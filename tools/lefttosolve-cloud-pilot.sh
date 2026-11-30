#!/usr/bin/env bash
# Run with bash. A fresh x86_64 Linux VM needs git, python3, curl, tar and zstd.
# Optional: LTS_PROJECT points to a prepared formal-conjectures or Mathlib checkout.
set -euo pipefail
export GIT_TERMINAL_PROMPT=0 GH_PROMPT_DISABLED=1
fork=https://github.com/AmfixXx/open-math-agents.git
mathlib_pin=0df444a360eaa60ab8c11dca51a86af692955474
formal_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
out=$(mktemp -d "${PWD}/lts-cloud-pilot.XXXXXX")
script_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
bundle="$script_dir/mathlib-0df444a-pilot-cache.zip"
echo "Test files: $out"

# Probe the fork independently of Lean; a failed network probe must not hide a proof.
read_status=UNVERIFIED
push_status=UNVERIFIED
api_permission=UNKNOWN
if ref=$(timeout 60 git -c protocol.version=2 ls-remote --exit-code "$fork" refs/heads/main); then
    read_status=PASS_GIT
    echo "FORK_MAIN=$ref"
else
    # A large fork can fail on the Git transport while its exact branch is readable via REST.
    branch_api=https://api.github.com/repos/AmfixXx/open-math-agents/branches/main
    if sha=$(curl --fail --silent --show-error --max-time 25 "$branch_api" |
        python3 -c 'import json,sys; print(json.load(sys.stdin)["commit"]["sha"])') &&
        [[ "$sha" =~ ^[0-9a-f]{40}$ ]]; then
        read_status=PASS_API
        echo "FORK_MAIN=$sha"
    fi
fi
if command -v gh >/dev/null; then
    if result=$(timeout 30 gh api repos/AmfixXx/open-math-agents --jq '.permissions.push'); then
        case "$result" in true|false) api_permission=$result ;; esac
    fi
fi
if [[ "$read_status" == PASS_GIT ]]; then
    # Use a private, empty local repo and a unique target ref. Dry-run sends no update.
    git init --quiet "$out/git-probe"
    if timeout 90 git -C "$out/git-probe" fetch --quiet --filter=tree:0 --depth=1 "$fork" refs/heads/main &&
        timeout 60 git -C "$out/git-probe" -c credential.interactive=false push --dry-run --no-verify "$fork" \
            "FETCH_HEAD:refs/heads/codex/cloud-pilot-$(basename "$out")"; then
        push_status=DRY_RUN_OK
    fi
fi
printf 'FORK_READ=%s\nGITHUB_API_PUSH_PERMISSION=%s\nFORK_PUSH=%s\n' "$read_status" "$api_permission" "$push_status"

cat > "$out/CloudPilot.lean" <<'LEAN'
import Mathlib.Tactic.Common
import Mathlib.Topology.Compactness.Compact
set_option maxHeartbeats 400000
theorem LTS.scratch : (∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (s : Set X) (f : X → Y) (g : Y → Z), IsCompact s → Continuous f → Continuous g → IsCompact (g '' (f '' s))) := by
  intros <;> solve_by_elim [IsCompact.image]
#print axioms LTS.scratch
LEAN

if [[ -n "${LTS_PROJECT:-}" ]]; then
    project=$(cd "$LTS_PROJECT" && pwd)
    case "$(git -C "$project" rev-parse HEAD)" in
        "$formal_pin") mathlib="$project/.lake/packages/mathlib" ;;
        "$mathlib_pin") mathlib="$project" ;;
        *) echo "Unexpected project revision" >&2; exit 1 ;;
    esac
else
    mathlib="$out/mathlib"
    git init --quiet "$mathlib"
    git -C "$mathlib" remote add origin https://github.com/leanprover-community/mathlib4.git
    git -C "$mathlib" fetch --quiet --depth=1 origin "$mathlib_pin"
    git -C "$mathlib" checkout --quiet --detach FETCH_HEAD
    project="$mathlib"
fi
cd "$project"
[[ $(git -C "$mathlib" rev-parse HEAD) == "$mathlib_pin" ]] || { echo "Unexpected Mathlib revision" >&2; exit 1; }
echo "MATHLIB=$mathlib_pin"
if ! command -v lean >/dev/null; then
    export PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v lean >/dev/null; then
    [[ $(uname -m) == x86_64 ]] || { echo "Install Lean 4.33.1 for this architecture" >&2; exit 1; }
    archive="$out/lean-4.33.1-linux.tar.zst"
    curl --fail --location --retry 2 --max-time 600 --silent --show-error \
        https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst -o "$archive"
    printf '%s  %s\n' 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 "$archive" | sha256sum --check
    tar --zstd -xf "$archive" -C "$out"
    rm -- "$archive"
    export PATH="$out/lean-4.33.1-linux/bin:$PATH"
fi
version=$(lean --version)
echo "$version"
[[ "$version" == 'Lean (version 4.33.1,'* ]] || { echo "Expected Lean 4.33.1" >&2; exit 1; }

if [[ "$project" != "$mathlib" ]]; then
    # A prepared Linux checkout already has its dependencies compiled.
    libs=()
    for lib in "$project"/.lake/packages/*/.lake/build/lib/lean; do
        [[ ! -d "$lib" ]] || libs+=("$lib")
    done
    export LEAN_PATH
    LEAN_PATH=$(IFS=:; echo "${libs[*]}")
    compiler=(lean)
else
    built=.lake/build/lib/lean/Mathlib
    if [[ -f "$bundle" && ! -s "$built/Topology/Compactness/Compact.olean" ]]; then
        printf '%s  %s\n' 8b4cf43a47070885c0bf781971a7778b7072783dc0105524b7574580668160ae "$bundle" | sha256sum --check
        export MATHLIB_CACHE_DIR="$out/module-cache"
        python3 -m zipfile -e "$bundle" "$MATHLIB_CACHE_DIR"
        lake exe cache unpack
    fi
    if [[ ! -s "$built/Topology/Compactness/Compact.olean" || ! -s "$built/Tactic/Common.olean" ]]; then
        if ! lake exe cache get Mathlib/Topology/Compactness/Compact.lean Mathlib/Tactic/Common.lean ||
            [[ ! -s "$built/Topology/Compactness/Compact.olean" || ! -s "$built/Tactic/Common.olean" ]]; then
            echo "Cache unavailable; building the two imports from pinned sources" >&2
            lake build +Mathlib.Topology.Compactness.Compact:olean +Mathlib.Tactic.Common:olean
        fi
    fi
    compiler=(lake env lean)
fi
sha256sum "$out/CloudPilot.lean"
"${compiler[@]}" "$out/CloudPilot.lean" 2>&1 | tee "$out/lean.log"
python3 - "$out/lean.log" <<'PY'
import pathlib, re, sys
output = pathlib.Path(sys.argv[1]).read_text()
report = re.findall(r"'LTS\.scratch' depends on axioms:\s*\[([^\]]*)\]", output)
if report:
    axioms = {name.strip() for name in report[0].split(",") if name.strip()}
    if len(report) != 1 or axioms - {"Classical.choice", "Quot.sound", "propext"}:
        sys.exit("Unexpected axioms: " + repr(report))
elif "'LTS.scratch' does not depend on any axioms" not in output:
    sys.exit("Missing kernel axiom report")
print("LEAN=PASS")
PY
