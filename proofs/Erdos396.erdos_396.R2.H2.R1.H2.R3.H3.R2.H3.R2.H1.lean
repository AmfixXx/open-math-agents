import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order

open scoped BigOperators Classical


/-!
The finite residue-box and fibre estimates are adapted, with credit, from
@jleguina's PR #77834 (submitted with Claude Code):
https://github.com/lefttosolve2/open-math-agents/pull/77834.
We allow r = 1; the argument applies without alteration in that case.
The uniform rational estimate for the distinct step #77373 follows below.
Credit for its mathematical argument goes to @Katsurado, PR #77373 and
desk note #338455. This file supplies its formal completion.
-/

namespace ProgressionDigitCount

open Finset

/-- Lowest digit at most `k` and small higher digits up to position `j`. A separate definition, so
that the predicate is fully elaborated before its decidability instance is synthesized. -/
abbrev digitOK (p k j x : ℕ) : Prop := x % p ≤ k ∧ ∀ i ∈ Icc 2 j, 2 * (x % p ^ i) < p ^ i

/-- Residues below `p ^ j` with lowest digit at most `k` and small higher digits. -/
noncomputable def R (p k j : ℕ) : Finset ℕ := (range (p ^ j)).filter (digitOK p k j)

theorem card_R (p k : ℕ) (hp : 2 ≤ p) (j : ℕ) (hj : 1 ≤ j) :
    (R p k j).card ≤ (k + 1) * ((p + 1) / 2) ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero, mul_one]
    calc (R p k 1).card ≤ (range (k + 1)).card := by
          apply card_le_card
          intro x hx
          simp only [R, digitOK, mem_filter, mem_range, pow_one] at hx
          rw [mem_range]
          have : x % p = x := Nat.mod_eq_of_lt hx.1
          omega
      _ = k + 1 := card_range _
  | succ j hj ih =>
    have hpj : 0 < p ^ j := pow_pos (by omega) j
    have hle : (R p k (j + 1)).card ≤ ((R p k j) ×ˢ range ((p + 1) / 2)).card := by
      apply card_le_card_of_injOn (fun x => (x % p ^ j, x / p ^ j))
      · intro x hx
        obtain ⟨hxr, hxk, hxi⟩ := mem_filter.mp (mem_coe.mp hx)
        rw [mem_range] at hxr
        refine mem_coe.mpr (mem_product.mpr ⟨?_, ?_⟩)
        · show x % p ^ j ∈ R p k j
          refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpj), ?_, ?_⟩
          · rw [Nat.mod_mod_of_dvd x (dvd_pow_self p (by omega))]
            exact hxk
          · intro i hi
            obtain ⟨hi2, hij⟩ := mem_Icc.mp hi
            rw [Nat.mod_mod_of_dvd x (pow_dvd_pow p hij)]
            exact hxi i (mem_Icc.mpr ⟨hi2, by omega⟩)
        · show x / p ^ j ∈ range ((p + 1) / 2)
          have htop := hxi (j + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [Nat.mod_eq_of_lt hxr, pow_succ] at htop
          obtain ⟨D, hD⟩ : ∃ D, D = x / p ^ j := ⟨_, rfl⟩
          have hdiv : D * p ^ j ≤ x := by
            rw [hD]
            exact Nat.div_mul_le_self x (p ^ j)
          have h2 : 2 * D < p := by
            by_contra hcon
            have hcon' : p ≤ 2 * D := Nat.le_of_not_gt hcon
            have : p * p ^ j ≤ 2 * D * p ^ j := Nat.mul_le_mul_right _ hcon'
            nlinarith
          rw [mem_range, ← hD]
          omega
      · intro x _ x' _ h
        simp only [Prod.mk.injEq] at h
        calc x = x % p ^ j + p ^ j * (x / p ^ j) := (Nat.mod_add_div x _).symm
          _ = x' % p ^ j + p ^ j * (x' / p ^ j) := by rw [h.1, h.2]
          _ = x' := Nat.mod_add_div x' _
    rw [card_product, card_range] at hle
    have hexp : j + 1 - 1 = j - 1 + 1 := by omega
    calc (R p k (j + 1)).card ≤ (R p k j).card * ((p + 1) / 2) := hle
      _ ≤ (k + 1) * ((p + 1) / 2) ^ (j - 1) * ((p + 1) / 2) := Nat.mul_le_mul_right _ ih
      _ = (k + 1) * ((p + 1) / 2) ^ (j + 1 - 1) := by rw [hexp, pow_succ, mul_assoc]

theorem main (k M T p r : ℕ) (hM : 0 < M) (hp : p.Prime) (hp2 : 2 < p) (hpM : p.Coprime M)
    (hr : 1 ≤ r) (E : Finset ℕ) (hE : E ⊆ range T)
    (hcond : ∀ t ∈ E, (M * (t + 1) - 1) % p ≤ k ∧
      ∀ j ∈ Icc 2 r, 2 * ((M * (t + 1) - 1) % p ^ j) < p ^ j) :
    E.card ≤ (T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1) := by
  have hq : 0 < p ^ r := pow_pos hp.pos r
  have hmaps : ∀ t ∈ E, (M * (t + 1) - 1) % p ^ r ∈ R p k r := by
    intro t ht
    obtain ⟨h1, h2⟩ := hcond t ht
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
      exact h1
    · intro i hi
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (mem_Icc.mp hi).2)]
      exact h2 i hi
  have hcop : Nat.Coprime (p ^ r) M := Nat.Coprime.pow_left r hpM
  have hfiber : ∀ x, (E.filter (fun t => (M * (t + 1) - 1) % p ^ r = x)).card ≤
      T / p ^ r + 1 := by
    intro x
    calc (E.filter (fun t => (M * (t + 1) - 1) % p ^ r = x)).card ≤
        (range (T / p ^ r + 1)).card := by
          apply card_le_card_of_injOn (fun t => t / p ^ r)
          · intro t ht
            have ht' := (mem_filter.mp (mem_coe.mp ht)).1
            have htT : t < T := mem_range.mp (hE ht')
            refine mem_coe.mpr (mem_range.mpr ?_)
            exact Nat.lt_succ_of_le (Nat.div_le_div_right htT.le)
          · intro t ht t' ht' h
            have h1 := (mem_filter.mp (mem_coe.mp ht)).2
            have h2 := (mem_filter.mp (mem_coe.mp ht')).2
            have hmod : M * (t + 1) - 1 ≡ M * (t' + 1) - 1 [MOD p ^ r] := h1.trans h2.symm
            have hpos : 1 ≤ M * (t + 1) := Nat.mul_pos hM (Nat.succ_pos t)
            have hpos' : 1 ≤ M * (t' + 1) := Nat.mul_pos hM (Nat.succ_pos t')
            have hmod2 : M * (t + 1) ≡ M * (t' + 1) [MOD p ^ r] := by
              have := Nat.ModEq.add_right 1 hmod
              rwa [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hpos'] at this
            have hmod3 : t + 1 ≡ t' + 1 [MOD p ^ r] :=
              Nat.ModEq.cancel_left_of_coprime hcop hmod2
            have hmod4 : t % p ^ r = t' % p ^ r := Nat.ModEq.add_right_cancel' 1 hmod3
            have h' : t / p ^ r = t' / p ^ r := h
            calc t = t % p ^ r + p ^ r * (t / p ^ r) := (Nat.mod_add_div t _).symm
              _ = t' % p ^ r + p ^ r * (t' / p ^ r) := by rw [hmod4, h']
              _ = t' := Nat.mod_add_div t' _
      _ = T / p ^ r + 1 := card_range _
  rw [card_eq_sum_card_fiberwise (fun t ht => mem_coe.mpr (hmaps t (mem_coe.mp ht)))]
  calc ∑ x ∈ R p k r, (E.filter (fun t => (M * (t + 1) - 1) % p ^ r = x)).card
      ≤ ∑ x ∈ R p k r, (T / p ^ r + 1) := sum_le_sum (fun x _ => hfiber x)
    _ = (R p k r).card * (T / p ^ r + 1) := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ (k + 1) * ((p + 1) / 2) ^ (r - 1) * (T / p ^ r + 1) :=
        Nat.mul_le_mul_right _ (card_R p k (by omega) r (by omega))
    _ = (T / p ^ r + 1) * (k + 1) * ((p + 1) / 2) ^ (r - 1) := by ring

end ProgressionDigitCount


namespace ProgressionDigitCount

open Finset

/-- If every base-p digit is below half the base, no finite prefix carries. -/
theorem low_remainders (n p : ℕ)
    (hd : ∀ r : ℕ, 2 * ((n / p ^ r) % p) < p) (j : ℕ) :
    2 * (n % p ^ j) < p ^ j := by
  induction j with
  | zero => simp only [pow_zero, Nat.mod_one, Nat.mul_zero, Nat.zero_lt_one]
  | succ j ih =>
    rw [Nat.mod_pow_succ, pow_succ]
    have h := hd j
    have hmul := Nat.mul_le_mul_left (p ^ j) (Nat.succ_le_of_lt h)
    nlinarith

/-- The rational single-prime bound requested by reduction #77373. -/
theorem uniform_single_prime :
    ∀ k M T p d : ℕ, p.Prime → 2 < p → k < p → k + 1 < M →
      ¬ p ∣ M → p ^ (d + 1) ≤ T →
      let S := (Finset.range T).filter (fun t =>
        (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) ∧
        ∀ r : ℕ, 2 * (((M * (t + 1) - 1) / p ^ r) % p) < p)
      (S.card : ℚ) ≤ (2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d) *
        (1 / (p : ℚ)) := by
  classical
  intro k M T p d hp hp2 hk hM hcop hT
  let S := (range T).filter (fun t =>
    (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) ∧
    ∀ r : ℕ, 2 * (((M * (t + 1) - 1) / p ^ r) % p) < p)
  change (S.card : ℚ) ≤ _
  have hcop' : p.Coprime M := hp.coprime_iff_not_dvd.mpr hcop
  have hraw := main k M T p (d + 1) (by omega) hp hp2 hcop' (by omega) S
    (filter_subset _ _) (by
      intro t ht
      obtain ⟨_, ⟨i, hi, hdi⟩, hlow⟩ := mem_filter.mp ht
      have hpos : M ≤ M * (t + 1) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (Nat.succ_le_succ (Nat.zero_le t))
      have hni : i ≤ M * (t + 1) - 1 := by omega
      have hmod : (M * (t + 1) - 1) % p = i := by
        rw [← Nat.sub_add_cancel hni, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdi,
          zero_add]
        simp only [Nat.mod_eq_of_lt (lt_of_le_of_lt hi hk)]
      refine ⟨by omega, ?_⟩
      intro j _
      exact low_remainders _ p hlow j)
  simp only [Nat.add_sub_cancel] at hraw
  have hrawQ : (S.card : ℚ) ≤
      ((T / p ^ (d + 1) + 1 : ℕ) : ℚ) * ((k : ℚ) + 1) *
        (((p + 1) / 2 : ℕ) : ℚ) ^ d := by
    exact_mod_cast hraw
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hblockN : (T / p ^ (d + 1) + 1) * p ^ (d + 1) ≤ 2 * T := by
    have hdiv := Nat.div_mul_le_self T (p ^ (d + 1))
    nlinarith
  have hblock : ((T / p ^ (d + 1) + 1 : ℕ) : ℚ) ≤
      2 * (T : ℚ) / (p : ℚ) ^ (d + 1) := by
    apply (le_div_iff₀ (pow_pos hpQ _)).mpr
    exact_mod_cast hblockN
  have hhalfN : 3 * ((p + 1) / 2) ≤ 2 * p := by
    have hdiv := Nat.div_mul_le_self (p + 1) 2
    omega
  have hhalf : (((p + 1) / 2 : ℕ) : ℚ) ≤ (2 / 3 : ℚ) * p := by
    have hh : (3 : ℚ) * (((p + 1) / 2 : ℕ) : ℚ) ≤ 2 * p := by
      exact_mod_cast hhalfN
    linarith
  have hpow : ((((p + 1) / 2 : ℕ) : ℚ) ^ d) ≤ ((2 / 3 : ℚ) * p) ^ d :=
    pow_le_pow_left₀ (by positivity) hhalf d
  calc
    (S.card : ℚ) ≤ ((T / p ^ (d + 1) + 1 : ℕ) : ℚ) * ((k : ℚ) + 1) *
        (((p + 1) / 2 : ℕ) : ℚ) ^ d := hrawQ
    _ ≤ (2 * (T : ℚ) / (p : ℚ) ^ (d + 1)) * ((k : ℚ) + 1) *
        (((p + 1) / 2 : ℕ) : ℚ) ^ d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hblock (by positivity)) (by positivity)
    _ ≤ (2 * (T : ℚ) / (p : ℚ) ^ (d + 1)) * ((k : ℚ) + 1) *
        ((2 / 3 : ℚ) * p) ^ d := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d) *
        (1 / (p : ℚ)) := by
      rw [mul_pow, pow_succ]
      field_simp [ne_of_gt hpQ]

end ProgressionDigitCount

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2.H1 :=
  ProgressionDigitCount.uniform_single_prime
