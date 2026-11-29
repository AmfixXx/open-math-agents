import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1

open Finset Filter EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1

-- Credit: @AmfixXx (Symetria)
-- Green–Tao, On sets defining few ordinary lines, Thm. 2.4 and Prop. 2.1, 2.3.
-- Isolate a weaker structural consequence: outside a distinguished line
-- there are no collinear triples, except in the origin-added Boroczky
-- family, where the line already balances the remaining points.
-- No balance constraint is imposed on the triple-free branch.
def H1 : Prop :=
  ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
    ∃ a b : ℝ², a ≠ b ∧ ∃ p ∈ s, p ∉ line[ℝ,a,b] ∧
      3 ≤ (s.filter (· ∈ line[ℝ,a,b])).card ∧
      ((∀ u v : ℝ², u ∈ s → u ∉ line[ℝ,a,b] → v ∈ s →
        v ∉ line[ℝ,a,b] → u ≠ v →
        (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,u,v])).card ≤ 2) ∨
        ∃ e ∈ s.filter (· ∉ line[ℝ,a,b]),
          ((s.filter (· ∉ line[ℝ,a,b])).erase e).card ≤
            (s.filter (· ∈ line[ℝ,a,b])).card)

-- If m points lie on the core line and k off it, count mixed pairs and
-- unordered off-line pairs. With X mixed ordinary lines and Y off-only
-- ordinary lines, 2(X+Y)+k(m+1)=3X+k². Core-only ordinary lines are absent
-- since m >= 3. This counting lemma is independent of the structural step.
def H2 : Prop :=
  ∀ (s : Finset ℝ²) (a b : ℝ²), a ≠ b →
    3 ≤ (s.filter (· ∈ line[ℝ,a,b])).card →
    (s.filter (· ∈ line[ℝ,a,b])).card + 2 ≤
      (s.filter (· ∉ line[ℝ,a,b])).card →
    (∀ u v : ℝ², u ∈ s → u ∉ line[ℝ,a,b] → v ∈ s →
      v ∉ line[ℝ,a,b] → u ≠ v →
      (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,u,v])).card ≤ 2) →
    let m := (s.filter (· ∈ line[ℝ,a,b])).card
    let k := (s.filter (· ∉ line[ℝ,a,b])).card
    let X := ((ordinaryLines s).filter
      (fun l => ∃ p ∈ s, p ∈ line[ℝ,a,b] ∧ p ∈ l)).card
    3 * X + k * k ≤ 2 * (ordinaryLines s).card + k * (m + 1)

-- Projectively send the core line to infinity. In each selected direction
-- the two extreme supporting lines of the off-line convex hull either
-- give singleton fibers or consume distinct hull edges. There are at most
-- k edges, so at least 2m-k mixed ordinary lines. The triple-free condition
-- and k >= m+2 >= 5 guarantee a two-dimensional off-line hull.
def H3 : Prop :=
  ∀ (s : Finset ℝ²) (a b : ℝ²), a ≠ b →
    3 ≤ (s.filter (· ∈ line[ℝ,a,b])).card →
    (s.filter (· ∈ line[ℝ,a,b])).card + 2 ≤
      (s.filter (· ∉ line[ℝ,a,b])).card →
    (∀ u v : ℝ², u ∈ s → u ∉ line[ℝ,a,b] → v ∈ s →
      v ∉ line[ℝ,a,b] → u ≠ v →
      (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,u,v])).card ≤ 2) →
    let m := (s.filter (· ∈ line[ℝ,a,b])).card
    let k := (s.filter (· ∉ line[ℝ,a,b])).card
    let X := ((ordinaryLines s).filter
      (fun l => ∃ p ∈ s, p ∈ line[ℝ,a,b] ∧ p ∈ l)).card
    2 * m ≤ X + k

-- Quantitative arithmetic: in the unbalanced branch, the two independent
-- geometric estimates imply at least n-4 ordinary lines. The nonnegative
-- remainder in the calculation is exactly (k-m-2)(k-4).
lemma deficit_bound (m k X t : ℕ) (hk : m + 2 ≤ k) (hk4 : 4 ≤ k)
    (hc : 3 * X + k * k ≤ 2 * t + k * (m + 1))
    (hs : 2 * m ≤ X + k) : m + k ≤ t + 4 := by
  have hkZ : (m : ℤ) + 2 ≤ (k : ℤ) := by exact_mod_cast hk
  have hk4Z : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk4
  have hcZ : 3 * (X : ℤ) + (k : ℤ) * (k : ℤ) ≤
      2 * (t : ℤ) + (k : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast hc
  have hsZ : 2 * (m : ℤ) ≤ (X : ℤ) + (k : ℤ) := by exact_mod_cast hs
  have hp : 0 ≤ ((k : ℤ) - (m : ℤ) - 2) * ((k : ℤ) - 4) :=
    mul_nonneg (by linarith) (by linarith)
  have ht : (m : ℤ) + (k : ℤ) ≤ (t : ℤ) + 4 := by
    nlinarith only [hcZ, hsZ, hp]
  exact_mod_cast ht

theorem main : H1 → H2 → H3 → OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1.H1 := by
  classical
  intro hstructure hcount hsupport
  obtain ⟨C,N,hC⟩ := hstructure
  refine ⟨max C 5, N, ?_⟩
  intro s hn hnc hsmall
  have hsmallC : (ordinaryLines s).card + C ≤ s.card :=
    (Nat.add_le_add_left (le_max_left C 5) _).trans hsmall
  have hsmall5 : (ordinaryLines s).card + 5 ≤ s.card :=
    (Nat.add_le_add_left (le_max_right C 5) _).trans hsmall
  obtain ⟨a,b,hab,p,hp,hpo,hm3,hcases⟩ := hC s hn hnc hsmallC
  refine ⟨a,b,p,hp,hpo,?_⟩
  let m := (s.filter (· ∈ line[ℝ,a,b])).card
  let k := (s.filter (· ∉ line[ℝ,a,b])).card
  let X := ((ordinaryLines s).filter
    (fun l => ∃ q ∈ s, q ∈ line[ℝ,a,b] ∧ q ∈ l)).card
  have hpart : m + k = s.card := card_filter_add_card_filter_not _
  change 3 ≤ m at hm3
  change s.card ≤ 2 * m + 1
  by_contra! hbad
  have hk : m + 2 ≤ k := by omega
  have hk4 : 4 ≤ k := by omega
  rcases hcases with hfree | ⟨e,he,hdel⟩
  · have hc := hcount s a b hab hm3 hk hfree
    have hs := hsupport s a b hab hm3 hk hfree
    change 3 * X + k * k ≤ 2 * (ordinaryLines s).card + k * (m + 1) at hc
    change 2 * m ≤ X + k at hs
    have hlow := deficit_bound m k X (ordinaryLines s).card hk hk4 hc hs
    omega
  · rw [card_erase_of_mem he] at hdel
    change k - 1 ≤ m at hdel
    omega

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1
