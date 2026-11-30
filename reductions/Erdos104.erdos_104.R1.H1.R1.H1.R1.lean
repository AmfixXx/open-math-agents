import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1

-- Credit: @AmfixXx (Symetria)
-- A quantitative triangle-removal consequence for incidence families.
-- The graph has three disjoint vertex parts.  Every member of U supplies
-- a transversal triangle; every edge is supported by at most two members.
-- Making the graph triangle-free therefore requires deleting at least
-- |U|/2 edges.  Apply the triangle-removal lemma on the ambient vertex set.
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧
    ∀ (α β : Type) (Q A B C : Finset α) (U : Finset β) (R : α → β → Prop),
      A ⊆ Q → B ⊆ Q → C ⊆ Q → Disjoint A B → Disjoint A C → Disjoint B C →
      (∀ s ∈ U, ∃ a ∈ A, ∃ b ∈ B, ∃ d ∈ C, R a s ∧ R b s ∧ R d s) →
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b →
        {s ∈ (U : Set β) | R a s ∧ R b s}.ncard ≤ 2) →
      ρ * (Q.card : ℝ)^2 ≤ (U.card : ℝ) →
      η * (Q.card : ℝ)^3 ≤
        ({x : α × α × α | x.1 ∈ A ∧ x.2.1 ∈ B ∧ x.2.2 ∈ C ∧
          (∃ s ∈ U, R x.1 s ∧ R x.2.1 s) ∧
          (∃ s ∈ U, R x.1 s ∧ R x.2.2 s) ∧
          (∃ s ∈ U, R x.2.1 s ∧ R x.2.2 s)}.ncard : ℝ)

-- Localize to a single ordered triple of small grid cells.  All genuine
-- triangles have determinant at least 1/16, and the coordinate perturbation
-- bound for a mesh 1/1024 gives at least 1/32 for every mixed triple too.
-- A fixed mesh has finitely many ordered cell triples, independent of |Q|.
def H2 : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (Q : Finset ℝ²),
    (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) →
    ∀ (T : Finset (Sphere ℝ²)),
      (∀ s ∈ T, s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → (1 / 2 : ℝ) ≤ dist a b ∧ dist a b ≠ 2)) →
      ∃ (A B C : Finset ℝ²) (U : Finset (Sphere ℝ²)),
        A ⊆ Q ∧ B ⊆ Q ∧ C ⊆ Q ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
        U ⊆ T ∧ κ * (T.card : ℝ) ≤ (U.card : ℝ) ∧
        (∀ x ∈ A, ∀ y ∈ A, ∀ i : Fin 2, |x i - y i| ≤ (1/1024 : ℝ)) ∧
        (∀ x ∈ B, ∀ y ∈ B, ∀ i : Fin 2, |x i - y i| ≤ (1/1024 : ℝ)) ∧
        (∀ x ∈ C, ∀ y ∈ C, ∀ i : Fin 2, |x i - y i| ≤ (1/1024 : ℝ)) ∧
        (∀ a ∈ A, ∀ b ∈ B, ∀ d ∈ C,
          (1/32 : ℝ) ≤ |(b 0-a 0)*(d 1-a 1)-(b 1-a 1)*(d 0-a 0)|) ∧
        (∀ s ∈ U, ∃ a ∈ A, ∃ b ∈ B, ∃ d ∈ C, a ∈ s ∧ b ∈ s ∧ d ∈ s)

-- Remaining geometric question: count mixed triangles of the local
-- tripartite contact-shadow relation, not the circles themselves.
-- Three edges may come from three different circles in U.
def H3 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ (Q A B C : Finset ℝ²), N ≤ Q.card →
    (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) →
    A ⊆ Q → B ⊆ Q → C ⊆ Q → Disjoint A B → Disjoint A C → Disjoint B C →
    (∀ x ∈ A, ∀ y ∈ A, ∀ i : Fin 2, |x i - y i| ≤ (1/1024 : ℝ)) →
    (∀ x ∈ B, ∀ y ∈ B, ∀ i : Fin 2, |x i - y i| ≤ (1/1024 : ℝ)) →
    (∀ x ∈ C, ∀ y ∈ C, ∀ i : Fin 2, |x i - y i| ≤ (1/1024 : ℝ)) →
    (∀ a ∈ A, ∀ b ∈ B, ∀ d ∈ C,
      (1/32 : ℝ) ≤ |(b 0-a 0)*(d 1-a 1)-(b 1-a 1)*(d 0-a 0)|) →
    ∀ U : Finset (Sphere ℝ²),
      (∀ s ∈ U, s.radius = 1 ∧ {p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3 ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → (1 / 2 : ℝ) ≤ dist a b ∧ dist a b ≠ 2)) →
      (∀ s ∈ U, ∃ a ∈ A, ∃ b ∈ B, ∃ d ∈ C, a ∈ s ∧ b ∈ s ∧ d ∈ s) →
      ({x : ℝ² × ℝ² × ℝ² | x.1 ∈ A ∧ x.2.1 ∈ B ∧ x.2.2 ∈ C ∧
        (∃ s ∈ U, x.1 ∈ s ∧ x.2.1 ∈ s) ∧
        (∃ s ∈ U, x.1 ∈ s ∧ x.2.2 ∈ s) ∧
        (∃ s ∈ U, x.2.1 ∈ s ∧ x.2.2 ∈ s)}.ncard : ℝ) ≤ e * (Q.card : ℝ)^3

lemma count_swap {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) =
      ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  classical
  have h : (∑ a ∈ A, ∑ b ∈ B, if R a b then (1 : ℕ) else 0) =
      ∑ b ∈ B, ∑ a ∈ A, if R a b then (1 : ℕ) else 0 := Finset.sum_comm
  simpa only [Finset.sum_boole, Nat.cast_id] using h

lemma pair_cap (U : Finset (Sphere ℝ²)) (a b : ℝ²) (hab : a ≠ b)
    (hu : ∀ s ∈ U, s.radius = 1) :
    {s ∈ (U : Set (Sphere ℝ²)) | a ∈ s ∧ b ∈ s}.ncard ≤ 2 := by
  classical
  obtain ⟨hf, hb⟩ :=
    OMA.R_Erdos104_erdos_104_R1_H1_R1.Erdos104Loc.pair_circles_finite hab
  have hsub : {s ∈ (U : Set (Sphere ℝ²)) | a ∈ s ∧ b ∈ s} ⊆
      {s : Sphere ℝ² | s.radius = 1 ∧ a ∈ s ∧ b ∈ s} := by
    rintro s ⟨hs,ha,hb'⟩
    exact ⟨hu s hs,ha,hb'⟩
  exact (Set.ncard_le_ncard hsub hf).trans hb

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos104_erdos_104_R1_H1_R1.H1 := by
  classical
  intro hgraph hloc hgeom c hc
  obtain ⟨κ,hκ,hK⟩ := hloc
  obtain ⟨η,hη,hG⟩ := hgraph (κ*c/3) (by positivity)
  obtain ⟨N,hN⟩ := hgeom (η/2) (by positivity)
  refine ⟨max 1 N, ?_⟩
  intro Q hQ hbox T hgood hall
  let n : ℝ := Q.card
  have hn : 0 < n := by
    have hq : 1 ≤ Q.card := (le_max_left 1 N).trans hQ
    dsimp [n]
    exact_mod_cast (show 0 < Q.card by omega)
  have hQN : N ≤ Q.card := (le_max_right 1 N).trans hQ
  have hcontacts (s : Sphere ℝ²) (hs : s ∈ T) : (Q.filter (fun p => p ∈ s)).card = 3 :=
    (OMA.R_Erdos104_erdos_104_R1_H1_R1.Erdos104Loc.contacts_card Q s).trans (hgood s hs).2.1
  have hinc : (∑ p ∈ Q, ((T.filter (fun s => p ∈ s)).card : ℝ)) =
      ∑ s ∈ T, ((Q.filter (fun p => p ∈ s)).card : ℝ) := by
    have hnat := count_swap Q T (fun p s => p ∈ s)
    have hreal := congrArg (fun x : ℕ => (x : ℝ)) hnat
    simp only [Nat.cast_sum] at hreal
    convert hreal using 1 <;>
      apply Finset.sum_congr rfl <;> intro i hi <;>
      apply congrArg (fun U : Finset _ => (U.card : ℝ)) <;>
      ext x <;> simp only [Finset.mem_filter]
  have hlower : c * n ^ 2 ≤ 3 * (T.card : ℝ) := by
    calc
      _ = ∑ _p ∈ Q, c * n := by simp only [Finset.sum_const, nsmul_eq_mul] <;> change _ = n * (c * n) <;> ring
      _ ≤ ∑ p ∈ Q, ((T.filter (fun s => p ∈ s)).card : ℝ) := Finset.sum_le_sum hall
      _ = _ := hinc
      _ = ∑ _s ∈ T, (3 : ℝ) := Finset.sum_congr rfl (fun s hs => by rw [hcontacts s hs]; norm_num)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  obtain ⟨A,B,C,U,hA,hB,hC,hAB,hAC,hBC,hUT,hU,hsA,hsB,hsC,hdet,hhit⟩ :=
    hK Q hbox T hgood
  have huGood (s : Sphere ℝ²) (hs : s ∈ U) := hgood s (hUT hs)
  have hcap (a : ℝ²) (_ha : a ∈ Q) (b : ℝ²) (_hb : b ∈ Q) (hab : a ≠ b) :
      {s ∈ (U : Set (Sphere ℝ²)) | a ∈ s ∧ b ∈ s}.ncard ≤ 2 :=
    pair_cap U a b hab (fun s hs => (huGood s hs).1)
  have hdens : (κ*c/3) * n^2 ≤ (U.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlower hκ.le
    have hq : (κ*c/3) * n^2 ≤ κ * (T.card : ℝ) := by nlinarith only [hm]
    exact hq.trans hU
  have hlarge := hG ℝ² (Sphere ℝ²) Q A B C U (fun p s => p ∈ s)
    hA hB hC hAB hAC hBC hhit hcap hdens
  have hsmall := hN Q A B C hQN hbox hA hB hC hAB hAC hBC hsA hsB hsC hdet U huGood hhit
  have hpos : 0 < η * n^3 := mul_pos hη (pow_pos hn _)
  change η*n^3 ≤ _ at hlarge
  change _ ≤ (η/2)*n^3 at hsmall
  have hhalf : (η/2)*n^3 = η*n^3/2 := by ring
  rw [hhalf] at hsmall
  linarith only [hlarge,hsmall,hpos]

end OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1
