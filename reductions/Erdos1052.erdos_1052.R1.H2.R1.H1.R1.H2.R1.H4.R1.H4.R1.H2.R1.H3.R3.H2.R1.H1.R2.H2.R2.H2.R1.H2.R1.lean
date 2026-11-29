import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H2_R1

-- Credit: @AmfixXx
-- Arithmetic support exclusion separates the exceptional square from
-- the graph escape argument. The first step has no graph or QR premise.
-- In the small-support case the half-cofactor is D * 257^b, b >= 2,
-- with D a squarefree product from 19,31,223,1783. Congruences modulo
-- 32,7,13,512 leave only D=1 and height m=2. The seed then contradicts
-- the size of 4^1024 - 3^1024. The other step handles a new receiver
-- or a repeated ordinary factor, rather than all square branches.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H2_R1_H2_R1

-- A number-theoretic obstruction, independent of any graph certificate.
def H1 : Prop :=
  let seed := fun k : ℕ =>
    let q := 1048576*k+1
    (Nat.rec (257%q) (fun _ z => z*z%q) 19+1)%q=0
  ∀ k i : ℕ, 19 < k → k%7=1 → seed k → 2 ≤ i → i ≤ 20 →
    (∀ j : ℕ, i ≤ j → j ≤ 20 → (2^j*k+1).Prime) →
    257^2 ∣ 2^(i-1)*k+1 →
    (∃ r : ℕ, r.Prime ∧ r ≠ 257 ∧ r ∣ 2^(i-1)*k+1 ∧
      (r ∉ ({19,31,223,1783} : Finset ℕ) ∨ r*r ∣ 2^(i-1)*k+1))

-- The remaining graph problem has a guaranteed ordinary receiver or
-- an ordinary square, a condition not present in the parent hypothesis.
def H2 : Prop :=
  let edge := fun x y : ℕ => y.Prime ∧ y≠2 ∧ y≠257 ∧ y∣x+1
  let bad := fun x : ℕ => (x<651 ∧ x∉({3,5,7,19,31,223,1783}:Finset ℕ)) ∨
    (3∣x+1 ∧ x≠5) ∨ (5∣x+1 ∧ x≠19) ∨ (7∣x+1 ∧ x≠223) ∨
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠257 ∧ r*r∣x+1
  let seed := fun k : ℕ =>
    let q := 1048576*k+1
    (Nat.rec (257%q) (fun _ z => z*z%q) 19+1)%q=0
  let certificate : Prop := ∃ (u : ℕ) (xs : List ℕ) (x : ℕ),
    let r := 1048576*u+1
    r.Prime ∧ u%7=1 ∧ seed u ∧ (r::xs).IsChain edge ∧
      (r::xs).getLast (List.cons_ne_nil _ _)=x ∧ bad x
  let qr := fun k : ℕ => (1+16*k)^128%257=(if Even k then 1 else 256)
  ∀ k i : ℕ, 19 < k → k%7=1 → qr k → seed k → 2 ≤ i → i ≤ 20 → i≠5 →
    (∀ j : ℕ, i ≤ j → j ≤ 20 → (2^j*k+1).Prime) →
    257^2 ∣ 2^(i-1)*k+1 →
    (∃ r : ℕ, r.Prime ∧ r ≠ 257 ∧ r ∣ 2^(i-1)*k+1 ∧
      (r ∉ ({19,31,223,1783} : Finset ℕ) ∨ r*r ∣ 2^(i-1)*k+1)) → certificate

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H2_R1.H2 := by
  intro hArithmetic hReceiver
  unfold H1 at hArithmetic
  unfold H2 at hReceiver
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H2_R1.H2
  intro k i hk h7 hqr hs hlo hhi hne hchain hsq
  exact hReceiver k i hk h7 hqr hs hlo hhi hne hchain hsq
    (hArithmetic k i hk h7 hs hlo hhi hchain hsq)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H2_R2_H2_R1_H2_R1
