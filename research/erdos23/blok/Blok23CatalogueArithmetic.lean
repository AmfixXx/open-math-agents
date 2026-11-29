import Mathlib

/-! Auxiliary finite certificates, not a proof of the complete n5 target.
The six catalogue rows are from the upstream reduction n5.R2.H2.R3.
No claim that the catalogue is complete is made here. -/
namespace Blok23Catalogue
open Finset

def cap : Fin 5 → ℕ := ![5,4,5,5,4]
def profiles : Fin 6 → Fin 5 → ℕ := ![
  ![5,0,5,0,0], ![0,4,0,5,0], ![0,0,5,0,4],
  ![5,0,0,5,0], ![0,4,0,0,4], ![5,0,1,1,0]]
def side (i j : Fin 5) : Bool := decide (j = i ∨ j = i+1 ∨ j = i+3)
def baseCost (i : Fin 5) : ℕ := if i=2 then 25 else 20

def cost (a b : Fin 5 → ℕ) (e : Bool) (i : Fin 5) (x y : Bool) : ℕ :=
  baseCost i + (∑ j, if side i j = x then a j else 0) +
  (∑ j, if side i j = y then b j else 0) + (if e && (x == y) then 1 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem maximal_profiles_certificate : ∀ a b : Fin 6, ∀ e : Bool,
    ∃ (i : Fin 5) (x y : Bool), cost (profiles a) (profiles b) e i x y ≤ 25 := by
  decide +kernel

def admissible (a : Fin 5 → Fin 6) : Prop :=
  (∀ i, (a i).val ≤ cap i) ∧
  ((∀ i, (a i).val * (a (i+1)).val = 0) ∨
    (a 1 = 0 ∧ a 4 = 0 ∧ a 2 = 1 ∧ a 3 = 1))

-- This checks bounded five-tuples; compilation cost is unmeasured.
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem bounded_profile_certificate : ∀ a : Fin 5 → Fin 6,
    admissible a → ∃ z : Fin 6, ∀ j, (a j).val ≤ profiles z j := by
  unfold admissible
  decide +kernel

end Blok23Catalogue
