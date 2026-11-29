import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2
import Mathlib

-- Credit: @AmfixXx
-- Split the joint large-prime density problem from a uniform cutoff-transfer estimate.
-- The latter has a written proof using the residue-box count of Katsurado (#77373)
-- and the prime reciprocal asymptotic; the density hypothesis is still open.
-- The budget is 2(k+1) * 2^(-L)/(L+1), rather than 12(k+1) * (2/3)^L.

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2_H2_R1

open Finset
open scoped BigOperators Classical

/-- For fixed M the square-root correction is eventually smaller than any
positive multiple of the prefix length. -/
private theorem sqrt_overhead (k M : ℕ) (η : ℚ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
      ((k:ℚ)+1)*((Nat.sqrt (M*T):ℚ)+1) ≤ η*(T:ℚ) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2*((k:ℚ)+1)/η)
  have hc : 2*((k:ℚ)+1) ≤ η*(q:ℚ) := by
    have hh := (div_lt_iff₀ hη).mp hq
    simpa only [mul_comm (q:ℚ) η] using hh.le
  refine ⟨max q (M*q*q), ?_⟩
  intro T hT
  have hqT : q ≤ T := (le_max_left _ _).trans hT
  have hMq : M*q*q ≤ T := (le_max_right _ _).trans hT
  have hsq : (q*Nat.sqrt (M*T))*(q*Nat.sqrt (M*T)) ≤ T*T := calc
    _ = q*q*(Nat.sqrt (M*T)*Nat.sqrt (M*T)) := by ring
    _ ≤ q*q*(M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le (M*T))
    _ = (M*q*q)*T := by ring
    _ ≤ T*T := Nat.mul_le_mul_right T hMq
  have hmul : q*Nat.sqrt (M*T) ≤ T := by
    by_contra! h
    exact (not_lt_of_ge hsq) (Nat.mul_self_lt_mul_self_iff.mpr h)
  have hmulQ : (q:ℚ)*(Nat.sqrt (M*T):ℚ) ≤ (T:ℚ) := by exact_mod_cast hmul
  have hqTQ : (q:ℚ) ≤ (T:ℚ) := by exact_mod_cast hqT
  calc
    _ = (2*((k:ℚ)+1))*((Nat.sqrt (M*T):ℚ)+1)/2 := by ring
    _ ≤ (η*(q:ℚ))*((Nat.sqrt (M*T):ℚ)+1)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by norm_num)
    _ = η*((q:ℚ)*(Nat.sqrt (M*T):ℚ)+(q:ℚ))/2 := by ring
    _ ≤ η*((T:ℚ)+(T:ℚ))/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hmulQ hqTQ) hη.le) (by norm_num)
    _ = _ := by ring

/-- A fixed cutoff with enough joint mass along arbitrarily long prefixes.
The cutoff and the positive margin may depend on k but not on the smooth modulus. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B L : ℕ, ∃ η : ℚ, 2 ≤ B ∧ k < B ∧ 0 < η ∧
    ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ N : ℕ, ∃ T : ℕ, N ≤ T ∧ 0 < T ∧
      let A := (range T).filter (fun t => ∀ p : ℕ, p.Prime → B < p → T < p^(L+1) →
        ∀ i ≤ k, p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p))
      (((k:ℚ)+1)/(B:ℚ) + 2*((k:ℚ)+1)*(1/2:ℚ)^L/((L:ℚ)+1) + η)*(T:ℚ)
        ≤ (A.card:ℚ)

/-- Uniform asymptotic cost of increasing a cutoff. This has no positive-density
assumption and is a one-prime counting problem followed by a union bound. -/
def H2 : Prop :=
  ∀ k B L : ℕ, 2 ≤ B → k < B → ∀ ε : ℚ, 0 < ε →
    ∃ N : ℕ, ∀ M T D : ℕ, k+1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → N ≤ T → 0 < T → L ≤ D →
      let A := fun j : ℕ => (range T).filter (fun t => ∀ p : ℕ, p.Prime → B < p →
        T < p^(j+1) → ∀ i ≤ k, p ∣ M*(t+1)-1-i →
        ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p))
      (((A L \ A D).card):ℚ) ≤
        (2*((k:ℚ)+1)*(1/2:ℚ)^L/((L:ℚ)+1) + ε)*(T:ℚ)


theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2.H2 := by
  classical
  intro hMass hTail k
  obtain ⟨B,L,η,hB,hk,hη,hMass⟩ := hMass k
  obtain ⟨N,hN⟩ := hTail k B L hB hk (η/4) (by positivity)
  have hpos : 0 < 48*((k:ℚ)+1)*(2/3:ℚ)^L := by positivity
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one
    (show 0 < η/(48*((k:ℚ)+1)*(2/3:ℚ)^L) by positivity)
    (show (2/3:ℚ) < 1 by norm_num)
  let D := L+d
  have hLD : L ≤ D := by dsimp [D]; omega
  have hsmall : 12*((k:ℚ)+1)*(2/3:ℚ)^D < η/4 := by
    have hp := (lt_div_iff₀ hpos).mp hd
    dsimp [D]
    rw [pow_add]
    nlinarith only [hp]
  refine ⟨D,B,hB,hk,?_⟩
  intro M hM smooth
  obtain ⟨N',hOver⟩ := sqrt_overhead k M (η/4) (by positivity)
  obtain ⟨T,hTbig,hTpos,hA⟩ := hMass M hM smooth (max N N')
  have htN : N ≤ T := (le_max_left _ _).trans hTbig
  have htN' : N' ≤ T := (le_max_right _ _).trans hTbig
  have hdiff := hN M T D hM smooth htN hTpos hLD
  have hOverT := hOver T htN'
  let A := fun j : ℕ => (range T).filter (fun t => ∀ p : ℕ, p.Prime → B < p →
    T < p^(j+1) → ∀ i ≤ k, p ∣ M*(t+1)-1-i →
    ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p))
  change (((k:ℚ)+1)/(B:ℚ) + 2*((k:ℚ)+1)*(1/2:ℚ)^L/((L:ℚ)+1) + η)*(T:ℚ)
    ≤ ((A L).card:ℚ) at hA
  change (((A L \ A D).card):ℚ) ≤
    (2*((k:ℚ)+1)*(1/2:ℚ)^L/((L:ℚ)+1) + η/4)*(T:ℚ) at hdiff
  have hcard : ((A L).card:ℚ) ≤ (((A L \ A D).card):ℚ)+((A D).card:ℚ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=A L) (t:=A D))
  have hBq : 0 < (B:ℚ) := by exact_mod_cast (show 0 < B by omega)
  have hdivNat : (T/B)*B ≤ T := Nat.div_mul_le_self T B
  have hdivQ : ((T/B:ℕ):ℚ)*(B:ℚ) ≤ (T:ℚ) := by exact_mod_cast hdivNat
  have hdiv : ((T/B:ℕ):ℚ) ≤ (T:ℚ)/(B:ℚ) := (le_div_iff₀ hBq).mpr hdivQ
  have hfloor : (((k+1)*(T/B + Nat.sqrt (M*T) + 1):ℕ):ℚ) ≤
      (((k:ℚ)+1)/(B:ℚ))*(T:ℚ) + (η/4)*(T:ℚ) := calc
    _ = ((k:ℚ)+1)*((T/B:ℕ):ℚ) + ((k:ℚ)+1)*((Nat.sqrt (M*T):ℚ)+1) := by
      push_cast
      ring
    _ ≤ ((k:ℚ)+1)*((T:ℚ)/(B:ℚ)) + (η/4)*(T:ℚ) :=
      add_le_add (mul_le_mul_of_nonneg_left hdiv (by positivity)) hOverT
    _ = _ := by ring
  refine ⟨T,hTpos,?_⟩
  change (((k+1)*(T/B + Nat.sqrt (M*T)+1):ℕ):ℚ) +
    12*((k:ℚ)+1)*(T:ℚ)*(2/3:ℚ)^D < ((A D).card:ℚ)
  have hTqpos : 0 < (T:ℚ) := by exact_mod_cast hTpos
  have hpT := mul_lt_mul_of_pos_right hsmall hTqpos
  have hmargin : 0 < (η/4)*(T:ℚ) := by positivity
  nlinarith only [hcard,hA,hdiff,hfloor,hpT,hmargin]

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2_H2_R1
