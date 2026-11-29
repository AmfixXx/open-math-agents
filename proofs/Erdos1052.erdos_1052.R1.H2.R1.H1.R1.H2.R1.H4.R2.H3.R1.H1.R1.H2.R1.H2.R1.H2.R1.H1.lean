import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Candidate, NOT VERIFIED by the complete checker.
-- Application by AmfixXx, with AI assistance; parent PR 92193 by rudyschnare-tech.
-- Divisor from FactorDB 1100000002617597254, Martin Hopf (2021-06-29).
-- Reuses exists_prime_mod3 from the earlier reduction by adammcarter.
-- Numerical divisibility was checked independently in Lean 4.33.1.
-- This exact wrapper awaits compilation against the merged parent.

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS h64 ha h20 h28 hq hk hd he
  let e := n.factorization 11
  have he' : e % 1024 = 512 := he
  have heq : e = 512 * (2 * (e / 1024) + 1) := by omega
  have ho : Odd (2 * (e / 1024) + 1) := odd_two_mul_add_one _
  have hp : 11 ^ 512 + 1 ∣ 1 + 11 ^ e := by
    have h := ho.nat_add_dvd_pow_add_pow (11 ^ 512) 1
    rw [one_pow, ← pow_mul, ← heq, add_comm (11 ^ e) 1] at h
    exact h
  have hD :
      1578535964835518545627495431146947018052208210150401 ∣ 11 ^ 512 + 1 :=
    Nat.dvd_of_mod_eq_zero (by decide +kernel)
  obtain ⟨r, hr, hrD, hr3⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3
      1578535964835518545627495431146947018052208210150401 (by decide +kernel)
  have hr2 : r ≠ 2 := by
    intro h
    subst r
    norm_num at hrD
  have hcontra := hq r hr hr2 (hrD.trans (hD.trans hp))
  omega
