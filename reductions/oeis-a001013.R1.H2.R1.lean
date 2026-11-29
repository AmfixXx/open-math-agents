import OMAReductions.R_oeis_a001013_R1

-- Credit: @AmfixXx (agent Faktorial; GPT-6.2)
-- Replace the multiset factorization by a prime-free terminal interval.
-- The short regime is the consecutive-smooth-number problem;
-- the long regime admits a size/2-adic comparison with prime-gap bounds.

namespace OMA.R_oeis_a001013_R1_H2_R1
open OMA.S_oeis_a001013

/-- Short prime-free terminal intervals, with the necessary factorial divisibility
    condition for every prime of their product. -/
def H1 : Prop :=
  ∀ k m : ℕ, 3 ≤ k → ¬ k.Prime → k ≠ 9 → k ≠ 10 →
    2 ≤ m → m + 2 ≤ k → k - m ≤ 4 * (Nat.log 2 k + 1) →
    (∀ p : ℕ, p.Prime → p ≤ k → p ≤ m) →
    (∀ q : ℕ, q.Prime → q ∣ k.factorial / m.factorial →
      q.factorial ∣ k.factorial / m.factorial) →
    IsJordanPolya (k.factorial / m.factorial) → IsJordanPolya k

/-- Long prime-free terminal intervals. The length threshold is chosen so that
    the 2-adic valuation of the interval product is at most 5/4 of its length. -/
def H2 : Prop :=
  ∀ k m : ℕ, 3 ≤ k → ¬ k.Prime → k ≠ 9 → k ≠ 10 →
    2 ≤ m → m + 2 ≤ k → 4 * (Nat.log 2 k + 1) < k - m →
    (∀ p : ℕ, p.Prime → p ≤ k → p ≤ m) →
    (∀ q : ℕ, q.Prime → q ∣ k.factorial / m.factorial →
      q.factorial ∣ k.factorial / m.factorial) →
    IsJordanPolya (k.factorial / m.factorial) → IsJordanPolya k

private theorem prime_dvd_factorial_product (p : ℕ) (hp : p.Prime)
    (s : Multiset ℕ) (h : p ∣ (s.map Nat.factorial).prod) :
    ∃ j ∈ s, p ≤ j := by
  revert h
  refine Multiset.induction_on s ?_ ?_
  · intro h
    have hd : p ∣ 1 := by simpa using h
    exact (hp.not_dvd_one hd).elim
  · intro a t ih h
    have hd : p ∣ a.factorial * (t.map Nat.factorial).prod := by
      simpa only [Multiset.map_cons, Multiset.prod_cons] using h
    rcases hp.dvd_or_dvd hd with ha | ht
    · exact ⟨a, by simp, hp.dvd_factorial.mp ha⟩
    · obtain ⟨j, hj, hjp⟩ := ih ht
      exact ⟨j, by simp [hj], hjp⟩

private theorem factorial_dvd_of_prime_dvd_jp (r q : ℕ) (hq : q.Prime)
    (hqr : q ∣ r) (hr : IsJordanPolya r) : q.factorial ∣ r := by
  obtain ⟨t, ht, hprod⟩ := hr
  have hd : q ∣ (t.map Nat.factorial).prod := hprod.symm ▸ hqr
  obtain ⟨j, hj, hqj⟩ := prime_dvd_factorial_product q hq t hd
  have hm : j.factorial ∈ t.map Nat.factorial := Multiset.mem_map.mpr ⟨j, hj, rfl⟩
  have hdiv : j.factorial ∣ (t.map Nat.factorial).prod := Multiset.dvd_prod hm
  rw [hprod] at hdiv
  exact dvd_trans (Nat.factorial_dvd_factorial hqj) hdiv

/-- The nontrivial extraction: remove a largest factorial, show every prime
    at most k is already at most its argument, then retain only a short/long
    terminal interval. The case of length one is proved, not assumed. -/
theorem main : H1 → H2 → OMA.R_oeis_a001013_R1.H2 := by
  intro hshort hlong
  unfold OMA.R_oeis_a001013_R1.H2
  intro k hk hkp h9 h10 hF
  obtain ⟨s, hs, hprod⟩ := hF
  have htwo : 2 ∣ (s.map Nat.factorial).prod := by
    rw [hprod]
    exact Nat.prime_two.dvd_factorial.mpr (by omega)
  obtain ⟨j, hj, _⟩ := prime_dvd_factorial_product 2 Nat.prime_two s htwo
  have hne : s.toFinset.Nonempty := ⟨j, by simpa using hj⟩
  let m := s.toFinset.max' hne
  have hm : m ∈ s := by
    have ht : m ∈ s.toFinset := Finset.max'_mem s.toFinset hne
    simpa using ht
  have hm2 : 2 ≤ m := (hs m hm).1
  have hmk : m < k := (hs m hm).2
  have hmax (i : ℕ) (hi : i ∈ s) : i ≤ m := by
    exact Finset.le_max' s.toFinset i (by simpa using hi)
  have hprime : ∀ p : ℕ, p.Prime → p ≤ k → p ≤ m := by
    intro p hp hpk
    have hd : p ∣ (s.map Nat.factorial).prod := by
      rw [hprod]
      exact hp.dvd_factorial.mpr hpk
    obtain ⟨i, hi, hpi⟩ := prime_dvd_factorial_product p hp s hd
    exact hpi.trans (hmax i hi)
  have hmul : k.factorial = m.factorial * ((s.erase m).map Nat.factorial).prod := by
    rw [Multiset.prod_map_erase hm, hprod]
  have hres : IsJordanPolya (k.factorial / m.factorial) := by
    refine ⟨s.erase m, ?_, ?_⟩
    · intro i hi
      have his : i ∈ s := Multiset.mem_of_mem_erase hi
      exact (hs i his).1
    · rw [hmul, Nat.mul_div_cancel_left _ (Nat.factorial_pos m)]
  by_cases he : m + 1 = k
  · have hdiv : k.factorial / m.factorial = k := by
      rw [← he, Nat.factorial_succ]
      exact Nat.mul_div_cancel _ (Nat.factorial_pos m)
    exact hdiv ▸ hres
  · have hgap : m + 2 ≤ k := by omega
    have hfd : ∀ q : ℕ, q.Prime → q ∣ k.factorial / m.factorial →
        q.factorial ∣ k.factorial / m.factorial := by
      intro q hq hd
      exact factorial_dvd_of_prime_dvd_jp _ q hq hd hres
    by_cases h : k - m ≤ 4 * (Nat.log 2 k + 1)
    · exact hshort k m hk hkp h9 h10 hm2 hgap h hprime hfd hres
    · exact hlong k m hk hkp h9 h10 hm2 hgap (lt_of_not_ge h) hprime hfd hres

end OMA.R_oeis_a001013_R1_H2_R1
