import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1
import Mathlib

-- Credit: @AmfixXx (Refutacja).
-- Remove the near-diagonal range by a factorial argument, and use
-- the Lucas digit obstruction in the upper range.
namespace OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H1_R1

open Filter

private lemma paired_factor (k c : ℕ) (hk : 2 ≤ k)
    (hc : ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ c) (r : ℕ)
    (hr : 2*r ≤ k) :
    ∃ e : ℕ, (k+1)^r ≤ e ∧ e.Coprime c ∧
      e ∣ (k+1).ascFactorial (2*r) := by
  induction r with
  | zero => exact ⟨1, by simp, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨e, he, hec, hed⟩ := ih (by omega)
    let q := (k+2*r+2)/2
    let u := 2*q
    have hq : q ≤ k := by dsimp [q]; omega
    have hqpos : 0 < q := by dsimp [q]; omega
    have hu : u = k+2*r+1 ∨ u = k+2*r+2 := by
      dsimp [u, q]
      omega
    have huc : u.Coprime c := by
      apply Nat.coprime_of_dvd
      intro p hp hpd
      apply hc p hp
      change p ∣ 2*q at hpd
      rcases hp.dvd_mul.mp hpd with h | h
      · exact le_trans (Nat.le_of_dvd (by decide : 0 < 2) h) hk
      · exact le_trans (Nat.le_of_dvd hqpos h) hq
    have hblock : (k+1+2*r).ascFactorial 2 =
        (k+2*r+1)*(k+2*r+2) := by
      simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, mul_one]
      ring
    have hud : u ∣ (k+1+2*r).ascFactorial 2 := by
      rw [hblock]
      rcases hu with h | h
      · exact ⟨k+2*r+2, by rw [h]⟩
      · exact ⟨k+2*r+1, by rw [h]; ac_rfl⟩
    refine ⟨e*u, ?_, hec.mul_left huc, ?_⟩
    · rw [pow_succ]
      have hku : k+1 ≤ u := by rcases hu with h | h <;> omega
      exact Nat.mul_le_mul he hku
    · have hmul := Nat.mul_dvd_mul hed hud
      rw [Nat.ascFactorial_mul_ascFactorial] at hmul
      simpa only [show 2*r+2 = 2*(r+1) by omega] using hmul

private lemma near_diagonal (k m : ℕ) (hm : 2 ≤ m) (hs : m*m ≤ k) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ (k+m).choose k := by
  classical
  by_contra h
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ k → ¬ p ∣ (k+m).choose k := by
    intro p hp hpk hpd
    exact h ⟨p,hp,hpk,hpd⟩
  have hmk : m ≤ k := by
    have hh := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    simp only [Nat.mul_one] at hh
    exact hh.trans hs
  have hk : 2 ≤ k := hm.trans hmk
  obtain ⟨e, he, hec, hed⟩ :=
    paired_factor k ((k+m).choose k) hk hsmall (m/2) (by omega)
  have hprefix : (k+1).ascFactorial (2*(m/2)) ∣ (k+1).ascFactorial m := by
    refine ⟨(k+1+2*(m/2)).ascFactorial (m-2*(m/2)), ?_⟩
    rw [Nat.ascFactorial_mul_ascFactorial]
    rw [show 2*(m/2) + (m-2*(m/2)) = m by omega]
  have hwhole := hed.trans hprefix
  have hf : (k+1).ascFactorial m = m.factorial * (k+m).choose k := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.choose_symm_add (a := k) (b := m)]
  rw [hf] at hwhole
  have hd : e ∣ m.factorial := hec.dvd_of_dvd_mul_right hwhole
  have hl : (k+1)^(m/2) ≤ m.factorial :=
    he.trans (Nat.le_of_dvd (Nat.factorial_pos m) hd)
  have hb : m.factorial ≤ m^(m-1) := by
    have hb' := Nat.descFactorial_le_pow m (m-1)
    rw [Nat.descFactorial_eq_div (by omega : m-1 ≤ m),
      show m-(m-1)=1 by omega, Nat.factorial_one, Nat.div_one] at hb'
    exact hb'
  have hp : m^(m-1) ≤ (m*m)^(m/2) := by
    calc
      m^(m-1) ≤ m^(2*(m/2)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (m*m)^(m/2) := by rw [pow_mul, pow_two]
  have hlt : (m*m)^(m/2) < (k+1)^(m/2) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  exact (not_lt_of_ge hl) (lt_of_le_of_lt (hb.trans hp) hlt)

private lemma digit_dvd (p : ℕ) (hp : p.Prime) (i n k : ℕ)
    (h : (n / p^i) % p < (k / p^i) % p) : p ∣ n.choose k := by
  letI : Fact p.Prime := ⟨hp⟩
  induction i generalizing n k with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := n) (k := k) (p := p)
    rw [Nat.choose_eq_zero_of_lt h, zero_mul] at hmod
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
  | succ i ih =>
    have h' : (n/p / p^i)%p < (k/p / p^i)%p := by
      simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using h
    have hd := ih (n/p) (k/p) h'
    have hprod : p ∣ (n%p).choose (k%p) * (n/p).choose (k/p) :=
      dvd_mul_of_dvd_right hd _
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := n) (k := k) (p := p)
    change n.choose k % p = ((n%p).choose (k%p) * (n/p).choose (k/p)) % p at hmod
    exact Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.mod_eq_zero_of_dvd hprod))

def H1 : Prop := ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
  k+1 < n → n ≤ 2*k → k < (n-k)*(n-k) →
  ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ p ∣ n.choose k

def H2 : Prop := ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
  2*k < n → n < k^3 → ∃ p : ℕ, p.Prime ∧ p ≤ k ∧
    ∃ i : ℕ, (n / p^i)%p < (k / p^i)%p

theorem main : H1 → H2 →
    OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H1
  filter_upwards [h1,h2] with k hk1 hk2
  intro n hn hn3
  by_cases hnear : (n-k)*(n-k) ≤ k
  · have hh : k+(n-k) = n := by omega
    simpa only [hh] using near_diagonal k (n-k) (by omega) hnear
  · by_cases hmid : n ≤ 2*k
    · exact hk1 n hn hmid (lt_of_not_ge hnear)
    · obtain ⟨p,hp,hpk,i,hi⟩ := hk2 n (lt_of_not_ge hmid) hn3
      exact ⟨p,hp,hpk,digit_dvd p hp i n k hi⟩

end OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H1_R1
