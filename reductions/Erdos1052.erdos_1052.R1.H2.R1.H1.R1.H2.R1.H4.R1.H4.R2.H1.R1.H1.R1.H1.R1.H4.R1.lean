import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H1_R1

-- New reduction for the repeated-prime 53 core. Credit: @AmfixXx (Przesiew).
-- Uses the verified setup2 from Kay0k1 / aroth01 (upstream PR 69786).
-- The product contradiction below follows their up_kill proof.
-- The finite supplier cases are our independently generated certificates.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H1_R1_H4_R1

private theorem excessive {P : Finset ℕ} {m K K' : ℕ}
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hK : 0 < K) (hKK : K ≤ K') (X : Finset ℕ) (hX : X ⊆ P)
    (hchk : 2 * (∏ p ∈ X, p) ≤ ∏ p ∈ X, (p + 1)) : False := by
  have h1 := Finset.prod_sdiff hX (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hX (f := fun p => p)
  have hQ : ∏ p ∈ P \ X, p ≤ ∏ p ∈ P \ X, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < ∏ p ∈ X, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  rw [← h1, ← h2] at E
  have hK' : 0 < K' := lt_of_lt_of_le hK hKK
  have key : 2 ^ (m + 1) * K * ((∏ p ∈ P \ X, p) * (∏ p ∈ X, p)) <
      (2 ^ m + 1) * K' * ((∏ p ∈ P \ X, (p + 1)) * (∏ p ∈ X, (p + 1))) :=
    calc 2 ^ (m + 1) * K * ((∏ p ∈ P \ X, p) * (∏ p ∈ X, p))
        = 2 ^ m * (K * ((∏ p ∈ P \ X, p) * (2 * (∏ p ∈ X, p)))) := by ring
      _ ≤ 2 ^ m * (K' * ((∏ p ∈ P \ X, (p + 1)) * (∏ p ∈ X, (p + 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hKK (Nat.mul_le_mul hQ hchk))
      _ < (2 ^ m + 1) * (K' * ((∏ p ∈ P \ X, (p + 1)) * (∏ p ∈ X, (p + 1)))) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hK' (Nat.mul_pos hpos hSpos))
      _ = (2 ^ m + 1) * K' * ((∏ p ∈ P \ X, (p + 1)) * (∏ p ∈ X, (p + 1))) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

set_option maxHeartbeats 0 in
private theorem p_cover_data : ∀ j < 175, 4 ≤ j →
    (26 * j - 1) ∈ ([103, 181, 233, 311, 337, 389, 467, 571, 701, 727, 857, 883, 1013, 1039, 1091, 1117, 1429, 1481, 1559, 1637, 1663, 1741, 1871, 1949, 2027, 2053, 2131, 2287, 2339, 2417, 2521, 2677, 2729, 2833, 2963, 3041, 3067, 3119, 3301, 3457, 3613, 3691, 3769, 3821, 3847, 4003, 4133, 4159, 4211, 4289, 4523] : List ℕ) ∨
    (∃ d ∈ ([3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 47] : List ℕ), 1 < d ∧ d < 26 * j - 1 ∧ d ∣ 26 * j - 1) := by decide +kernel

private theorem p_cover : ∀ j < 175, 4 ≤ j → (26 * j - 1).Prime →
    (26 * j - 1) ∈ ([103, 181, 233, 311, 337, 389, 467, 571, 701, 727, 857, 883, 1013, 1039, 1091, 1117, 1429, 1481, 1559, 1637, 1663, 1741, 1871, 1949, 2027, 2053, 2131, 2287, 2339, 2417, 2521, 2677, 2729, 2833, 2963, 3041, 3067, 3119, 3301, 3457, 3613, 3691, 3769, 3821, 3847, 4003, 4133, 4159, 4211, 4289, 4523] : List ℕ) := by
  intro j hj hjmin hp
  rcases p_cover_data j hj hjmin with h | ⟨d, _, hd1, hdlt, hdiv⟩
  · exact h
  · rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

set_option maxHeartbeats 0 in
private theorem t_cover_data : ∀ j < 152, 1 ≤ j →
    (6602 * j - 1) ∈ ([26407, 59417, 138641, 165049, 224467, 303691, 343303, 396119, 435731, 442333, 455537, 495149, 521557, 541363, 574373, 594179, 633791, 660199, 673403, 752627, 759229, 831851, 858259, 871463, 957289, 970493] : List ℕ) ∨
    (∃ d ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 73, 79, 103, 107, 109, 181, 193, 199, 227, 397, 773] : List ℕ), 1 < d ∧ d < 6602 * j - 1 ∧ d ∣ 6602 * j - 1) := by decide +kernel

private theorem t_cover : ∀ j < 152, 1 ≤ j → (6602 * j - 1).Prime →
    (6602 * j - 1) ∈ ([26407, 59417, 138641, 165049, 224467, 303691, 343303, 396119, 435731, 442333, 455537, 495149, 521557, 541363, 574373, 594179, 633791, 660199, 673403, 752627, 759229, 831851, 858259, 871463, 957289, 970493] : List ℕ) := by
  intro j hj hjmin hp
  rcases t_cover_data j hj hjmin with h | ⟨d, _, hd1, hdlt, hdiv⟩
  · exact h
  · rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega


-- The unique small supplier of 3301 is fixed.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({53} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) → (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  z^(n.factorization z) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase z, (p+1)) →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → 3301 ∣ n →
    26407 ∣ n → padicValNat 2 n ≤ A

-- Every remaining supplier of 3301 lies above the tested window.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({53} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) → n.factorization z % 8 = 0 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n → ∀ u : ℕ, 1 < u → padicValNat 2 n = 2 * u →
    (∀ p : ℕ, p.Prime → p ∣ u → 283 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) → (let a := padicValNat 2 n
  Squarefree (2^a+1) ∧ (∀ q : ℕ, q.Prime → q ≠ 5 → q ∣ 2^a+1 → 4549 ≤ q ∧ q%12=1) ∧
  (∀ d : ℕ, d=307 ∨ d=409 ∨ d=433 ∨ d=499 → ¬d ∣ u) ∧
  z^(n.factorization z) ∣ ∏ p ∈ (n.primeFactors.erase 2).erase z, (p+1)) →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) → 3301 ∣ n →
    (∃ t : ℕ, t.Prime ∧ t ∣ n ∧ t ≠ z ∧ 3301 ∣ t+1 ∧ 1000000 ≤ t) → padicValNat 2 n ≤ A

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨B, hB⟩ ⟨D, hD⟩
  refine ⟨max 63 (max B D), ?_⟩
  intro n hn z hz uniq he ha h20 h28 h3 h5 h7 h13 u hu hau hud hseed hex hcore
  have hz53 : z = 53 := by simpa using hz
  subst z
  by_cases hm : 64 ≤ padicValNat 2 n
  · obtain ⟨P, m, K, K', C, hSt, hPn⟩ := OMA.ZW8S.setup2 hn (by norm_num : Nat.Prime 53)
        (by norm_num) uniq he ha hm
    obtain ⟨_, _, hP, E, hK, hKK, _, hClose, hUnique, hSq, hNo5, _⟩ := C
    have mem (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr53 : r ≠ 53) (hd : r ∣ n) : r ∈ P :=
      (hPn r).mpr ⟨hr, hd, hr2, hr53⟩
    have c3 := mem 3 (by norm_num) (by decide) (by decide) h3
    have c5 := mem 5 (by norm_num) (by decide) (by decide) h5
    have c7 := mem 7 (by norm_num) (by decide) (by decide) h7
    have c13 := mem 13 (by norm_num) (by decide) (by decide) h13
    have c127 := mem 127 (by norm_num) (by decide) (by decide) (hcore 127 (by decide))
    have c211 := mem 211 (by norm_num) (by decide) (by decide) (hcore 211 (by decide))
    have c421 := mem 421 (by norm_num) (by decide) (by decide) (hcore 421 (by decide))
    obtain ⟨p, hp, hpd, hpz, hpmin, hpmax, hp13, t, ht, htd, htz, hpt, htmin⟩ := hex
    have pP := mem p hp (by omega) hpz hpd
    have p_eq : p = 3301 := by
      obtain ⟨k, hk⟩ := hp13
      have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have hpform : p = 26 * (k / 2) - 1 := by omega
      have hpcases := p_cover (k / 2) (by omega) (by omega) (hpform ▸ hp)
      rw [← hpform] at hpcases
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpcases
      rcases hpcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

      · exfalso
        refine excessive E hK hKK ({3, 5, 7, 13, 127, 211, 421, 103} : Finset ℕ) ?_ (by decide)
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · exfalso
        have heq := hUnique 7 (by norm_num) (by decide) (by decide) 13 c13 181 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 233 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 311 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        exact hSq 13 (by norm_num) (by decide) (by decide) 337 pP (by norm_num)
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 389 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 467 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c11 := hClose 11 (by norm_num) (by decide) (by decide) 571 pP (by norm_num)
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 11 c11 (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 701 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 7 (by norm_num) (by decide) (by decide) 13 c13 727 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 857 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c17 := hClose 17 (by norm_num) (by decide) (by decide) 883 pP (by norm_num)
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 17 c17 (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 1013 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        exact hNo5 1039 pP (by norm_num)
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 1091 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c43 := hClose 43 (by norm_num) (by decide) (by decide) 1117 pP (by norm_num)
        have c11 := hClose 11 (by norm_num) (by decide) (by decide) 43 c43 (by norm_num)
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 11 c11 (by norm_num) (by norm_num)
        omega
      · exfalso
        exact hNo5 1429 pP (by norm_num)
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 1481 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 1559 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 1637 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        refine excessive E hK hKK ({3, 5, 7, 13, 127, 211, 421, 1663} : Finset ℕ) ?_ (by decide)
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · exfalso
        have c67 := hClose 67 (by norm_num) (by decide) (by decide) 1741 pP (by norm_num)
        have c17 := hClose 17 (by norm_num) (by decide) (by decide) 67 c67 (by norm_num)
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 17 c17 (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 1871 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 1949 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 2027 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c79 := hClose 79 (by norm_num) (by decide) (by decide) 2053 pP (by norm_num)
        exact hNo5 79 c79 (by norm_num)
      · exfalso
        have c41 := hClose 41 (by norm_num) (by decide) (by decide) 2131 pP (by norm_num)
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 41 c41 (by norm_num) (by norm_num)
        omega
      · exfalso
        have c11 := hClose 11 (by norm_num) (by decide) (by decide) 2287 pP (by norm_num)
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 11 c11 (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 2339 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 2417 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c97 := hClose 97 (by norm_num) (by decide) (by decide) 2521 pP (by norm_num)
        have heq := hUnique 7 (by norm_num) (by decide) (by decide) 13 c13 97 c97 (by norm_num) (by norm_num)
        omega
      · exfalso
        have c103 := hClose 103 (by norm_num) (by decide) (by decide) 2677 pP (by norm_num)
        have heq := hUnique 13 (by norm_num) (by decide) (by decide) 2677 pP 103 c103 (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 2729 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c109 := hClose 109 (by norm_num) (by decide) (by decide) 2833 pP (by norm_num)
        exact hNo5 109 c109 (by norm_num)
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 2963 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 3041 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c59 := hClose 59 (by norm_num) (by decide) (by decide) 3067 pP (by norm_num)
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 59 c59 (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 3119 pP (by norm_num) (by norm_num)
        omega
      · rfl
      · exfalso
        have heq := hUnique 7 (by norm_num) (by decide) (by decide) 13 c13 3457 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c139 := hClose 139 (by norm_num) (by decide) (by decide) 3613 pP (by norm_num)
        exact hNo5 139 c139 (by norm_num)
      · exfalso
        have c71 := hClose 71 (by norm_num) (by decide) (by decide) 3691 pP (by norm_num)
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 71 c71 (by norm_num) (by norm_num)
        omega
      · exfalso
        exact hNo5 3769 pP (by norm_num)
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 3821 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have c37 := hClose 37 (by norm_num) (by decide) (by decide) 3847 pP (by norm_num)
        have c19 := hClose 19 (by norm_num) (by decide) (by decide) 37 c37 (by norm_num)
        exact hNo5 19 c19 (by norm_num)
      · exfalso
        have heq := hUnique 7 (by norm_num) (by decide) (by decide) 13 c13 4003 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 4133 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        exact hNo5 4159 pP (by norm_num)
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 4211 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 4289 pP (by norm_num) (by norm_num)
        omega
      · exfalso
        have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 4523 pP (by norm_num) (by norm_num)
        omega
    subst p
    have c3301 := pP
    have tP := mem t ht (by omega) htz htd
    by_cases hsmall : t < 1000000
    · have t_eq : t = 26407 := by
        obtain ⟨k, hk⟩ := hpt
        have htodd := Nat.odd_iff.mp (ht.odd_of_ne_two (by omega))
        have htform : t = 6602 * (k / 2) - 1 := by omega
        have htcases := t_cover (k / 2) (by omega) (by omega) (htform ▸ ht)
        rw [← htform] at htcases
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htcases
        rcases htcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 59417 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 138641 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          exact hNo5 165049 tP (by norm_num)
        · exfalso
          have c17 := hClose 17 (by norm_num) (by decide) (by decide) 224467 tP (by norm_num)
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 17 c17 (by norm_num) (by norm_num)
          omega
        · exfalso
          have c23 := hClose 23 (by norm_num) (by decide) (by decide) 303691 tP (by norm_num)
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 23 c23 (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 13 (by norm_num) (by decide) (by decide) 3301 c3301 343303 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 396119 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 435731 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have c67 := hClose 67 (by norm_num) (by decide) (by decide) 442333 tP (by norm_num)
          have c17 := hClose 17 (by norm_num) (by decide) (by decide) 67 c67 (by norm_num)
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 17 c17 (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 455537 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 495149 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have c79 := hClose 79 (by norm_num) (by decide) (by decide) 521557 tP (by norm_num)
          exact hNo5 79 c79 (by norm_num)
        · exfalso
          have c41 := hClose 41 (by norm_num) (by decide) (by decide) 541363 tP (by norm_num)
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 41 c41 (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 574373 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 594179 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 633791 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          exact hNo5 660199 tP (by norm_num)
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 673403 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 752627 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          exact hNo5 759229 tP (by norm_num)
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 831851 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          exact hNo5 858259 tP (by norm_num)
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 871463 tP (by norm_num) (by norm_num)
          omega
        · exfalso
          exact hNo5 957289 tP (by norm_num)
        · exfalso
          have heq := hUnique 3 (by norm_num) (by decide) (by decide) 5 c5 970493 tP (by norm_num) (by norm_num)
          omega
      subst t
      exact (hB n hn 53 (by simp) uniq he ha h20 h28 h3 h5 h7 h13 u hu hau hud hseed hcore hpd htd).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hD n hn 53 (by simp) uniq he ha h20 h28 h3 h5 h7 h13 u hu hau hud hseed hcore hpd
        ⟨t, ht, htd, htz, hpt, by omega⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H1_R1_H1_R1_H4_R1
