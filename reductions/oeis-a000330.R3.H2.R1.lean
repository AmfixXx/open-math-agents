import OMAReductions.R_oeis_a000330_R3

-- Credit: @AmfixXx (Wycena, GPT-6.2).
-- The parent reduction is due to @blakestone-x. The finite-table proof pattern
-- follows its from_block lemma, with new independently computed witnesses.
-- H1 removes the sign and finite small range of the tetrahedral case.
-- H2 is a one-parameter divisor/discriminant criterion for all other orders:
-- for fixed s, only signed divisors u with 3*|u|^3 <= |K| are needed.
namespace OMA.R_oeis_a000330_R3_H2_R1

open OMA.S_oeis_a000330

def H1 : Prop :=
  ∀ z : ℤ, 256 < z → ∃ x y w : ℤ,
    (x^3-x)+(y^3-y)+(w^3-w) = 6*z

def H2 : Prop :=
  ∀ d z : ℤ, 3 ≤ d → ∃ s u k : ℤ,
    let L := 2*d*s+6
    let K := d^3*(s^3-s)+9*d^2*s^2+3*d^2*s-6*d^2*z+24*d*s+24
    K ≠ 0 ∧ u ≠ 0 ∧ u ∣ K ∧ 3*u.natAbs^3 ≤ K.natAbs ∧ 0 ≤ k ∧
    d ∣ u-2 ∧ 2*d ∣ L-u+k-4 ∧ 2*d ∣ L-u-k-4 ∧
    3*u*((L-u)^2-k^2) = 4*K

private theorem numerator_dvd (d x : ℤ) : 6 ∣ x*(x+1)*(d*x+3-d) := by
  have hx : x ≡ x%6 [ZMOD 6] := (Int.mod_modEq _ _).symm
  have hd : d ≡ d%6 [ZMOD 6] := (Int.mod_modEq _ _).symm
  have hm : x*(x+1)*(d*x+3-d) ≡
      (x%6)*(x%6+1)*((d%6)*(x%6)+3-d%6) [ZMOD 6] :=
    (hx.mul (hx.add (Int.ModEq.refl 1))).mul
      (((hd.mul hx).add (Int.ModEq.refl 3)).sub hd)
  change _ % 6 = _ % 6 at hm
  apply Int.dvd_of_emod_eq_zero
  rw [hm]
  have hx0 := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
  have hx6 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
  have hd0 := Int.emod_nonneg d (by decide : (6 : ℤ) ≠ 0)
  have hd6 := Int.emod_lt_of_pos d (by decide : (0 : ℤ) < 6)
  have xc : x%6=0 ∨ x%6=1 ∨ x%6=2 ∨ x%6=3 ∨ x%6=4 ∨ x%6=5 := by omega
  have dc : d%6=0 ∨ d%6=1 ∨ d%6=2 ∨ d%6=3 ∨ d%6=4 ∨ d%6=5 := by omega
  rcases xc with h|h|h|h|h|h <;> rw [h] <;>
    rcases dc with t|t|t|t|t|t <;> rw [t] <;> decide

private theorem scaled (r : ℕ) (x : ℤ) :
    6 * generalizedPolygonalPyramidal r x = ((r:ℤ)-2)*(x^3-x)+3*x*(x+1) := by
  obtain ⟨q,hq⟩ := numerator_dvd ((r:ℤ)-2) x
  have hn : x*(x+1)*(((r:ℤ)-2)*x-((r:ℤ)-5)) = 6*q := by
    calc
      _ = x*(x+1)*(((r:ℤ)-2)*x+3-((r:ℤ)-2)) := by ring
      _ = _ := hq
  have ht : ((r:ℤ)-2)*(x^3-x)+3*x*(x+1) = 6*q := by
    calc
      _ = x*(x+1)*(((r:ℤ)-2)*x-((r:ℤ)-5)) := by ring
      _ = _ := hn
  unfold generalizedPolygonalPyramidal
  rw [hn, ht]
  omega

private theorem tetra_scaled (x : ℤ) :
    6 * generalizedPolygonalPyramidal 3 (x-1) = x^3-x := by
  rw [scaled]
  norm_num <;> ring

private theorem from_block (base size n : ℕ) (table : List (ℤ × ℤ × ℤ))
    (checked : table.map (fun w => (w.1^3-w.1)+(w.2.1^3-w.2.1)+(w.2.2^3-w.2.2)) =
      (List.range size).map (fun j : ℕ => 6 * ((base+j : ℕ) : ℤ)))
    (lo : base ≤ n) (hi : n < base+size) :
    ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*(n:ℤ) := by
  have member : 6*(n:ℤ) ∈ (List.range size).map (fun j : ℕ => 6*((base+j : ℕ):ℤ)) :=
    List.mem_map.mpr ⟨n-base, List.mem_range.mpr (by omega), by simp [Nat.add_sub_of_le lo]⟩
  rw [← checked] at member
  obtain ⟨⟨a,b,c⟩,_,e⟩ := List.mem_map.mp member
  exact ⟨a,b,c,e⟩

private theorem block_0 (n : ℕ) (lo : 0 ≤ n) (hi : n < 64) :
    ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*(n:ℤ) := by
  apply from_block 0 64 n [
    (0,0,0), (-2,2,2), (-1,2,2), (2,2,2),
    (-3,3,3), (-1,2,3), (2,2,3), (-2,3,3),
    (-1,3,3), (2,3,3), (-4,4,4), (-1,2,4),
    (3,3,3), (-2,3,4), (-1,3,4), (2,3,4),
    (-3,4,4), (-3,2,5), (3,3,4), (-2,4,4),
    (-1,4,4), (2,4,4), (2,2,5), (-2,3,5),
    (3,4,4), (2,3,5), (-3,4,5), (-3,-3,6),
    (3,3,5), (-2,4,5), (4,4,4), (2,4,5),
    (-3,2,6), (-2,-2,6), (3,4,5), (-6,6,6),
    (-3,5,5), (2,2,6), (-2,3,6), (-2,5,5),
    (-1,5,5), (2,5,5), (-4,-3,7), (3,3,6),
    (3,5,5), (-4,5,6), (2,4,6), (-4,2,7),
    (-3,-3,7), (3,4,6), (4,5,5), (-3,5,6),
    (-3,-1,7), (-3,2,7), (-2,5,6), (-1,5,6),
    (2,5,6), (-1,2,7), (2,2,7), (3,5,6),
    (5,5,5), (2,3,7), (-3,4,7), (-7,6,8)
  ] _ lo hi
  decide +kernel

private theorem block_64 (n : ℕ) (lo : 64 ≤ n) (hi : n < 128) :
    ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*(n:ℤ) := by
  apply from_block 64 64 n [
    (3,3,7), (4,5,6), (-3,6,6), (2,4,7),
    (-5,3,8), (-2,6,6), (-1,6,6), (2,6,6),
    (-3,5,7), (-4,-2,8), (3,6,6), (5,5,6),
    (-1,5,7), (-6,7,7), (-4,3,8), (-3,-2,8),
    (4,6,6), (-4,6,7), (-2,-2,8), (-2,-1,8),
    (-8,8,8), (-1,2,8), (4,5,7), (-3,6,7),
    (-1,3,8), (2,3,8), (5,6,6), (-1,6,7),
    (-5,7,7), (-2,4,8), (-4,5,8), (3,6,7),
    (5,5,7), (-17,-7,18), (3,4,8), (-5,6,8),
    (-3,5,8), (4,6,7), (-4,7,7), (-2,5,8),
    (-1,5,8), (6,6,6), (-4,-3,9), (-394,297,327),
    (-3,7,7), (-4,6,8), (-5,4,9), (-2,7,7),
    (-1,7,7), (2,7,7), (4,5,8), (-3,6,8),
    (3,7,7), (-3,2,9), (-2,6,8), (-1,6,8),
    (-5,7,8), (-1,2,9), (4,7,7), (3,6,8),
    (5,5,8), (2,3,9), (6,6,7), (-74,32,72)
  ] _ lo hi
  decide +kernel

private theorem block_128 (n : ℕ) (lo : 128 ≤ n) (hi : n < 192) :
    ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*(n:ℤ) := by
  apply from_block 128 64 n [
    (3,3,9), (4,6,8), (-4,7,8), (2,4,9),
    (5,7,7), (-6,8,8), (3,4,9), (-5,6,9),
    (-3,7,8), (-8,7,10), (-198,152,162), (-2,7,8),
    (-1,7,8), (2,7,8), (-13,11,12), (-11,-2,13),
    (3,7,8), (-4,6,9), (-5,2,10), (6,7,7),
    (-5,8,8), (-5,3,10), (4,7,8), (-3,6,9),
    (-17,-2,18), (-17,-1,18), (6,6,8), (-1,6,9),
    (-8,9,9), (-3,-3,10), (-4,8,8), (3,6,9),
    (5,7,8), (-3,-1,10), (-3,2,10), (-2,-2,10),
    (-3,8,8), (4,6,9), (-4,7,9), (-2,8,8),
    (7,7,7), (2,8,8), (2,3,10), (-3,4,10),
    (3,8,8), (3,3,10), (-2,4,10), (6,7,8),
    (-1,7,9), (2,7,9), (4,8,8), (3,4,10),
    (3,7,9), (-3,5,10), (-8,-5,12), (-817,-182,820),
    (-7,9,9), (-1,5,10), (4,7,9), (-33,-18,35),
    (5,8,8), (3,5,10), (6,6,9), (-18,5,19)
  ] _ lo hi
  decide +kernel

private theorem block_192 (n : ℕ) (lo : 192 ≤ n) (hi : n < 256) :
    ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*(n:ℤ) := by
  apply from_block 192 64 n [
    (-8,7,11), (-7,8,10), (-4,8,9), (4,5,10),
    (7,7,8), (-13,2,15), (-8,-3,12), (-2,6,10),
    (-3,8,9), (-8,9,10), (-8,-1,12), (6,8,8),
    (-1,8,9), (-6,9,9), (-4,-3,11), (-18,-13,21),
    (3,8,9), (-4,-2,11), (-9,10,10), (6,7,9),
    (-3,-3,11), (-27,-10,28), (4,8,9), (-3,-2,11),
    (-3,-1,11), (-3,7,10), (-2,-2,11), (-2,-1,11),
    (-5,9,9), (-1,7,10), (2,7,10), (-2,3,11),
    (7,8,8), (3,7,10), (-3,4,11), (-18,7,19),
    (3,3,11), (-7,9,10), (-4,9,9), (4,7,10),
    (7,7,9), (-16,-7,18), (3,4,11), (6,6,10),
    (-3,9,9), (-8,6,12), (-25,-17,28), (-2,9,9),
    (-1,9,9), (2,9,9), (-18,-15,22), (-12,10,13),
    (3,9,9), (-3,8,10), (-8,10,10), (-6,-3,12),
    (-2,8,10), (-1,8,10), (4,9,9), (-3,6,11),
    (8,8,8), (3,8,10), (-2,6,11), (-1,6,11)
  ] _ lo hi
  decide +kernel

private theorem block_256 (n : ℕ) (lo : 256 ≤ n) (hi : n < 257) :
    ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*(n:ℤ) := by
  apply from_block 256 1 n [
    (6,7,10)
  ] _ lo hi
  decide +kernel

private theorem small_center (z : ℤ) (lo : 0 ≤ z) (hi : z ≤ 256) :
    ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*z := by
  let n := z.toNat
  have hn : n ≤ 256 := by dsimp [n]; omega
  have hcast : (n:ℤ) = z := Int.toNat_of_nonneg lo
  have hw : ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*(n:ℤ) := by
    by_cases h0 : n < 64
    · exact block_0 n (by omega) h0
    by_cases h1 : n < 128
    · exact block_64 n (by omega) h1
    by_cases h2 : n < 192
    · exact block_128 n (by omega) h2
    by_cases h3 : n < 256
    · exact block_192 n (by omega) h3
    exact block_256 n (by omega) (by omega)
  rw [hcast] at hw
  exact hw

private theorem center_all (h : H1) (z : ℤ) :
    ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*z := by
  have pos (v : ℤ) (hv : 0 ≤ v) :
      ∃ x y w : ℤ, (x^3-x)+(y^3-y)+(w^3-w) = 6*v := by
    by_cases ht : 256 < v
    · exact h v ht
    · exact small_center v hv (by omega)
  by_cases hz : 0 ≤ z
  · exact pos z hz
  · obtain ⟨x,y,w,e⟩ := pos (-z) (by omega)
    refine ⟨-x,-y,-w,?_⟩
    linear_combination -e

private theorem product_formula (r : ℕ) (d s a b c : ℤ)
    (hd : d = (r:ℤ)-2) (hs : a+b+c=s) :
    3*(d*(b+c)+2)*(d*(a+c)+2)*(d*(a+b)+2) =
      d^3*(s^3-s)+9*d^2*s^2+3*d^2*s
        -6*d^2*(generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
          generalizedPolygonalPyramidal r c)+24*d*s+24 := by
  subst s
  have ha := scaled r a
  have hb := scaled r b
  have hc := scaled r c
  rw [← hd] at ha hb hc
  linear_combination d^2 * ha + d^2 * hb + d^2 * hc

private theorem reconstruct (r : ℕ) (d z : ℤ) (hd : d = (r:ℤ)-2) (hd3 : 3 ≤ d)
    (s u k : ℤ) (hu : d ∣ u-2)
    (hv : 2*d ∣ 2*d*s+6-u+k-4)
    (hw : 2*d ∣ 2*d*s+6-u-k-4)
    (he : 3*u*((2*d*s+6-u)^2-k^2) =
      4*(d^3*(s^3-s)+9*d^2*s^2+3*d^2*s-6*d^2*z+24*d*s+24)) :
    ∃ a b c : ℤ, z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c := by
  obtain ⟨A,hA⟩ := hu
  obtain ⟨B,hB⟩ := hv
  obtain ⟨C,hC⟩ := hw
  have hd0 : d ≠ 0 := by omega
  have hsum2 : 2*d*(A+B+C-2*s) = 0 := by
    linear_combination -2*hA - hB - hC
  have hsum0 : A+B+C-2*s = 0 :=
    (mul_eq_zero.mp hsum2).resolve_left (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hd0)
  let a := s-A
  let b := s-B
  let c := s-C
  have hs : a+b+c=s := by dsimp [a,b,c]; omega
  have hbc : b+c=A := by dsimp [b,c]; omega
  have hac : a+c=B := by dsimp [a,c]; omega
  have hab : a+b=C := by dsimp [a,b]; omega
  have hu' : d*(b+c)+2 = u := by rw [hbc]; omega
  have hv2 : 2*(d*(a+c)+2) = 2*d*s+6-u+k := by
    rw [hac]
    linear_combination -hB
  have hw2 : 2*(d*(a+b)+2) = 2*d*s+6-u-k := by
    rw [hab]
    linear_combination -hC
  have hsquare : (2*d*s+6-u)^2-k^2 = 4*(d*(a+c)+2)*(d*(a+b)+2) := by
    calc
      _ = (2*d*s+6-u+k)*(2*d*s+6-u-k) := by ring
      _ = (2*(d*(a+c)+2))*(2*(d*(a+b)+2)) := by rw [← hv2,← hw2]
      _ = _ := by ring
  have h4 : 4*(3*(d*(b+c)+2)*(d*(a+c)+2)*(d*(a+b)+2)) =
      4*(d^3*(s^3-s)+9*d^2*s^2+3*d^2*s-6*d^2*z+24*d*s+24) := by
    rw [hsquare,← hu'] at he
    linear_combination he
  have hprod : 3*(d*(b+c)+2)*(d*(a+c)+2)*(d*(a+b)+2) =
      d^3*(s^3-s)+9*d^2*s^2+3*d^2*s-6*d^2*z+24*d*s+24 := by
    exact mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) h4
  have hid := product_formula r d s a b c hd hs
  have hzero : d^2 * (6*(generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c)-6*z) = 0 := by
    linear_combination hid - hprod
  have hz : 6*(generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c)-6*z = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hd0)
  exact ⟨a,b,c,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a000330_R3.H2 := by
  intro h1 h2 r hr hr4 z
  by_cases h3 : r=3
  · subst r
    obtain ⟨x,y,w,e⟩ := center_all h1 z
    refine ⟨x-1,y-1,w-1,?_⟩
    have hx := tetra_scaled x
    have hy := tetra_scaled y
    have hw := tetra_scaled w
    omega
  · let d : ℤ := (r:ℤ)-2
    have hd3 : 3 ≤ d := by dsimp [d]; omega
    obtain ⟨s,u,k,_,_,_,_,_,hu,hv,hw,he⟩ := h2 d z hd3
    exact reconstruct r d z rfl hd3 s u k hu hv hw he

end OMA.R_oeis_a000330_R3_H2_R1
