import OMAStatements.S_mo_478556

-- Reduction mo-478556.R3 of Infinite number of decompositions into sum of four cubes
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_478556_R3

/-!
Lowering the sum of the four roots

Let s = a+b+c+d. For k positive and congruent to 4 or 5 modulo 9,
a finite set of solutions forces every point except a permutation of (p,p,q,q) to have positive
pair sums and to satisfy 4k < s³. See compact_level below.

Use the three differences x,y,z of complementary pair sums. At fixed s
the cubic equation becomes

    16k = s³ + 3F,    F = s(x²+y²+z²) - 2xyz.

A finite set of integral solutions lets us isolate a point by congruences.
Above F = s³, flipping the smallest absolute coordinate increases the
normalized sum of absolute values at a uniform positive rate. A coordinate
must eventually pass s in absolute value, where a congruent Pell move
contradicts isolation. The flip need only be rational. The proof keeps
track of the denominators by changing the scale and the modulus. For example, (1,4,28,49) represents
139666 with all roots positive and 82³ < 4 times 139666.

This builds on @alinamuliak's fixed-level Vieta observation on the problem
board. The quantitative growth argument avoids a rotation density theorem.
The progression identity is from @sunidhiashtekar's board note. For the
classical cases see also @sunidhiashtekar's proof of R1.H1. We give the
details here so that both remaining questions concern exceptional residues.

References include Mordell (1936), Demjanenko (1966), and H. Cohen,
Number Theory I, Theorem 6.4.25, for the polynomial identities and
Watkins's choice of the prime 83. The linear identity for 216t-16 is
due to D. Alpern. All identities used here are verified below.
-/

-- Adapted from @mariebks, reductions/mo-478556.R1.lean (Apache 2.0).
-- Mordell, Note on the Four Integer Cube Problem (ICM 1936), the Richmond
-- identity, and uvdose's integral move in MathOverflow question 478556.
private lemma vector_mem (a b c d k : ℤ) (he : a^3 + b^3 + c^3 + d^3 = k) :
    ![a,b,c,d] ∈ {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k} := by
  simpa [Fin.sum_univ_four, add_assoc] using he

private lemma four_cube_move (a b c d t z : ℤ)
    (h : t^2 + t + (a+b)*(c+d)*z^2 = 0) :
    let l := (a-b)*t - (c+d)*(c-d)*z
    let r := (c-d)*t + (a+b)*(a-b)*z
    (a+l)^3 + (b-l)^3 + (c+r)^3 + (d-r)^3 = a^3+b^3+c^3+d^3 := by
  dsimp only
  linear_combination 3 * ((a+b)*(a-b)^2 + (c+d)*(c-d)^2) * h

/-- An ordered nonconstant pair of differences, with pair sums of opposite
sign and nonsquare negative product, generates infinitely many representations. -/
private lemma pell_seed (a b c d k : ℤ) (hsum : a^3+b^3+c^3+d^3 = k)
    (hu : 0 < a+b) (hv : c+d < 0) (hab : b ≤ a) (hcd : d ≤ c)
    (hne : 0 < a-b+(c-d)) (hns : ¬ IsSquare (-(a+b)*(c+d))) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  let u := a+b
  let v := c+d
  let D := -u*v
  have hD : 0 < D := mul_pos_of_neg_of_neg (neg_neg_of_pos hu) hv
  obtain ⟨e, hex, hey⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hD hns
  let t := D * e.y^2
  let z := e.x * e.y
  have ht : 0 < t := mul_pos hD (sq_pos_of_pos hey)
  have hz : 0 < z := mul_pos (by omega) hey
  have hel : e.x^2 - D * e.y^2 = 1 := e.prop
  have hpell : t^2+t+u*v*z^2=0 := by
    dsimp [t,z,D] at *
    linear_combination (u*v*e.y^2) * hel
  let S : Set (Fin 4 → ℤ) := {x | x ∈ {x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k} ∧ x 0 + x 1 = u ∧ x 2 + x 3 = v ∧
    x 1 ≤ x 0 ∧ x 3 ≤ x 2 ∧ 0 < x 0 - x 1 + (x 2 - x 3)}
  have hseed : ![a,b,c,d] ∈ S :=
    ⟨vector_mem _ _ _ _ _ hsum, rfl, rfl, hab, hcd, hne⟩
  intro hfin
  have hfS : S.Finite := hfin.subset (fun _ hx => hx.1)
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image S (fun x => x 0 + x 2) hfS ⟨_, hseed⟩
  obtain ⟨hrep, hx01, hx23, hx10, hx32, hgap⟩ := hx
  let A := x 0 - x 1
  let B := x 2 - x 3
  let l := A*t + (-v)*B*z
  let r := B*t + u*A*z
  have hA : 0 ≤ A := sub_nonneg.mpr hx10
  have hB : 0 ≤ B := sub_nonneg.mpr hx32
  have hL : 0 ≤ (-v)*B*z := mul_nonneg (mul_nonneg (by omega) hB) hz.le
  have hR : 0 ≤ u*A*z := mul_nonneg (mul_nonneg hu.le hA) hz.le
  have hl : 0 ≤ l := add_nonneg (mul_nonneg hA ht.le) hL
  have hr : 0 ≤ r := add_nonneg (mul_nonneg hB ht.le) hR
  have hlt : 0 < l+r := by
    have hg : 0 < (A+B)*t := mul_pos hgap ht
    dsimp only [l,r]
    linarith only [hg,hL,hR]
  have hcubes : x 0^3 + x 1^3 + x 2^3 + x 3^3 = k := by
    simpa [Fin.sum_univ_four, add_assoc] using hrep
  have hm := four_cube_move (x 0) (x 1) (x 2) (x 3) t z (by simpa [hx01,hx23] using hpell)
  let y : Fin 4 → ℤ := ![x 0+l,x 1-l,x 2+r,x 3-r]
  have hy : y ∈ S := by
    refine ⟨vector_mem _ _ _ _ _ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hl' : l = (x 0-x 1)*t - (x 2+x 3)*(x 2-x 3)*z := by
        dsimp only [l,A,B]
        rw [hx23]
        ring
      have hr' : r = (x 2-x 3)*t + (x 0+x 1)*(x 0-x 1)*z := by
        dsimp only [r,A,B]
        rw [hx01]
      rw [hl',hr']
      exact hm.trans hcubes
    · change x 0 + l + (x 1 - l) = u
      omega
    · change x 2 + r + (x 3 - r) = v
      omega
    · change x 1-l ≤ x 0+l
      omega
    · change x 3-r ≤ x 2+r
      omega
    · change 0 < x 0+l-(x 1-l)+(x 2+r-(x 3-r))
      omega
  have hbound := hmax y hy
  change x 0+l+(x 2+r) ≤ x 0+x 2 at hbound
  omega

private lemma nonsquare_between (m n : ℤ) (hm : 0 ≤ m)
    (hl : m^2 < n) (hu : n < (m+1)^2) : ¬ IsSquare n := by
  rintro ⟨x,rfl⟩
  have hx : x*x = |x| ^ 2 := by rw [sq_abs,pow_two]
  by_cases h : |x| ≤ m
  · have hh := mul_self_le_mul_self (abs_nonneg x) h
    nlinarith
  · have hh := mul_self_le_mul_self (by omega : 0 ≤ m+1) (by omega : m+1 ≤ |x|)
    nlinarith

private lemma six_mul_add_three (m : ℕ) : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 6*(m:ℤ)+3}).Infinite := by
  by_cases h : m < 5
  · interval_cases m
    · apply pell_seed 4 4 0 (-5) <;> norm_num
    · apply pell_seed 3 2 1 (-3) <;> norm_num
    · apply pell_seed 11 (-7) 3 (-10) <;> norm_num
    · apply pell_seed 4 (-2) (-2) (-3) <;> norm_num
    · apply pell_seed 3 2 0 (-2) <;> norm_num
  · let j := (m:ℤ)
    have hj : 5 ≤ j := by dsimp [j]; omega
    apply pell_seed (2*j-5) j (4-j) (4-2*j)
    · dsimp [j]; ring
    · omega
    · omega
    · omega
    · omega
    · omega
    · apply nonsquare_between (3*j-7)
      · omega
      · nlinarith
      · nlinarith

private lemma neg_reps {k : ℤ} (h : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite) : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = -k}).Infinite := by
  apply (h.image (f := fun x => -x) neg_injective.injOn).mono
  rintro _ ⟨x, hx, rfl⟩
  change (∑ i, (-x i)^3) = -k
  simp only [show ∀ t : ℤ, (-t)^3 = -(t^3) by intro t; ring, Finset.sum_neg_distrib]
  exact congrArg Neg.neg hx

private lemma pair_seed (a b c d k : ℤ) (h : a^3+b^3+c^3+d^3=k)
    (hp : 0 < a+b) (hn : c+d < 0) (he : a≠b ∨ c≠d)
    (hns : ¬ IsSquare (-(a+b)*(c+d))) : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  rcases le_total b a with h1|h1 <;> rcases le_total d c with h2|h2
  · exact pell_seed a b c d k h hp hn h1 h2 (by omega) hns
  · exact pell_seed a b d c k (by linarith) hp (by omega) h1 h2 (by omega)
      (by rwa [add_comm d c])
  · exact pell_seed b a c d k (by linarith) (by omega) hn h1 h2 (by omega)
      (by rwa [add_comm b a])
  · exact pell_seed b a d c k (by linarith) (by omega) (by omega) h1 h2 (by omega)
      (by rwa [add_comm b a,add_comm d c])

private lemma gap_seed (a b c d k m : ℤ) (h : a^3+b^3+c^3+d^3=k)
    (he : a≠b ∨ c≠d) (hm : 0 ≤ m)
    (hl : m^2 < -(a+b)*(c+d)) (hu : -(a+b)*(c+d) < (m+1)^2) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  have hn := nonsquare_between m _ hm hl hu
  have hp := lt_of_le_of_lt (sq_nonneg m) hl
  rcases mul_pos_iff.mp hp with ⟨h1,h2⟩|⟨h1,h2⟩
  · apply pair_seed c d a b k (by linarith) h2 (by omega) he.symm
    rwa [show -(c+d)*(a+b) = -(a+b)*(c+d) by ring]
  exact pair_seed a b c d k h (by omega) h2 he hn

-- For k=6n choose pair sums u=2n or -2n and v=-4u.
-- Factoring the difference of squares of the pair differences gives
-- the next two families after choosing the sign and parity of n.
-- We use a different pairing for the Pell step.
private lemma twelve_mul (t : ℤ) (ht : t ≠ 0) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 12*t}).Infinite := by
  have h1 : 0 ≤ t^2+t := by
    rcases le_or_gt 0 t with h|h
    · positivity
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le (show t+1 ≤ 0 by omega)]
  have ht2 := sq_pos_of_ne_zero ht
  apply gap_seed (42*t^2+2*t+1) (21*t^2-8*t) (-42*t^2+2*t-1) (-21*t^2-8*t) _ (63*t^2)
  · ring
  · by_contra! he; omega
  · linarith only [h1, sq_nonneg t]
  · linarith only [h1, sq_nonneg t]
  · linarith only [ht2]

private lemma twenty_four_mul_add_six (t : ℤ) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 24*t+6}).Infinite := by
  have h1 : 0 ≤ t^2+t := by
    rcases le_or_gt 0 t with h|h
    · positivity
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le (show t+1 ≤ 0 by omega)]
  apply gap_seed (84*t^2+38*t+5) (42*t^2+37*t+6) (-84*t^2-46*t-7) (-42*t^2-5*t+2) _ (126*t^2+63*t+7)
  · ring
  · by_contra! he; omega
  · linarith only [h1, sq_nonneg t]
  · linarith only [h1, sq_nonneg t]
  · linarith only [h1, sq_nonneg t]

private lemma fifty_four_mul_add_two (t : ℤ) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 54*t+2}).Infinite := by
  have h1 : 0 ≤ t^2+t := by
    rcases le_or_gt 0 t with h|h
    · positivity
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le (show t+1 ≤ 0 by omega)]
  apply gap_seed (29484*t^2+2211*t+43) (9828*t^2+485*t+4) (-29484*t^2-2157*t-41) (-9828*t^2-971*t-22) _ (39312*t^2+2912*t+54)
  · ring
  · by_contra! he; omega
  · linarith only [h1, sq_nonneg t]
  · linarith only [h1, sq_nonneg t]
  · linarith only [h1, sq_nonneg t]

private lemma multiple_of_83 (t : ℤ) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 8964*t+3818}).Infinite := by
  have h1 : 0 ≤ t^2+t := by
    rcases le_or_gt 0 t with h|h
    · positivity
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h.le (show t+1 ≤ 0 by omega)]
  apply gap_seed (29484*t^2+25143*t+5371) (9828*t^2+8129*t+1682) (-29484*t^2-25089*t-5348) (-9828*t^2-8615*t-1889) _ (39312*t^2+33488*t+7144)
  · ring
  · by_contra! he; omega
  · linarith only [h1, sq_nonneg t]
  · linarith only [h1, sq_nonneg t]
  · linarith only [h1, sq_nonneg t]

private lemma square_factor (u v g : ℤ) (hu : 0 < u) (hg : g ≠ 0)
    (hc : IsCoprime u v) (h : IsSquare (u*v*g^2)) : IsSquare u := by
  obtain ⟨n,hn⟩ := h
  let r : ℚ := (n:ℚ)/((g:ℚ)*u)
  have hq : (r.num:ℚ)/(r.den:ℚ) = (n:ℚ)/((g:ℚ)*u) := r.num_div_den
  have hD : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hB : (g:ℚ)*u ≠ 0 := by exact_mod_cast mul_ne_zero hg hu.ne'
  have e : r.num*(g*u) = n*(r.den:ℤ) := by
    exact_mod_cast (div_eq_div_iff hD hB).mp hq
  have eq : u*r.num^2 = v*(r.den:ℤ)^2 := by
    apply mul_left_cancel₀ (show g^2*u ≠ 0 from mul_ne_zero (pow_ne_zero 2 hg) hu.ne')
    linear_combination (r.num*(g*u)+n*(r.den:ℤ))*e-(r.den:ℤ)^2*hn
  have cop : IsCoprime (r.den:ℤ) r.num := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact r.reduced.symm
  have hd : u ∣ (r.den:ℤ)^2 := hc.dvd_of_dvd_mul_left ⟨_,eq.symm⟩
  have he : (r.den:ℤ)^2 ∣ u := (cop.pow_left.pow_right).dvd_of_dvd_mul_right
    ⟨v,by rw [eq,mul_comm]⟩
  exact ⟨r.den,by rw [←pow_two]; exact Int.dvd_antisymm hu.le (sq_nonneg _) hd he⟩

private lemma not_sq (u v g : ℤ) (hu : 0 < u) (hg : g ≠ 0)
    (hc : IsCoprime u v)
    (hres : u%3 = 2 ∨ u%7 = 5 ∨ u%7 = 6) : ¬ IsSquare (u*v*g^2) := by
  intro h
  obtain ⟨n,hn⟩ := square_factor u v g hu hg hc h
  rw [hn, Int.mul_emod, Int.mul_emod n n 7] at hres
  have h3 : n%3*(n%3)%3 ≠ 2 := by
    have hn3 : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases hn3 with h|h|h <;> rw [h] <;> decide
  have h7 : n%7*(n%7)%7 ≠ 5 ∧ n%7*(n%7)%7 ≠ 6 := by
    have : 0 ≤ n%7 := by omega
    have : n%7 < 7 := by omega
    interval_cases (n%7) <;> decide
  tauto

private lemma residue_7 (t : ℤ) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 18*t+7}).Infinite := by
  rcases lt_trichotomy t 0 with h|h|h
  · apply pair_seed (8*t-2) (-9*t+2) (6*t-1) (t+2) _ (by ring) (by omega) (by omega)
      (by omega)
    rw [show -(8*t-2+(-9*t+2))*(6*t-1+(t+2)) = (-7*t-1)*(-t)*(1:ℤ)^2 by ring]
    exact not_sq _ _ _ (by omega) (by decide) ⟨-1,7,by ring⟩ (by omega)
  · subst t
    apply pell_seed 2 0 0 (-1) <;> norm_num
  · apply pair_seed (8*t-2) (t+2) (6*t-1) (-9*t+2) _ (by ring) (by omega) (by omega)
      (by omega)
    rw [show -(8*t-2+(t+2))*(6*t-1+(-9*t+2)) = (3*t-1)*t*3^2 by ring]
    exact not_sq _ _ _ (by omega) (by decide) ⟨-1,3,by ring⟩ (by omega)

private lemma residue_neg16 (t : ℤ) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 216*t-16}).Infinite := by
  rcases le_or_gt t 0 with h|h
  · apply pair_seed (24*t-12) (-27*t+13) (18*t-8) (3*t+3) _ (by ring) (by omega)
      (by omega) (by omega)
    rcases (show ∃ p : ℤ, t=2*p ∨ t=2*p+1 from ⟨t/2,by omega⟩) with ⟨p,rfl|rfl⟩
    · convert not_sq (5-42*p) (1-6*p) 1 (by omega) (by decide)
        ⟨-3*p,1+21*p,by ring⟩ (by omega) using 2
      ring
    · convert not_sq (-8-21*p) (-1-3*p) 2 (by omega) (by decide)
        ⟨-1,7,by ring⟩ (by omega) using 2
      ring
  · apply pair_seed (24*t-12) (3*t+3) (18*t-8) (-27*t+13) _ (by ring)
      (by omega) (by omega) (by omega)
    rcases (show ∃ p : ℤ, t=2*p ∨ t=2*p+1 from ⟨t/2,by omega⟩) with ⟨p,rfl|rfl⟩
    · convert not_sq (6*p-1) (18*p-5) 3 (by omega) (by decide)
        ⟨1-3*(3*p-1),3*p-1,by ring⟩ (by omega) using 2
      ring
    · convert not_sq (9*p+2) (3*p+1) 6 (by omega) (by decide)
        ⟨-1,3,by ring⟩ (by omega) using 2
      ring

private lemma eighteen_one (t : ℤ) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 18*t+1}).Infinite := by
  by_cases h : -10 ≤ t ∧ t ≤ -8
  · obtain ⟨ha,hb⟩ := h
    interval_cases t
    · apply pell_seed 4 (-3) 0 (-6) <;> norm_num
    · apply pell_seed 3 3 1 (-6) <;> norm_num
    · apply pell_seed 2 1 (-3) (-5) <;> norm_num
  rcases (show t ≤ -11 ∨ -7 ≤ t by omega) with ht|ht
  · apply gap_seed (2*t+14) (3*t+30) (-2*t-23) (-3*t-26) _ (-5*t-47)
      (by ring) (by omega) (by omega) <;> linarith only [ht]
  · apply gap_seed (2*t+14) (3*t+30) (-2*t-23) (-3*t-26) _ (5*t+46)
      (by ring) (by omega) (by omega) <;> linarith only [ht]

private lemma eighteen_eight (t : ℤ) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 18*t+8}).Infinite := by
  by_cases h : 8 ≤ t ∧ t ≤ 11
  · obtain ⟨ha,hb⟩ := h
    interval_cases t
    · apply pell_seed 6 0 0 (-4) <;> norm_num
    · apply pell_seed 6 2 (-3) (-3) <;> norm_num
    · apply pell_seed 6 (-1) 0 (-3) <;> norm_num
    · apply pell_seed 6 (-2) (-1) (-1) <;> norm_num
  rcases (show t ≤ 7 ∨ 12 ≤ t by omega) with ht|ht
  · apply gap_seed (t-5) (3*t-30) (-t+14) (-3*t+29) _ (-4*t+38)
      (by ring) (by omega) (by omega) <;> linarith only [ht]
  · apply gap_seed (t-5) (3*t-30) (-t+14) (-3*t+29) _ (4*t-40)
      (by ring) (by omega) (by omega) <;> linarith only [ht]

private lemma residue_20 (t : ℤ) (h : 83 ∣ 54*t+20) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 54*t+20}).Infinite := by
  obtain ⟨l,hl⟩ := h
  rcases (show t ≤ 1 ∨ 6 ≤ t by omega) with ht|ht
  · apply gap_seed (3*t-11) (t+2) (-3*t+10) (-t+7) _ (-4*t+12)
      (by ring) (by omega) (by omega) <;> linarith only [ht]
  · apply gap_seed (3*t-11) (t+2) (-3*t+10) (-t+7) _ (4*t-14)
      (by ring) (by omega) (by omega) <;> linarith only [ht]

private lemma residue_92 (t : ℤ) (h : 83 ∣ 216*t+92) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 216*t+92}).Infinite := by
  obtain ⟨l,hl⟩ := h
  rcases (show t ≤ -45 ∨ t=38 ∨ 121 ≤ t by omega) with ht|rfl|ht
  · apply gap_seed (3*t-164) (t-35) (-3*t+160) (-t+71) _ (-4*t+214)
      (by ring) (by omega) (by omega) <;> linarith only [ht]
  · apply pell_seed 19 13 (-3) (-9) <;> norm_num
  · apply gap_seed (3*t-164) (t-35) (-3*t+160) (-t+71) _ (4*t-216)
      (by ring) (by omega) (by omega) <;> linarith only [ht]

-- For k = 2 mod 18 away from multiples of 83, multiply a Pell unit
-- starting at -(3041 + 52√3420) by its cube at every step. This
-- preserves the required residues at 2 and 3 and multiplies the
-- constant term by 50 modulo 83.
private lemma dem_mod (a b : ℤ) :
    ((25*a-2937*b)^3+(-19*a+2746*b)^3+(-9*a-602*b)^3+(27*a-928*b)^3 : ℤ) ≡
    81*(a-10*b)^3 [ZMOD 83] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-(333*a^3-56703*a^2*b+3338373*a*b^2-68017819*b^3), by ring⟩

private lemma dem_pow (n : ℕ) :
    ∃ a b : ℤ, a^2-3420*b^2=1 ∧ a%3=1 ∧ b%6=2 ∧ a*b ≥ 0 ∧ (n:ℤ) ≤ |a| ∧
      81*(a-10*b)^3 ≡ 71*50^n [ZMOD 83] := by
  induction n with
  | zero => exact ⟨-3041,-52, by norm_num, by decide, by decide, by norm_num, by norm_num, by decide⟩
  | succ n ih =>
    obtain ⟨a,b,h,ha,hb,hab,hn,he⟩ := ih
    let c := -112488782561*a - 3420*1923517596*b
    let d := -1923517596*a - 112488782561*b
    refine ⟨c,d,?_,?_,?_,?_,?_,?_⟩
    · dsimp [c,d]; linear_combination h
    · dsimp [c]; omega
    · dsimp [d]; omega
    · dsimp [c,d]; nlinarith only [sq_nonneg a,sq_nonneg b,hab]
    · have : 1 ≤ |a| := by
        have h1 := abs_nonneg a
        have h2 : |a| ≠ 0 := by rw [ne_eq,abs_eq_zero]; intro e; rw [e] at ha; norm_num at ha
        omega
      have hh : (|a|+1)^2 ≤ |c|^2 := by
        rw [sq_abs, add_sq, sq_abs]
        dsimp [c]
        have hsq : |a| ≤ a^2 := by nlinarith [sq_abs a]
        nlinarith only [hsq,this,hab,sq_nonneg b]
      rw [Nat.cast_succ]
      by_contra! en
      have := pow_lt_pow_left₀ (show |c| < |a|+1 by omega) (abs_nonneg c) (by decide : (2:ℕ) ≠ 0)
      exact (not_lt.mpr hh) this
    · have e : c-10*d ≡ 6*(a-10*b) [ZMOD 83] := by
        apply Int.modEq_iff_dvd.mpr
        exact ⟨1123537429*a+65705329550*b, by dsimp [c,d]; ring⟩
      calc
        _ ≡ 81*(6*(a-10*b))^3 [ZMOD 83] := (Int.ModEq.refl 81).mul (e.pow 3)
        _ = 81*(a-10*b)^3*6^3 := by ring
        _ ≡ 71*50^n*50 [ZMOD 83] := he.mul (by decide)
        _ = _ := by ring

-- A small witness table for the orbit of 71 under multiplication by 50.
private lemma dem18 (a b : ℤ) (ha : a%3=1) (hb : b%6=2) :
    ((25*a-2937*b)^3+(-19*a+2746*b)^3+(-9*a-602*b)^3+(27*a-928*b)^3 : ℤ) ≡ 2 [ZMOD 18] := by
  obtain ⟨u,rfl⟩ : ∃ u : ℤ, a=1+3*u := ⟨a/3,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℤ, b=2+6*v := ⟨b/6,by omega⟩
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-2448079590-22214330489*v^1-67192501206*v^2-67746719724*v^3+181614180*u^1+1099019478*u^1*v^1+1662655554*u^1*v^2-4667199*u^2-14126337*u^2*v^1+41580*u^3, by ring⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma cycles : ∀ i : Fin 83, i.val ≠ 0 →
    ∃ j : ℕ, 71*(50:ℤ)^j % 83 = i.val := by
  let table : List ℕ := [0,65,68,35,71,64,38,7,74,5,67,55,41,50,10,34,77,69,8,42,70,59,58,81,44,63,53,57,13,19,37,15,80,25,72,6,11,43,45,20,73,21,62,32,61,4,2,52,47,31,66,39,56,78,60,54,16,12,22,3,40,17,18,29,1,49,28,36,75,51,9,0,14,26,46,33,48,79,23,30,76,27,24]
  have check : ∀ i : Fin 83, i.val ≠ 0 →
      71*(50:ℤ)^(table[i.val]!)%83 = i.val := by
    unfold table
    decide
  exact fun i h => ⟨_,check i h⟩

private lemma dem_index (k L : ℤ) (h : ¬ 83 ∣ k) :
    ∃ n : ℕ, L < n ∧ 71*(50:ℤ)^n ≡ k [ZMOD 83] := by
  let i : Fin 83 := ⟨(k%83).toNat,by omega⟩
  have ei : (i.val : ℤ) = k%83 := by dsimp [i]; omega
  obtain ⟨j,hj⟩ := cycles i (by omega)
  refine ⟨j+82*(L.toNat+1),by omega,?_⟩
  rw [pow_add,pow_mul]
  have h50 : (50:ℤ)^82 ≡ 1 [ZMOD 83] := by decide
  have he := (Int.ModEq.refl ((50:ℤ)^j)).mul (h50.pow (L.toNat+1))
  rw [one_pow, mul_one] at he
  exact ((Int.ModEq.refl 71).mul he).trans (hj.trans ei)

private lemma dem_nonzero (k : ℤ) (hk : k%18=2) (h : ¬ 83 ∣ k) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  intro hf
  let height (x : Fin 4 → ℤ) : ℤ := |35920*x 0+41355*x 1+13395*x 2|
  obtain ⟨L,hL⟩ := (hf.image height).bddAbove
  obtain ⟨n,hn,he⟩ := dem_index k L h
  obtain ⟨a,b,heq,ha,hb,_,hg,hn83⟩ := dem_pow n
  let P := (25*a-2937*b)^3+(-19*a+2746*b)^3+(-9*a-602*b)^3+(27*a-928*b)^3
  have hp : P ≡ k [ZMOD 18] := (dem18 a b ha hb).trans (show (2:ℤ)%18=k%18 by omega)
  have hp' : P ≡ k [ZMOD 83] := (dem_mod a b).trans (hn83.trans he)
  obtain ⟨u,hu⟩ := hp.dvd
  obtain ⟨v,hv⟩ := hp'.dvd
  let t := 5*u-23*v
  have ht : 1494*t = k-P := by dsimp [t]; linarith only [hu,hv]
  let w := -24*t+25*a-2937*b
  let x := 27*t-19*a+2746*b
  let y := -19*t-9*a-602*b
  let z := 10*t+27*a-928*b
  have eq : w^3+x^3+y^3+z^3 = k := by
    dsimp [w,x,y,z]
    dsimp [P] at ht
    linear_combination 1494*t*heq+ht
  have hh := hL (Set.mem_image_of_mem height (vector_mem w x y z k eq))
  change |35920*w+41355*x+13395*y| ≤ L at hh
  rw [show 35920*w+41355*x+13395*y = -8300*a by dsimp [w,x,y]; ring,
      abs_mul, show |(-8300:ℤ)| = 8300 by decide] at hh
  omega

set_option maxHeartbeats 800000 in
private lemma eighteen_two (k : ℤ) (hk : k%18=2) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  by_cases h : 83 ∣ k
  · have rem : k%54=2 ∨ k%54=20 ∨ k%216=200 ∨ k%216=92 ∨ k%108=38 := by
      clear h
      rcases (show k%54=2 ∨ k%54=20 ∨ k%54=38 by omega) with hh|hh|hh
      · exact .inl hh
      · exact .inr (.inl hh)
      right; right
      rcases (show k%108=38 ∨ k%108=92 by omega) with ht|ht
      · exact .inr (.inr ht)
      exact (show k%216=200 ∨ k%216=92 by omega).imp_right Or.inl
    rcases rem with h1|h1|h1|h1|h1
    · rw [show k = 54*(k/54)+2 by omega]
      exact fifty_four_mul_add_two _
    · rw [show k = 54*(k/54)+20 by omega]
      exact residue_20 _ (by omega)
    · rw [show k = 216*(k/216+1)-16 by omega]
      exact residue_neg16 _
    · rw [show k = 216*(k/216)+92 by omega]
      exact residue_92 _ (by omega)
    · have he : k = 8964*(k/8964)+3818 := by
        obtain ⟨m,hm⟩ := h
        have eq : (k-3818) = 8964*(10*(m-46)-13*((k-38)/108-35)) := by omega
        omega
      rw [he]
      exact multiple_of_83 _
  exact dem_nonzero k hk h

private lemma zero_many : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = 0}).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℤ => ![n,-n,0,0])
  · intro n m h
    exact congrFun h 0
  · intro n
    simp [Fin.sum_univ_four]
    ring

lemma classical_residues (k : ℤ) (hk : 0 ≤ k) (h4 : k%9≠4) (h5 : k%9≠5) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  by_cases h0 : k = 0
  · rw [h0]; exact zero_many
  by_cases h : k%3 = 0
  · rcases (show k%6=3 ∨ k%12=0 ∨ k%24=6 ∨ k%24=18 by omega) with hm|hm|hm|hm
    · rw [show k=6*((k/6).toNat:ℤ)+3 by omega]
      exact six_mul_add_three _
    · rw [show k=12*(k/12) by omega]
      exact twelve_mul _ (by omega)
    · rw [show k=24*(k/24)+6 by omega]
      exact twenty_four_mul_add_six _
    · rw [show k = -(24*(-(k/24)-1)+6) by omega]
      exact neg_reps (twenty_four_mul_add_six _)
  rcases (show k%18=1 ∨ k%18=2 ∨ k%18=7 ∨ k%18=8 ∨
      k%18=10 ∨ k%18=11 ∨ k%18=16 ∨ k%18=17 by omega) with h1|h1|h1|h1|h1|h1|h1|h1
  · rw [show k=18*(k/18)+1 by omega]; exact eighteen_one _
  · exact eighteen_two k h1
  · rw [show k=18*(k/18)+7 by omega]; exact residue_7 _
  · rw [show k=18*(k/18)+8 by omega]; exact eighteen_eight _
  · rw [show k= -(18*(-(k/18)-1)+8) by omega]; exact neg_reps (eighteen_eight _)
  · rw [show k= -(18*(-(k/18)-1)+7) by omega]; exact neg_reps (residue_7 _)
  · simpa only [neg_neg] using neg_reps (eighteen_two (-k) (by omega))
  · rw [show k= -(18*(-(k/18)-1)+1) by omega]; exact neg_reps (eighteen_one _)

private lemma cubic_level (a b c d : ℤ) :
    let s := a+b+c+d
    let x := c+d-a-b
    let y := b+d-a-c
    let z := b+c-a-d
    16*(a^3+b^3+c^3+d^3) = s^3 + 3*(s*(x^2+y^2+z^2)-2*x*y*z) := by
  dsimp
  ring

private lemma pell_congruent (s z m : ℤ) (hs : s % 3 ≠ 0) (hz : z % 3 = 0)
    (hm : m % 3 ≠ 0) (hb : |s| < |z|) :
    ∃ p q : ℤ, 1 < p ∧ m ∣ p-1 ∧ m ∣ q ∧ p^2-(z^2-s^2)*q^2 = 1 := by
  let D := (z^2-s^2)*m^2
  have hd : 0 < D := by
    have : s^2 < z^2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hb (abs_nonneg s) (by decide : (2:ℕ) ≠ 0)
    exact mul_pos (sub_pos.mpr this) (sq_pos_of_ne_zero (by omega))
  have ns : ¬ IsSquare D := by
    rintro ⟨u, hu⟩
    have : D % 3 = 2 := by
      unfold D
      rw [Int.mul_emod, Int.sub_emod, pow_two, pow_two, pow_two,
          Int.mul_emod z, Int.mul_emod s, Int.mul_emod m, hz]
      rcases (show s%3=1 ∨ s%3=2 by omega) with h|h <;>
        rcases (show m%3=1 ∨ m%3=2 by omega) with g|g <;> rw [h,g] <;> decide
    rw [hu, Int.mul_emod] at this
    rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with h|h|h <;>
      rw [h] at this <;> norm_num at this
  obtain ⟨e, _, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd ns
  have he : e.x^2-D*e.y^2 = 1 := e.prop
  refine ⟨1+2*D*e.y^2, 2*m*e.x*e.y, ?_, ⟨2*(z^2-s^2)*m*e.y^2, ?_⟩, ⟨2*e.x*e.y, by ring⟩, ?_⟩
  · have := mul_pos hd (sq_pos_of_pos hy)
    linarith
  · dsimp [D]; ring
  · dsimp [D] at *
    linear_combination -4*(z^2-s^2)*m^2*e.y^2*he

private lemma isolated_bound (s x y z m : ℤ) (hs : s % 3 ≠ 0) (hz : z%3 = 0)
    (hm : m%3 ≠ 0) (hne : x ≠ 0 ∨ y ≠ 0)
    (hi : (∀ X Y Z : ℤ, s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z →
        m ∣ X-x → m ∣ Y-y → m ∣ Z-z → X=x ∧ Y=y ∧ Z=z)) : |z| ≤ |s| := by
  by_contra! h
  obtain ⟨p,q,hp,hpm,hqm,hpq⟩ := pell_congruent s z m hs hz hm h
  have act (t : ℤ) (ht : m ∣ t) (he : p^2-(z^2-s^2)*t^2 = 1) :
      p*x+t*(z*x-s*y) = x ∧ p*y+t*(s*x-z*y) = y ∧ z=z := by
    apply hi
    · linear_combination (s*(x^2+y^2)-2*x*y*z)*he
    · rw [show p*x+t*(z*x-s*y)-x = (p-1)*x+t*(z*x-s*y) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hpm x) (dvd_mul_of_dvd_left ht _)
    · rw [show p*y+t*(s*x-z*y)-y = (p-1)*y+t*(s*x-z*y) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hpm y) (dvd_mul_of_dvd_left ht _)
    · simp
  obtain ⟨h1,h2,_⟩ := act q hqm hpq
  obtain ⟨h3,h4,_⟩ := act (-q) (dvd_neg.mpr hqm) (by rw [neg_sq]; exact hpq)
  rcases hne with hx|hy
  · exact mul_ne_zero (by omega : p-1 ≠ 0) hx (by linarith only [h1,h3])
  · exact mul_ne_zero (by omega : p-1 ≠ 0) hy (by linarith only [h2,h4])

-- The Vieta move replaces x by 2yz/s - x. Multiply all coordinates
-- by s. Congruence modulo s³m in the new variables pulls back to
-- congruence modulo m before the move.
private lemma vieta_identity (s x y z : ℤ) :
    s^2*((2*y*z-s*x)^2+(s*y)^2+(s*z)^2)-2*(2*y*z-s*x)*(s*y)*(s*z) =
      s^3*(s*(x^2+y^2+z^2)-2*x*y*z) := by ring

private lemma lift_flip (s x y z m : ℤ) (hs : 0 < s)
    (hi : (∀ X Y Z : ℤ, s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z →
        m ∣ X-x → m ∣ Y-y → m ∣ Z-z → X=x ∧ Y=y ∧ Z=z)) :
    (∀ X Y Z : ℤ, (s^2)*(X^2+Y^2+Z^2)-2*X*Y*Z = (s^2)*((2*y*z-s*x)^2+(s*y)^2+(s*z)^2)-2*(2*y*z-s*x)*(s*y)*(s*z) →
        (s^3*m) ∣ X-(2*y*z-s*x) → (s^3*m) ∣ Y-(s*y) → (s^3*m) ∣ Z-(s*z) → X=(2*y*z-s*x) ∧ Y=(s*y) ∧ Z=(s*z)) := by
  intro X Y Z h hX hY hZ
  obtain ⟨i,hi'⟩ := hX
  obtain ⟨j,hj⟩ := hY
  obtain ⟨l,hl⟩ := hZ
  let b := y+s^2*m*j
  let c := z+s^2*m*l
  let a := x+m*(2*s*(y*l+j*c)-s^2*i)
  have eX : X = 2*b*c-s*a := by dsimp [a,b,c]; linear_combination hi'
  have eY : Y = s*b := by dsimp [b]; linear_combination hj
  have eZ : Z = s*c := by dsimp [c]; linear_combination hl
  rw [eX,eY,eZ,vieta_identity,vieta_identity] at h
  obtain ⟨ea,eb,ec⟩ := hi a b c (mul_left_cancel₀ (by positivity : s^3 ≠ 0) h)
    ⟨_, add_sub_cancel_left _ _⟩ ⟨s^2*j, by dsimp [b]; ring⟩ ⟨s^2*l, by dsimp [c]; ring⟩
  rw [eX,eY,eZ,ea,eb,ec]
  exact ⟨rfl,rfl,rfl⟩

-- Sort absolute values a ≤ b ≤ c ≤ s. In the positive-product case
-- compare the cubic at a with its value at b, which is at most s³.
private lemma grow_aux (s a b c : ℤ) (hs : 0 < s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ s)
    (ht : s^3 < s*(a^2+b^2+c^2)-2*a*b*c) :
    s*(a^2+b^2+c^2)-2*a*b*c - s^3 ≤ 2*s*(|2*b*c-s*a| - s*a) := by
  have h₁ : 0 ≤ (s-c)*(s*(s+c)-2*b^2) := by
    apply mul_nonneg (by omega)
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ b) hbc,
      mul_nonneg (show 0 ≤ s-c by omega) (show 0 ≤ s+2*c by omega)]
  have h₂ : s*(a^2+b^2+c^2)-2*a*b*c - s^3 ≤ (b-a)*(2*b*c-s*a-s*b) := by
    linarith only [h₁]
  have hx : 0 < 2*b*c-s*a-s*b := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) h
    linarith only [this,ht,h₂]
  apply h₂.trans
  exact mul_le_mul (by omega) (by linarith [le_abs_self (2*b*c-s*a),mul_nonneg hs.le (sub_nonneg.mpr hab)])
    hx.le (by omega)

private lemma grow (s x y z : ℤ) (hs : 0 < s) (hx : |x| ≤ |y|) (hy : |y| ≤ |z|)
    (hz : |z| ≤ s) (ht : s^3 < s*(x^2+y^2+z^2)-2*x*y*z) :
    s*(x^2+y^2+z^2)-2*x*y*z-s^3 ≤ 2*s*(|2*y*z-s*x| - s* |x|) := by
  have ha : 0 ≤ |x| := abs_nonneg _
  have e : |x*y*z| = |x| * |y| * |z| := by rw [abs_mul, abs_mul]
  by_cases h : 0 ≤ x*y*z
  · rw [abs_of_nonneg h] at e
    have he : abs (2 * |y| * |z| - s * |x|) = |2*y*z-s*x| := by
      apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      rw [sq_abs,sq_abs,sub_sq,sub_sq]
      simp only [mul_pow, sq_abs]
      linear_combination 4*s*e
    have H := grow_aux s |x| |y| |z| hs ha hx hy hz
    rw [he, sq_abs, sq_abs, sq_abs, show 2* |x| * |y| * |z| = 2*x*y*z by
      linear_combination -2*e] at H
    exact H ht
  · rw [abs_of_neg (by omega : x*y*z<0)] at e
    have he : |2*y*z-s*x| = 2* |y| * |z|+s* |x| := by
      apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,sub_sq,add_sq]
      simp only [mul_pow, sq_abs]
      linear_combination 4*s*e
    rw [he]
    have h₁ : 0 ≤ s*(|y| * |z| - x^2) := mul_nonneg hs.le (by
      simpa only [← pow_two, sq_abs] using
        (sub_nonneg.mpr (mul_le_mul hx (hx.trans hy) ha (abs_nonneg _))))
    have h₂ : 0 ≤ s*(|y| * |z| - y^2) := mul_nonneg hs.le (by
      simpa only [← pow_two,sq_abs] using sub_nonneg.mpr (mul_le_mul_of_nonneg_left hy (abs_nonneg y)))
    have h₃ : 0 ≤ s*(s^2-z^2) := mul_nonneg hs.le (by
      simpa only [sq_abs] using sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg z) hz 2))
    have h₄ := mul_nonneg (sub_nonneg.mpr (hx.trans (hy.trans hz))) (mul_nonneg (abs_nonneg y) (abs_nonneg z))
    linarith only [h₁,h₂,h₃,h₄,e]

private lemma ordered_triple (P : ℤ → ℤ → ℤ → Prop)
    (hxy : ∀ x y z, P y x z → P x y z)
    (hyz : ∀ x y z, P x z y → P x y z)
    (ho : ∀ x y z, |x| ≤ |y| → |y| ≤ |z| → P x y z) (x y z : ℤ) : P x y z := by
  have sort_first (a b c : ℤ) (h : |a| ≤ |b|) : P a b c := by
    by_cases hbc : |b| ≤ |c|
    · exact ho a b c h hbc
    apply hyz
    by_cases hac : |a| ≤ |c|
    · exact ho a c b hac (by omega)
    exact hxy a c b (ho _ _ _ (by omega) h)
  by_cases h : |x| ≤ |y|
  · exact sort_first x y z h
  exact hxy x y z (sort_first y x z (by omega))

private lemma permute_step (n : ℕ) (s m : ℤ)
    (ho : ∀ x y z : ℤ, |x| ≤ |y| → |y| ≤ |z| → x % 3 = 0 → y % 3 = 0 → z % 3 = 0 →
    (x ≠ 0 ∨ y ≠ 0) → (y ≠ 0 ∨ z ≠ 0) → (z ≠ 0 ∨ x ≠ 0) →
    s^3 < s*(x^2+y^2+z^2)-2*x*y*z →
    (∀ X Y Z : ℤ, s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z →
        m ∣ X-x → m ∣ Y-y → m ∣ Z-z → X=x ∧ Y=y ∧ Z=z) →
    (n : ℤ)*(s*(x^2+y^2+z^2)-2*x*y*z-s^3)+
      2*s^2*(|x|+|y|+|z|) ≤ 6*s^3) :
    ∀ x y z : ℤ, x % 3 = 0 → y % 3 = 0 → z % 3 = 0 →
    (x ≠ 0 ∨ y ≠ 0) → (y ≠ 0 ∨ z ≠ 0) → (z ≠ 0 ∨ x ≠ 0) →
    s^3 < s*(x^2+y^2+z^2)-2*x*y*z →
    (∀ X Y Z : ℤ, s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z →
        m ∣ X-x → m ∣ Y-y → m ∣ Z-z → X=x ∧ Y=y ∧ Z=z) →
    (n : ℤ)*(s*(x^2+y^2+z^2)-2*x*y*z-s^3)+
      2*s^2*(|x|+|y|+|z|) ≤ 6*s^3 := by
  refine ordered_triple (fun x y z => x % 3 = 0 → y % 3 = 0 → z % 3 = 0 →
    (x ≠ 0 ∨ y ≠ 0) → (y ≠ 0 ∨ z ≠ 0) → (z ≠ 0 ∨ x ≠ 0) →
    s^3 < s*(x^2+y^2+z^2)-2*x*y*z →
    (∀ X Y Z : ℤ, s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z →
        m ∣ X-x → m ∣ Y-y → m ∣ Z-z → X=x ∧ Y=y ∧ Z=z) →
    (n : ℤ)*(s*(x^2+y^2+z^2)-2*x*y*z-s^3)+
      2*s^2*(|x|+|y|+|z|) ≤ 6*s^3) ?_ ?_ ho
  · intro x y z H hx hy hz hab hbc hca ht hi
    have h := H hy hx hz hab.symm hca.symm hbc.symm (by linarith only [ht]) (by
      intro X Y Z he hX hY hZ
      obtain ⟨e,f,g⟩ := hi Y X Z (by linarith only [he]) hY hX hZ
      exact ⟨f,e,g⟩)
    linarith only [h]
  · intro x y z H hx hy hz hab hbc hca ht hi
    have h := H hx hz hy hca.symm hbc.symm hab.symm (by linarith only [ht]) (by
      intro X Y Z he hX hY hZ
      obtain ⟨e,f,g⟩ := hi X Z Y (by linarith only [he]) hX hZ hY
      exact ⟨e,g,f⟩)
    linarith only [h]

-- Iteration would spend at least F-s³ of the fixed budget 6s³ per
-- flip. Both quantities are multiplied by s³ by the rescaling.
private lemma iter_bound (n : ℕ) :
    ∀ s m : ℤ, 0 < s → s % 3 ≠ 0 → m % 3 ≠ 0 →
    ∀ x y z : ℤ, x % 3 = 0 → y % 3 = 0 → z % 3 = 0 →
    (x ≠ 0 ∨ y ≠ 0) → (y ≠ 0 ∨ z ≠ 0) → (z ≠ 0 ∨ x ≠ 0) →
    s^3 < s*(x^2+y^2+z^2)-2*x*y*z →
    (∀ X Y Z : ℤ, s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z →
        m ∣ X-x → m ∣ Y-y → m ∣ Z-z → X=x ∧ Y=y ∧ Z=z) →
    (n : ℤ)*(s*(x^2+y^2+z^2)-2*x*y*z-s^3)+
      2*s^2*(|x|+|y|+|z|) ≤ 6*s^3 := by
  induction n with
  | zero =>
    intro s m hs hs3 hm3
    apply permute_step
    intro x y z hxy hyz hx hy hz hab hbc hca ht hi
    have hb := isolated_bound s x y z m hs3 hz hm3 hab hi
    rw [abs_of_pos hs] at hb
    rw [Nat.cast_zero,zero_mul,zero_add]
    linarith only [mul_le_mul_of_nonneg_left
      (show |x|+|y|+|z| ≤ 3*s by omega) (sq_nonneg s)]
  | succ n ih =>
    intro s m hs hs3 hm3
    apply permute_step
    intro x y z hxy hyz hx hy hz hab hbc hca ht hi
    have hb := isolated_bound s x y z m hs3 hz hm3 hab hi
    rw [abs_of_pos hs] at hb
    have hg := grow s x y z hs hxy hyz hb ht
    have sy : s*y ≠ 0 := mul_ne_zero hs.ne' (by
      intro ey
      rw [ey,abs_zero] at hxy
      exact (hab.resolve_left (not_not.mpr (abs_eq_zero.mp (le_antisymm hxy (abs_nonneg _))))) ey)
    have sz : s*z ≠ 0 := mul_ne_zero hs.ne' (by
      intro ez
      rw [ez,abs_zero] at hyz
      have : y = 0 := abs_eq_zero.mp (le_antisymm hyz (abs_nonneg _))
      exact sy (by rw [this, mul_zero]))
    have pow3 : (s^2)%3 ≠ 0 ∧ (s^3*m)%3 ≠ 0 := by
      rw [show s^3 = s^2*s by ring, pow_two, Int.mul_emod _ m, Int.mul_emod (s*s) s, Int.mul_emod s s]
      rcases (show s%3=1 ∨ s%3=2 by omega) with h|h <;>
        rcases (show m%3=1 ∨ m%3=2 by omega) with g|g <;> rw [h,g] <;> decide
    have hff : (2*y*z-s*x)%3 = 0 := by
      rw [Int.sub_emod, Int.mul_emod _ z, Int.mul_emod s x, hz, hx]
      simp
    have hnew : (s^2)^3 < s^2*((2*y*z-s*x)^2+(s*y)^2+(s*z)^2)-2*(2*y*z-s*x)*(s*y)*(s*z) := by
      rw [vieta_identity]
      linarith only [mul_lt_mul_of_pos_left ht (by positivity : 0 < s^3)]
    have h := ih (s^2) (s^3*m) (by positivity) pow3.1 pow3.2 (2*y*z-s*x) (s*y) (s*z)
      hff (by rw [Int.mul_emod,hy]; simp) (by rw [Int.mul_emod,hz]; simp)
      (.inr sy) (.inl sy) (.inl sz) hnew (lift_flip s x y z m hs hi)
    rw [vieta_identity, abs_mul s y, abs_mul s z,abs_of_pos hs] at h
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < s^3)
    linarith only [h, mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ s^3)]

private lemma level_bound (s m x y z : ℤ) (hs : 0 < s)
    (hs3 : s%3 ≠ 0) (hm : m%3 ≠ 0) (hx : x%3 = 0) (hy : y%3 = 0) (hz : z%3 = 0)
    (hab : x ≠ 0 ∨ y ≠ 0) (hbc : y ≠ 0 ∨ z ≠ 0) (hca : z ≠ 0 ∨ x ≠ 0)
    (hi : (∀ X Y Z : ℤ, s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z →
        m ∣ X-x → m ∣ Y-y → m ∣ Z-z → X=x ∧ Y=y ∧ Z=z)) :
    s*(x^2+y^2+z^2)-2*x*y*z ≤ s^3 := by
  by_contra! h
  have hh := iter_bound (6*s^3+1).toNat s m hs hs3 hm x y z hx hy hz hab hbc hca h hi
  rw [Int.toNat_of_nonneg (by positivity)] at hh
  have h1 : 1 ≤ s*(x^2+y^2+z^2)-2*x*y*z-s^3 := by omega
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6*s^3+1)
  linarith only [hh,h2,show 0 ≤ 2*s^2*(|x|+|y|+|z|) by positivity]

-- A finite set is separated by a modulus 3|L|+1 for a large L.
-- Multiplying that modulus by four handles the inverse change of basis.
private lemma finite_separates (k : ℤ)
    (hf : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Finite) :
    ∃ m : ℤ, m%3 ≠ 0 ∧ ∀ a b c d A B C D : ℤ,
      a^3+b^3+c^3+d^3 = k → A^3+B^3+C^3+D^3 = k →
      m ∣ A-a → m ∣ B-b → m ∣ C-c → m ∣ D-d →
      A=a ∧ B=b ∧ C=c ∧ D=d := by
  obtain ⟨L,hL⟩ := (hf.image (fun x => |x 0|+|x 1|+|x 2|+|x 3|)).bddAbove
  have bd (a b c d : ℤ) (h : a^3+b^3+c^3+d^3=k) : |a|+|b|+|c|+|d| ≤ L := by
    have hmem : ![a,b,c,d] ∈ ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}) := by
      simpa [Fin.sum_univ_four,add_assoc] using h
    exact hL (Set.mem_image_of_mem _ hmem)
  refine ⟨3*|L|+1, by omega, ?_⟩
  intro a b c d A B C D habc hABC h1 h2 h3 h4
  have h := bd a b c d habc
  have g := bd A B C D hABC
  have le (n : ℤ) : -|n| ≤ n ∧ n ≤ |n| ∧ 0 ≤ |n| := ⟨neg_abs_le _, le_abs_self _, abs_nonneg _⟩
  have := le L
  have la := le a
  have lb := le b
  have lc := le c
  have ld := le d
  have lA := le A
  have lB := le B
  have lC := le C
  have lD := le D
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply sub_eq_zero.mp
  all_goals apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (by assumption)
  all_goals omega

private lemma coord_isolation (a b c d k : ℤ) (h : a^3+b^3+c^3+d^3=k)
    (hf : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Finite) :
    let s := a+b+c+d
    let x := c+d-a-b
    let y := b+d-a-c
    let z := b+c-a-d
    ∃ m : ℤ, m%3 ≠ 0 ∧ (∀ X Y Z : ℤ, s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z →
        m ∣ X-x → m ∣ Y-y → m ∣ Z-z → X=x ∧ Y=y ∧ Z=z) := by
  intro s x y z
  obtain ⟨m,hm,sep⟩ := finite_separates k hf
  refine ⟨4*m, by omega, ?_⟩
  intro X Y Z H hX hY hZ
  obtain ⟨i,ei⟩ := hX
  obtain ⟨j,ej⟩ := hY
  obtain ⟨l,el⟩ := hZ
  let A := a+m*(-i-j-l)
  let B := b+m*(-i+j+l)
  let C := c+m*(i-j+l)
  let D := d+m*(i+j-l)
  have s' : A+B+C+D = s := by dsimp [A,B,C,D,s]; ring
  have x' : C+D-A-B = X := by dsimp [A,B,C,D]; dsimp [x] at ei; linear_combination -ei
  have y' : B+D-A-C = Y := by dsimp [A,B,C,D]; dsimp [y] at ej; linear_combination -ej
  have z' : B+C-A-D = Z := by dsimp [A,B,C,D]; dsimp [z] at el; linear_combination -el
  have e := cubic_level A B C D
  dsimp only at e
  rw [s',x',y',z',H] at e
  have e0 : 16*k = s^3+3*(s*(x^2+y^2+z^2)-2*x*y*z) := by
    rw [← h]; exact cubic_level a b c d
  have h' : A^3+B^3+C^3+D^3 = k := by linarith only [e,e0]
  obtain ⟨ea,eb,ec,ed⟩ := sep a b c d A B C D h h'
    ⟨_,add_sub_cancel_left _ _⟩ ⟨_,add_sub_cancel_left _ _⟩
    ⟨_,add_sub_cancel_left _ _⟩ ⟨_,add_sub_cancel_left _ _⟩
  rw [← x',← y',← z',ea,eb,ec,ed]
  exact ⟨rfl,rfl,rfl⟩

private lemma cube_sign (a : ℤ) :
    (a%3 = 0 ∧ a^3%9 = 0) ∨ (a%3 = 1 ∧ a^3%9 = 1) ∨ (a%3 = 2 ∧ a^3%9 = 8) := by
  have e : a^3 = (a%3)^3 + 9*((a/3)*(a%3)^2+3*(a/3)^2*(a%3)+3*(a/3)^3) := by
    nth_rw 1 [show a= a%3+3*(a/3) by omega]
    ring
  rw [e, Int.add_mul_emod_self_left]
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h|h|h <;> rw [h] <;> decide

private lemma exceptional_mod (a b c d k : ℤ) (h : a^3+b^3+c^3+d^3=k)
    (hk : k%9=4 ∨ k%9=5) :
    (a+b+c+d)%3 ≠ 0 ∧ (c+d-a-b)%3 = 0 ∧ (b+d-a-c)%3 = 0 ∧ (b+c-a-d)%3 = 0 := by
  have ha := cube_sign a
  have hb := cube_sign b
  have hc := cube_sign c
  have hd := cube_sign d
  omega

private lemma pair_nonpos (a b : ℤ) (h : a+b ≤ 0) : a^3+b^3 ≤ 0 := by
  have ee : 0 ≤ a^2-a*b+b^2 := by nlinarith [sq_nonneg (a-b)]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h ee]

set_option maxHeartbeats 600000 in
lemma compact_level (a b c d k : ℤ) (hk : 0 < k)
    (he : k%9=4 ∨ k%9=5) (h : a^3+b^3+c^3+d^3=k)
    (hn : (a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c))
    (hf : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Finite) :
    0 < a+b ∧ 0 < c+d ∧ 4*k < (a+b+c+d)^3 := by
  let s := a+b+c+d
  let x := c+d-a-b
  let y := b+d-a-c
  let z := b+c-a-d
  obtain ⟨hs,hx,hy,hz⟩ := exceptional_mod a b c d k h he
  obtain ⟨m,hm,hi⟩ := coord_isolation a b c d k h hf
  have hxy : x ≠ 0 ∨ y ≠ 0 := by dsimp [x,y]; omega
  have hyz : y ≠ 0 ∨ z ≠ 0 := by dsimp [y,z]; omega
  have hzx : z ≠ 0 ∨ x ≠ 0 := by dsimp [z,x]; omega
  clear hn
  have hxle : |x| ≤ |s| := by
    apply isolated_bound s y z x m hs hx hm hyz
    intro Y Z X e hY hZ hX
    obtain ⟨ex,ey,ez⟩ := hi X Y Z (by
      change s*(X^2+Y^2+Z^2)-2*X*Y*Z = s*(x^2+y^2+z^2)-2*x*y*z
      linarith only [e]) hX hY hZ
    exact ⟨ey, ez, ex⟩
  have pos : 0 < s := by
    by_contra! hneg
    rw [abs_of_nonpos hneg, abs_le] at hxle
    dsimp [x,s] at hxle
    linarith only [hk,h,pair_nonpos a b (by omega),pair_nonpos c d (by omega)]
  rw [abs_of_pos pos,abs_le] at hxle
  have hxne : x ≠ s ∧ x ≠ -s := by clear * - hx hs; dsimp [x,s]; omega
  have pq : 0 < a+b ∧ 0 < c+d := by clear * - hxle hxne; dsimp [x,s] at hxle hxne; omega
  refine ⟨pq.1,pq.2,?_⟩
  have e : 16*k = s^3+3*(s*(x^2+y^2+z^2)-2*x*y*z) := by
    rw [← h]; exact cubic_level a b c d
  have hb := level_bound s m x y z pos hs hm hx hy hz hxy hyz hzx hi
  change 4*k < s^3
  have hc := cube_sign s
  have hne : 4*k ≠ s^3 := by clear * - hc he; omega
  exact lt_of_le_of_ne (by linarith only [e,hb]) hne

/-- The progression identity also treats three equal roots.
It suffices to use it in the positive-pair region. -/
private lemma no_progression (k : ℤ) (hk : 0 < k) (he : k%9=4 ∨ k%9=5)
    (hf : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Finite) :
    ¬ ∃ u e v : ℤ, 0 ≤ e ∧ e < u ∧ -u < v ∧ 3*u^3+24*u*e^2+v^3=k := by
  rintro ⟨u,e,v,h0,h1,h2,eq⟩
  have H := compact_level (-5*u) (4*u-e) (4*u+e) v k hk he
    (by linear_combination eq) (by omega) hf
  omega

/-- If p-q=m(r²+t²), rotate the pair of differences (p-q,p-q)
by the rational rotation built from (r,t), keeping both pair sums p+q. -/
private lemma unpair (p q m r t : ℤ) (hpq : p ≠ q) (hr : 0 < r)
    (ht : 0 < t) (hrt : r ≠ t) (hm : p-q=m*(r^2+t^2)) :
    ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=2*p^3+2*q^3 ∧
      (a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c) := by
  have hn : m ≠ 0 := by intro h; rw [h,zero_mul] at hm; omega
  have nw : m*r*t ≠ 0 := mul_ne_zero (mul_ne_zero hn hr.ne') ht.ne'
  have nd : m*(r^2-t^2) ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hn (mul_ne_zero (by omega) (by omega))
  refine ⟨p+m*t*(r-t), q-m*t*(r-t), p-m*t*(r+t), q+m*t*(r+t), ?_, ?_⟩
  · rw [show p = q+m*(r^2+t^2) by omega]
    ring
  · refine ⟨?_, .inl ?_, .inl ?_⟩
    · by_contra! h
      apply nw
      linarith only [h.1,h.2]
    · intro h
      apply nw
      linarith only [h]
    · intro h
      apply nd
      linarith only [h,hm]

/-- Two choices of pair sums, (4s,-2s) and (s,-17s) for s=p+q,
turn unpairing into binary quadratic norm equations. -/
private lemma norm_unpair (p q : ℤ) (hs : 0 < p+q)
    (h : ∃ x y : ℤ, 4*(y^2-2*x^2) = 9*(p+q)^2-(p-q)^2 ∨
      (2*x-(p+q))^2-17*(2*y+17*(p+q))^2 = 1638*(p+q)^2+2*(p-q)^2) :
    ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=2*p^3+2*q^3 ∧
      (a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c) := by
  obtain ⟨x,y,h|h⟩ := h
  · by_cases hz : x=0 ∧ y=0
    · obtain ⟨rfl,rfl⟩ := hz
      refine ⟨20*(p+q),11*(p+q),11*(p+q),-22*(p+q),?_,by omega⟩
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      linear_combination -3*(p+q)*h
    · refine ⟨2*(p+q)+x,2*(p+q)-x,-(p+q)+y,-(p+q)-y,?_,by omega⟩
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      linear_combination -3*(p+q)*h
  · have hn : 2*x-(p+q) ≠ 0 := by
      intro h0
      rw [h0] at h
      nlinarith only [sq_pos_of_pos hs, sq_nonneg (p-q),sq_nonneg (2*y+17*(p+q)),h]
    refine ⟨x,p+q-x,y,-17*(p+q)-y,?_,by omega⟩
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination 3*(p+q)*h

set_option maxHeartbeats 600000 in
private lemma first_proper (h₂ :
    ∀ p q : ℤ, q < p → 0 < p+q →
      ((2*p^3+2*q^3)%9=4 ∨ (2*p^3+2*q^3)%9=5) →
      (¬ ∃ m r t : ℤ, 0 < r ∧ 0 < t ∧ r ≠ t ∧ p-q=m*(r^2+t^2)) →
      (¬ ∃ x y : ℤ, 4*(y^2-2*x^2) = 9*(p+q)^2-(p-q)^2 ∨
         (2*x-(p+q))^2-17*(2*y+17*(p+q))^2 = 1638*(p+q)^2+2*(p-q)^2) →
      ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=2*p^3+2*q^3 ∧
        (a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c))
    (k : ℤ) (hk : 0 < k)
    (he : k%9=4 ∨ k%9=5) (hf : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Finite)
    (x : Fin 4 → ℤ) (hx : (∑ i, x i ^ 3) = k) :
    ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=k ∧
      (a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c) := by
  have twin (p q : ℤ) (h : 2*p^3+2*q^3=k) :
      ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=k ∧
        (a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c) := by
    have hpq : 0 < p+q := by
      by_contra! hc
      linarith only [pair_nonpos p q hc,h,hk]
    have p_ne : p ≠ q := by
      intro eq
      subst q
      exact no_progression k hk he hf ⟨p,0,p,by omega,by omega,by omega,by linarith only [h]⟩
    rw [← h] at he ⊢
    by_cases hn : ∃ m r t : ℤ, 0 < r ∧ 0 < t ∧ r ≠ t ∧ p-q=m*(r^2+t^2)
    · obtain ⟨m,r,t,hr,ht,hrt,hm⟩ := hn
      exact unpair p q m r t p_ne hr ht hrt hm
    by_cases hn' : ∃ x y : ℤ, 4*(y^2-2*x^2) = 9*(p+q)^2-(p-q)^2 ∨
        (2*x-(p+q))^2-17*(2*y+17*(p+q))^2 = 1638*(p+q)^2+2*(p-q)^2
    · exact norm_unpair p q hpq hn'
    rcases lt_or_gt_of_ne p_ne with hl|hl
    · rw [add_comm (2*p^3) (2*q^3)] at he ⊢
      refine h₂ q p hl (by omega) he ?_ ?_
      · rintro ⟨m,r,t,hr,ht,hrt,hm⟩
        exact hn ⟨-m,r,t,hr,ht,hrt, by linear_combination -hm⟩
      · rw [add_comm q p,show (q-p)^2 = (p-q)^2 by ring]
        exact hn'
    exact h₂ p q hl hpq he hn hn'
  rw [Fin.sum_univ_four] at hx
  by_cases h : (x 0 ≠ x 1 ∨ x 2 ≠ x 3) ∧ (x 0 ≠ x 2 ∨ x 1 ≠ x 3) ∧ (x 0 ≠ x 3 ∨ x 1 ≠ x 2)
  · exact ⟨_,_,_,_,hx,h⟩
  simp only [not_and_or,not_or,not_not] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb] at hx
    exact twin (x 1) (x 3) (by linarith only [hx])
  · rw [ha,hb] at hx
    exact twin (x 2) (x 3) (by linarith only [hx])
  · rw [ha,hb] at hx
    exact twin (x 3) (x 2) (by linarith only [hx])

set_option maxHeartbeats 800000 in
private lemma exceptional (h₁ :
    ∀ k a b c d : ℤ, 0 < k → (k%9=4 ∨ k%9=5) →
      a^3+b^3+c^3+d^3=k →
      ((a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c)) →
      0 < a+b → 0 < a+c → 0 < a+d → 0 < b+c → 0 < b+d → 0 < c+d →
      4*k < (a+b+c+d)^3 →
      (¬ ∃ u e v : ℤ, 0 ≤ e ∧ e < u ∧ -u < v ∧ 3*u^3+24*u*e^2+v^3=k) →
      ∃ w x y z : ℤ, w^3+x^3+y^3+z^3=k ∧
        ((w ≠ x ∨ y ≠ z) ∧ (w ≠ y ∨ x ≠ z) ∧ (w ≠ z ∨ x ≠ y)) ∧
        (w+x ≤ 0 ∨ w+x+y+z < a+b+c+d))
    (k : ℤ) (hk : 0 < k)
    (he : k%9=4 ∨ k%9=5)
    (proper : ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Finite →
      ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=k ∧
      (a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c)) :
    ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Infinite := by
  intro hf
  let S : Set (Fin 4 → ℤ) := {v | (∑ i, v i ^ 3) = k ∧
    (v 0 ≠ v 1 ∨ v 2 ≠ v 3) ∧ (v 0 ≠ v 2 ∨ v 1 ≠ v 3) ∧ (v 0 ≠ v 3 ∨ v 1 ≠ v 2)}
  have hS : S.Finite := hf.subset fun _ h => h.1
  have hne : S.Nonempty := by
    obtain ⟨a,b,c,d,h,hn⟩ := proper hf
    exact ⟨![a,b,c,d],vector_mem a b c d k h,hn⟩
  obtain ⟨v,⟨hv,hv'⟩,hmin⟩ :=
    Set.exists_min_image S (fun v => v 0+v 1+v 2+v 3) hS hne
  rw [Fin.sum_univ_four] at hv
  obtain ⟨hab,hcd,hs⟩ := compact_level _ _ _ _ k hk he hv hv' hf
  obtain ⟨hac,hbd,_⟩ := compact_level (v 0) (v 2) (v 1) (v 3) k hk he
    (by linarith only [hv]) ⟨hv'.2.1,hv'.1,hv'.2.2.imp_right Ne.symm⟩ hf
  obtain ⟨had,hbc,_⟩ := compact_level (v 0) (v 3) (v 1) (v 2) k hk he
    (by linarith only [hv]) ⟨hv'.2.2,hv'.1.imp_right Ne.symm,hv'.2.1.imp_right Ne.symm⟩ hf
  obtain ⟨a,b,c,d,hh,hp,hm⟩ := h₁ k _ _ _ _ hk he hv hv' hab hac had hbc hbd hcd hs
    (no_progression k hk he hf)
  rcases hm with ht|ht
  · exact (not_lt.mpr ht) (compact_level a b c d k hk he hh hp hf).1
  · exact (not_lt.mpr (hmin ![a,b,c,d] ⟨vector_mem a b c d k hh,hp⟩)) ht

/-- On the compact levels it suffices to break positivity of one pair
or decrease the total, allowing the new point to stay on a compact level.
Each point must be different from two constant pairs in every ordering. -/
def H1 : Prop := ∀ k a b c d : ℤ, 0 < k → (k%9=4 ∨ k%9=5) →
  a^3+b^3+c^3+d^3=k →
  ((a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c)) →
  0 < a+b → 0 < a+c → 0 < a+d → 0 < b+c → 0 < b+d → 0 < c+d →
  4*k < (a+b+c+d)^3 →
  (¬ ∃ u e v : ℤ, 0 ≤ e ∧ e < u ∧ -u < v ∧ 3*u^3+24*u*e^2+v^3=k) →
  ∃ w x y z : ℤ, w^3+x^3+y^3+z^3=k ∧
    ((w ≠ x ∨ y ≠ z) ∧ (w ≠ y ∨ x ≠ z) ∧ (w ≠ z ∨ x ≠ y)) ∧
    (w+x ≤ 0 ∨ w+x+y+z < a+b+c+d)

/-- For the two repeated pairs it suffices to find a single representation
outside the repeated pairs. No growth, sign, or size condition is needed. -/
def H2 : Prop := ∀ p q : ℤ, q < p → 0 < p+q →
  ((2*p^3+2*q^3)%9=4 ∨ (2*p^3+2*q^3)%9=5) →
  (¬ ∃ m r t : ℤ, 0 < r ∧ 0 < t ∧ r ≠ t ∧ p-q=m*(r^2+t^2)) →
  (¬ ∃ x y : ℤ, 4*(y^2-2*x^2) = 9*(p+q)^2-(p-q)^2 ∨
     (2*x-(p+q))^2-17*(2*y+17*(p+q))^2 = 1638*(p+q)^2+2*(p-q)^2) →
  ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=2*p^3+2*q^3 ∧
    (a ≠ b ∨ c ≠ d) ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_478556.main := by
  intro h₁ h₂ k rep
  have pos (l : ℤ) (hl : 0 ≤ l) (x : Fin 4 → ℤ) (hx : (∑ i, x i ^ 3)=l) :
      ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = l}).Infinite := by
    by_cases h : l%9=4 ∨ l%9=5
    · have hp : 0 < l := by omega
      exact exceptional h₁ l hp h (fun hf => first_proper h₂ l hp h hf x hx)
    exact classical_residues l hl (by omega) (by omega)
  obtain ⟨x,hx⟩ := rep
  rcases le_total 0 k with hk|hk
  · exact pos k hk x hx
  have hn : (∑ i, (-x i)^3) = -k := by
    simp only [show ∀ t : ℤ, (-t)^3 = -(t^3) by intro t; ring, Finset.sum_neg_distrib, hx]
  simpa only [neg_neg] using neg_reps (pos (-k) (by omega) (-x) hn)

end OMA.R_mo_478556_R3
