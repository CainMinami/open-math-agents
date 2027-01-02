import OMAReductions.R_oeis_a084829_R1

-- Reduction oeis-a084829.R1.H2.R1 of step oeis-a084829.R1.H2
-- Credit: @flash631
-- Source: https://oeis.org/A084829
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b20919cfb8f28c0cc08172438c73c50e637187d/reductions/oeis-a084829.R1.lean
-- Credit: @para1lel
-- Source: https://www.packomania.com/ssp/ssp.html
-- Source: https://spherical-codes.org/
-- Source: https://github.com/lkryvono/Tammes-15-to-23-Points/tree/510335497711796b2d610eb5f9f680da3a6c30a5

/-!
# Density records and interior centres

The degree-eight polynomial below rules out the thirteen-centre case
unconditionally. It also proves that thirteen balls lose to twelve.
The remaining implications use three hypotheses. The first asks for
weaker versions of bounds in the Tammes problem. A change of directions settles the
twenty-three-centre case from the last two such bounds alone. The
second hypothesis concerns twenty-four and twenty-five balls with
exactly two or three centres off the wall respectively. The third
bounds the search using contact equations and smaller packings.

Maximize the sum of squared norms. Moving a single centre all the way
to the wall excludes an open layer. If the wall centres are fixed, a
motion in the kernel of the contact equations could be taken in both
directions. Strict convexity rules it out. Finally the interior centres
fit in a smaller ball. Scaling this subpacking and using strong induction
gives the count limits in the last hypothesis.
-/

namespace OMA.R_oeis_a084829_R1_H2_R1

open Finset

/-- Lower bounds on the largest pairwise inner product, in units of
1/100000, indexed by the number of directions minus thirteen. -/
def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 23 →
    let S : ℕ := ([52700, 55800, 58470, 60830, 62582, 64680, 66350,
      67470, 69030, 71030, 72280] : List ℕ)[n-13]?.getD 0
    ∀ y : Fin n → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ (S:ℝ)/100000 ≤ inner ℝ (y i) (y j)

/-- At 24 and 25 balls respectively, exactly two and three centres
are off the wall. Each interior centre has a contact on the wall.
The linear equations with the wall fixed must have trivial kernel. -/
def H2 : Prop :=
  ∀ m : ℕ, 24 ≤ m → m ≤ 25 →
    let r : ℝ := if m = 24 then 68584 else 67829
    let B := 250000 - r
    let d := 2*r
    let L : ℝ := if m = 24 then 75471 else 81130
    ¬ ∃ x : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ ≤ B) ∧
      (∀ i j, i ≠ j → d ≤ dist (x i) (x j)) ∧
      (univ.filter (fun i => ‖x i‖ < B)).card = (if m = 25 then 3 else 2 : ℕ) ∧
      (∀ v : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = B → v i = 0) →
        (∀ i j, dist (x i) (x j) = d → inner ℝ (x i - x j) (v i - v j) = 0) →
        ∀ i, v i = 0) ∧
      ∀ i, ‖x i‖ < B →
        ‖x i‖ < L ∧
        ∃ j k l, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
          ‖x j‖ = B ∧
          dist (x i) (x j) = d ∧ dist (x i) (x k) = d ∧ dist (x i) (x l) = d

/-- For 26 through 60 the table indexed by m-26 bounds the number
of interior centres. Each such centre has three tight contacts.
Following the first contact strictly increases the squared radius. -/
def H3 : Prop :=
  ∀ m : ℕ, 26 ≤ m → m ≤ 60 →
    let r : ℤ := ([0, 0, 132813, 123679, 118536, 104314, 104015, 98364, 95168, 92101, 88346,
     88677, 86222, 83874, 81827, 79967, 78265, 76699, 75486, 73976, 72722, 71851,
     70602, 69564, 68584, 67829, 66914, 66077, 65281, 64522, 63972, 63361, 62829,
     62378, 61800, 61354, 61220, 60228, 60209, 59608, 59107, 58623, 58154, 57699,
     57259, 56831, 56417, 56014, 55622, 55368, 54945, 54767, 54282, 54250, 53734,
     53406, 53357, 52950, 52644, 52648, 52563] : List ℕ)[m]?.getD 0
    let B := 250000 - (r:ℝ)
    let d := 2*(r:ℝ)
    let C := ([4, 4, 6, 7, 7, 8, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13,
      14, 15, 15, 16, 17, 17, 18, 18, 19, 20, 21, 21, 22, 23, 23, 24, 24, 24, 25] :
        List ℕ)[m-26]?.getD 0
    ¬ ∃ x : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ ≤ B) ∧
      (∀ i j, i ≠ j → d ≤ dist (x i) (x j)) ∧
      (univ.filter (fun i => ‖x i‖ < B)).card ≤ C ∧
      (∀ v : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = B → v i = 0) →
        (∀ i j, dist (x i) (x j) = d → inner ℝ (x i - x j) (v i - v j) = 0) →
        ∀ i, v i = 0) ∧
      ∀ i, ‖x i‖ < B →
        B*‖x i‖ < B^2 - d^2 ∧
        ∃ j k l, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
          ‖x i‖^2 + d^2 ≤ ‖x j‖^2 ∧
          dist (x i) (x j) = d ∧ dist (x i) (x k) = d ∧ dist (x i) (x l) = d

-- Credit: @flash631
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6def83d0a28e36163d02fba6b1c6f4244d823bc1/reductions/oeis-a084829.R3.lean
-- Source: https://github.com/adamtaheri/open-math-agents/blob/9d0da221e7c20a29b2012fe0733845265d40f89d/reductions/oeis-a084829.R2.lean
-- Credit: @adamtaheri
-- Source: https://arxiv.org/abs/math/0608426

namespace Thirteen

open Finset RealInnerProductSpace

/-- The azimuthal kernel of every nonnegative integer order is positive semidefinite. -/
theorem harmSum {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (k : ℕ) (f : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, f i * f j *
      ((((⟨x i 0, x i 1⟩ : ℂ) * star (⟨x j 0, x j 1⟩ : ℂ)) ^ k).re) := by
  let a : Fin m → ℂ := fun i => ⟨x i 0, x i 1⟩
  change 0 ≤ ∑ i, ∑ j, f i * f j * ((a i * star (a j)) ^ k).re
  refine (add_nonneg (sq_nonneg (∑ i, f i * (a i ^ k).re))
    (sq_nonneg (∑ i, f i * (a i ^ k).im))).trans_eq ?_
  simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← star_pow, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Express the next real part in terms of the preceding two. -/
theorem harmStep (z : ℂ) (k : ℕ) :
    (z ^ (k+2)).re = 2 * z.re * (z ^ (k+1)).re - Complex.normSq z * (z ^ k).re := by
  rw [pow_succ z (k+1), pow_succ z k, Complex.mul_re, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

/-- The two inputs to the recurrence depend only on the inner product and heights. -/
theorem harmXY (x y : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    let a : ℂ := (⟨x 0, x 1⟩ : ℂ) * star (⟨y 0, y 1⟩ : ℂ)
    a.re = inner ℝ x y - x 2 * y 2 ∧
      Complex.normSq a = (1 - (x 2)^2) * (1 - (y 2)^2) := by
  have normXY (u : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) :
      Complex.normSq (⟨u 0, u 1⟩ : ℂ) = 1 - (u 2)^2 := by
    have h := EuclideanSpace.real_norm_sq_eq u
    simp [hu, Fin.sum_univ_succ] at h
    change u 0 * u 0 + u 1 * u 1 = 1 - (u 2)^2
    linarith only [h]
  constructor
  · change x 0 * y 0 - x 1 * (-y 1) = inner ℝ x y - x 2 * y 2
    simp [PiLp.inner_apply, Fin.sum_univ_succ]
    ring
  · rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, normXY x hx, normXY y hy]

/- Addition identities for the needed Legendre polynomials. Each integer
weight times a square kernel is nonnegative after summing over the two
indices. We use only orders 1 through 5 and 8. -/

set_option maxHeartbeats 16000000 in
private lemma expansion1 (t u v : ℝ) (z : ℂ)
    (hu : z.re = t - u*v) (_hv : Complex.normSq z = (1-u^2)*(1-v^2)) :
    1 * (t) =
      1 * ((u) * (v) * (z^0).re) +
      1 * ((1) * (1) * (z^1).re) := by
  simp only [pow_zero, pow_one, Complex.one_re, hu]
  ring

set_option maxHeartbeats 3000000 in
lemma degree1 {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, ((inner ℝ (x i) (x j))) := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (harmSum x 0 (fun i => (x i 2)))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (harmSum x 1 (fun _ => 1))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 1 by norm_num)
  refine (add_nonneg h0 h1).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hu, hv⟩ := harmXY (x i) (x j) (hx i) (hx j)
  exact (expansion1 _ _ _ _ hu hv).symm

set_option maxHeartbeats 16000000 in
private lemma expansion2 (t u v : ℝ) (z : ℂ)
    (hu : z.re = t - u*v) (hv : Complex.normSq z = (1-u^2)*(1-v^2)) :
    2 * (3*t^2 - 1) =
      1 * ((3*u^2 - 1) * (3*v^2 - 1) * (z^0).re) +
      12 * ((u) * (v) * (z^1).re) +
      3 * ((1) * (1) * (z^2).re) := by
  have s2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  simp only [s2, pow_zero, pow_one, Complex.one_re, hu, hv]
  ring

set_option maxHeartbeats 3000000 in
lemma degree2 {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, (3*(inner ℝ (x i) (x j))^2 - 1) := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (harmSum x 0 (fun i => 3*(x i 2)^2 - 1))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 12 by norm_num) (harmSum x 1 (fun i => (x i 2)))
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (harmSum x 2 (fun _ => 1))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 2 by norm_num)
  refine (add_nonneg (add_nonneg h0 h1) h2).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hu, hv⟩ := harmXY (x i) (x j) (hx i) (hx j)
  exact (expansion2 _ _ _ _ hu hv).symm

set_option maxHeartbeats 16000000 in
private lemma expansion3 (t u v : ℝ) (z : ℂ)
    (hu : z.re = t - u*v) (hv : Complex.normSq z = (1-u^2)*(1-v^2)) :
    4 * (5*t^3 - 3*t) =
      2 * ((5*u^3 - 3*u) * (5*v^3 - 3*v) * (z^0).re) +
      3 * ((5*u^2 - 1) * (5*v^2 - 1) * (z^1).re) +
      30 * ((u) * (v) * (z^2).re) +
      5 * ((1) * (1) * (z^3).re) := by
  have s2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have s3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  simp only [s3, s2, pow_zero, pow_one, Complex.one_re, hu, hv]
  ring

set_option maxHeartbeats 3000000 in
lemma degree3 {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, (5*(inner ℝ (x i) (x j))^3 - 3*(inner ℝ (x i) (x j))) := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (harmSum x 0 (fun i => 5*(x i 2)^3 - 3*(x i 2)))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (harmSum x 1 (fun i => 5*(x i 2)^2 - 1))
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 30 by norm_num) (harmSum x 2 (fun i => (x i 2)))
  have h3 := mul_nonneg (show (0 : ℝ) ≤ 5 by norm_num) (harmSum x 3 (fun _ => 1))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 4 by norm_num)
  refine (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hu, hv⟩ := harmXY (x i) (x j) (hx i) (hx j)
  exact (expansion3 _ _ _ _ hu hv).symm

set_option maxHeartbeats 16000000 in
private lemma expansion4 (t u v : ℝ) (z : ℂ)
    (hu : z.re = t - u*v) (hv : Complex.normSq z = (1-u^2)*(1-v^2)) :
    8 * (35*t^4 - 30*t^2 + 3) =
      1 * ((35*u^4 - 30*u^2 + 3) * (35*v^4 - 30*v^2 + 3) * (z^0).re) +
      40 * ((7*u^3 - 3*u) * (7*v^3 - 3*v) * (z^1).re) +
      20 * ((7*u^2 - 1) * (7*v^2 - 1) * (z^2).re) +
      280 * ((u) * (v) * (z^3).re) +
      35 * ((1) * (1) * (z^4).re) := by
  have s2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have s3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  have s4 : (z^4).re = 2*z.re*(z^3).re - Complex.normSq z*(z^2).re := harmStep z 2
  simp only [s4, s3, s2, pow_zero, pow_one, Complex.one_re, hu, hv]
  ring

set_option maxHeartbeats 3000000 in
lemma degree4 {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, (35*(inner ℝ (x i) (x j))^4 - 30*(inner ℝ (x i) (x j))^2 + 3) := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (harmSum x 0 (fun i => 35*(x i 2)^4 - 30*(x i 2)^2 + 3))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 40 by norm_num) (harmSum x 1 (fun i => 7*(x i 2)^3 - 3*(x i 2)))
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 20 by norm_num) (harmSum x 2 (fun i => 7*(x i 2)^2 - 1))
  have h3 := mul_nonneg (show (0 : ℝ) ≤ 280 by norm_num) (harmSum x 3 (fun i => (x i 2)))
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 35 by norm_num) (harmSum x 4 (fun _ => 1))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 8 by norm_num)
  refine (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hu, hv⟩ := harmXY (x i) (x j) (hx i) (hx j)
  exact (expansion4 _ _ _ _ hu hv).symm

set_option maxHeartbeats 16000000 in
private lemma expansion5 (t u v : ℝ) (z : ℂ)
    (hu : z.re = t - u*v) (hv : Complex.normSq z = (1-u^2)*(1-v^2)) :
    16 * (63*t^5 - 70*t^3 + 15*t) =
      2 * ((63*u^5 - 70*u^3 + 15*u) * (63*v^5 - 70*v^3 + 15*v) * (z^0).re) +
      30 * ((21*u^4 - 14*u^2 + 1) * (21*v^4 - 14*v^2 + 1) * (z^1).re) +
      840 * ((3*u^3 - u) * (3*v^3 - v) * (z^2).re) +
      35 * ((9*u^2 - 1) * (9*v^2 - 1) * (z^3).re) +
      630 * ((u) * (v) * (z^4).re) +
      63 * ((1) * (1) * (z^5).re) := by
  have s2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have s3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  have s4 : (z^4).re = 2*z.re*(z^3).re - Complex.normSq z*(z^2).re := harmStep z 2
  have s5 : (z^5).re = 2*z.re*(z^4).re - Complex.normSq z*(z^3).re := harmStep z 3
  simp only [s5, s4, s3, s2, pow_zero, pow_one, Complex.one_re, hu, hv]
  ring

set_option maxHeartbeats 3000000 in
lemma degree5 {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, (63*(inner ℝ (x i) (x j))^5 - 70*(inner ℝ (x i) (x j))^3 + 15*(inner ℝ (x i) (x j))) := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (harmSum x 0 (fun i => 63*(x i 2)^5 - 70*(x i 2)^3 + 15*(x i 2)))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 30 by norm_num) (harmSum x 1 (fun i => 21*(x i 2)^4 - 14*(x i 2)^2 + 1))
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 840 by norm_num) (harmSum x 2 (fun i => 3*(x i 2)^3 - (x i 2)))
  have h3 := mul_nonneg (show (0 : ℝ) ≤ 35 by norm_num) (harmSum x 3 (fun i => 9*(x i 2)^2 - 1))
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 630 by norm_num) (harmSum x 4 (fun i => (x i 2)))
  have h5 := mul_nonneg (show (0 : ℝ) ≤ 63 by norm_num) (harmSum x 5 (fun _ => 1))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 16 by norm_num)
  refine (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4) h5).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hu, hv⟩ := harmXY (x i) (x j) (hx i) (hx j)
  exact (expansion5 _ _ _ _ hu hv).symm

set_option maxHeartbeats 16000000 in
private lemma expansion8 (t u v : ℝ) (z : ℂ)
    (hu : z.re = t - u*v) (hv : Complex.normSq z = (1-u^2)*(1-v^2)) :
    128 * (6435*t^8 - 12012*t^6 + 6930*t^4 - 1260*t^2 + 35) =
      1 * ((6435*u^8 - 12012*u^6 + 6930*u^4 - 1260*u^2 + 35) * (6435*v^8 - 12012*v^6 + 6930*v^4 - 1260*v^2 + 35) * (z^0).re) +
      144 * ((715*u^7 - 1001*u^5 + 385*u^3 - 35*u) * (715*v^7 - 1001*v^5 + 385*v^3 - 35*v) * (z^1).re) +
      2520 * ((143*u^6 - 143*u^4 + 33*u^2 - 1) * (143*v^6 - 143*v^4 + 33*v^2 - 1) * (z^2).re) +
      18480 * ((39*u^5 - 26*u^3 + 3*u) * (39*v^5 - 26*v^3 + 3*v) * (z^3).re) +
      2772 * ((65*u^4 - 26*u^2 + 1) * (65*v^4 - 26*v^2 + 1) * (z^4).re) +
      144144 * ((5*u^3 - u) * (5*v^3 - v) * (z^5).re) +
      3432 * ((15*u^2 - 1) * (15*v^2 - 1) * (z^6).re) +
      102960 * ((u) * (v) * (z^7).re) +
      6435 * ((1) * (1) * (z^8).re) := by
  have s2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have s3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  have s4 : (z^4).re = 2*z.re*(z^3).re - Complex.normSq z*(z^2).re := harmStep z 2
  have s5 : (z^5).re = 2*z.re*(z^4).re - Complex.normSq z*(z^3).re := harmStep z 3
  have s6 : (z^6).re = 2*z.re*(z^5).re - Complex.normSq z*(z^4).re := harmStep z 4
  have s7 : (z^7).re = 2*z.re*(z^6).re - Complex.normSq z*(z^5).re := harmStep z 5
  have s8 : (z^8).re = 2*z.re*(z^7).re - Complex.normSq z*(z^6).re := harmStep z 6
  simp only [s8, s7, s6, s5, s4, s3, s2, pow_zero, pow_one, Complex.one_re, hu, hv]
  ring

set_option maxHeartbeats 3000000 in
lemma degree8 {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, (6435*(inner ℝ (x i) (x j))^8 - 12012*(inner ℝ (x i) (x j))^6 + 6930*(inner ℝ (x i) (x j))^4 - 1260*(inner ℝ (x i) (x j))^2 + 35) := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (harmSum x 0 (fun i => 6435*(x i 2)^8 - 12012*(x i 2)^6 + 6930*(x i 2)^4 - 1260*(x i 2)^2 + 35))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 144 by norm_num) (harmSum x 1 (fun i => 715*(x i 2)^7 - 1001*(x i 2)^5 + 385*(x i 2)^3 - 35*(x i 2)))
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 2520 by norm_num) (harmSum x 2 (fun i => 143*(x i 2)^6 - 143*(x i 2)^4 + 33*(x i 2)^2 - 1))
  have h3 := mul_nonneg (show (0 : ℝ) ≤ 18480 by norm_num) (harmSum x 3 (fun i => 39*(x i 2)^5 - 26*(x i 2)^3 + 3*(x i 2)))
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 2772 by norm_num) (harmSum x 4 (fun i => 65*(x i 2)^4 - 26*(x i 2)^2 + 1))
  have h5 := mul_nonneg (show (0 : ℝ) ≤ 144144 by norm_num) (harmSum x 5 (fun i => 5*(x i 2)^3 - (x i 2)))
  have h6 := mul_nonneg (show (0 : ℝ) ≤ 3432 by norm_num) (harmSum x 6 (fun i => 15*(x i 2)^2 - 1))
  have h7 := mul_nonneg (show (0 : ℝ) ≤ 102960 by norm_num) (harmSum x 7 (fun i => (x i 2)))
  have h8 := mul_nonneg (show (0 : ℝ) ≤ 6435 by norm_num) (harmSum x 8 (fun _ => 1))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 128 by norm_num)
  refine (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4) h5) h6) h7) h8).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hu, hv⟩ := harmXY (x i) (x j) (hx i) (hx j)
  exact (expansion8 _ _ _ _ hu hv).symm

set_option maxHeartbeats 3000000 in
/-- A degree-eight linear programming bound in dimension three. There is
no degree-six or degree-seven term in the Legendre expansion. -/
theorem close (x : Fin 13 → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ (25 : ℝ) / 51 ≤ inner ℝ (x i) (x j) := by
  by_contra! bad
  let t := fun i j => inner ℝ (x i) (x j)
  let F := fun z : ℝ => 15015 * (1+z) * (5*z+4)^2 * (3*z+1)^2 *
    (21675*z^2 - 60180*z + 72806) * (51*z-25)
  have top (i j : Fin 13) : F (t i j) ≤ if j = i then 34708869074880 else 0 := by
    split_ifs with e
    · subst j
      simp only [F, t, real_inner_self_eq_norm_sq, hx]
      norm_num
    · have h : |t i j| ≤ 1 := by
        simpa [t, hx] using abs_real_inner_le_norm (x i) (x j)
      have h₁ : 0 ≤ 1 + t i j := by linarith [(abs_le.mp h).1]
      have h₂ : 0 ≤ 21675*(t i j)^2 - 60180*t i j + 72806 := by
        linarith only [sq_nonneg (t i j), (abs_le.mp h).2]
      have h₃ : 51 * t i j - 25 ≤ 0 := by
        unfold t
        linarith only [bad i j (Ne.symm e)]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h₃
  have up : (∑ i, ∑ j, F (t i j)) ≤ 13 * 34708869074880 := by
    have v := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => top i j
    simpa using v
  have expandF (z : ℝ) : F z = 2673582063152 +
      7426667185080 * z +
      4919217172220 * (3*z^2 - 1) +
      4287680777380 * (5*z^3 - 3*z) +
      596016696231 * (35*z^4 - 30*z^2 + 3) +
      169050724700 * (63*z^5 - 70*z^3 + 15*z) +
      580348125 * (6435*z^8 - 12012*z^6 + 6930*z^4 - 1260*z^2 + 35) := by
    unfold F
    ring
  have h := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7426667185080) (degree1 x hx))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4919217172220) (degree2 x hx)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4287680777380) (degree3 x hx)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 596016696231) (degree4 x hx)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 169050724700) (degree5 x hx)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 580348125) (degree8 x hx))
  have lo : (∑ _i : Fin 13, ∑ _j : Fin 13, (2673582063152 : ℝ)) ≤ ∑ i, ∑ j, F (t i j) := by
    refine (le_add_of_nonneg_right h).trans_eq ?_
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [expandF]
    simp only [t, add_assoc]
  have impossible := lo.trans up
  norm_num at impossible

open OMA.S_oeis_a084829

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b20919cfb8f28c0cc08172438c73c50e637187d/reductions/oeis-a084829.R1.lean
-- Credit: @para1lel
lemma radial {x y : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hxy : ‖x‖ ≤ ‖y‖) (hy : ‖y‖ ≤ a) (hy0 : y ≠ 0) (hfar : a < dist x y) :
    dist x y ≤ a * dist (NormedSpace.normalize x) (NormedSpace.normalize y) := by
  let u := NormedSpace.normalize x
  let v := NormedSpace.normalize y
  have he : x - y = ‖x‖ • (u - v) - (‖y‖ - ‖x‖) • v := by
    rw [smul_sub, sub_smul, show ‖x‖ • u = x from NormedSpace.norm_smul_normalize x,
      show ‖y‖ • v = y from NormedSpace.norm_smul_normalize y]
    abel
  have h : dist x y ≤ ‖x‖ * dist u v + (‖y‖ - ‖x‖) := by
    rw [dist_eq_norm, he, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy),
      show ‖v‖ = 1 from NormedSpace.norm_normalize hy0, mul_one]
  have hd : 1 ≤ dist u v := by
    by_contra! hl
    linarith [mul_le_mul_of_nonneg_left hl.le (norm_nonneg x)]
  change dist x y ≤ a * dist u v
  linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (hxy.trans hy))]

/-- The distance bound for integer triples gives a real packing. -/
lemma castLayout {m : ℕ} {r : ℤ} (hr : 0 < r) (hr' : r ≤ 250000)
    (p : Fin m → Fin 3 → ℤ)
    (hb : ∀ i, ∑ k, (p i k)^2 ≤ (250000-r)^2)
    (hd : ∀ i j, i ≠ j → (2*r)^2 ≤ ∑ k, (p i k - p j k)^2) :
    ∃ c : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖c i‖ ≤ 250000 - (r : ℝ)) ∧
      ∀ i j, i ≠ j → 2*(r : ℝ) ≤ dist (c i) (c j) := by
  let c : Fin m → EuclideanSpace ℝ (Fin 3) := fun i => WithLp.toLp 2 (fun k => (p i k : ℝ))
  refine ⟨c, ?_, ?_⟩
  · intro i
    apply (sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hr'))).mp
    rw [EuclideanSpace.norm_sq_eq]
    simp only [c, Real.norm_eq_abs, sq_abs]
    exact_mod_cast hb i
  · intro i j hij
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, c, Real.norm_eq_abs, sq_abs]
    exact_mod_cast hd i j hij

theorem impossible (c : Fin 13 → EuclideanSpace ℝ (Fin 3))
    (hb : ∀ i, ‖c i‖ ≤ 166126)
    (hd : ∀ i j, i ≠ j → 167748 ≤ dist (c i) (c j)) : False := by
  have hn (i) : c i ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    intro hi
    have h := hd j i hj
    rw [hi, dist_zero_right] at h
    linarith only [h, hb j]
  let x := fun i => NormedSpace.normalize (c i)
  have hx (i) : ‖x i‖ = 1 := NormedSpace.norm_normalize (hn i)
  obtain ⟨i, j, hij, he⟩ := close x hx
  have proj : dist (c i) (c j) ≤ 166126 * dist (x i) (x j) := by
    rcases le_total ‖c i‖ ‖c j‖ with h | h
    · exact radial h (hb j) (hn j) (by linarith only [hd i j hij])
    · rw [dist_comm, dist_comm (x i)]
      exact radial h (hb i) (hn i) (by linarith only [hd j i hij.symm])
  have hh := pow_le_pow_left₀ (by norm_num) ((hd i j hij).trans proj) 2
  rw [mul_pow, dist_eq_norm, norm_sub_sq_real, hx, hx] at hh
  linarith only [he, hh]

theorem lattice : ¬ ∃ p : Fin 13 → Fin 3 → ℤ,
    (∀ i, ∑ k, (p i k)^2 ≤ 166126^2) ∧
    ∀ i j, i ≠ j → 167748^2 ≤ ∑ k, (p i k - p j k)^2 := by
  rintro ⟨p, hb, hd⟩
  obtain ⟨c, h, e⟩ := castLayout (r := 83874) (by decide) (by decide) p hb hd
  exact impossible c (by norm_num at h; exact h) (by norm_num at e; exact e)

theorem radius : rad 13 ≤ 83874 / 250000 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro t ⟨_, c, hc, hd⟩
  by_contra! h
  apply impossible (fun i => (250000 : ℝ) • c i)
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 250000)]
    linarith only [h, hc i]
  · intro i j hij
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 250000)]
    linarith only [h, hd i j hij]

set_option maxHeartbeats 700000 in
lemma twelve : (86143 : ℝ) / 250000 ≤ rad 12 := by
  exact OMA.R_oeis_a084829_R1.lower 12 86143 [
      (-78238, -48556, -135535), (82200, -100380, -100079), (-98425, 109979, -71174),
      (161169, 26127, -13805), (-49537, -156136, -4059), (49537, 156136, 4059),
      (-161169, -26127, 13805), (98425, -109979, 71174), (-82200, 100380, 100079),
      (78238, 48556, 135535), (-51985, -64088, 141559), (51985, 64088, -141559)] (by decide +kernel)

theorem loses : density 13 < density 12 := by
  unfold density
  calc
    _ ≤ (13 : ℝ) * (83874 / 250000)^3 := by
      have ha : 0 ≤ rad 13 := Real.sSup_nonneg fun _ hx => hx.1.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha radius 3) (by positivity)
    _ < (12 : ℝ) * (86143 / 250000)^3 := by norm_num
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) twelve 3) (by positivity)

theorem not_record : ¬ IsRecord 13 := by
  intro h
  exact loses.asymm (h.2 12 (by decide) (by decide))

end Thirteen

namespace Wall

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6def83d0a28e36163d02fba6b1c6f4244d823bc1/reductions/oeis-a084829.R3.lean
-- Credit: @flash631
-- Source: https://github.com/adamtaheri/open-math-agents/blob/9d0da221e7c20a29b2012fe0733845265d40f89d/reductions/oeis-a084829.R2.lean
-- Credit: @adamtaheri
/-- A direction perpendicular to two given vectors. -/
lemma twoNormal (x y : EuclideanSpace ℝ (Fin 3)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ inner ℝ x v = 0 ∧ inner ℝ y v = 0 := by
  classical
  let b : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![x,y]
  let K := Submodule.span ℝ (Set.range b)
  have h : Module.finrank ℝ K ≤ 2 := by
    simpa only [K, Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := ℝ) b)
  have hne : Kᗮ ≠ ⊥ := by
    intro he
    have hf := K.finrank_add_finrank_orthogonal
    rw [he, finrank_euclideanSpace_fin] at hf
    simp at hf
    omega
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have g (i) : inner ℝ (b i) v = 0 :=
    (K.mem_orthogonal v).mp hv (b i) (Submodule.subset_span ⟨i,rfl⟩)
  exact ⟨v,hn,g 0,g 1⟩

/-- Any active contact has companions on opposite sides of its meridian. -/
lemma threeTouch {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (p : Fin m) (T : Fin m → Prop) (j : Fin m)
    (blocked : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → inner ℝ (x p) v = 0 →
      ∃ k, T k ∧ 0 < inner ℝ (x k) v) :
    ∃ k l, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ T k ∧ T l := by
  obtain ⟨v,hv,ho,hz⟩ := twoNormal (x p) (x j)
  obtain ⟨k,hk,pk⟩ := blocked v hv ho
  obtain ⟨l,hl,pl⟩ := blocked (-v) (neg_ne_zero.mpr hv) (by rw [inner_neg_right,ho,neg_zero])
  rw [inner_neg_right] at pl
  refine ⟨k,l,?_,?_,?_,hk,hl⟩
  · rintro rfl
    linarith only [pk,hz]
  · rintro rfl
    linarith only [pl,hz]
  · rintro rfl
    linarith only [pk,pl]

/-- Among feasible packings maximize the sum of squared norms. Replacing
one centre cannot then increase its norm. -/
lemma outward {m : ℕ} {B d : ℝ} (c : Fin m → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ i, ‖c i‖ ≤ B) (hd : ∀ i j, i ≠ j → d ≤ dist (c i) (c j)) :
    ∃ x : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ ≤ B) ∧
      (∀ i j, i ≠ j → d ≤ dist (x i) (x j)) ∧
      (∀ y : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ ≤ B) →
        (∀ i j, i ≠ j → d ≤ dist (y i) (y j)) → ∑ i, ‖y i‖^2 ≤ ∑ i, ‖x i‖^2) ∧
      ∀ i (w : EuclideanSpace ℝ (Fin 3)), ‖w‖ ≤ B →
        (∀ j, i ≠ j → d ≤ dist w (x j)) → ‖w‖ ≤ ‖x i‖ := by
  let C : Set (Fin m → EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, ‖x i‖ ≤ B}
  let D : Set (Fin m → EuclideanSpace ℝ (Fin 3)) :=
    {x | ∀ i j, i ≠ j → d ≤ dist (x i) (x j)}
  have cc : IsCompact C := by
    have e : C = Set.univ.pi (fun _ : Fin m =>
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) B) := by
      ext x
      simp [C,Set.mem_pi,Metric.mem_closedBall]
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have cd : IsClosed D := by
    simp only [D, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  let F : (Fin m → EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => ∑ i, ‖x i‖^2
  have cf : Continuous F := continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2
  obtain ⟨x,⟨hb,hh⟩,hmax⟩ := (cc.inter_right cd).exists_isMaxOn ⟨c,hc,hd⟩ cf.continuousOn
  refine ⟨x,hb,hh,fun _ b s => hmax ⟨b,s⟩,?_⟩
  intro i w hw hs
  let y := Function.update x i w
  have yi : y i = w := Function.update_self _ _ _
  have yj (k) (hk : k ≠ i) : y k = x k := Function.update_of_ne hk _ _
  have hy : y ∈ C ∩ D := by
    constructor
    · intro k
      by_cases h : k = i
      · rwa [h,yi]
      · rw [yj k h]
        exact hb k
    · intro k l kl
      by_cases hk : k = i
      · subst k
        rw [yi,yj l kl.symm]
        exact hs l kl
      by_cases hl : l = i
      · subst l
        rw [dist_comm,yi,yj k kl]
        exact hs k kl.symm
      rw [yj k hk,yj l hl]
      exact hh k l kl
  have bd : F y ≤ F x := hmax hy
  have same : ∑ k ∈ univ.erase i, ‖y k‖^2 = ∑ k ∈ univ.erase i, ‖x k‖^2 :=
    sum_congr rfl fun k hk => by rw [yj k (mem_erase.mp hk).1]
  unfold F at bd
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun k => ‖x k‖^2) (mem_univ i),
    same,yi] at bd
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_add_le_add_left bd)

open Filter Topology in
/-- At an interior centre any direction that would increase its
norm must be blocked by a touching neighbour. -/
lemma outwardBlock {m : ℕ} {B d : ℝ}
    (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hd : ∀ i j, i ≠ j → d ≤ dist (x i) (x j))
    (i : Fin m) (hi : ‖x i‖ < B)
    (hmax : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ B →
        (∀ j, i ≠ j → d ≤ dist w (x j)) → ‖w‖ ≤ ‖x i‖)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) (ho : 0 ≤ inner ℝ (x i) v) :
    ∃ j, i ≠ j ∧ dist (x i) (x j) = d ∧ inner ℝ (x i) v < inner ℝ (x j) v := by
  by_contra! h
  let u (t : ℝ) := x i + t • v
  have cu : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := eventually_mem_nhdsWithin
  have bound : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖u t‖ < B :=
    eventually_nhdsWithin_of_eventually_nhds
      (cu.norm.continuousAt.eventually_lt continuousAt_const (by simpa [u] using hi))
  have sep : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, i ≠ j → d ≤ dist (u t) (x j) := by
    apply eventually_all.mpr
    intro j
    by_cases ij : i ≠ j
    · rcases (hd i j ij).lt_or_eq with gap | edge
      · have good : ∀ᶠ t in 𝓝 (0:ℝ), d < dist (u t) (x j) :=
          continuousAt_const.eventually_lt (cu.dist continuous_const).continuousAt
            (by simpa [u] using gap)
        exact eventually_nhdsWithin_of_eventually_nhds (good.mono fun _ g _ => g.le)
      · refine pos.mono fun t pt _ => ?_
        rw [edge]
        apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
        rw [dist_eq_norm, dist_eq_norm, show u t - x j = x i - x j + t • v by unfold u; abel,
          norm_add_sq_real, real_inner_smul_right, inner_sub_left]
        linarith only [mul_nonneg pt.le (sub_nonneg.mpr (h j ij edge.symm)), sq_nonneg ‖t • v‖]
    · exact Eventually.of_forall fun _ e => (ij e).elim
  obtain ⟨t,pt,hb,hs⟩ := (pos.and (bound.and sep)).exists
  have a := pow_le_pow_left₀ (norm_nonneg _) (hmax _ hb.le hs) 2
  unfold u at a
  rw [norm_add_sq_real,real_inner_smul_right] at a
  linarith only [a,mul_nonneg pt.le ho,sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero pt.ne' hv))]

/-- Moving a centre radially all the way to the boundary is safe
when its norm is at least B - d²/B. Intermediate points of this
move need not be feasible. -/
lemma push {x y : EuclideanSpace ℝ (Fin 3)} {B d : ℝ}
    (hb : 0 < B) (hd : 0 < d) (h0 : x ≠ 0)
    (hx : ‖x‖ < B) (hy : ‖y‖ ≤ B) (h : d ≤ dist x y)
    (ha : B^2-d^2 ≤ B*‖x‖) :
    d ≤ dist (B • NormedSpace.normalize x) y := by
  let u := NormedSpace.normalize x
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize h0
  have hn : ‖B • u‖ = B := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb,hu,mul_one]
  have he : inner ℝ x y = ‖x‖ * inner ℝ u y := by
    rw [← real_inner_smul_left, show ‖x‖ • u = x from NormedSpace.norm_smul_normalize x]
  have bound : 0 ≤ B*‖x‖ + d^2 - ‖y‖^2 := by
    linarith only [ha,pow_le_pow_left₀ (norm_nonneg _) hy 2]
  have hh := pow_le_pow_left₀ hd.le h 2
  rw [dist_eq_norm,norm_sub_sq_real,he] at hh
  change d ≤ dist (B • u) y
  apply (sq_le_sq₀ hd.le dist_nonneg).mp
  rw [dist_eq_norm,norm_sub_sq_real,hn,real_inner_smul_left]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h0)
  linarith only [mul_le_mul_of_nonneg_left hh hb.le,
    mul_nonneg (sub_nonneg.mpr hx.le) bound]

/-- A contact of an interior centre in an outward direction
increases the squared radius by at least the squared separation. -/
lemma grow {m : ℕ} {B d : ℝ} (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hsep : ∀ i j, i ≠ j → d ≤ dist (x i) (x j)) (i : Fin m)
    (hi : ‖x i‖ < B)
    (hmax : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ B →
      (∀ j, i ≠ j → d ≤ dist w (x j)) → ‖w‖ ≤ ‖x i‖) :
    ∃ j, i ≠ j ∧ dist (x i) (x j) = d ∧ ‖x i‖^2 + d^2 ≤ ‖x j‖^2 := by
  by_cases hz : x i = 0
  · obtain ⟨v,hv,ho,_⟩ := twoNormal (x i) (x i)
    obtain ⟨j,ij,a,_⟩ := outwardBlock x hsep i hi hmax v hv ho.ge
    refine ⟨j,ij,a,?_⟩
    rw [hz, dist_zero_left] at a
    simp [hz,a]
  obtain ⟨j,ij,a,b⟩ := outwardBlock x hsep i hi hmax (x i) hz real_inner_self_nonneg
  refine ⟨j,ij,a,?_⟩
  have h := congrArg (fun z : ℝ => z^2) a
  change dist (x i) (x j) ^ 2 = d^2 at h
  rw [dist_eq_norm,norm_sub_sq_real] at h
  rw [real_inner_self_eq_norm_sq,real_inner_comm] at b
  linarith only [h,b]

open Filter Topology in
/-- With the boundary fixed, the linear equations at the contacts
have zero kernel. Both signs of a small motion preserving those
equations are feasible, contradicting strict convexity. -/
lemma pinned {m : ℕ} {B d : ℝ}
    (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hb : ∀ i, ‖x i‖ ≤ B) (hs : ∀ i j, i ≠ j → d ≤ dist (x i) (x j))
    (hmax : (∀ y : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ ≤ B) →
        (∀ i j, i ≠ j → d ≤ dist (y i) (y j)) → ∑ i, ‖y i‖^2 ≤ ∑ i, ‖x i‖^2)) :
    (∀ v : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = B → v i = 0) →
        (∀ i j, dist (x i) (x j) = d → inner ℝ (x i - x j) (v i - v j) = 0) →
        ∀ i, v i = 0) := by
  intro v hw ht
  let move (w : Fin m → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin m) := x i + t • w i
  have stays (w : Fin m → EuclideanSpace ℝ (Fin 3))
      (bw : ∀ i, ‖x i‖ = B → w i = 0)
      (tw : ∀ i j, dist (x i) (x j) = d → inner ℝ (x i - x j) (w i - w j) = 0) :
      ∀ᶠ t in 𝓝 (0 : ℝ), ∑ i, ‖move w t i‖^2 ≤ ∑ i, ‖x i‖^2 := by
    have cm (i) : Continuous (fun t => move w t i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have b : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ‖move w t i‖ ≤ B := by
      apply eventually_all.mpr
      intro i
      rcases (hb i).lt_or_eq with h | h
      · have good : ∀ᶠ t in 𝓝 (0 : ℝ), ‖move w t i‖ < B :=
          (cm i).norm.continuousAt.eventually_lt continuousAt_const (by simpa [move] using h)
        exact good.mono fun _ hl => hl.le
      · exact Eventually.of_forall fun t => by simp [move, bw i h, h]
    have e : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → d ≤ dist (move w t i) (move w t j) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases ij : i ≠ j
      · rcases (hs i j ij).lt_or_eq with h | h
        · have good : ∀ᶠ t in 𝓝 (0 : ℝ), d < dist (move w t i) (move w t j) :=
            continuousAt_const.eventually_lt ((cm i).dist (cm j)).continuousAt
              (by simpa [move] using h)
          exact good.mono fun _ hl _ => hl.le
        · refine Eventually.of_forall fun t _ => ?_
          rw [h]
          apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
          rw [dist_eq_norm,dist_eq_norm,
            show move w t i - move w t j = x i - x j + t • (w i - w j) by
              unfold move
              rw [smul_sub]
              abel,
            norm_add_sq_real,real_inner_smul_right,tw i j h.symm]
          linarith only [sq_nonneg ‖t • (w i - w j)‖]
      · exact Eventually.of_forall fun _ h => (ij h).elim
    exact (b.and e).mono fun _ h => hmax _ h.1 h.2
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := eventually_mem_nhdsWithin
  have rev := stays (-v) (by intro i h; simp [hw i h]) (by
    intro i j h
    rw [Pi.neg_apply,Pi.neg_apply,show -v i - -v j = -(v i - v j) by abel,
      inner_neg_right,ht i j h,neg_zero])
  obtain ⟨t,pt,hf,hr⟩ :=
    (pos.and (eventually_nhdsWithin_of_eventually_nhds ((stays v hw ht).and rev))).exists
  intro i
  by_contra hi
  have identity (j) : ‖move v t j‖^2 + ‖move (-v) t j‖^2 =
      (‖x j‖^2 + ‖x j‖^2) + 2*‖t • v j‖^2 := by
    simp only [move,Pi.neg_apply,smul_neg,← sub_eq_add_neg,norm_add_sq_real,norm_sub_sq_real]
    ring
  have lt : (∑ j, (‖x j‖^2 + ‖x j‖^2)) <
      ∑ j, (‖move v t j‖^2 + ‖move (-v) t j‖^2) := by
    apply sum_lt_sum
    · intro j _
      rw [identity]
      exact le_add_of_nonneg_right (by positivity)
    · refine ⟨i,mem_univ _,?_⟩
      rw [identity]
      have h := sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero pt.ne' hi))
      linarith only [h]
  rw [sum_add_distrib,sum_add_distrib] at lt
  exact lt.not_ge (add_le_add hf hr)

/-- Interior points live in a smaller concentric ball. Each touches
three neighbours, one at a strictly larger radius. -/
lemma tight {m : ℕ} {B d : ℝ} (hb : 0 < B) (hd : 0 < d) (hdb : d < B)
    (c : Fin m → EuclideanSpace ℝ (Fin 3))
    (hc : ∀ i, ‖c i‖ ≤ B) (hs : ∀ i j, i ≠ j → d ≤ dist (c i) (c j)) :
    ∃ x : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ ≤ B) ∧
      (∀ i j, i ≠ j → d ≤ dist (x i) (x j)) ∧
      (∀ v : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = B → v i = 0) →
        (∀ i j, dist (x i) (x j) = d → inner ℝ (x i - x j) (v i - v j) = 0) →
        ∀ i, v i = 0) ∧
      ∀ i, ‖x i‖ < B →
        B*‖x i‖ < B^2 - d^2 ∧
        ∃ j k l, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
          ‖x i‖^2 + d^2 ≤ ‖x j‖^2 ∧
          dist (x i) (x j) = d ∧ dist (x i) (x k) = d ∧ dist (x i) (x l) = d := by
  obtain ⟨x,hb',he,hscore,hmax⟩ := outward c hc hs
  refine ⟨x,hb',he,pinned x hb' he hscore,?_⟩
  intro i hi
  constructor
  · by_contra! ha
    have nz : x i ≠ 0 := by
      intro hz
      rw [hz,norm_zero,mul_zero] at ha
      linarith only [ha,pow_lt_pow_left₀ hdb hd.le (by decide : (2:ℕ) ≠ 0)]
    have norm : ‖B • NormedSpace.normalize (x i)‖ = B := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb,NormedSpace.norm_normalize nz,mul_one]
    exact hi.not_ge (norm.ge.trans (hmax i _ norm.le fun j ij =>
      push hb hd nz hi (hb' j) (he i j ij) ha))
  obtain ⟨j,_,hij,step⟩ := grow x he i hi (hmax i)
  let T := fun k => dist (x i) (x k) = d
  have block (v) (hv : v ≠ 0) (ho : inner ℝ (x i) v = 0) :
      ∃ k, T k ∧ 0 < inner ℝ (x k) v := by
    obtain ⟨k,_,a,b⟩ := outwardBlock x he i hi (hmax i) v hv ho.ge
    exact ⟨k,a,ho ▸ b⟩
  obtain ⟨k,l,jk,jl,kl,hk,hl⟩ := threeTouch x i T j block
  exact ⟨j,k,l,jk,jl,kl,step,hij,hk,hl⟩

lemma pick {m n : ℕ} {T : Finset (Fin m)} (h : n ≤ T.card) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, f i ∈ T := by
  classical
  have hc : Fintype.card (Fin n) ≤ Fintype.card T := by simpa using h
  rw [Fintype.card_fin] at hc
  let f (i : Fin n) := (Fintype.equivFin T).symm (Fin.castLE hc i)
  refine ⟨fun i => (f i).val, ?_, fun i => (f i).property⟩
  intro i j he
  have a : f i = f j := Subtype.ext he
  have b : Fin.castLE hc i = Fin.castLE hc j := (Fintype.equivFin T).symm.injective a
  exact Fin.ext (congrArg (@Fin.val (Fintype.card T)) b)

/-- For two radii in [L,B] the quadratic for the squared separation
is largest at a corner of the square. -/
lemma box {L B s a b d : ℝ} (ha : L ≤ a) (ha' : a ≤ B) (hb : L ≤ b) (hb' : b ≤ B)
    (hL : 0 < L) (hs : s ≤ 1)
    (top : (2-2*s)*B^2 < d^2) (cross : L^2+B^2-2*s*L*B < d^2) :
    a^2+b^2-2*s*a*b < d^2 := by
  have one (x y : ℝ) (lo : L ≤ x) (hi : x ≤ B)
      (p : L^2+y^2-2*s*L*y < d^2) (q : B^2+y^2-2*s*B*y < d^2) :
      x^2+y^2-2*s*x*y < d^2 := by
    rcases le_total (x+L) (2*s*y) with t|t
    · linarith only [p,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr t)]
    · have r : 2*s*y ≤ B+x := by linarith only [lo,hi,t]
      linarith only [q,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr r)]
  have bot : L^2+L^2-2*s*L*L < d^2 := by
    have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (ha.trans ha') 2)
      (show 0 ≤ 2-2*s by linarith only [hs])
    linarith only [top,e]
  refine one a b ha ha' ?_ ?_
  · have h := one b L hb hb' bot (by linarith only [cross])
    linarith only [h]
  · have h := one b B hb hb' cross (by linarith only [top])
    linarith only [h]

/-- A spherical bound limits the whole outer layer, including
points lying strictly inside the wall. -/
lemma fewHigh {m n : ℕ} {B L d s : ℝ} (hL : 0 < L) (hd : 0 < d) (hs : s ≤ 1)
    (top : (2-2*s)*B^2 < d^2) (cross : L^2+B^2-2*s*L*B < d^2)
    (hcode : ∀ y : Fin n → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ s ≤ inner ℝ (y i) (y j))
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hb : ∀ i, ‖x i‖ ≤ B)
    (sep : ∀ i j, i ≠ j → d ≤ dist (x i) (x j)) :
    m < n + (univ.filter (fun i => ‖x i‖ < L)).card := by
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (p := fun i => ‖x i‖ < L)
  rw [card_univ,Fintype.card_fin] at c
  by_contra! h
  have hi : n ≤ (univ.filter (fun i => ¬ ‖x i‖ < L)).card := by omega
  obtain ⟨f,hf,w⟩ := pick hi
  have low (i) : L ≤ ‖x (f i)‖ := le_of_not_gt (mem_filter.mp (w i)).2
  let y (i) := NormedSpace.normalize (x (f i))
  obtain ⟨i,j,ij,he⟩ := hcode y fun i =>
    NormedSpace.norm_normalize (norm_pos_iff.mp (hL.trans_le (low i)))
  have dot : inner ℝ (x (f i)) (x (f j)) = ‖x (f i)‖ * (‖x (f j)‖ * inner ℝ (y i) (y j)) := by
    unfold y
    rw [← real_inner_smul_right,← real_inner_smul_left,
      NormedSpace.norm_smul_normalize,NormedSpace.norm_smul_normalize]
  have e := pow_le_pow_left₀ hd.le (sep _ _ (hf.ne ij)) 2
  rw [dist_eq_norm,norm_sub_sq_real,dot] at e
  have g := box (low i) (hb _) (low j) (hb _) hL hs top cross
  linarith only [e,g,mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg (x (f i)))
    (norm_nonneg (x (f j))))]

/-- Sum the row bounds for a set of k interior points and use
nonnegativity of the squared norm of their sum. -/
lemma fewInside {m k : ℕ} {A B d : ℝ} (hk : 0 < k) (hd : 0 < d)
    (hgap : 2*(k:ℝ)*A^2 ≤ ((k:ℝ)-1)*d^2)
    (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hs : ∀ i j, i ≠ j → d ≤ dist (x i) (x j))
    (ha : ∀ i, ‖x i‖ < B → ‖x i‖ < A) :
    (univ.filter (fun i => ‖x i‖ < B)).card < k := by
  by_contra! h
  obtain ⟨f,hf,w⟩ := pick h
  let y (i : Fin k) := x (f i)
  have hnorm (i) : ‖y i‖^2 < A^2 :=
    pow_lt_pow_left₀ (ha _ (mem_filter.mp (w i)).2) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  have entry (i j : Fin k) : inner ℝ (y i) (y j) <
      A^2 - d^2/2 + if j = i then d^2/2 else 0 := by
    split_ifs with e
    · subst j
      rw [real_inner_self_eq_norm_sq]
      linarith only [hnorm i]
    · have l : d^2 ≤ dist (y i) (y j)^2 := pow_le_pow_left₀ hd.le (hs _ _ (hf.ne (Ne.symm e))) 2
      rw [dist_eq_norm,norm_sub_sq_real] at l
      linarith only [l,hnorm i,hnorm j]
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have row (i : Fin k) : ∑ j, inner ℝ (y i) (y j) < 0 := by
    have hrow := sum_lt_sum_of_nonempty univ_nonempty fun j _ => entry i j
    simp [sum_add_distrib] at hrow
    linarith only [hrow,hgap]
  have neg : (∑ i, ∑ j, inner ℝ (y i) (y j)) < 0 := by
    simpa using (sum_lt_sum_of_nonempty univ_nonempty fun i _ => row i)
  apply neg.not_ge
  rw [sum_comm]
  simpa only [sum_inner, inner_sum] using
    (real_inner_self_nonneg (x := ∑ i, y i))

/-- Too many interior points yield a smaller packing at an already
excluded radius. Scaling is exact and uses no further rounding. -/
lemma shrink {m n : ℕ} {r s B : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : 0 < B)
    (hgap : s*(B^2 - (2*r)^2) ≤ B*r*(250000-s))
    (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hsep : ∀ i j, i ≠ j → 2*r ≤ dist (x i) (x j))
    (ht : ∀ i, ‖x i‖ < B → B*‖x i‖ < B^2 - (2*r)^2)
    (hsmall : ¬ ∃ y : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖y i‖ ≤ 250000 - s) ∧ ∀ i j, i ≠ j → 2*s ≤ dist (y i) (y j)) :
    (univ.filter (fun i => ‖x i‖ < B)).card < n := by
  by_contra! h
  obtain ⟨f,hf,w⟩ := pick h
  have pos : 0 < s/r := div_pos hs hr
  apply hsmall
  refine ⟨fun i => (s/r) • x (f i), ?_, ?_⟩
  · intro i
    have hi := ht _ (mem_filter.mp (w i)).2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,div_mul_eq_mul_div]
    apply (div_le_iff₀ hr).mpr
    apply le_of_mul_le_mul_left _ hb
    linarith only [hgap, mul_le_mul_of_nonneg_left hi.le hs.le]
  · intro i j ij
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos pos,div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    linarith only [mul_le_mul_of_nonneg_left (hsep _ _ (hf.ne ij)) hs.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b20919cfb8f28c0cc08172438c73c50e637187d/reductions/oeis-a084829.R1.H1.R1.lean
-- Credit: @Zihanbubu
theorem orthoplex {m : ℕ} (hm : 5 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) :
    ∃ i j, i ≠ j ∧ 0 ≤ inner ℝ (x i) (x j) := by
  have dep : ¬ AffineIndependent ℝ x := by
    intro hi
    have h := hi.card_le_finrank_succ
    have k := (vectorSpan ℝ (Set.range x)).finrank_le
    rw [finrank_euclideanSpace_fin] at k
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨I,p,hp,hq⟩ := Convex.radon_partition dep
  by_contra! bad
  have extend (v : EuclideanSpace ℝ (Fin 3)) (A : Set (Fin m))
      (h : ∀ i ∈ A, inner ℝ v (x i) < 0) (mem : p ∈ convexHull ℝ (x '' A)) :
      inner ℝ v p < 0 := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₗ _ v).isLinear (0 : ℝ)) mem
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  apply (real_inner_self_nonneg (x := p)).not_gt
  apply extend p I _ hp
  intro i hi
  rw [real_inner_comm]
  exact extend (x i) Iᶜ (fun j hj => bad i j fun e => hj (e ▸ hi)) hq

set_option maxHeartbeats 1700000 in
/-- A quartic certificate for the smaller interior subpackings. -/
lemma quartic {n : ℕ} (b s : ℝ) (hn : 0 < (n:ℝ))
    (h₁ : 0 ≤ b^2 - s*(b^2+2*b) + 3*(2*b+1-s)/5)
    (h₂ : 0 ≤ (b^2+2*b-s*(1+2*b)+6/7)/3)
    (h₃ : 0 ≤ (2*b+1-s)/5)
    (gap : 2*(1+b)^2*(1-s) < (n:ℝ)*(-b^2*s + (b^2+2*b-s*(1+2*b)+6/7)/3 - 3/35))
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ s ≤ inner ℝ (x i) (x j) := by
  by_contra! bad
  let t := fun i j => inner ℝ (x i) (x j)
  let F := fun z : ℝ => (1+z)*(z+b)^2*(z-s)
  let a := -b^2*s + (b^2+2*b-s*(1+2*b)+6/7)/3 - 3/35
  have entry (i j) : F (t i j) ≤ if j = i then 2*(1+b)^2*(1-s) else 0 := by
    split_ifs with e
    · subst j
      simp only [F,t,real_inner_self_eq_norm_sq,hx]
      exact le_of_eq (by ring)
    · have h : |t i j| ≤ 1 := by simpa [t,hx] using abs_real_inner_le_norm (x i) (x j)
      have h' : 0 ≤ 1 + t i j := by linarith only [(abs_le.mp h).1]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h' (sq_nonneg _))
        (sub_nonpos.mpr (bad i j (Ne.symm e)).le)
  have up : (∑ i, ∑ j, F (t i j)) ≤ (n:ℝ)*(2*(1+b)^2*(1-s)) := by
    simpa using (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => entry i j)
  have h := add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg h₁ (Thirteen.degree1 x hx))
    (mul_nonneg h₂ (Thirteen.degree2 x hx)))
    (mul_nonneg h₃ (Thirteen.degree3 x hx)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/35) (Thirteen.degree4 x hx))
  have lo : (∑ _i : Fin n, ∑ _j : Fin n, a) ≤ ∑ i, ∑ j, F (t i j) := by
    refine (le_add_of_nonneg_right h).trans_eq ?_
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold F t a
    ring
  have contra := lo.trans up
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,a] at contra
  exact (mul_lt_mul_of_pos_left gap hn).not_ge contra

lemma ballCap {n : ℕ} {s A d : ℝ}
    (hn : 2 ≤ n) (ha : 0 < A) (had : A < d) (gap : (2-2*s)*A^2 < d^2)
    (code : ∀ x : Fin n → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) →
      ∃ i j, i ≠ j ∧ s ≤ inner ℝ (x i) (x j)) :
    ¬ ∃ c : Fin n → EuclideanSpace ℝ (Fin 3), (∀ i, ‖c i‖ ≤ A) ∧
      ∀ i j, i ≠ j → d ≤ dist (c i) (c j) := by
  rintro ⟨c,hb,hd⟩
  have : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  have nz (i) : c i ≠ 0 := by
    obtain ⟨j,ij⟩ := exists_ne i
    intro z
    have hh := hd j i ij
    rw [z,dist_zero_right] at hh
    exact had.not_ge (hh.trans (hb j))
  let y := fun i => NormedSpace.normalize (c i)
  have hy (i) : ‖y i‖ = 1 := NormedSpace.norm_normalize (nz i)
  obtain ⟨i,j,ij,h⟩ := code y hy
  have proj : dist (c i) (c j) ≤ A * dist (y i) (y j) := by
    rcases le_total ‖c i‖ ‖c j‖ with q | q
    · exact Thirteen.radial q (hb j) (nz j) (had.trans_le (hd i j ij))
    · rw [dist_comm,dist_comm (y i)]
      exact Thirteen.radial q (hb i) (nz i) (had.trans_le (hd j i ij.symm))
  have e := pow_le_pow_left₀ (ha.trans had).le ((hd i j ij).trans proj) 2
  rw [mul_pow,dist_eq_norm,norm_sub_sq_real,hy,hy] at e
  linarith only [e,gap,mul_le_mul_of_nonneg_left h (sq_nonneg A)]

set_option maxHeartbeats 5000000 in
lemma tiny (n : ℕ) (hn : 5 ≤ n) (hn' : n ≤ 12) :
    let r : ℤ := ([0,0,0,0,0,103554,103554,103249,97951,93349,91216,88946,86511] : List ℕ)[n]?.getD 0
    ¬ ∃ c : Fin n → EuclideanSpace ℝ (Fin 3), (∀ i, ‖c i‖ ≤ 250000 - (r:ℝ)) ∧
      ∀ i j, i ≠ j → 2*(r:ℝ) ≤ dist (c i) (c j) := by
  interval_cases n
  · apply ballCap (n := 5) (s := 0) (by decide) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    exact orthoplex (by decide) x
  · apply ballCap (n := 6) (s := 0) (by decide) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    exact orthoplex (by decide) x
  · apply ballCap (n := 7) (s := 1/100) (by decide) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    exact quartic 1 (1/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx
  · apply ballCap (n := 8) (s := 17/100) (by decide) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    exact quartic 1 (17/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx
  · apply ballCap (n := 9) (s := 1449/5000) (by decide) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    exact quartic (69/100) (1449/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx
  · apply ballCap (n := 10) (s := 34/100) (by decide) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    exact quartic (3/5) (34/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx
  · apply ballCap (n := 11) (s := 39/100) (by decide) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    exact quartic (1/2) (39/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx
  · apply ballCap (n := 12) (s := 44/100) (by decide) (by norm_num) (by norm_num) (by norm_num)
    intro x hx
    exact quartic (1/2) (44/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x hx

end Wall

set_option maxHeartbeats 3000000 in
/-- Shift directions away from a pole. The squared chord multiplier
is explicit, so no estimate of an inverse trigonometric function is needed. -/
lemma shift {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i, ‖x i‖ = 1) (p : Fin m)
    (pole : ∀ j, p ≠ j → inner ℝ (x p) (x j) < 7277/10000)
    (rest : ∀ i j, i ≠ p → j ≠ p → i ≠ j → inner ℝ (x i) (x j) < 7146/10000) :
    ∃ y : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) ∧
      ∀ i j, i ≠ j → inner ℝ (y i) (y j) < 72280/100000 := by
  let a (i) := inner ℝ (x p) (x i)
  let D (i) := 28901 - 340*a i
  let N (i) := (28899:ℝ) • x i + (2*a i - 340) • x p
  let y (i) := (D i)⁻¹ • N i
  have unit (i) : inner ℝ (x i) (x i) = 1 := by rw [real_inner_self_eq_norm_sq,hx]; norm_num
  have rangeD (i) : 0 < D i ∧ D i ≤ 29241 := by
    have h : |a i| ≤ 1 := by simpa [a,hx] using abs_real_inner_le_norm (x p) (x i)
    unfold D
    constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have north : D p = 28561 := by norm_num [D,a,hx]
  have num (i j) : inner ℝ (N i) (N j) =
      D i*D j - (28899:ℝ)^2 * (1 - inner ℝ (x i) (x j)) := by
    simp only [N,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,unit]
    rw [real_inner_comm (x p) (x i)]
    unfold D a
    ring
  have ident (i j) : D i*D j * (1-inner ℝ (y i) (y j)) =
      (28899:ℝ)^2 * (1-inner ℝ (x i) (x j)) := by
    have hi := (rangeD i).1.ne'
    have hj := (rangeD j).1.ne'
    rw [show y i = (D i)⁻¹ • N i from rfl,show y j = (D j)⁻¹ • N j from rfl,
      real_inner_smul_left,real_inner_smul_right,num]
    field_simp
    ring
  have hy (i) : ‖y i‖ = 1 := by
    have h := ident i i
    rw [unit,sub_self,mul_zero,real_inner_self_eq_norm_sq] at h
    have g := (mul_eq_zero.mp h).resolve_left (mul_pos (rangeD i).1 (rangeD i).1).ne'
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    linarith only [g]
  have near (j) (pj : p ≠ j) : inner ℝ (y p) (y j) < 72280/100000 := by
    have h := ident p j
    rw [north] at h
    by_contra! e
    have h' := mul_le_mul_of_nonneg_left e (show 0 ≤ 28561*D j by
      exact (mul_pos (by norm_num) (rangeD j).1).le)
    unfold D a at h h'
    linarith only [h,h',pole _ pj]
  refine ⟨y,hy,?_⟩
  intro i j ij
  by_cases a1 : i = p
  · subst i
    exact near _ ij
  by_cases a2 : j = p
  · subst j
    rw [real_inner_comm]
    exact near _ ij.symm
  have bound := mul_le_mul (rangeD i).2 (rangeD j).2 (rangeD j).1.le (by norm_num)
  by_contra! e
  have h' := mul_le_mul_of_nonneg_left e (mul_pos (rangeD i).1 (rangeD j).1).le
  linarith only [ident i j,h',bound,rest _ _ a1 a2 ij]

open OMA.S_oeis_a084829

lemma direction {B L d s : ℝ} (hL : 0 < L) (hd : 0 < d) (hs : s ≤ 1)
    (top : (2-2*s)*B^2 < d^2) (cross : L^2+B^2-2*s*L*B < d^2)
    {u v : EuclideanSpace ℝ (Fin 3)} (a : L ≤ ‖u‖) (a' : ‖u‖ ≤ B)
    (b : L ≤ ‖v‖) (b' : ‖v‖ ≤ B) (sep : d ≤ dist u v) :
    inner ℝ (NormedSpace.normalize u) (NormedSpace.normalize v) < s := by
  have dot : inner ℝ u v = ‖u‖ * (‖v‖ * inner ℝ (NormedSpace.normalize u) (NormedSpace.normalize v)) := by
    rw [← real_inner_smul_right,← real_inner_smul_left,
      NormedSpace.norm_smul_normalize,NormedSpace.norm_smul_normalize]
  have e := pow_le_pow_left₀ hd.le sep 2
  rw [dist_eq_norm,norm_sub_sq_real,dot] at e
  have g := Wall.box a a' b b' hL hs top cross
  by_contra! he
  linarith only [e,g,mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

/-- Two spherical bounds force at least two small radii. Pick a pole
with norm below 68706 and separate the other directions from it. -/
lemma twentyThree
    (h22 : ∀ y : Fin 22 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ (71030:ℝ)/100000 ≤ inner ℝ (y i) (y j))
    (h23 : ∀ y : Fin 23 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ (72280:ℝ)/100000 ≤ inner ℝ (y i) (y j))
    (c : Fin 23 → EuclideanSpace ℝ (Fin 3))
    (b : ∀ i, ‖c i‖ ≤ 180436) (d : ∀ i j, i ≠ j → 139128 ≤ dist (c i) (c j)) : False := by
  have two := Wall.fewHigh (L := 71372) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h22 c b d
  have one := Wall.fewHigh (L := 68706) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h23 c b d
  obtain ⟨p,hp⟩ := card_pos.mp
    (show 0 < (univ.filter (fun i => ‖c i‖ < 68706)).card by omega)
  have small := (mem_filter.mp hp).2
  have tri (i j) (ij : i ≠ j) : 139128 ≤ ‖c i‖ + ‖c j‖ := by
    have h := d i j ij
    rw [dist_eq_norm] at h
    exact h.trans (norm_sub_le _ _)
  have other (j) (hj : j ≠ p) : 70422 ≤ ‖c j‖ := by linarith only [tri j p hj,small]
  have low (i) : 67756 ≤ ‖c i‖ := by
    obtain ⟨j,hj,k,hk,jk⟩ := Finset.one_lt_card.mp
      (show 1 < (univ.filter (fun l => ‖c l‖ < 71372)).card by omega)
    by_cases h : i = j
    · subst i
      linarith only [tri j k jk,(mem_filter.mp hk).2]
    · linarith only [tri i j h,(mem_filter.mp hj).2]
  let x (i) := NormedSpace.normalize (c i)
  have hx (i) : ‖x i‖ = 1 :=
    NormedSpace.norm_normalize (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (low i)))
  have pole (j) (ij : p ≠ j) : inner ℝ (x p) (x j) < 7277/10000 :=
    direction (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (low p) (b p) (low j) (b j) (d p j ij)
  have rest (i j) (hi : i ≠ p) (hj : j ≠ p) (ij : i ≠ j) :
      inner ℝ (x i) (x j) < 7146/10000 :=
    direction (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (other i hi) (b i) (other j hj) (b j) (d i j ij)
  obtain ⟨y,hy,separated⟩ := shift x hx p pole rest
  obtain ⟨i,j,ij,contr⟩ := h23 y hy
  exact (separated i j ij).not_ge contr

theorem twentyThreeRadius
    (h22 : ∀ y : Fin 22 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ (71030:ℝ)/100000 ≤ inner ℝ (y i) (y j))
    (h23 : ∀ y : Fin 23 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ (72280:ℝ)/100000 ≤ inner ℝ (y i) (y j)) : rad 23 ≤ 69564 / 250000 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro t ⟨_, c, hc, hd⟩
  by_contra! h
  apply twentyThree h22 h23 (fun i => (250000 : ℝ) • c i)
  · intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 250000)]
    linarith only [h, hc i]
  · intro i j hij
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 250000)]
    linarith only [h, hd i j hij]

set_option maxHeartbeats 4000000 in
lemma twentyOne : (71707 : ℝ) / 250000 ≤ rad 21 := by
  exact OMA.R_oeis_a084829_R1.lower 21 71707 [
      (-104327, 85911, 115917), (104352, -85911, -115917), (80983, 153490, -40871),
      (74480, -161970, 2538), (-53005, -156073, 67967), (164058, -56685, 40740),
      (52172, 71341, -154844), (-164820, 66688, -13228), (19944, 153251, 88907),
      (142900, 82641, 67364), (160736, 37312, -67527), (-159419, -61438, 50981),
      (-61450, 164906, -28598), (-89895, 73433, -135331), (50435, 36880, 166985),
      (-24028, -49251, -169661), (-45796, -155003, -75264), (63127, -101665, 132163),
      (-144111, -51825, -91292), (-66312, -46031, 158971), (0, 0, 0)] (by decide +kernel)

theorem twentyThreeLoses
    (h22 : ∀ y : Fin 22 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ (71030:ℝ)/100000 ≤ inner ℝ (y i) (y j))
    (h23 : ∀ y : Fin 23 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ (72280:ℝ)/100000 ≤ inner ℝ (y i) (y j)) : density 23 < density 21 := by
  unfold density
  calc
    _ ≤ (23 : ℝ) * (69564 / 250000)^3 := by
      have ha : 0 ≤ rad 23 := Real.sSup_nonneg fun _ hx => hx.1.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (twentyThreeRadius h22 h23) 3) (by positivity)
    _ < (21 : ℝ) * (71707 / 250000)^3 := by norm_num
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) twentyOne 3) (by positivity)

set_option maxHeartbeats 5000000 in
/-- At most one point can be off the wall. -/
lemma middle (h₁ : H1) (m : ℕ) (hm : 14 ≤ m) (hm' : m ≤ 22) :
    let r : ℤ := ([0, 0, 132813, 123679, 118536, 104314, 104015, 98364, 95168, 92101, 88346,
     88677, 86222, 83874, 81827, 79967, 78265, 76699, 75486, 73976, 72722, 71851,
     70602, 69564, 68584, 67829, 66914, 66077, 65281, 64522, 63972, 63361, 62829,
     62378, 61800, 61354, 61220, 60228, 60209, 59608, 59107, 58623, 58154, 57699,
     57259, 56831, 56417, 56014, 55622, 55368, 54945, 54767, 54282, 54250, 53734,
     53406, 53357, 52950, 52644, 52648, 52563] : List ℕ)[m]?.getD 0
    ¬ ∃ c : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖c i‖ ≤ 250000 - (r:ℝ)) ∧
      ∀ i j, i ≠ j → 2*(r:ℝ) ≤ dist (c i) (c j) := by
  intro r
  let B := 250000 - (r:ℝ)
  let d := 2*(r:ℝ)
  let n := m-1
  let s : ℝ := ((([52700, 55800, 58470, 60830, 62582, 64680, 66350,
      67470, 69030, 71030, 72280] : List ℕ)[n-13]?.getD 0 : ℕ) : ℝ)/100000
  have params : 0 < B ∧ 0 < d ∧ d < B ∧ B^2 - d^2 ≤ B*(r:ℝ) ∧
      s ≤ 1 ∧ (2-2*s)*B^2 < d^2 := by
    dsimp only [B,d,s,n,r]
    interval_cases m <;> norm_num
  obtain ⟨b,p,db,hg,sh,gh⟩ := params
  rintro ⟨c,hc,hd⟩
  obtain ⟨x,hb,hs,_,hin⟩ := Wall.tight b p db c hc hd
  have low i (hi : ‖x i‖ < B) : ‖x i‖ < (r:ℝ) :=
    lt_of_mul_lt_mul_left (((hin i hi).1).trans_le hg) b.le
  have atMost := Wall.fewInside (k := 2) (by decide) p (by
    unfold d
    norm_num
    linarith only [sq_nonneg (r:ℝ)]) x hs low
  have many := Wall.fewHigh (L := B) b p sh gh (by linarith only [gh])
    (h₁ n (by omega) (by omega)) x hb hs
  omega

set_option maxHeartbeats 5000000 in
/-- At 24 and 25 the lower bound on the number of small radii
and the upper bound from the centroid agree. -/
lemma transition (h₁ : H1) (h₂ : H2) (m : ℕ) (hm : 24 ≤ m) (hm' : m ≤ 25) :
    let r : ℝ := if m = 24 then 68584 else 67829
    ¬ ∃ c : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖c i‖ ≤ 250000-r) ∧
      ∀ i j, i ≠ j → 2*r ≤ dist (c i) (c j) := by
  intro r
  let B := 250000-r
  let d := 2*r
  let L : ℝ := if m = 24 then 75471 else 81130
  let k := (if m = 25 then 3 else 2 : ℕ)
  let n := m-k+1
  let s : ℝ := ((([52700, 55800, 58470, 60830, 62582, 64680, 66350,
      67470, 69030, 71030, 72280] : List ℕ)[n-13]?.getD 0 : ℕ) : ℝ)/100000
  let A : ℝ := if m = 25 then 6*r/5 else 8*r/7
  have params : 0 < B ∧ 0 < d ∧ d < B ∧ B^2 - d^2 ≤ B*A ∧ A < d ∧
      2*((k+1:ℕ):ℝ)*A^2 ≤ (((k+1:ℕ):ℝ)-1)*d^2 ∧
      0 < L ∧ L ≤ B ∧ s ≤ 1 ∧ (2-2*s)*B^2 < d^2 ∧ L^2+B^2-2*s*L*B < d^2 := by
    dsimp only [B,d,r,A,k,n,L,s]
    interval_cases m <;> norm_num
  obtain ⟨b,p,db,hg,ad,hk,l,lb,sh,gh,cross⟩ := params
  rintro ⟨c,hc,hd⟩
  obtain ⟨x,hb,hs,hp,hin⟩ := Wall.tight b p db c hc hd
  have low i (hi : ‖x i‖ < B) : ‖x i‖ < A :=
    lt_of_mul_lt_mul_left (((hin i hi).1).trans_le hg) b.le
  have atMost := Wall.fewInside (k := k+1) (by omega) p hk x hs low
  have kk : k = 2 ∨ k = 3 := by unfold k; split <;> omega
  have many := Wall.fewHigh l p sh gh cross (h₁ n (by omega) (by unfold n k; split <;> omega)) x hb hs
  have sub : (univ.filter (fun i => ‖x i‖ < L)) ⊆ (univ.filter (fun i => ‖x i‖ < B)) :=
    fun i h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans_le lb⟩
  have size := card_le_card sub
  have same := eq_of_subset_of_card_le sub (by omega)
  apply h₂ m hm hm'
  refine ⟨x,hb,hs,?_,hp,?_⟩
  · change (univ.filter (fun i => ‖x i‖ < B)).card = k
    omega
  · intro i hi
    have mem : i ∈ univ.filter (fun j => ‖x j‖ < L) :=
      same.symm ▸ (mem_filter.mpr ⟨mem_univ _,hi⟩ : i ∈ univ.filter (fun j => ‖x j‖ < B))
    obtain ⟨j,a,c',ja,jc,ac,grow,ij,ia,ic⟩ := (hin i hi).2
    refine ⟨(mem_filter.mp mem).2,j,a,c',ja,jc,ac,?_,ij,ia,ic⟩
    apply (hb j).eq_or_lt.resolve_right
    intro inside
    have lt := pow_lt_pow_left₀ ((low j inside).trans ad) (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
    linarith only [grow,lt,sq_nonneg ‖x i‖]

set_option maxHeartbeats 4000000 in
/-- The interior limit at m uses a smaller count at its own radius.
Handle every size in increasing order so the comparison is acyclic. -/
lemma exclude (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    let U : ℕ → ℤ := fun m => ([0, 0, 132813, 123679, 118536, 104314, 104015, 98364, 95168, 92101, 88346,
     88677, 86222, 83874, 81827, 79967, 78265, 76699, 75486, 73976, 72722, 71851,
     70602, 69564, 68584, 67829, 66914, 66077, 65281, 64522, 63972, 63361, 62829,
     62378, 61800, 61354, 61220, 60228, 60209, 59608, 59107, 58623, 58154, 57699,
     57259, 56831, 56417, 56014, 55622, 55368, 54945, 54767, 54282, 54250, 53734,
     53406, 53357, 52950, 52644, 52648, 52563] : List ℕ)[m]?.getD 0
    let V : ℕ → ℤ := fun m => if m < 13 then
      ([0,0,0,0,0,103554,103554,103249,97951,93349,91216,88946,86511] : List ℕ)[m]?.getD 0 else U m
    ∀ m : ℕ, 5 ≤ m → m ≤ 60 →
    ¬ ∃ x : Fin m → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖x i‖ ≤ 250000 - (V m : ℝ)) ∧
      ∀ i j, i ≠ j → 2*(V m : ℝ) ≤ dist (x i) (x j) := by
  intro U V
  let C : ℕ → ℕ := fun m => ([4, 4, 6, 7, 7, 8, 8, 8, 9, 10, 10, 11, 11, 12, 13, 13,
      14, 15, 15, 16, 17, 17, 18, 18, 19, 20, 21, 21, 22, 23, 23, 24, 24, 24, 25] :
        List ℕ)[m-26]?.getD 0
  have data : ∀ j : Fin 61, 26 ≤ j.val →
      let m := j.val
      let n := C m + 1
      let r := U m
      let s := V n
      let B := 250000-r
      5 ≤ n ∧ n < m ∧ 0 < s ∧ 0 < r ∧ 2*r < B ∧
        s*(B^2 - (2*r)^2) ≤ B*r*(250000-s) := by
    unfold C V U
    decide +kernel
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hm'
    by_cases sm : m ≤ 12
    · simpa only [V, if_pos (show m < 13 by omega)] using Wall.tiny m hm sm
    have eq : V m = U m := if_neg (by omega)
    rw [eq]
    by_cases e : m = 13
    · subst m
      rintro ⟨x,hb,hs⟩
      exact Thirteen.impossible x (by norm_num [U] at hb; exact hb)
        (by norm_num [U] at hs; exact hs)
    by_cases mid : m ≤ 22
    · exact middle h₁ m (by omega) mid
    by_cases h23 : m = 23
    · subst m
      rintro ⟨c,hb,hd⟩
      exact twentyThree (h₁ 22 (by decide) (by decide)) (h₁ 23 (by decide) (by decide)) c
        (by norm_num [U] at hb; exact hb) (by norm_num [U] at hd; exact hd)
    by_cases small : m ≤ 25
    · have e : (U m : ℝ) = (if m = 24 then 68584 else 67829 : ℝ) := by
        have : 24 ≤ m := by omega
        interval_cases m <;> norm_num [U]
      rw [e]
      exact transition h₁ h₂ m (by omega) small
    let n := C m + 1
    have large : 26 ≤ m := by omega
    have ht : 5 ≤ n ∧ n < m ∧ 0 < V n ∧ 0 < U m ∧ 2*U m < 250000-U m ∧
        V n*((250000-U m)^2 - (2*U m)^2) ≤ (250000-U m)*U m*(250000-V n) :=
      data ⟨m,by omega⟩ large
    obtain ⟨lo,lt,ps,pr,db,gap⟩ := ht
    have r : 0 < (U m:ℝ) := by exact_mod_cast pr
    have s : 0 < (V n:ℝ) := by exact_mod_cast ps
    have hdb : 2*(U m:ℝ) < 250000-(U m:ℝ) := by exact_mod_cast db
    have b : 0 < 250000-(U m:ℝ) := lt_trans (by positivity) hdb
    rintro ⟨c,hb,hd⟩
    obtain ⟨x,bx,sx,rank,inner⟩ := Wall.tight b (by positivity) hdb c hb hd
    have count := Wall.shrink r s b (by exact_mod_cast gap) x sx (fun i hi => (inner i hi).1)
      (ih n lt lo (by omega))
    apply h₃ m large hm'
    exact ⟨x,bx,sx,Nat.le_of_lt_succ count,rank,inner⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a084829_R1.H2 := by
  intro h₁ h₂ h₃ m hm hm'
  let U : ℕ → ℤ := fun m => ([0, 0, 132813, 123679, 118536, 104314, 104015, 98364, 95168, 92101, 88346,
     88677, 86222, 83874, 81827, 79967, 78265, 76699, 75486, 73976, 72722, 71851,
     70602, 69564, 68584, 67829, 66914, 66077, 65281, 64522, 63972, 63361, 62829,
     62378, 61800, 61354, 61220, 60228, 60209, 59608, 59107, 58623, 58154, 57699,
     57259, 56831, 56417, 56014, 55622, 55368, 54945, 54767, 54282, 54250, 53734,
     53406, 53357, 52950, 52644, 52648, 52563] : List ℕ)[m]?.getD 0
  have h : ∀ j : Fin 61, 13 ≤ j.val → 0 < U j.val ∧ U j.val ≤ 250000 := by
    unfold U
    decide +kernel
  intro r
  rintro ⟨p,b,d⟩
  obtain ⟨hr,hr'⟩ := h ⟨m,by omega⟩ hm
  have bad := Thirteen.castLayout (r := U m) hr hr' p b d
  have good := exclude h₁ h₂ h₃ m (by omega) hm'
  simp only [if_neg (not_lt.mpr hm)] at good
  exact good bad

end OMA.R_oeis_a084829_R1_H2_R1
