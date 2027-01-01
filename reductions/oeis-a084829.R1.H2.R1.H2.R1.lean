import OMAReductions.R_oeis_a084829_R1_H2_R1
import Mathlib.Analysis.Real.Pi.Bounds

-- Reduction oeis-a084829.R1.H2.R1.H2.R1 of step oeis-a084829.R1.H2.R1.H2
-- Credit: @flash631
-- Source: https://oeis.org/A084829
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4f15ae1bbbafa102adecaa526ab64f7f1d8564c/reductions/oeis-a084829.R1.H2.R1.lean
-- Credit: @adamtaheri
-- Source: https://github.com/adamtaheri/open-math-agents/blob/9d0da221e7c20a29b2012fe0733845265d40f89d/reductions/oeis-a084829.R2.lean
-- Background: https://arxiv.org/abs/math/0608426

/-!
# Two or three centres away from the wall

The 25-ball case is proved outright in OrbitTotal.twentyFive. Project the
centres onto the sphere and bound the excess over a dot product of 0.62
in each row. A degree-four polynomial on the tangent circle controls
this excess. A degree-seven polynomial on the sphere then rules out all
25 directions, accounting for the three exceptional radii together.

For 24 balls, project the two interior points and label them 1 and 2
in order of radius. Their effective radii u and d-u control the short
chords. Add points until the open caps cover the sphere.

H1 asks for the corner data of a spherical Delaunay triangulation.
It does not involve marks, or a bound on the number of points.
H2 is an inequality on one triangle with at most one marked vertex.
It involves only the edge lengths, one radius parameter, and the marks.
The two assumptions are independent.

The common-edge terms cancel or give a saving. At vertices of degree
at least six, the angle sum forces a deficit. The bonuses at the two
marked vertices have constant sum. These estimates suffice even at
the smallest possible number of corners, 132.
-/

namespace OMA.R_oeis_a084829_R1_H2_R1_H2_R1

namespace OrbitKernel
open OMA.R_oeis_a084829_R1_H2_R1.Thirteen Finset

set_option maxHeartbeats 16000000 in
private lemma expansion6 (t u v : ℝ) (z : ℂ)
    (hu : z.re = t - u*v) (hv : Complex.normSq z = (1-u^2)*(1-v^2)) :
    32 * (231*t^6 - 315*t^4 + 105*t^2 - 5) =
      2 * ((231*u^6 - 315*u^4 + 105*u^2 - 5) * (231*v^6 - 315*v^4 + 105*v^2 - 5) * (z^0).re) +
      168 * ((33*u^5 - 30*u^3 + 5*u) * (33*v^5 - 30*v^3 + 5*v) * (z^1).re) +
      105 * ((33*u^4 - 18*u^2 + 1) * (33*v^4 - 18*v^2 + 1) * (z^2).re) +
      420 * ((11*u^3 - 3*u) * (11*v^3 - 3*v) * (z^3).re) +
      126 * ((11*u^2 - 1) * (11*v^2 - 1) * (z^4).re) +
      2772 * ((u) * (v) * (z^5).re) +
      231 * ((1) * (1) * (z^6).re) := by
  have s2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have s3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  have s4 : (z^4).re = 2*z.re*(z^3).re - Complex.normSq z*(z^2).re := harmStep z 2
  have s5 : (z^5).re = 2*z.re*(z^4).re - Complex.normSq z*(z^3).re := harmStep z 3
  have s6 : (z^6).re = 2*z.re*(z^5).re - Complex.normSq z*(z^4).re := harmStep z 4
  simp only [s6, s5, s4, s3, s2, pow_zero, pow_one, Complex.one_re, hu, hv]
  ring

set_option maxHeartbeats 3000000 in
lemma degree6 {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, (231*(inner ℝ (x i) (x j))^6 - 315*(inner ℝ (x i) (x j))^4 + 105*(inner ℝ (x i) (x j))^2 - 5) := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (harmSum x 0 (fun i => 231*(x i 2)^6 - 315*(x i 2)^4 + 105*(x i 2)^2 - 5))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 168 by norm_num) (harmSum x 1 (fun i => 33*(x i 2)^5 - 30*(x i 2)^3 + 5*(x i 2)))
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 105 by norm_num) (harmSum x 2 (fun i => 33*(x i 2)^4 - 18*(x i 2)^2 + 1))
  have h3 := mul_nonneg (show (0 : ℝ) ≤ 420 by norm_num) (harmSum x 3 (fun i => 11*(x i 2)^3 - 3*(x i 2)))
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 126 by norm_num) (harmSum x 4 (fun i => 11*(x i 2)^2 - 1))
  have h5 := mul_nonneg (show (0 : ℝ) ≤ 2772 by norm_num) (harmSum x 5 (fun i => (x i 2)))
  have h6 := mul_nonneg (show (0 : ℝ) ≤ 231 by norm_num) (harmSum x 6 (fun _ => 1))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 32 by norm_num)
  refine (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4) h5) h6).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hu, hv⟩ := harmXY (x i) (x j) (hx i) (hx j)
  exact (expansion6 _ _ _ _ hu hv).symm

set_option maxHeartbeats 16000000 in
private lemma expansion7 (t u v : ℝ) (z : ℂ)
    (hu : z.re = t - u*v) (hv : Complex.normSq z = (1-u^2)*(1-v^2)) :
    64 * (429*t^7 - 693*t^5 + 315*t^3 - 35*t) =
      4 * ((429*u^7 - 693*u^5 + 315*u^3 - 35*u) * (429*v^7 - 693*v^5 + 315*v^3 - 35*v) * (z^0).re) +
      7 * ((429*u^6 - 495*u^4 + 135*u^2 - 5) * (429*v^6 - 495*v^4 + 135*v^2 - 5) * (z^1).re) +
      42 * ((143*u^5 - 110*u^3 + 15*u) * (143*v^5 - 110*v^3 + 15*v) * (z^2).re) +
      21 * ((143*u^4 - 66*u^2 + 3) * (143*v^4 - 66*v^2 + 3) * (z^3).re) +
      924 * ((13*u^3 - 3*u) * (13*v^3 - 3*v) * (z^4).re) +
      231 * ((13*u^2 - 1) * (13*v^2 - 1) * (z^5).re) +
      6006 * ((u) * (v) * (z^6).re) +
      429 * ((1) * (1) * (z^7).re) := by
  have s2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have s3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  have s4 : (z^4).re = 2*z.re*(z^3).re - Complex.normSq z*(z^2).re := harmStep z 2
  have s5 : (z^5).re = 2*z.re*(z^4).re - Complex.normSq z*(z^3).re := harmStep z 3
  have s6 : (z^6).re = 2*z.re*(z^5).re - Complex.normSq z*(z^4).re := harmStep z 4
  have s7 : (z^7).re = 2*z.re*(z^6).re - Complex.normSq z*(z^5).re := harmStep z 5
  simp only [s7, s6, s5, s4, s3, s2, pow_zero, pow_one, Complex.one_re, hu, hv]
  ring

set_option maxHeartbeats 3000000 in
lemma degree7 {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    0 ≤ ∑ i, ∑ j, (429*(inner ℝ (x i) (x j))^7 - 693*(inner ℝ (x i) (x j))^5 + 315*(inner ℝ (x i) (x j))^3 - 35*(inner ℝ (x i) (x j))) := by
  have h0 := mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (harmSum x 0 (fun i => 429*(x i 2)^7 - 693*(x i 2)^5 + 315*(x i 2)^3 - 35*(x i 2)))
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 7 by norm_num) (harmSum x 1 (fun i => 429*(x i 2)^6 - 495*(x i 2)^4 + 135*(x i 2)^2 - 5))
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 42 by norm_num) (harmSum x 2 (fun i => 143*(x i 2)^5 - 110*(x i 2)^3 + 15*(x i 2)))
  have h3 := mul_nonneg (show (0 : ℝ) ≤ 21 by norm_num) (harmSum x 3 (fun i => 143*(x i 2)^4 - 66*(x i 2)^2 + 3))
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 924 by norm_num) (harmSum x 4 (fun i => 13*(x i 2)^3 - 3*(x i 2)))
  have h5 := mul_nonneg (show (0 : ℝ) ≤ 231 by norm_num) (harmSum x 5 (fun i => 13*(x i 2)^2 - 1))
  have h6 := mul_nonneg (show (0 : ℝ) ≤ 6006 by norm_num) (harmSum x 6 (fun i => (x i 2)))
  have h7 := mul_nonneg (show (0 : ℝ) ≤ 429 by norm_num) (harmSum x 7 (fun _ => 1))
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 64 by norm_num)
  refine (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4) h5) h6) h7).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hu, hv⟩ := harmXY (x i) (x j) (hx i) (hx j)
  exact (expansion7 _ _ _ _ hu hv).symm

end OrbitKernel

namespace OrbitKernel

open OMA.R_oeis_a084829_R1_H2_R1.Thirteen Finset

/-- A degree-seven polynomial has a nonpositive part below 0.62,
then two linear majorants up to the largest allowed dot product. -/
lemma upper (t : ℝ) (ht : t ≤ 76/100) :
    (50*t-31)*(9*t+8)^2*(11*t+5)^2*(13*t-2)^2 ≤
      97000000 * max (min t (723/1000) - 62/100) 0 + 193000000 * max (t-723/1000) 0 := by
  rcases le_total t (62/100) with h|h
  · refine le_trans ?_ (show (0:ℝ) ≤ _ by
      exact add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
        (mul_nonneg (by norm_num) (le_max_right _ _)))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (sq_nonneg _))
        (sq_nonneg _)) (sq_nonneg _)
  rcases le_total t (723/1000) with p|p
  · rw [min_eq_left p, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr p),
        mul_zero, add_zero]
    have le : 50*(9*t+8)^2*(11*t+5)^2*(13*t-2)^2 ≤ (97000000:ℝ) := by
      calc
        _ ≤ 50*(9*((723:ℝ)/1000)+8)^2*(11*(723/1000)+5)^2*(13*(723/1000)-2)^2 := by
          gcongr
          linarith only [h,p]
        _ ≤ _ := by norm_num
    linarith only [mul_le_mul_of_nonneg_right le (sub_nonneg.mpr h)]
  · rw [min_eq_right p, max_eq_left (by norm_num : (0:ℝ) ≤ 723/1000-62/100),
        max_eq_left (sub_nonneg.mpr p)]
    let u := t-723/1000
    have hu : 0 ≤ u := sub_nonneg.mpr p
    have hv : u ≤ 37/1000 := by unfold u; linarith
    let U (v : ℝ) := 3217904270108227547911847/20000000000000000 +
      15785236765918656401707/20000000000000*v +
      7301522496077411063/4000000000*v^2 + 9094952232352201/4000000*v^3 +
      31377199615381/20000*v^4 + 11296728729/20*v^5 + 82818450*v^6
    have le : U u ≤ 193000000 := by
      calc
        U u ≤ U (37/1000) := by unfold U; gcongr
        _ ≤ _ := by norm_num [U]
    have factor : (50*t-31)*(9*t+8)^2*(11*t+5)^2*(13*t-2)^2 =
        199103654970346336497745423/20000000000000000000 + U u * u := by
      unfold U u
      ring
    rw [factor]
    exact add_le_add (by norm_num) (mul_le_mul_of_nonneg_right le hu)

set_option maxHeartbeats 5000000 in
/-- Sum the positive kernels after clearing denominators. -/
lemma lower (x : Fin 25 → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    (8930000:ℝ) * 25^2 ≤ ∑ i, ∑ j, (let t := inner ℝ (x i) (x j);
      (50*t-31)*(9*t+8)^2*(11*t+5)^2*(13*t-2)^2) := by
  have h1 := mul_nonneg (show (0:ℝ) ≤ 7880687658 by norm_num) (degree1 x hx)
  have h2 := mul_nonneg (show (0:ℝ) ≤ 5510388765 by norm_num) (degree2 x hx)
  have h3 := mul_nonneg (show (0:ℝ) ≤ 5789226086 by norm_num) (degree3 x hx)
  have h4 := mul_nonneg (show (0:ℝ) ≤ 1208989782 by norm_num) (degree4 x hx)
  have h5 := mul_nonneg (show (0:ℝ) ≤ 807534430 by norm_num) (degree5 x hx)
  have h6 := mul_nonneg (show (0:ℝ) ≤ 198671265 by norm_num) (degree6 x hx)
  have h7 := mul_nonneg (show (0:ℝ) ≤ 60810750 by norm_num) (degree7 x hx)
  have h := (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5) h6) h7)
  have c : ((8930000:ℝ)*25^2)*315 ≤
      ∑ _i : Fin 25, ∑ _j : Fin 25, (2814279744:ℝ) := by norm_num
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 315 by norm_num)
  rw [mul_comm 315 ((8930000:ℝ)*25^2)]
  refine (le_trans c (le_add_of_nonneg_right h)).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end OrbitKernel

namespace OrbitCircle

open Finset
open OMA.R_oeis_a084829_R1_H2_R1.Thirteen (harmStep)

private lemma unit_mul_star (u v : ℂ) (hu : Complex.normSq u = 1)
    (hv : Complex.normSq v = 1) : Complex.normSq (u * star v) = 1 := by
  rw [Complex.star_def, Complex.normSq_mul, Complex.normSq_conj, hu, hv, mul_one]

private lemma harmonic_nonneg (S : Finset (Fin 25)) (z : Fin 25 → ℂ) (k : ℕ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, ((z i * star (z j)) ^ k).re := by
  refine (add_nonneg (sq_nonneg (∑ i ∈ S, (z i ^ k).re))
    (sq_nonneg (∑ i ∈ S, (z i ^ k).im))).trans_eq ?_
  simp only [sq, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← star_pow, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma fourth_expansion (u : ℂ) (hu : Complex.normSq u = 1) :
    (u.re + 1) * (u.re + 1/2)^2 * (u.re - 42/100) =
      475/1000 + (910/1000 * u.re + 705/1000 * (u^2).re +
        395/1000 * (u^3).re + 125/1000 * (u^4).re) := by
  have r2 : (u^2).re = 2 * u.re * (u^1).re - Complex.normSq u * (u^0).re := harmStep u 0
  have r3 : (u^3).re = 2 * u.re * (u^2).re - Complex.normSq u * (u^1).re := harmStep u 1
  have r4 : (u^4).re = 2 * u.re * (u^3).re - Complex.normSq u * (u^2).re := harmStep u 2
  simp only [r4, r3, r2, pow_zero, pow_one, Complex.one_re, hu]
  ring

lemma fourth (S : Finset (Fin 25)) (z : Fin 25 → ℂ)
    (hz : ∀ i ∈ S, Complex.normSq (z i) = 1) :
    (475:ℝ)/1000 * (S.card:ℝ)^2 ≤
      ∑ i ∈ S, ∑ j ∈ S, (let t := (z i * star (z j)).re; (t + 1)*(t+1/2)^2*(t-42/100)) := by
  have h1 := mul_nonneg (show (0 : ℝ) ≤ 910/1000 by norm_num) (harmonic_nonneg S z 1)
  have h2 := mul_nonneg (show (0 : ℝ) ≤ 705/1000 by norm_num) (harmonic_nonneg S z 2)
  have h3 := mul_nonneg (show (0 : ℝ) ≤ 395/1000 by norm_num) (harmonic_nonneg S z 3)
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 125/1000 by norm_num) (harmonic_nonneg S z 4)
  have hconst : (475:ℝ)/1000 * (S.card:ℝ)^2 = ∑ _i ∈ S, ∑ _j ∈ S, (475:ℝ)/1000 := by
    simp only [sum_const, nsmul_eq_mul]
    ring
  refine (le_add_of_nonneg_right (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4)).trans_eq ?_
  simp only [hconst, mul_sum, ← sum_add_distrib, pow_one]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact (fourth_expansion _ (unit_mul_star _ _ (hz i hi) (hz j hj))).symm

private lemma im_large (u : ℂ) (hu : Complex.normSq u = 1)
    (hlo : 42/100 < u.re) (hhi : u.re ≤ 612/1000) : 78/100 < |u.im| := by
  rw [Complex.normSq_apply] at hu
  have hr : u.re ^ 2 ≤ (612/1000 : ℝ)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 612/1000 + u.re by linarith)
    nlinarith only [h]
  by_contra! hi
  have h := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 78/100 + |u.im| by
    have := abs_nonneg u.im
    linarith)
  nlinarith only [h, sq_abs u.im, hr, hu]

private lemma same_sign_dot (u v : ℂ) (hu : Complex.normSq u = 1)
    (hv : Complex.normSq v = 1) (hlu : 42/100 < u.re) (hlv : 42/100 < v.re)
    (hbu : u.re ≤ 612/1000) (hbv : v.re ≤ 612/1000)
    (hs : 0 ≤ u.im ↔ 0 ≤ v.im) : 612/1000 < u.re * v.re + u.im * v.im := by
  have hr : (42/100 : ℝ) * (42/100) ≤ u.re * v.re :=
    mul_le_mul hlu.le hlv.le (by norm_num) (by linarith)
  have ha : (78/100 : ℝ) * (78/100) ≤ |u.im| * |v.im| :=
    mul_le_mul (im_large u hu hlu hbu).le (im_large v hv hlv hbv).le (by norm_num) (abs_nonneg _)
  have hi : (78/100 : ℝ) * (78/100) ≤ u.im * v.im := by
    by_cases h : 0 ≤ u.im
    · simpa only [abs_of_nonneg h, abs_of_nonneg (hs.mp h)] using ha
    · have hv' : ¬ 0 ≤ v.im := fun h' => h (hs.mpr h')
      simpa only [abs_of_neg (lt_of_not_ge h), abs_of_neg (lt_of_not_ge hv'), neg_mul_neg]
        using ha
  linarith only [hr, hi]

private lemma rotated_dot (a b c : ℂ) (ha : Complex.normSq a = 1) :
    (b * star c).re =
      (a * star b).re * (a * star c).re + (a * star b).im * (a * star c).im := by
  have hunit : a * star a = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ha, Complex.ofReal_one]
  have hfactor : star (a * star b) * (a * star c) = b * star c := by
    rw [star_mul, star_star]
    calc
      b * star a * (a * star c) = (a * star a) * (b * star c) := by ring
      _ = _ := by rw [hunit, one_mul]
  rw [← hfactor, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma degree (S : Finset (Fin 25)) (z : Fin 25 → ℂ)
    (hz : ∀ i ∈ S, Complex.normSq (z i) = 1)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (z i * star (z j)).re ≤ 612/1000)
    (i : Fin 25) (hi : i ∈ S) :
    ((S.erase i).filter fun j => 42/100 < (z i * star (z j)).re).card ≤ 2 := by
  let T := (S.erase i).filter fun j => 42/100 < (z i * star (z j)).re
  let sign (j : Fin 25) := decide (0 ≤ (z i * star (z j)).im)
  have hinj : (T : Set (Fin 25)).InjOn sign := by
    intro j hj k hk hsign
    change j ∈ (S.erase i).filter _ at hj
    change k ∈ (S.erase i).filter _ at hk
    obtain ⟨hj, hlj⟩ := mem_filter.mp hj
    obtain ⟨hk, hlk⟩ := mem_filter.mp hk
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    obtain ⟨hki, hk⟩ := mem_erase.mp hk
    by_contra hjk
    have hs : 0 ≤ (z i * star (z j)).im ↔ 0 ≤ (z i * star (z k)).im := by
      exact decide_eq_decide.mp hsign
    have hdot := same_sign_dot (z i * star (z j)) (z i * star (z k))
      (unit_mul_star _ _ (hz i hi) (hz j hj)) (unit_mul_star _ _ (hz i hi) (hz k hk))
      hlj hlk (hb i hi j hj hji.symm) (hb i hi k hk hki.symm) hs
    rw [← rotated_dot _ _ _ (hz i hi)] at hdot
    exact (not_lt_of_ge (hb j hj k hk hjk)) hdot
  have hcard := card_le_card_of_injOn (s := T) (t := univ) sign (fun _ _ => mem_univ _) hinj
  exact hcard.trans (by decide)

end OrbitCircle

namespace OrbitLocal

open Finset

private lemma dot_symm (a b : ℂ) : (a * star b).re = (b * star a).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma dot_lower (a b : ℂ) (ha : Complex.normSq a = 1)
    (hb : Complex.normSq b = 1) : -1 ≤ (a * star b).re := by
  have h : Complex.normSq (a * star b) = 1 := by
    rw [Complex.star_def, Complex.normSq_mul, Complex.normSq_conj, ha, hb, mul_one]
  rw [Complex.normSq_apply] at h
  nlinarith only [h, sq_nonneg (a * star b).im, sq_nonneg ((a * star b).re + 1)]

private lemma fourth_inactive {t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ 42/100) :
    (t + 1) * (t + 1/2)^2 * (t - 42/100) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by linarith only [hlo]) (sq_nonneg _)) (sub_nonpos.mpr hhi)

private lemma fourth_active {t : ℝ} (hlo : 42/100 < t) (hhi : t ≤ 612/1000) :
    (t + 1) * (t + 1/2)^2 * (t - 42/100) ≤ 2 * (t - 42/100) := by
  have habs : 0 ≤ t + 1/2 := by linarith only [hlo]
  have hbound : t + 1/2 ≤ (1112/1000 : ℝ) := by linarith only [hhi]
  have hsq : (t + 1/2)^2 ≤ (1112/1000 : ℝ)^2 := by
    simpa only [pow_two] using mul_le_mul hbound hbound habs (by norm_num)
  have hcoef : (t + 1) * (t + 1/2)^2 ≤ 2 := by
    refine (mul_le_mul (show t + 1 ≤ (1612/1000 : ℝ) by linarith only [hhi])
      hsq (sq_nonneg _) (by norm_num)).trans ?_
    norm_num
  exact mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hlo.le)

private lemma weighted_fourth (S : Finset (Fin 25)) (z : Fin 25 → ℂ) (w : Fin 25 → ℝ)
    (hz : ∀ i ∈ S, Complex.normSq (z i) = 1) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (z i * star (z j)).re ≤ 612/1000)
    (hW : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      let t := (z i * star (z j)).re
      42/100 < t → (t + 1)*(t + 1/2)^2*(t - 42/100) ≤ w i + w j) :
    (475:ℝ)/1000 * (S.card:ℝ)^2 ≤ 261/100 * S.card + 4 * ∑ i ∈ S, w i := by
  let t (i j : Fin 25) := (z i * star (z j)).re
  let F (x : ℝ) := (x + 1) * (x + 1/2)^2 * (x - 42/100)
  let T (i : Fin 25) := (S.erase i).filter fun j => 42/100 < t i j
  have hdiag (i : Fin 25) (hi : i ∈ S) : F (t i i) = 261/100 := by
    have hunit : z i * star (z i) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hz i hi, Complex.ofReal_one]
    change F ((z i * star (z i)).re) = _
    rw [hunit, Complex.one_re]
    norm_num [F]
  have hrow (i : Fin 25) (hi : i ∈ S) :
      ∑ j ∈ S, F (t i j) ≤ 261/100 + ∑ j ∈ T i, (w i + w j) := by
    have hrest : ∑ j ∈ S.erase i, F (t i j) ≤ ∑ j ∈ T i, (w i + w j) := by
      change _ ≤ ∑ j ∈ (S.erase i).filter (fun j => 42/100 < t i j), _
      rw [sum_filter]
      apply sum_le_sum
      intro j hj
      obtain ⟨hji, hjs⟩ := mem_erase.mp hj
      by_cases ht : 42/100 < t i j
      · rw [if_pos ht]
        exact hW i hi j hjs hji.symm ht
      · rw [if_neg ht]
        exact fourth_inactive (dot_lower _ _ (hz i hi) (hz j hjs)) (le_of_not_gt ht)
    calc
      _ = (∑ j ∈ S.erase i, F (t i j)) + F (t i i) := (sum_erase_add _ _ hi).symm
      _ ≤ _ := by
        rw [hdiag i hi]
        linarith only [hrest]
  have hsymm (i j : Fin 25) (hi : i ∈ S) (hj : j ∈ S) :
      j ∈ T i ↔ i ∈ T j := by
    change j ∈ (S.erase i).filter (fun j => 42/100 < (z i * star (z j)).re) ↔
      i ∈ (S.erase j).filter (fun i => 42/100 < (z j * star (z i)).re)
    simp only [mem_filter, mem_erase, hi, hj, and_true]
    rw [dot_symm (z i) (z j)]
    exact and_congr ne_comm Iff.rfl
  have hfilter (i : Fin 25) : S.filter (fun j => j ∈ T i) = T i := by
    ext j
    rw [mem_filter]
    exact ⟨And.right, fun hj => ⟨(mem_erase.mp (mem_filter.mp hj).1).2, hj⟩⟩
  have hind (i : Fin 25) (f : Fin 25 → ℝ) :
      (∑ j ∈ T i, f j) = ∑ j ∈ S, if j ∈ T i then f j else 0 := by
    rw [← sum_filter, hfilter]
  have hcols : (∑ i ∈ S, ∑ j ∈ T i, w j) = ∑ i ∈ S, ∑ _j ∈ T i, w i := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, if j ∈ T i then w j else 0 :=
        sum_congr rfl fun i _ => hind i w
      _ = ∑ j ∈ S, ∑ i ∈ S, if j ∈ T i then w j else 0 := sum_comm
      _ = _ := sum_congr rfl fun i hi => by
        rw [hind]
        exact sum_congr rfl fun j hj => by simp only [hsymm j i hj hi]
  have hweight (i : Fin 25) (hi : i ∈ S) : (∑ _j ∈ T i, w i) ≤ 2 * w i := by
    have hcard : (T i).card ≤ 2 := OrbitCircle.degree S z hz hb i hi
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw i hi)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, F (t i j) := OrbitCircle.fourth S z hz
    _ ≤ ∑ i ∈ S, (261/100 + ∑ j ∈ T i, (w i + w j)) :=
      sum_le_sum fun i hi => hrow i hi
    _ = 261/100 * S.card + 2 * (∑ i ∈ S, ∑ _j ∈ T i, w i) := by
      simp only [sum_add_distrib, hcols, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have h := sum_le_sum hweight
      rw [← mul_sum] at h
      linarith only [h]

lemma circleMass (S : Finset (Fin 25)) (z : Fin 25 → ℂ) (u e : Fin 25 → ℝ)
    (hz : ∀ i ∈ S, Complex.normSq (z i) = 1)
    (hu : ∀ i ∈ S, 62/100 ≤ u i ∧ u i ≤ 76/100)
    (he : ∀ i ∈ S, 0 ≤ e i) (hs : ∑ i ∈ S, e i ≤ 1)
    (hr : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      let r := (z i * star (z j)).re
      r ≤ 612/1000 ∧ r ≤ 56/100 + 52/1000*(e i + e j) ∧
      r ≤ 42/100 + 97/100*(max (723/1000 - u i) 0 + max (723/1000 - u j) 0) +
        78/1000*(e i + e j)) :
    ∑ i ∈ S, (min (u i) (723/1000) - 62/100) ≤ 515/1000 := by
  have hb (i : Fin 25) (hi : i ∈ S) (j : Fin 25) (hj : j ∈ S) (hn : i ≠ j) :
      (z i * star (z j)).re ≤ 612/1000 := (hr i hi j hj hn).1
  have hcoarse := weighted_fourth S z (fun i => 14/100 + 104/1000 * e i) hz
    (fun i hi => by linarith only [he i hi]) hb
    (fun i hi j hj hn ht => (fourth_active ht (hb i hi j hj hn)).trans (by
      linarith only [(hr i hi j hj hn).2.1]))
  have hquad : (475:ℝ)/1000 * (S.card:ℝ)^2 ≤ 317/100 * S.card + 416/1000 := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hcoarse
    linarith only [hcoarse, hs]
  have hn6 : S.card ≤ 6 := by
    by_contra! hn
    have h7 : (7 : ℝ) ≤ S.card := by exact_mod_cast hn
    have hterm := mul_nonneg (sub_nonneg.mpr h7) (show 0 ≤ (S.card:ℝ) by positivity)
    nlinarith only [hquad, hterm, h7]
  by_cases hsmall : S.card ≤ 5
  · calc
      _ ≤ ∑ _i ∈ S, (103:ℝ)/1000 := sum_le_sum fun i hi => by
        have hcap := min_le_min (hu i hi).2 (le_refl ((723:ℝ)/1000))
        rw [min_eq_right (by norm_num : (723:ℝ)/1000 ≤ 76/100)] at hcap
        linarith only [hcap]
      _ ≤ _ := by
        have hsmall' : (S.card : ℝ) ≤ 5 := by exact_mod_cast hsmall
        simp only [sum_const, nsmul_eq_mul]
        linarith only [hsmall']
  have h6 : (S.card : ℝ) = 6 := by
    exact_mod_cast (show S.card = 6 by omega)
  have hsharp := weighted_fourth S z
    (fun i => 194/100 * max (723/1000 - u i) 0 + 156/1000 * e i) hz
    (fun i hi => by linarith only [le_max_right ((723:ℝ)/1000 - u i) 0, he i hi]) hb
    (fun i hi j hj hn ht => (fourth_active ht (hb i hi j hj hn)).trans (by
      linarith only [(hr i hi j hj hn).2.2]))
  by_contra! hgoal
  have hdef : ∑ i ∈ S, max ((723:ℝ)/1000 - u i) 0 < 103/1000 := by
    have hterm (i : Fin 25) : max ((723:ℝ)/1000 - u i) 0 =
        103/1000 - (min (u i) (723/1000) - 62/100) := by
      by_cases hi : u i ≤ 723/1000
      · rw [min_eq_left hi, max_eq_left (sub_nonneg.mpr hi)]
        ring
      · have h' := le_of_lt (lt_of_not_ge hi)
        rw [min_eq_right h', max_eq_right (sub_nonpos.mpr h')]
        ring
    simp only [hterm]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [h6, hgoal]
  simp only [sum_add_distrib, ← mul_sum, h6] at hsharp
  norm_num at hsharp
  linarith only [hsharp, hdef, hs]

end OrbitLocal

namespace OrbitBound

private lemma base_lower {u a : ℝ} (hu : 62/100 ≤ u) (hu' : u ≤ 76/100)
    (ha : a^2 = 1-u^2) (a0 : 0 < a) : 1404/1000-u ≤ a := by
  have hsq : (1404/1000-u)^2 ≤ a^2 := by
    nlinarith only [ha, hu, hu', mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu')]
  by_contra! h
  nlinarith only [hsq, mul_pos (sub_pos.mpr h) (show 0 < 1404/1000-u+a by linarith)]

private lemma trial_lower {u v a b r t : ℝ} (hu : 62/100 ≤ u) (hu' : u ≤ 76/100)
    (hv : 62/100 ≤ v) (hv' : v ≤ 76/100) (ha : a^2 = 1-u^2) (hb : b^2 = 1-v^2)
    (a0 : 0 < a) (b0 : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 612/1000) (htr : t < r) :
    t*(784/1000)^2 + (62/100)^2 < r*a*b+u*v := by
  have hprod : (1404/1000-u)*(1404/1000-v) ≤ a*b :=
    mul_le_mul (base_lower hu hu' ha a0) (base_lower hv hv' hb b0) (by linarith) a0.le
  have hmin : t*(784/1000)^2 + (62/100)^2 ≤ t*((1404/1000-u)*(1404/1000-v))+u*v := by
    have hcoef : 0 ≤ 62/100-t*(784/1000) := by linarith
    have hsum : 0 ≤ (u-62/100)+(v-62/100) := by linarith
    nlinarith only [mul_nonneg hcoef hsum,
      mul_nonneg (show 0 ≤ t+1 by linarith) (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))]
  have hlt := mul_lt_mul_of_pos_right htr (mul_pos a0 b0)
  nlinarith only [hmin, mul_le_mul_of_nonneg_left hprod ht0, hlt]

private lemma clamp_bound {u a : ℝ} (hu : 62/100 ≤ u) (hu' : u ≤ 76/100)
    (ha : a^2 = 1-u^2) (a0 : 0 < a) :
    let p := max (u-723/1000) 0
    let x := max (723/1000-u) 0
    0 ≤ p ∧ 0 ≤ x ∧ u-p = 723/1000-x ∧ 62/100 ≤ u-p ∧
      a+111/100*p ≤ 83/100 ∧ 6908/10000+91/100*x ≤ a+111/100*p := by
  have hau : a ≤ 785/1000 := by
    by_contra! h
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u+62/100 by linarith),
      mul_pos (sub_pos.mpr h) (show 0 < a+785/1000 by linarith)]
  dsimp
  rcases le_total u (723/1000) with h | h
  · rw [max_eq_right (show u-723/1000 ≤ 0 by linarith),
      max_eq_left (show 0 ≤ 723/1000-u by linarith)]
    have hsq : (6908/10000+91/100*(723/1000-u))^2 ≤ a^2 := by
      nlinarith only [ha, hu, h, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
    have hlo : 6908/10000+91/100*(723/1000-u) ≤ a := by
      by_contra! hh
      nlinarith only [hsq, mul_pos (sub_pos.mpr hh)
        (show 0 < 6908/10000+91/100*(723/1000-u)+a by linarith)]
    exact ⟨le_rfl, by linarith, by ring, by linarith, by linarith, by linarith⟩
  · rw [max_eq_left (show 0 ≤ u-723/1000 by linarith),
      max_eq_right (show 723/1000-u ≤ 0 by linarith)]
    have hsq : (6908/10000-111/100*(u-723/1000))^2 ≤ a^2 := by
      nlinarith only [ha, h, hu', mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu')]
    have hlo : 6908/10000-111/100*(u-723/1000) ≤ a := by
      by_contra! hh
      nlinarith only [hsq, mul_pos (sub_pos.mpr hh)
        (show 0 < 6908/10000-111/100*(u-723/1000)+a by linarith)]
    exact ⟨by linarith, le_rfl, by ring, by linarith, by linarith, by linarith⟩

private lemma clamp_step {r a b p u v : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 612/1000)
    (hb : b ≤ 83/100) (hp : 0 ≤ p) (hv : 62/100 ≤ v) :
    r*(a+111/100*p)*b+(u-p)*v ≤ r*a*b+u*v := by
  have hcoef : r*(111/100)*b ≤ 62/100 := calc
    _ ≤ r*(111/100)*(83/100) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hr0 (by norm_num))
    _ ≤ (612/1000)*(111/100)*(83/100) := by linarith
    _ ≤ _ := by norm_num
  nlinarith only [mul_nonneg hp (show 0 ≤ v-r*(111/100)*b by linarith)]

set_option maxHeartbeats 3000000 in
lemma scalar {u v r a b e : ℝ} (hu : 62/100 ≤ u) (hu' : u ≤ 76/100)
    (hv : 62/100 ≤ v) (hv' : v ≤ 76/100) (ha : a^2 = 1-u^2) (hb : b^2 = 1-v^2)
    (a0 : 0 < a) (b0 : 0 < b) (he : e = 0 ∨ e = 1)
    (hr : r*a*b+u*v ≤ 723/1000 + 37/1000*e) :
    r ≤ 612/1000 ∧ r ≤ 56/100 + 52/1000*e ∧
    r ≤ 42/100 + 97/100*(max (723/1000 - u) 0 + max (723/1000 - v) 0) + 78/1000*e := by
  have he0 : 0 ≤ e := by rcases he with h | h <;> norm_num [h]
  have he1 : e ≤ 1 := by rcases he with h | h <;> norm_num [h]
  have hr1 : r ≤ 612/1000 := by
    by_contra! h
    have ht := trial_lower hu hu' hv hv' ha hb a0 b0 (t := 612/1000) (by norm_num) le_rfl h
    linarith only [hr, he1, ht]
  have hr2 : r ≤ 56/100+52/1000*e := by
    rcases he with h | h
    · by_contra! h'
      have htr : 56/100 < r := by linarith
      have ht := trial_lower hu hu' hv hv' ha hb a0 b0 (t := 56/100) (by norm_num)
        (by norm_num) htr
      linarith only [hr, h, ht]
    · linarith only [hr1, h]
  refine ⟨hr1, hr2, ?_⟩
  let p := max (u-723/1000) 0
  let q := max (v-723/1000) 0
  let x := max (723/1000-u) 0
  let y := max (723/1000-v) 0
  change r ≤ 42/100+97/100*(x+y)+78/1000*e
  rcases le_or_gt r (42/100) with hr42 | hr42
  · have hx : 0 ≤ x := le_max_right _ _
    have hy : 0 ≤ y := le_max_right _ _
    linarith only [hr42, hx, hy, he0]
  have hr0 : 0 ≤ r := by linarith
  have hc₁ : 0 ≤ p ∧ 0 ≤ x ∧ u-p = 723/1000-x ∧ 62/100 ≤ u-p ∧
      a+111/100*p ≤ 83/100 ∧ 6908/10000+91/100*x ≤ a+111/100*p :=
    clamp_bound hu hu' ha a0
  have hc₂ : 0 ≤ q ∧ 0 ≤ y ∧ v-q = 723/1000-y ∧ 62/100 ≤ v-q ∧
      b+111/100*q ≤ 83/100 ∧ 6908/10000+91/100*y ≤ b+111/100*q :=
    clamp_bound hv hv' hb b0
  rcases hc₁ with ⟨hp, hx, hu', hup, ha', hax⟩
  rcases hc₂ with ⟨hq, hy, hv', -, hb', hby⟩
  have hs₁ := clamp_step (a := a) (u := u) hr0 hr1
    (show b ≤ 83/100 by linarith) hp hv
  have hs₂ := clamp_step (a := b) (u := v) hr0 hr1 ha' hq hup
  have hshift : r*(a+111/100*p)*(b+111/100*q)+(u-p)*(v-q) ≤ 723/1000+37/1000*e := by
    linarith only [hs₁, hs₂, hr]
  rw [hu', hv'] at hshift
  have hprod : (6908/10000+91/100*x)*(6908/10000+91/100*y) ≤
      (a+111/100*p)*(b+111/100*q) :=
    mul_le_mul hax hby (by positivity) (by linarith)
  nlinarith only [hshift, mul_le_mul_of_nonneg_left hprod hr0,
    mul_nonneg (sub_nonneg.mpr hr42.le) (add_nonneg hx hy),
    mul_nonneg hx hy, mul_nonneg hr0 (mul_nonneg hx hy), hx, hy, he0]

end OrbitBound

namespace OrbitProject

open Finset
open OMA.R_oeis_a084829_R1_H2_R1.Thirteen (harmXY)

lemma project (y : Fin 25 → EuclideanSpace ℝ (Fin 3)) (hy : ∀ i, ‖y i‖ = 1)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1)
    (S : Finset (Fin 25)) (u : Fin 25 → ℝ)
    (hd : ∀ i ∈ S, u i = inner ℝ w (y i))
    (hu : ∀ i ∈ S, 62/100 ≤ u i ∧ u i ≤ 76/100) :
    ∃ (z : Fin 25 → ℂ) (a : Fin 25 → ℝ), (∀ i ∈ S, Complex.normSq (z i) = 1) ∧
      (∀ i ∈ S, 0 < a i ∧ (a i)^2 = 1 - (u i)^2) ∧
      ∀ i ∈ S, ∀ j ∈ S, (z i * star (z j)).re * a i * a j + u i * u j =
        inner ℝ (y i) (y j) := by
  -- Credit: @flash631
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/6def83d0a28e36163d02fba6b1c6f4244d823bc1/reductions/oeis-a084829.R3.lean
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let R := (Submodule.span ℝ {w - b}).orthogonal.reflection
  let x (i : Fin 25) := R (y i)
  have pole : R w = b := Submodule.reflection_sub (by simp [hw, b])
  have hx (i : Fin 25) : ‖x i‖ = 1 := (R.norm_map _).trans (hy i)
  have height (i : Fin 25) (hi : i ∈ S) : x i 2 = u i := by
    change R (y i) 2 = u i
    rw [hd i hi, ← R.inner_map_map w (y i), pole]
    simp [b, EuclideanSpace.inner_single_left]
  have plane (i : Fin 25) (hi : i ∈ S) :
      x i 0 * x i 0 + x i 1 * x i 1 = 1 - (u i)^2 := by
    have h := EuclideanSpace.real_norm_sq_eq (x i)
    simp [hx i, Fin.sum_univ_succ, height i hi] at h
    linarith only [h]
  let a (i : Fin 25) := Real.sqrt (1 - (u i)^2)
  have ha (i : Fin 25) (hi : i ∈ S) : 0 < a i ∧ (a i)^2 = 1 - (u i)^2 := by
    have hbelow : 0 < 1 - u i := by linarith only [(hu i hi).2]
    have habove : 0 < 1 + u i := by linarith only [(hu i hi).1]
    have hrad : 0 < 1 - (u i)^2 := by nlinarith only [mul_pos hbelow habove]
    exact ⟨Real.sqrt_pos.2 hrad, Real.sq_sqrt hrad.le⟩
  let z (i : Fin 25) : ℂ := ⟨x i 0 / a i, x i 1 / a i⟩
  refine ⟨z, a, ?_, ha, ?_⟩
  · intro i hi
    have hne := (ha i hi).1.ne'
    change (x i 0 / a i) * (x i 0 / a i) + (x i 1 / a i) * (x i 1 / a i) = 1
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
      div_eq_one_iff_eq (mul_ne_zero hne hne)]
    nlinarith only [plane i hi, (ha i hi).2]
  · intro i hi j hj
    have hinner : inner ℝ (x i) (x j) = inner ℝ (y i) (y j) := R.inner_map_map _ _
    have h := (harmXY (x i) (x j) (hx i) (hx j)).1
    change x i 0 * x j 0 - x i 1 * (-x j 1) =
      inner ℝ (x i) (x j) - x i 2 * x j 2 at h
    rw [mul_neg, sub_neg_eq_add, hinner, height i hi, height j hj] at h
    have scale (v t : ℝ) : (v / a i) * (t / a j) * a i * a j = v * t := by
      calc
        _ = (v / a i * a i) * (t / a j * a j) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (ha i hi).1.ne', div_mul_cancel₀ _ (ha j hj).1.ne']
    change ((x i 0 / a i) * (x j 0 / a j) - (x i 1 / a i) * (-(x j 1 / a j))) *
      a i * a j + u i * u j = inner ℝ (y i) (y j)
    simp only [mul_neg, sub_neg_eq_add, add_mul, scale]
    linarith only [h]

end OrbitProject

namespace OrbitSites

open Finset
open scoped RealInnerProductSpace

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edcc7e11d2410e3aaa8741cdb875fb79d1823ea4/proofs/oeis-a342843.R1.H3.lean#L109-L115 (via LTS Wiki)
theorem norm_add_three_sq_add_pairwise_sub_sq (u₀ u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖u₀ + u₁ + u₂‖ ^ 2 + ‖u₀ - u₁‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₀‖ ^ 2 =
      3 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  rw [norm_add_sq_real (u₀ + u₁) u₂, norm_add_sq_real u₀ u₁,
    norm_sub_sq_real u₀ u₁, norm_sub_sq_real u₁ u₂, norm_sub_sq_real u₂ u₀,
    inner_add_left, real_inner_comm u₂ u₀]
  ring

private lemma mixedRadius (r : ℝ) (hlo : 72380 ≤ r) (hhi : r ≤ 81130) :
    r ^ 2 + (182171 : ℝ) ^ 2 - (135658 : ℝ) ^ 2 ≤
      2 * (r * 182171) *
        (723 / 1000 + (37 / 1000) * ((81130 : ℝ) ^ 2 - r ^ 2) / 1343137736) := by
  let margin : ℝ → ℝ := fun t =>
    2 * (t * 182171) *
      (723 / 1000 + (37 / 1000) * ((81130 : ℝ) ^ 2 - t ^ 2) / 1343137736) -
        (t ^ 2 + (182171 : ℝ) ^ 2 - (135658 : ℝ) ^ 2)
  have hleft : 0 ≤ margin 72380 := by norm_num [margin]
  have hright : 0 ≤ margin 81130 := by norm_num [margin]
  have hdecomp : margin r =
      ((81130 - r) * margin 72380 + (r - 72380) * margin 81130) / 8750 +
        (1 + (2 * 182171 * (37 / 1000) / 1343137736) * (r + 72380 + 81130)) *
          ((r - 72380) * (81130 - r)) := by
    dsimp only [margin]
    ring
  have hr : 0 ≤ r := le_trans (by norm_num) hlo
  apply sub_nonneg.mp
  change 0 ≤ margin r
  rw [hdecomp]
  exact add_nonneg
    (div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hleft)
      (mul_nonneg (sub_nonneg.mpr hlo) hright)) (by norm_num))
    (mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)))

private lemma leOfPosMul {a b c : ℝ} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b :=
  le_of_not_gt fun hlt => (not_lt_of_ge h) (mul_lt_mul_of_pos_left hlt hc)

set_option maxHeartbeats 3000000 in
lemma directions (x : Fin 25 → EuclideanSpace ℝ (Fin 3))
    (hB : ∀ i, ‖x i‖ ≤ 182171)
    (hd : ∀ i j, i ≠ j → 135658 ≤ dist (x i) (x j))
    (hc : (univ.filter (fun i => ‖x i‖ < 182171)).card = 3)
    (hL : ∀ i, ‖x i‖ < 182171 → ‖x i‖ < 81130) :
    ∃ (y : Fin 25 → EuclideanSpace ℝ (Fin 3)) (P : Finset (Fin 25)) (e : Fin 25 → ℝ),
      (∀ i, ‖y i‖ = 1) ∧ (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ 37/1000 ∧
      (∀ i j, i ≠ j → inner ℝ (y i) (y j) ≤ 723/1000 + (e i + e j)) ∧
      (∀ i, i ∉ P → e i = 0) ∧
      ∀ i ∈ P, ∀ j ∈ P, i ≠ j → inner ℝ (y i) (y j) ≤ -(3/10) := by
  classical
  let r : Fin 25 → ℝ := fun i => ‖x i‖
  let P : Finset (Fin 25) := univ.filter (fun i => r i < 182171)
  have hmem (i : Fin 25) : i ∈ P ↔ r i < 182171 := by simp [P]
  have hwall (i : Fin 25) (hi : i ∉ P) : r i = 182171 :=
    le_antisymm (hB i) (le_of_not_gt (mt (hmem i).mpr hi))
  have hupper (i : Fin 25) (hi : i ∈ P) : r i ≤ 81130 :=
    (hL i ((hmem i).mp hi)).le
  have hupperSq (i : Fin 25) (hi : i ∈ P) : r i ^ 2 ≤ (81130 : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 (hupper i hi)
  have hsep (i j : Fin 25) (hij : i ≠ j) : (135658 : ℝ) ^ 2 ≤ ‖x i - x j‖ ^ 2 :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).2 (by simpa only [dist_eq_norm] using hd i j hij)
  have hcard : P.card = 3 := hc
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < P.card by omega)
  have hcardTwo : (P.erase a).card = 2 := by rw [card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (P.erase a).card by omega)
  have hcardOne : ((P.erase a).erase b).card = 1 := by rw [card_erase_of_mem hb, hcardTwo]
  obtain ⟨c, hcSingleton⟩ := card_eq_one.mp hcardOne
  have hcErase : c ∈ (P.erase a).erase b := by simp [hcSingleton]
  have hab : a ≠ b := (mem_erase.mp hb).1.symm
  have hbc : b ≠ c := (mem_erase.mp hcErase).1.symm
  have hac : a ≠ c := (mem_erase.mp (mem_erase.mp hcErase).2).1.symm
  have hPset : P = {a, b, c} := by
    calc
      P = insert a (P.erase a) := (insert_erase ha).symm
      _ = insert a (insert b ((P.erase a).erase b)) := by rw [insert_erase hb]
      _ = {a, b, c} := by rw [hcSingleton]
  have hsa := hupperSq a ha
  have hsb := hupperSq b (mem_erase.mp hb).2
  have hsc := hupperSq c (mem_erase.mp (mem_erase.mp hcErase).2).2
  have hthree : (135658 : ℝ) ^ 2 ≤ r a ^ 2 + r b ^ 2 + r c ^ 2 := by
    have hpol := norm_add_three_sq_add_pairwise_sub_sq (x a) (x b) (x c)
    change ‖x a + x b + x c‖ ^ 2 + ‖x a - x b‖ ^ 2 + ‖x b - x c‖ ^ 2 +
      ‖x c - x a‖ ^ 2 = 3 * (r a ^ 2 + r b ^ 2 + r c ^ 2) at hpol
    nlinarith only [hpol, hsep a b hab, hsep b c hbc, hsep c a hac.symm,
      sq_nonneg ‖x a + x b + x c‖]
  have hlowerSq (i : Fin 25) (hi : i ∈ P) : 5238939164 ≤ r i ^ 2 := by
    rw [hPset] at hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> nlinarith only [hthree, hsa, hsb, hsc]
  have hlower (i : Fin 25) (hi : i ∈ P) : 72380 ≤ r i := by
    by_contra! h
    have hs : r i ^ 2 < (72380 : ℝ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).2 h
    nlinarith only [hlowerSq i hi, hs]
  have hr (i : Fin 25) : 0 < r i := by
    by_cases hi : i ∈ P
    · exact lt_of_lt_of_le (by norm_num) (hlower i hi)
    · rw [hwall i hi]
      norm_num
  let y : Fin 25 → EuclideanSpace ℝ (Fin 3) := fun i => (r i)⁻¹ • x i
  let e : Fin 25 → ℝ := fun i =>
    if i ∈ P then (37 / 1000) * ((81130 : ℝ) ^ 2 - r i ^ 2) / 1343137736 else 0
  have hy (i : Fin 25) : ‖y i‖ = 1 := by
    change ‖(r i)⁻¹ • x i‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i))]
    change (r i)⁻¹ * r i = 1
    exact inv_mul_cancel₀ (ne_of_gt (hr i))
  have hxy (i : Fin 25) : r i • y i = x i := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hr i)), one_smul]
  have heon (i : Fin 25) (hi : i ∈ P) :
      e i = (37 / 1000) * ((81130 : ℝ) ^ 2 - r i ^ 2) / 1343137736 := if_pos hi
  have heoff (i : Fin 25) (hi : i ∉ P) : e i = 0 := if_neg hi
  have he (i : Fin 25) : 0 ≤ e i := by
    by_cases hi : i ∈ P
    · rw [heon i hi]
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hupperSq i hi))) (by norm_num)
    · rw [heoff i hi]
  have hsum : (∑ i, e i) ≤ 37 / 1000 := by
    have hsumEq : (∑ i, e i) = e a + e b + e c := by
      calc
        (∑ i, e i) = ∑ i ∈ P, e i :=
          (sum_subset (subset_univ P) (fun i _ hi => heoff i hi)).symm
        _ = e a + e b + e c := by simp [hPset, hab, hac, hbc, add_assoc]
    rw [hsumEq, heon a ha, heon b (mem_erase.mp hb).2,
      heon c (mem_erase.mp (mem_erase.mp hcErase).2).2]
    nlinarith only [hthree]
  have hcoeff (i j : Fin 25) : 0 < 2 * (r i * r j) :=
    mul_pos (by norm_num) (mul_pos (hr i) (hr j))
  have hdot (i j : Fin 25) (hij : i ≠ j) :
      2 * (r i * r j) * inner ℝ (y i) (y j) ≤ r i ^ 2 + r j ^ 2 - (135658 : ℝ) ^ 2 := by
    have hinner : inner ℝ (x i) (x j) = r i * (r j * inner ℝ (y i) (y j)) := by
      calc
        _ = inner ℝ (r i • y i) (r j • y j) := by rw [hxy i, hxy j]
        _ = _ := by rw [real_inner_smul_left, real_inner_smul_right]
    have hs := hsep i j hij
    rw [norm_sub_sq_real, hinner] at hs
    change (135658 : ℝ) ^ 2 ≤ r i ^ 2 - 2 * (r i * (r j * inner ℝ (y i) (y j))) +
      r j ^ 2 at hs
    nlinarith only [hs]
  have hboth (i : Fin 25) (hi : i ∈ P) (j : Fin 25) (hj : j ∈ P) (hij : i ≠ j) :
      inner ℝ (y i) (y j) ≤ -(3 / 10) := by
    have hp : r i * r j ≤ (81130 : ℝ) ^ 2 := by
      simpa only [pow_two] using
        mul_le_mul (hupper i hi) (hupper j hj) (norm_nonneg (x j)) (by norm_num : (0 : ℝ) ≤ 81130)
    apply leOfPosMul (hcoeff i j)
    apply (hdot i j hij).trans
    nlinarith only [hupperSq i hi, hupperSq j hj, hp]
  have hmixed (i j : Fin 25) (hij : i ≠ j) (hi : i ∈ P) (hj : j ∉ P) :
      inner ℝ (y i) (y j) ≤ 723 / 1000 + e i := by
    apply leOfPosMul (hcoeff i j)
    apply (hdot i j hij).trans
    rw [hwall j hj, heon i hi]
    exact mixedRadius (r i) (hlower i hi) (hupper i hi)
  refine ⟨y, P, e, hy, he, hsum, ?_, heoff, hboth⟩
  intro i j hij
  by_cases hi : i ∈ P <;> by_cases hj : j ∈ P
  · linarith only [hboth i hi j hj hij, he i, he j]
  · rw [heoff j hj, add_zero]
    exact hmixed i j hij hi hj
  · rw [heoff i hi, zero_add, real_inner_comm]
    exact hmixed j i hij.symm hj hi
  · rw [heoff i hi, heoff j hj, add_zero, add_zero]
    apply leOfPosMul (hcoeff i j)
    apply (hdot i j hij).trans
    rw [hwall i hi, hwall j hj]
    norm_num

end OrbitSites

namespace OrbitTotal

open Finset

/-- No two exceptional directions belong to one small neighbourhood. -/
lemma together (w x y : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : 62/100 < inner ℝ w x)
    (hv : 62/100 < inner ℝ w y) : -(3/10) < inner ℝ x y := by
  have h := real_inner_le_norm w (x + y)
  rw [inner_add_right, hw, one_mul] at h
  have he : (124/100:ℝ)^2 ≤ ‖x+y‖^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hu,hv,h]) 2
  rw [norm_add_sq_real, hx, hy] at he
  linarith only [he]

lemma charges (e : Fin 25 → ℝ) (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i ≤ 37/1000)
    (i j : Fin 25) (hij : i ≠ j) : e i + e j ≤ 37/1000 := by
  have h : ∑ k ∈ ({i,j} : Finset (Fin 25)), e k ≤ ∑ k, e k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => he k)
  rw [sum_pair hij] at h
  exact h.trans hs

set_option maxHeartbeats 2000000 in
/-- The truncated excess over 0.62 in each row is at most five
units of length 0.103. -/
lemma row (y : Fin 25 → EuclideanSpace ℝ (Fin 3)) (P : Finset (Fin 25))
    (e : Fin 25 → ℝ) (hy : ∀ i, ‖y i‖ = 1) (he : ∀ i, 0 ≤ e i)
    (hs : ∑ i, e i ≤ 37/1000)
    (hb : ∀ i j, i ≠ j → inner ℝ (y i) (y j) ≤ 723/1000 + (e i + e j))
    (he0 : ∀ i, i ∉ P → e i = 0)
    (hp : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → inner ℝ (y i) (y j) ≤ -(3/10))
    (i : Fin 25) :
    (∑ j, if i = j then (0:ℝ) else
      max (min (inner ℝ (y i) (y j)) (723/1000) - 62/100) 0) ≤ 515/1000 := by
  let u j := inner ℝ (y i) (y j)
  let S := (univ.erase i).filter (fun j => 62/100 < u j)
  have h1 (j) (hj : j ∈ S) : 62/100 < u j := (mem_filter.mp hj).2
  have h2 (j) (hj : j ∈ S) : i ≠ j := (mem_erase.mp (mem_filter.mp hj).1).1.symm
  have hr (j) (hj : j ∈ S) : 62/100 ≤ u j ∧ u j ≤ 76/100 := by
    refine ⟨(h1 j hj).le,?_⟩
    apply (hb i j (h2 j hj)).trans
    linarith only [charges e he hs i j (h2 j hj)]
  let w (j : Fin 25) : ℝ := if j ∈ P then 1 else 0
  have huni (j) (hj : j ∈ S) (hjp : j ∈ P) (k) (hk : k ∈ S) (hkp : k ∈ P) :
      j = k := by
    by_contra hjk
    exact (not_lt_of_ge (hp j hjp k hkp hjk))
      (together _ _ _ (hy i) (hy j) (hy k) (h1 j hj) (h1 k hk))
  have hc : (S.filter (fun j => j ∈ P)).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    exact huni j (mem_filter.mp hj).1 (mem_filter.mp hj).2 k
      (mem_filter.mp hk).1 (mem_filter.mp hk).2
  have hsum : ∑ j ∈ S, w j ≤ 1 := by
    dsimp [w]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  have hn (j) (_hj : j ∈ S) : 0 ≤ w j := by unfold w; split <;> norm_num
  obtain ⟨z,a,hz,ha,hza⟩ := OrbitProject.project y hy (y i) (hy i) S u (fun _ _ => rfl) hr
  have result : ∑ j ∈ S, (min (u j) (723/1000) - 62/100) ≤ 515/1000 := by
    apply OrbitLocal.circleMass S z u w hz hr hn hsum
    intro j hj k hk hjk
    have one : w j + w k = 0 ∨ w j + w k = 1 := by
      by_cases jp : j ∈ P <;> by_cases kp : k ∈ P
      · exact (hjk (huni _ hj jp _ hk kp)).elim
      all_goals norm_num [w,jp,kp]
    apply OrbitBound.scalar (hr j hj).1 (hr j hj).2 (hr k hk).1 (hr k hk).2
      (ha j hj).2 (ha k hk).2 (ha j hj).1 (ha k hk).1 one
    rw [hza _ hj _ hk]
    apply (hb j k hjk).trans
    rcases one with zero|one
    · have jw : w j = 0 := by linarith only [zero, hn j hj, hn k hk]
      have kw : w k = 0 := by linarith only [zero,jw]
      have jp : j ∉ P := fun h => by simp [w,h] at jw
      have kp : k ∉ P := fun h => by simp [w,h] at kw
      rw [he0 j jp, he0 k kp, zero]
      norm_num
    · rw [one,mul_one]
      exact add_le_add le_rfl (charges e he hs j k hjk)
  let f j : ℝ := if i = j then 0 else max (min (u j) (723/1000) - 62/100) 0
  have restrict : ∑ j, f j = ∑ j ∈ S, f j := by
    symm
    apply sum_subset (subset_univ S)
    intro j _ hj
    by_cases eq : i = j
    · exact if_pos eq
    have t : u j ≤ 62/100 :=
      le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_erase.mpr ⟨Ne.symm eq, mem_univ _⟩,h⟩)
    unfold f
    rw [if_neg eq, max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans t))]
  change ∑ j, f j ≤ _
  rw [restrict]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) result
  intro j hj
  unfold f
  rw [if_neg (h2 j hj), max_eq_left (sub_nonneg.mpr (le_min (h1 j hj).le (by norm_num)))]

end OrbitTotal

namespace OrbitTotal

open Finset

lemma price {t a b : ℝ} (hab : 0 ≤ a + b) (hb : t ≤ 723/1000+(a+b))
    (h : t ≤ 76/100) :
    let m := max (min t (723/1000) - 62/100) 0
    (50*t-31)*(9*t+8)^2*(11*t+5)^2*(13*t-2)^2 ≤
      97000000*m + 1880000000*(a*m) + 1880000000*(b*m) := by
  intro m
  apply (OrbitKernel.upper t h).trans
  rcases le_total t (723/1000) with l|l
  · rw [max_eq_right (sub_nonpos.mpr l)]
    have hm : 0 ≤ m := le_max_right _ _
    change 97000000*m + 193000000*0 ≤ _
    linarith only [mul_nonneg hab hm]
  · rw [max_eq_left (sub_nonneg.mpr l)]
    unfold m
    rw [min_eq_right l, max_eq_left (by norm_num : (0:ℝ) ≤ 723/1000 - 62/100)]
    linarith only [hab,hb]

/-- Summing the row estimates in both orders accounts for the
deviation of each exceptional direction only at its own row. -/
lemma total (m : Fin 25 → Fin 25 → ℝ) (e : Fin 25 → ℝ)
    (hsymm : ∀ i j, m i j = m j i) (hr : ∀ i, ∑ j, m i j ≤ 515/1000)
    (he : ∀ i, 0 ≤ e i) (hs : ∑ i, e i ≤ 37/1000) :
    (∑ i, ∑ j, ((if i = j then (170089216:ℝ) else 0) + 97000000 * m i j +
      1880000000 * (e i * m i j) + 1880000000 * (e j * m i j))) < 8930000 * 25^2 := by
  have up : (∑ i, ∑ j, m i j) ≤ (25:ℝ)*(515/1000) := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => hr i)
  have um : (∑ i, ∑ j, e i * m i j) ≤ (37:ℝ)/1000*(515/1000) := by
    simp only [← mul_sum]
    calc
      _ ≤ ∑ i, e i * (515/1000) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hr i) (he i)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hs (by norm_num)
  have sym : (∑ i, ∑ j, e j * m i j) = ∑ i, ∑ j, e i * m i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm]
  have diag : (∑ i : Fin 25, ∑ j : Fin 25, (if i = j then (170089216:ℝ) else 0)) =
      25*170089216 := by simp
  simp only [← mul_sum] at sym um
  simp only [sum_add_distrib, ← mul_sum, diag, sym]
  linarith only [up,um]

/-- The case of three centres strictly inside the boundary. -/
theorem twentyFive (x : Fin 25 → EuclideanSpace ℝ (Fin 3))
    (hB : ∀ i, ‖x i‖ ≤ 182171)
    (hd : ∀ i j, i ≠ j → 135658 ≤ dist (x i) (x j))
    (hc : (univ.filter (fun i => ‖x i‖ < 182171)).card = 3)
    (hL : ∀ i, ‖x i‖ < 182171 → ‖x i‖ < 81130) : False := by
  obtain ⟨y,P,e,hy,he,hs,hb,he0,hp⟩ := OrbitSites.directions x hB hd hc hL
  let m (i j : Fin 25) : ℝ := if i = j then 0 else
    max (min (inner ℝ (y i) (y j)) (723/1000) - 62/100) 0
  have symm (i j) : m i j = m j i := by
    by_cases h : i = j
    · rw [h]
    · simp only [m, if_neg h, if_neg (Ne.symm h), real_inner_comm (y j) (y i)]
  have lo := OrbitKernel.lower y hy
  have hi := total m e symm (row y P e hy he hs hb he0 hp) he hs
  apply not_lt_of_ge lo
  refine lt_of_le_of_lt (sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))) hi
  dsimp only
  by_cases eq : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq,hy i]
    norm_num [m]
  · have h := hb i j eq
    have ht : inner ℝ (y i) (y j) ≤ 76/100 := by
      linarith only [h, charges e he hs i j eq]
    simp only [m, if_neg eq, zero_add]
    exact price (add_nonneg (he i) (he j)) h ht

end OrbitTotal

namespace FirstPair

open Finset
open scoped RealInnerProductSpace

private lemma lowerRadius {t R l c : ℝ} (ht : 0 ≤ t) (htR : t ≤ R)
    (hR : 0 < R) (hprod : t * R ≤ c) (h : R * (2 - l ^ 2 - R) ≤ c) :
    t * (2 - l ^ 2 - t) ≤ c := by
  have hscaled := mul_nonneg ht (sub_nonneg.mpr h)
  have hgap := mul_nonneg (sub_nonneg.mpr htR) (sub_nonneg.mpr hprod)
  by_contra! hbad
  have hbad' := mul_lt_mul_of_pos_left hbad hR
  nlinarith only [hscaled, hgap, hbad']

lemma initial (x : Fin 24 → EuclideanSpace ℝ (Fin 3))
    (hB : ∀ i, ‖x i‖ ≤ 181416)
    (hd : ∀ i j, i ≠ j → 137168 ≤ dist (x i) (x j))
    (hc : (univ.filter (fun i => ‖x i‖ < 181416)).card = 2)
    (hL : ∀ i, ‖x i‖ < 181416 → ‖x i‖ < 75471) :
    let d : ℝ := 137168/181416
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 3))) (p q : EuclideanSpace ℝ (Fin 3)) (u : ℝ),
      S.card = 24 ∧ (∀ z ∈ S, ‖z‖ = 1) ∧ p ∈ S ∧ q ∈ S ∧ 14/10 < dist p q ∧
      61697/181416 ≤ u ∧ u ≤ d/2 ∧
      (∀ z ∈ S, z ≠ p → u*(2 - dist p z ^ 2 - u) ≤ 1 - d^2) ∧
      (∀ z ∈ S, z ≠ q → (d-u)*(2 - dist q z ^ 2 - (d-u)) ≤ 1 - d^2) ∧
      ∀ z ∈ S, ∀ w ∈ S, z ≠ w → z ≠ p → z ≠ q → w ≠ p → w ≠ q → d ≤ dist z w := by
  classical
  let d : ℝ := 137168 / 181416
  let z : Fin 24 → EuclideanSpace ℝ (Fin 3) := fun i => (181416 : ℝ)⁻¹ • x i
  let r : Fin 24 → ℝ := fun i => ‖z i‖
  let P : Finset (Fin 24) := univ.filter (fun i => ‖x i‖ < 181416)
  have hmem (i : Fin 24) : i ∈ P ↔ ‖x i‖ < 181416 := by simp [P]
  have hnorm (i : Fin 24) : ‖z i‖ = ‖x i‖ / 181416 := by
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (181416 : ℝ)⁻¹)]
    ring
  have hR (i : Fin 24) : r i ≤ 1 := by
    change ‖z i‖ ≤ 1
    rw [hnorm]
    exact (div_le_iff₀ (by norm_num)).2 (by simpa only [one_mul] using hB i)
  have hwall (i : Fin 24) (hi : i ∉ P) : r i = 1 := by
    have hx : ‖x i‖ = 181416 := le_antisymm (hB i) (le_of_not_gt (mt (hmem i).mpr hi))
    change ‖z i‖ = 1
    rw [hnorm, hx]
    norm_num
  have hshort (i : Fin 24) (hi : i ∈ P) : r i < 75471 / 181416 := by
    change ‖z i‖ < 75471 / 181416
    rw [hnorm]
    exact (div_lt_div_iff_of_pos_right (by norm_num)).2 (hL i ((hmem i).mp hi))
  have hsep (i j : Fin 24) (hij : i ≠ j) : d ≤ dist (z i) (z j) := by
    change (137168 : ℝ) / 181416 ≤ dist (z i) (z j)
    rw [dist_eq_norm]
    dsimp only [z]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : 0 < (181416 : ℝ)⁻¹), div_eq_mul_inv,
      mul_comm (137168 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hd i j hij)
      (by norm_num)
  have hPcard : P.card = 2 := hc
  obtain ⟨a₀, ha₀⟩ := card_pos.mp (show 0 < P.card by omega)
  have hcardOne : (P.erase a₀).card = 1 := by rw [card_erase_of_mem ha₀, hPcard]
  obtain ⟨b₀, hb₀⟩ := card_eq_one.mp hcardOne
  have hbErase : b₀ ∈ P.erase a₀ := by simp [hb₀]
  have hab₀ : a₀ ≠ b₀ := (mem_erase.mp hbErase).1.symm
  have hPset : P = {a₀, b₀} := by
    calc
      P = insert a₀ (P.erase a₀) := (insert_erase ha₀).symm
      _ = {a₀, b₀} := by rw [hb₀]
  have hordered : ∃ a b : Fin 24, a ≠ b ∧ P = {a, b} ∧ r a ≤ r b := by
    rcases le_total (r a₀) (r b₀) with hle | hle
    · exact ⟨a₀, b₀, hab₀, hPset, hle⟩
    · exact ⟨b₀, a₀, hab₀.symm, hPset.trans (pair_comm a₀ b₀), hle⟩
  obtain ⟨a, b, hab, hP, habOrder⟩ := hordered
  have ha : a ∈ P := by simp [hP]
  have hb : b ∈ P := by simp [hP]
  have hout (i : Fin 24) (hia : i ≠ a) (hib : i ≠ b) : i ∉ P := by simp [hP, hia, hib]
  have haShort := hshort a ha
  have hbShort := hshort b hb
  have hsum : d ≤ r a + r b := by
    apply (hsep a b hab).trans
    simpa only [r, dist_zero_right, dist_zero_left] using dist_triangle (z a) 0 (z b)
  have hlower (i : Fin 24) : 61697 / 181416 ≤ r i := by
    by_cases hi : i ∈ P
    · rw [hP] at hi
      simp only [mem_insert, mem_singleton] at hi
      dsimp only [d] at hsum
      rcases hi with rfl | rfl
      · linarith only [hsum, hbShort]
      · linarith only [hsum, haShort]
    · rw [hwall i hi]
      norm_num
  have hr (i : Fin 24) : 0 < r i := lt_of_lt_of_le (by norm_num) (hlower i)
  let y : Fin 24 → EuclideanSpace ℝ (Fin 3) := fun i => (r i)⁻¹ • z i
  have hy (i : Fin 24) : ‖y i‖ = 1 := by
    change ‖(r i)⁻¹ • z i‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr i))]
    change (r i)⁻¹ * r i = 1
    exact inv_mul_cancel₀ (ne_of_gt (hr i))
  have hzy (i : Fin 24) : r i • y i = z i := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hr i)), one_smul]
  have hunit (i : Fin 24) (hi : i ∉ P) : z i = y i := by
    calc
      z i = r i • y i := (hzy i).symm
      _ = y i := by rw [hwall i hi, one_smul]
  have hyInj : Function.Injective y := by
    intro i j he
    by_contra hij
    have hsame : dist (z i) (z j) = |r i - r j| := by
      rw [dist_eq_norm, ← hzy i, ← hzy j, he, ← sub_smul, norm_smul,
        Real.norm_eq_abs, hy, mul_one]
    have hdiff : |r i - r j| < d := by
      apply abs_lt.mpr
      dsimp only [d]
      constructor
      · linarith only [hlower i, hR j]
      · linarith only [hlower j, hR i]
    exact (not_lt_of_ge (hsep i j hij)) (hsame.symm ▸ hdiff)
  have hform (i j : Fin 24) (hij : i ≠ j) :
      d ^ 2 ≤ r i ^ 2 + r j ^ 2 - r i * r j * (2 - dist (y i) (y j) ^ 2) := by
    have hinner : inner ℝ (z i) (z j) = r i * (r j * inner ℝ (y i) (y j)) := by
      calc
        _ = inner ℝ (r i • y i) (r j • y j) := by rw [hzy i, hzy j]
        _ = _ := by rw [real_inner_smul_left, real_inner_smul_right]
    have hangle : dist (y i) (y j) ^ 2 = 2 - 2 * inner ℝ (y i) (y j) := by
      rw [dist_eq_norm, norm_sub_sq_real, hy i, hy j]
      ring
    have hactual : dist (z i) (z j) ^ 2 =
        r i ^ 2 + r j ^ 2 - r i * r j * (2 - dist (y i) (y j) ^ 2) := by
      rw [dist_eq_norm (z i) (z j), norm_sub_sq_real, hinner, hangle]
      change r i ^ 2 - 2 * (r i * (r j * inner ℝ (y i) (y j))) + r j ^ 2 = _
      ring
    rw [← hactual]
    exact (sq_le_sq₀ (by norm_num [d]) dist_nonneg).2 (hsep i j hij)
  have hfarSq : 2 < dist (y a) (y b) ^ 2 := by
    have haSq := (sq_lt_sq₀ (hr a).le (by norm_num)).2 haShort
    have hbSq := (sq_lt_sq₀ (hr b).le (by norm_num)).2 hbShort
    have hnum : 2 * (75471 / 181416 : ℝ) ^ 2 < d ^ 2 := by norm_num [d]
    by_contra! hclose
    have hprod := mul_nonneg (mul_nonneg (hr a).le (hr b).le) (sub_nonneg.mpr hclose)
    have hdrop := (hform a b hab).trans (sub_le_self _ hprod)
    have hsumSq : r a ^ 2 + r b ^ 2 < 2 * (75471 / 181416 : ℝ) ^ 2 := by
      linarith only [haSq, hbSq]
    exact (not_lt_of_ge hdrop) (hsumSq.trans hnum)
  have hfar : 14 / 10 < dist (y a) (y b) := by
    by_contra! hclose
    have hcloseSq := (sq_le_sq₀ dist_nonneg (by norm_num)).2 hclose
    nlinarith only [hfarSq, hcloseSq]
  let u : ℝ := min (r a) (d / 2)
  have huLo : 61697 / 181416 ≤ u := le_min (hlower a) (by norm_num [d])
  have huHalf : u ≤ d / 2 := min_le_right _ _
  have huA : u ≤ r a := min_le_left _ _
  have hvB : d - u ≤ r b := by
    dsimp only [u]
    rcases le_total (r a) (d / 2) with hle | hle
    · rw [min_eq_left hle]
      linarith only [hsum]
    · rw [min_eq_right hle]
      linarith only [hle, habOrder]
  have huPos : 0 ≤ u := le_trans (by norm_num) huLo
  have hvPos : 0 ≤ d - u := sub_nonneg.mpr (huHalf.trans (by norm_num [d]))
  have hnum : (75471 / 181416 : ℝ) ^ 2 < 1 - d ^ 2 := by norm_num [d]
  have hpole (i j : Fin 24) (hij : i ≠ j) (hi : i ∈ P) (hj : j ∉ P)
      {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ r i) :
      t * (2 - dist (y i) (y j) ^ 2 - t) ≤ 1 - d ^ 2 := by
    have hbase := hform i j hij
    rw [hwall j hj] at hbase
    have hpoly : r i * (2 - dist (y i) (y j) ^ 2 - r i) ≤ 1 - d ^ 2 := by
      nlinarith only [hbase]
    have hprod : t * r i ≤ 1 - d ^ 2 := by
      calc
        _ ≤ (75471 / 181416 : ℝ) * (75471 / 181416) :=
          mul_le_mul (htR.trans (hshort i hi).le) (hshort i hi).le (hr i).le (by norm_num)
        _ ≤ _ := by simpa only [pow_two] using hnum.le
    exact lowerRadius ht htR (hr i) hprod hpoly
  have hother {t : ℝ} (ht : 0 ≤ t) :
      t * (2 - dist (y a) (y b) ^ 2 - t) ≤ 1 - d ^ 2 := by
    have hnonpos : 2 - dist (y a) (y b) ^ 2 - t ≤ 0 := by
      linarith only [ht, hfarSq]
    exact (mul_nonpos_of_nonneg_of_nonpos ht hnonpos).trans (by norm_num [d])
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := univ.image y
  have hS (w : EuclideanSpace ℝ (Fin 3)) : w ∈ S ↔ ∃ i, y i = w := by simp [S]
  have hcardS : S.card = 24 := by
    calc
      S.card = (univ : Finset (Fin 24)).card := card_image_of_injective _ hyInj
      _ = 24 := by simp
  refine ⟨S, y a, y b, u, hcardS, ?_, (hS _).2 ⟨a, rfl⟩, (hS _).2 ⟨b, rfl⟩,
    hfar, huLo, huHalf, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := (hS w).1 hw
    exact hy i
  · intro w hw hwa
    obtain ⟨i, rfl⟩ := (hS w).1 hw
    have hia : i ≠ a := fun h => hwa (congrArg y h)
    by_cases hib : i = b
    · subst i
      exact hother huPos
    · exact hpole a i hia.symm ha (hout i hia hib) huPos huA
  · intro w hw hwb
    obtain ⟨i, rfl⟩ := (hS w).1 hw
    have hib : i ≠ b := fun h => hwb (congrArg y h)
    by_cases hia : i = a
    · subst i
      rw [dist_comm (y b) (y a)]
      exact hother hvPos
    · exact hpole b i hib.symm hb (hout i hia hib) hvPos hvB
  · intro v hv w hw hvw hva hvb hwa hwb
    obtain ⟨i, rfl⟩ := (hS v).1 hv
    obtain ⟨j, rfl⟩ := (hS w).1 hw
    have hij : i ≠ j := fun h => hvw (congrArg y h)
    have hi : i ∉ P := hout i (fun h => hva (congrArg y h)) (fun h => hvb (congrArg y h))
    have hj : j ∉ P := hout j (fun h => hwa (congrArg y h)) (fun h => hwb (congrArg y h))
    rw [← hunit i hi, ← hunit j hj]
    exact hsep i j hij

end FirstPair

namespace SphereNet

open Finset

lemma saturate (S : Finset (EuclideanSpace ℝ (Fin 3))) (hS : ∀ p ∈ S, ‖p‖ = 1)
    (d : ℝ) (hd : 0 < d) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 3)), S ⊆ T ∧ (∀ p ∈ T, ‖p‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∃ y ∈ T, dist x y < d) ∧
      ∀ p ∈ T, p ∉ S → ∀ q ∈ T, p ≠ q → d ≤ dist p q := by
  classical
  let V := EuclideanSpace ℝ (Fin 3)
  let A : Set V := {x | x ∈ Metric.sphere (0 : V) 1 ∧ ∀ y ∈ S, d ≤ dist x y}
  let family : Set (Set V) := {C | C ⊆ A ∧ C.Pairwise (fun p q => d ≤ dist p q)}
  obtain ⟨C, hC⟩ := zorn_subset family (by
    intro chain hchain hchainOrder
    refine ⟨⋃₀ chain, ⟨?_, ?_⟩, fun _ h => Set.subset_sUnion_of_mem h⟩
    · exact Set.sUnion_subset fun B hB => (hchain hB).1
    · intro p hp q hq hpq
      obtain ⟨P, hP, hpP⟩ := Set.mem_sUnion.mp hp
      obtain ⟨Q, hQ, hqQ⟩ := Set.mem_sUnion.mp hq
      rcases hchainOrder.total hP hQ with hPQ | hQP
      · exact (hchain hQ).2 (hPQ hpP) hqQ hpq
      · exact (hchain hP).2 hpP (hQP hqQ) hpq)
  have hCbounded : TotallyBounded C :=
    (isCompact_sphere (0 : V) 1).totallyBounded.subset
      fun _ hp => (hC.prop.1 hp).1
  obtain ⟨U, hUC, hUfinite, hUcover⟩ := Metric.finite_approx_of_totallyBounded hCbounded d hd
  have hCfinite : C.Finite := hUfinite.subset (by
    intro x hx
    have hxcover := hUcover hx
    simp only [Set.mem_iUnion, Metric.mem_ball] at hxcover
    obtain ⟨y, hy, hxy⟩ := hxcover
    by_cases h : x = y
    · exact h ▸ hy
    · exact False.elim ((not_lt_of_ge (hC.prop.2 hx (hUC hy) h)) hxy))
  let Cfin := hCfinite.toFinset
  have hmem {x : V} : x ∈ Cfin ↔ x ∈ C := hCfinite.mem_toFinset
  refine ⟨S ∪ Cfin, Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · simpa only [Metric.mem_sphere, dist_zero_right] using (hC.prop.1 (hmem.mp hp)).1
  · intro x hx
    by_contra! h
    have hxA : x ∈ A :=
      ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hx,
        fun y hy => h y (Finset.mem_union_left Cfin hy)⟩
    have hnew : ∀ y ∈ C, d ≤ dist x y :=
      fun y hy => h y (Finset.mem_union_right S (hmem.mpr hy))
    have hins : (insert x C : Set V) ∈ family :=
      ⟨Set.insert_subset hxA hC.prop.1, hC.prop.2.insert fun y hy _ =>
        ⟨hnew y hy, by simpa only [dist_comm y x] using hnew y hy⟩⟩
    have hxC : x ∈ C := hC.mem_of_prop_insert hins
    exact hd.not_ge (by simpa only [dist_self] using hnew x hxC)
  · intro p hp hpS q hq hpq
    have hpC : p ∈ C := hmem.mp ((Finset.mem_union.mp hp).resolve_left hpS)
    rcases Finset.mem_union.mp hq with hq | hq
    · exact (hC.prop.1 hpC).2 q hq
    · exact hC.prop.2 hpC (hmem.mp hq) hpq

end SphereNet

open Finset
open scoped Classical

/-- A finite set covering the unit sphere by open caps admits
oriented triangular faces. Index a corner by i, rotate inside a face
with r, and cross its opposite edge with s. The two normalized
cotangents on a common edge obey the supporting-plane inequality. -/
def H1 : Prop :=
  let root := fun (a b c : ℝ) =>
      Real.sqrt (4*b^2*c^2 - (b^2+c^2-a^2)^2 - a^2*b^2*c^2)
  let angle := fun (a b c : ℝ) =>
      Real.arccos ((b^2+c^2-a^2-b^2*c^2/2) /
        (2 * Real.sqrt (b^2 * (1-b^2/4)) * Real.sqrt (c^2 * (1-c^2/4))))
  ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ z ∈ T, ‖z‖ = 1) →
    (∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∃ y ∈ T, dist x y < 137168/181416) →
    ∃ (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin 3)) (r s : Equiv.Perm (Fin k))
        (a g θ : Fin k → ℝ),
      6*T.card ≤ k+12 ∧
      (∀ i, v i ∈ T) ∧ (∀ i, r (r (r i)) = i) ∧
      (∀ i, a i = dist (v (r i)) (v (r (r i)))) ∧
      (∀ i, 0 < a i ∧ a i ≤ 14/10) ∧
      (∀ i, 10202/10000 * a i * a (r i) * a (r (r i)) ≤
        root (a i) (a (r i)) (a (r (r i)))) ∧
      (∀ i, g i = (a i ^ 2 - a (r i) ^ 2 - a (r (r i)) ^ 2) /
        root (a i) (a (r i)) (a (r (r i)))) ∧
      (∀ i, θ i = angle (a i) (a (r i)) (a (r (r i)))) ∧
      (∀ i, a (s i) = a i ∧ g (s i) ≤ -g i) ∧
      ∀ x ∈ T, ∑ i ∈ univ.filter (fun i => v i = x), θ i = 2 * Real.pi

/-- A scalar inequality on the three chord lengths of a single
triangle. The marks 0, 1, 2 represent an ordinary vertex and the
two poles. Each side has at least one ordinary endpoint. -/
def H2 : Prop :=
  let d : ℝ := 137168/181416
  let root := fun (a b c : ℝ) =>
      Real.sqrt (4*b^2*c^2 - (b^2+c^2-a^2)^2 - a^2*b^2*c^2)
  let angle := fun (a b c : ℝ) =>
      Real.arccos ((b^2+c^2-a^2-b^2*c^2/2) /
        (2 * Real.sqrt (b^2 * (1-b^2/4)) * Real.sqrt (c^2 * (1-c^2/4))))
  let gain := fun (l g : ℝ) =>
      let z := max g 0
      min (1/5) (min (85/100 * max (l-1) 0)
        (45/1000*z + 205/1000*z^2 + 55/1000 * max (z - 23/10 * max (10693/10000-l) 0) 0))
  ∀ u : ℝ, 61697/181416 ≤ u → u ≤ d/2 →
    let edge := fun (j k : ℕ) (l : ℝ) =>
      (j = 0 ∨ k = 0) ∧
      (d ≤ l ∨ (j+k = 1 ∧ u*(2-l^2-u) ≤ 1-d^2) ∨
        (j+k = 2 ∧ (d-u)*(2-l^2-(d-u)) ≤ 1-d^2))
    let bonus := fun (m : ℕ) =>
      if m = 1 then 3750/100000 + 83/100 * (d/2-u)
      else if m = 2 then 3930/100000 + 83/100 * (u-d/2)
      else (0:ℝ)
    let adjust := fun (m : ℕ) (t : ℝ) =>
      t + bonus m * t +
        (if m = 1 then 4389/100000 * t
         else 5516/100000 - max (1141068/1000000 - t) 0 / (1021/100))
    let score := fun (m : ℕ) (a b c : ℝ) =>
      let g := (a^2 - b^2 - c^2) / root a b c
      adjust m (angle a b c) + (gain a g - gain a (-g))
    ∀ (i j k : ℕ) (a b c : ℝ), i ≤ 2 → j ≤ 2 → k ≤ 2 →
      (0 < a ∧ a ≤ 14/10) → (0 < b ∧ b ≤ 14/10) → (0 < c ∧ c ≤ 14/10) →
      edge j k a → edge k i b → edge i j c →
      10202/10000 * a * b * c ≤ root a b c →
      Real.pi + 28157/100000 + 3 * (5516/100000) ≤
        score i a b c + score j b c a + score k c a b

namespace RoundCorners

open Finset
open scoped Classical


/-- One charge is placed on each side of a common edge. -/
lemma transfers {k : ℕ} (s : Equiv.Perm (Fin k)) (a g : Fin k → ℝ)
    (hs : ∀ i, a (s i) = a i ∧ g (s i) ≤ -g i) :
    let gain := fun (l g : ℝ) =>
      let z := max g 0
      min (1/5) (min (85/100 * max (l-1) 0)
        (45/1000*z + 205/1000*z^2 + 55/1000 * max (z - 23/10 * max (10693/10000-l) 0) 0))
    ∑ i, (gain (a i) (g i) - gain (a i) (-g i)) ≤ 0 := by
  intro gain
  have mono (l : ℝ) : Monotone (gain l) := by
    intro x y h
    have hle : max x 0 ≤ max y 0 := max_le_max h le_rfl
    have hpos : 0 ≤ max x 0 := le_max_right _ _
    dsimp only [gain]
    gcongr
  rw [sum_sub_distrib, sub_nonpos]
  refine (Equiv.sum_comp s (fun i => gain (a i) (g i))).symm.trans_le ?_
  refine sum_le_sum fun i _ => ?_
  rw [(hs i).1]
  exact mono _ (hs i).2

lemma rotations {k : ℕ} (r : Equiv.Perm (Fin k)) (f : Fin k → ℝ) (t : ℝ)
    (h : ∀ i, t ≤ f i + f (r i) + f (r (r i))) :
    k * t ≤ 3 * ∑ i, f i := by
  have hp := sum_le_sum (s := univ) (fun i _ => h i)
  have h1 := Equiv.sum_comp r f
  have h2 := Equiv.sum_comp r (fun j => f (r j))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib] at hp
  linarith only [hp, h1, h2]

/-- The remaining numerical gap increases with the number of vertices. -/
lemma gap {n k : ℕ} (hn : 24 ≤ n) (hc : 6*n ≤ k+12) :
    3 * (n * (2 * Real.pi + 5 * (5516/100000)) + 2 * Real.pi * (768/10000)) <
      k * (Real.pi + 28157/100000 + 3 * (5516/100000)) := by
  have h1 : (24:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (6:ℝ)*n ≤ k+12 := by exact_mod_cast hc
  have h3 : 0 ≤ Real.pi + 28157/100000 + 3 * (5516/100000) := by
    linarith only [Real.pi_pos]
  linarith only [h1, Real.pi_lt_d6, mul_nonneg (sub_nonneg.mpr h2) h3]

end RoundCorners

namespace RoundCorners

open Finset
open scoped Classical


lemma totals (T : Finset (EuclideanSpace ℝ (Fin 3))) (p q : EuclideanSpace ℝ (Fin 3))
    (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q) (k : ℕ) (u : ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (θ : Fin k → ℝ)
    (hv : ∀ i, v i ∈ T)
    (ht : ∀ x ∈ T, ∑ i ∈ univ.filter (fun i => v i = x), θ i = 2 * Real.pi) :
    let d : ℝ := 137168/181416
    let mark := fun (z : EuclideanSpace ℝ (Fin 3)) => if z = p then (1:ℕ) else if z = q then 2 else 0
    let bonus := fun (m : ℕ) =>
      if m = 1 then 3750/100000 + 83/100 * (d/2-u)
      else if m = 2 then 3930/100000 + 83/100 * (u-d/2)
      else (0:ℝ)
    let adjust := fun (m : ℕ) (t : ℝ) =>
      t + bonus m * t +
        (if m = 1 then 4389/100000 * t
         else 5516/100000 - max (1141068/1000000 - t) 0 / (1021/100))
    (∑ i, adjust (mark (v i)) (θ i)) ≤
      T.card * (2 * Real.pi + 5 * (5516/100000)) + 2 * Real.pi * (768/10000) := by
  intro d mark bonus adjust
  let δ : ℝ := 5516 / 100000
  let extra (m : ℕ) (t : ℝ) : ℝ :=
    if m = 1 then 4389 / 100000 * t
    else δ - max (1141068 / 1000000 - t) 0 / (1021 / 100)
  let contribution (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    bonus (mark x) * (2 * Real.pi)
  change _ ≤ (T.card : ℝ) * (2 * Real.pi + 5 * δ) + 2 * Real.pi * (768 / 10000)
  have hextra (s : Finset (Fin k)) (m : ℕ)
      (hs : ∑ i ∈ s, θ i = 2 * Real.pi) :
      ∑ i ∈ s, extra m (θ i) ≤ 5 * δ := by
    by_cases hm : m = 1
    · simp only [extra, if_pos hm, ← mul_sum, hs, δ]
      linarith only [Real.pi_lt_d6]
    · simp only [extra, if_neg hm]
      by_cases hcard : s.card ≤ 5
      · calc
          _ ≤ ∑ _i ∈ s, δ := sum_le_sum fun i _ =>
            sub_le_self _ (div_nonneg (le_max_right _ _) (by norm_num))
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num [δ])
      · have hsize : (6 : ℝ) ≤ s.card := by
          exact_mod_cast (Nat.lt_of_not_ge hcard : 6 ≤ s.card)
        have hcoeff : δ - (1141068 / 1000000) / (1021 / 100) ≤ 0 := by norm_num [δ]
        have hscale := mul_le_mul_of_nonpos_right hsize hcoeff
        calc
          _ ≤ ∑ i ∈ s, (δ - (1141068 / 1000000) / (1021 / 100) + θ i / (1021 / 100)) := by
            apply sum_le_sum
            intro i _
            have hmax := div_le_div_of_nonneg_right
              (le_max_left (1141068 / 1000000 - θ i) 0)
              (by norm_num : (0 : ℝ) ≤ 1021 / 100)
            linarith only [hmax]
          _ = (s.card : ℝ) * (δ - (1141068 / 1000000) / (1021 / 100)) +
              (2 * Real.pi) / (1021 / 100) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, hs]
          _ ≤ _ := by
            dsimp [δ] at hscale ⊢
            linarith only [Real.pi_lt_d6, hscale]
  have hvertex (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ T) :
      (∑ i ∈ univ.filter (fun i => v i = x), adjust (mark (v i)) (θ i)) ≤
        2 * Real.pi + 5 * δ + contribution x := by
    let s := univ.filter (fun i => v i = x)
    change (∑ i ∈ s, adjust (mark (v i)) (θ i)) ≤ _
    have hθ : ∑ i ∈ s, θ i = 2 * Real.pi := ht x hx
    have hfiber : (∑ i ∈ s, adjust (mark (v i)) (θ i)) =
        ∑ i ∈ s, (θ i + bonus (mark x) * θ i + extra (mark x) (θ i)) := by
      apply sum_congr rfl
      intro i hi
      have heq : v i = x := (mem_filter.mp hi).2
      rw [heq]
    rw [hfiber, sum_add_distrib, sum_add_distrib, ← mul_sum, hθ]
    dsimp only [contribution]
    linarith only [hextra s (mark x) hθ]
  have hbonus : ∑ x ∈ T, contribution x = 2 * Real.pi * (768 / 10000) := by
    have hqe : q ∈ T.erase p := mem_erase.mpr ⟨hne.symm, hq⟩
    rw [← sum_erase_add T contribution hp, ← sum_erase_add (T.erase p) contribution hqe]
    have hzero : ∑ x ∈ (T.erase p).erase q, contribution x = 0 := by
      apply sum_eq_zero
      intro x hx
      have hxp : x ≠ p := (mem_erase.mp (mem_erase.mp hx).2).1
      have hxq : x ≠ q := (mem_erase.mp hx).1
      simp [contribution, mark, bonus, hxp, hxq]
    rw [hzero]
    simp [contribution, mark, bonus, hne.symm]
    ring
  calc
    _ = ∑ x ∈ T, ∑ i ∈ univ.filter (fun i => v i = x), adjust (mark (v i)) (θ i) :=
      (sum_fiberwise_of_maps_to (s := univ) (t := T) (fun i _ => hv i) _).symm
    _ ≤ ∑ x ∈ T, (2 * Real.pi + 5 * δ + contribution x) := sum_le_sum hvertex
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, hbonus]

end RoundCorners

namespace RoundCorners

open Finset
open scoped Classical


lemma shortEdge (S T : Finset (EuclideanSpace ℝ (Fin 3))) (p q : EuclideanSpace ℝ (Fin 3))
    (u : ℝ) (hp : p ∈ S) (hq : q ∈ S) (hfar : 14/10 < dist p q)
    (h1 : ∀ z ∈ S, z ≠ p → u*(2 - dist p z ^ 2 - u) ≤ 1 - (137168/181416)^2)
    (h2 : ∀ z ∈ S, z ≠ q →
      (137168/181416-u)*(2 - dist q z ^ 2 - (137168/181416-u)) ≤ 1 - (137168/181416)^2)
    (h0 : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → z ≠ p → z ≠ q → w ≠ p → w ≠ q → 137168/181416 ≤ dist z w)
    (hadd : ∀ z ∈ T, z ∉ S → ∀ w ∈ T, z ≠ w → 137168/181416 ≤ dist z w)
    (z w : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ T) (hw : w ∈ T)
    (hb : 0 < dist z w ∧ dist z w ≤ 14/10) :
    let d : ℝ := 137168/181416
    let mark := fun (z : EuclideanSpace ℝ (Fin 3)) => if z = p then (1:ℕ) else if z = q then 2 else 0
    let edge := fun (j k : ℕ) (l : ℝ) =>
      (j = 0 ∨ k = 0) ∧
      (d ≤ l ∨ (j+k = 1 ∧ u*(2-l^2-u) ≤ 1-d^2) ∨
        (j+k = 2 ∧ (d-u)*(2-l^2-(d-u)) ≤ 1-d^2))
    edge (mark z) (mark w) (dist z w) := by
  intro d mark edge
  dsimp only [edge]
  have hzw : z ≠ w := by
    intro heq
    exact (ne_of_gt hb.1) (dist_eq_zero.mpr heq)
  have hunmarked : (z ≠ p ∧ z ≠ q) ∨ (w ≠ p ∧ w ≠ q) := by
    by_cases hzp : z = p
    · right
      constructor
      · intro hwp
        exact hzw (hzp.trans hwp.symm)
      · intro hwq
        exact hfar.not_ge (by simpa only [hzp, hwq] using hb.2)
    by_cases hzq : z = q
    · right
      constructor
      · intro hwp
        exact hfar.not_ge (by simpa only [hzq, hwp, dist_comm q p] using hb.2)
      · intro hwq
        exact hzw (hzq.trans hwq.symm)
    exact Or.inl ⟨hzp, hzq⟩
  constructor
  · rcases hunmarked with hz0 | hw0
    · exact Or.inl (by simp [mark, hz0.1, hz0.2])
    · exact Or.inr (by simp [mark, hw0.1, hw0.2])
  by_cases hlong : d ≤ dist z w
  · exact Or.inl hlong
  right
  have endpointMem (a b : EuclideanSpace ℝ (Fin 3)) (ha : a ∈ T) (hbT : b ∈ T)
      (hab : a ≠ b) (hshort : ¬ d ≤ dist a b) : a ∈ S := by
    by_cases hap : a = p
    · exact hap.symm ▸ hp
    by_cases haq : a = q
    · exact haq.symm ▸ hq
    by_contra h
    exact hshort (hadd a ha h b hbT hab)
  have hshortRev : ¬ d ≤ dist w z := by simpa only [dist_comm w z] using hlong
  have hzS := endpointMem z w hz hw hzw hlong
  have hwS := endpointMem w z hw hz hzw.symm hshortRev
  have classify (a b : EuclideanSpace ℝ (Fin 3)) (ha : a ∈ S) (hbS : b ∈ S)
      (hab : a ≠ b) (hb0 : b ≠ p ∧ b ≠ q) (hshort : ¬ d ≤ dist a b) :
      (mark a = 1 ∧ u*(2 - dist a b ^ 2 - u) ≤ 1 - d^2) ∨
      (mark a = 2 ∧ (d-u)*(2 - dist a b ^ 2 - (d-u)) ≤ 1 - d^2) := by
    by_cases hap : a = p
    · subst a
      exact Or.inl ⟨by simp [mark], h1 b hbS hb0.1⟩
    by_cases haq : a = q
    · subst a
      exact Or.inr ⟨by simp [mark, hap], h2 b hbS hb0.2⟩
    exact (hshort (h0 a ha b hbS hab hap haq hb0.1 hb0.2)).elim
  rcases hunmarked with hz0 | hw0
  · have hzmark : mark z = 0 := by simp [mark, hz0.1, hz0.2]
    simpa only [hzmark, zero_add, dist_comm w z] using
      classify w z hwS hzS hzw.symm hz0 hshortRev
  · have hwmark : mark w = 0 := by simp [mark, hw0.1, hw0.2]
    simpa only [hwmark, add_zero] using classify z w hzS hwS hzw hw0 hlong

end RoundCorners

namespace RoundCorners

open Finset
open scoped Classical

/- The 24 directions are distinct. Cover the rest of the
sphere, then sum the triangle estimates across the cover. -/
set_option maxHeartbeats 5000000 in
theorem twentyFour (geom : H1) (localBound : H2)
    (x : Fin 24 → EuclideanSpace ℝ (Fin 3))
    (hB : ∀ i, ‖x i‖ ≤ 181416)
    (hd : ∀ i j, i ≠ j → 137168 ≤ dist (x i) (x j))
    (hc : (univ.filter (fun i => ‖x i‖ < 181416)).card = 2)
    (hL : ∀ i, ‖x i‖ < 181416 → ‖x i‖ < 75471) : False := by
  obtain ⟨S,p,q,u,hS,huS,hp,hq,hfar,hlo,hhi,h1,h2,h0⟩ := FirstPair.initial x hB hd hc hL
  let d : ℝ := 137168/181416
  obtain ⟨T,hST,hT,hcover,hadd⟩ := SphereNet.saturate S huS d (by norm_num [d])
  have hn : 24 ≤ T.card := hS ▸ card_le_card hST
  have hne : p ≠ q := fun h => by rw [h, dist_self] at hfar; norm_num at hfar
  obtain ⟨k,v,r,s,a,g,θ,hsize,hv,hr,ha,hb,hh,hg,hθ,hs,ht⟩ := geom T hT hcover
  let mark := fun (z : EuclideanSpace ℝ (Fin 3)) => if z = p then (1:ℕ) else if z = q then 2 else 0
  let edge := fun (j k : ℕ) (l : ℝ) =>
      (j = 0 ∨ k = 0) ∧
      (d ≤ l ∨ (j+k = 1 ∧ u*(2-l^2-u) ≤ 1-d^2) ∨
        (j+k = 2 ∧ (d-u)*(2-l^2-(d-u)) ≤ 1-d^2))
  let gain := fun (l g : ℝ) =>
      let z := max g 0
      min (1/5) (min (85/100 * max (l-1) 0)
        (45/1000*z + 205/1000*z^2 + 55/1000 * max (z - 23/10 * max (10693/10000-l) 0) 0))
  let bonus := fun (m : ℕ) =>
      if m = 1 then 3750/100000 + 83/100 * (d/2-u)
      else if m = 2 then 3930/100000 + 83/100 * (u-d/2)
      else (0:ℝ)
  let adjust := fun (m : ℕ) (t : ℝ) =>
      t + bonus m * t +
        (if m = 1 then 4389/100000 * t
         else 5516/100000 - max (1141068/1000000 - t) 0 / (1021/100))
  let cost (i : Fin k) := adjust (mark (v i)) (θ i) + (gain (a i) (g i) - gain (a i) (-g i))
  have hmark (i : Fin k) : mark (v i) ≤ 2 := by
    dsimp only [mark]
    split_ifs <;> decide
  have hedge (i : Fin k) : edge (mark (v (r i))) (mark (v (r (r i)))) (a i) := by
    have hlen := hb i
    rw [ha i] at hlen ⊢
    exact shortEdge S T p q u hp hq hfar h1 h2 h0 hadd _ _ (hv _) (hv _) hlen
  let bound : ℝ := Real.pi + 28157/100000 + 3 * (5516/100000)
  have localSum (i : Fin k) : bound ≤ cost i + cost (r i) + cost (r (r i)) := by
    have he2 := hedge (r i)
    have he3 := hedge (r (r i))
    simp only [hr] at he2 he3
    have h := localBound u hlo hhi _ _ _ _ _ _ (hmark i) (hmark (r i)) (hmark (r (r i)))
      (hb i) (hb (r i)) (hb (r (r i))) (hedge i) he2 he3 (hh i)
    simp only [cost, hθ, hg, hr]
    exact h
  have hlower := rotations r cost bound localSum
  have hupper : (∑ i, cost i) ≤ T.card * (2 * Real.pi + 5 * (5516/100000)) +
      2 * Real.pi * (768/10000) := by
    unfold cost
    rw [sum_add_distrib]
    exact (add_le_of_nonpos_right (transfers s a g hs)).trans
      (totals T p q (hST hp) (hST hq) hne k u v θ hv ht)
  exact (not_lt_of_ge hlower) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hupper
    (by norm_num : (0:ℝ) ≤ 3)) (gap hn hsize))

end RoundCorners

theorem main : H1 → H2 → OMA.R_oeis_a084829_R1_H2_R1.H2 := by
  intro geom localBound m hlo hhi
  rcases (show m = 24 ∨ m = 25 by omega) with rfl | rfl
  · intro r B d L
    rintro ⟨x,hB,hd,hc,_,hL⟩
    apply RoundCorners.twentyFour geom localBound x
    · norm_num [B,r] at hB
      exact hB
    · norm_num [d,r] at hd
      exact hd
    · norm_num [B,r] at hc
      exact hc
    · norm_num [L,B,r] at hL
      exact fun i hi => (hL i hi).1
  · intro r B d L
    rintro ⟨x,hB,hd,hc,_,hL⟩
    apply OrbitTotal.twentyFive x
    · norm_num [B,r] at hB
      exact hB
    · norm_num [d,r] at hd
      exact hd
    · norm_num [B,r] at hc
      exact hc
    · norm_num [L,B,r] at hL
      exact fun i hi => (hL i hi).1

end OMA.R_oeis_a084829_R1_H2_R1_H2_R1
