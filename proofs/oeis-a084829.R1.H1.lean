import OMAReductions.R_oeis_a084829_R1
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort

-- Step oeis-a084829.R1.H1
-- Credit: @flash631
-- Source: https://oeis.org/A084829
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b20919cfb8f28c0cc08172438c73c50e637187d/reductions/oeis-a084829.R1.lean
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b20919cfb8f28c0cc08172438c73c50e637187d/reductions/oeis-a084829.R1.H1.R1.lean
-- Credit: @Zihanbubu
-- Source: https://github.com/adamtaheri/open-math-agents/blob/9d0da221e7c20a29b2012fe0733845265d40f89d/reductions/oeis-a084829.R2.lean
-- Credit: @adamtaheri
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a084829.R1.lean
-- Source: https://oeis.org/A084829. Parent thresholds from @para1lel.
-- Source: https://www.packomania.com/ssp/ssp.html
-- Source: https://www.hars.us/Papers/Tammes10-StudScientMath_21-1986.pdf
-- Source: https://arxiv.org/abs/math/0608426
-- Source: https://doi.org/10.1007/BF02921548
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6def83d0a28e36163d02fba6b1c6f4244d823bc1/reductions/oeis-a084829.R3.lean
-- Source: https://github.com/flash631/open-math-agents/blob/8d77f5f63606295554e4efc3f192eb162c0c070c/proofs/oeis-a084829.R3.H1.lean

/-!
For each count from two through twelve we find a pair of unit vectors
with a sufficiently large inner product. For ten we prove a continuous
bound using a pole, three marked contacts and seven angular trees.
The resulting chord bounds also settle the strict density records
through twelve in the original problem.

The integer layouts and comparison method are due to @para1lel.
We use the elementary and fourth-moment estimates of @Zihanbubu and
the three-point inequalities and contact lemmas of @adamtaheri as
adapted in R3. The seven-tree certificate of @flash631 is included
in full, with the geometric argument applied directly to real vectors.
-/

namespace SmallCodes
open Finset

-- Classical simplex, orthoplex and polynomial bounds for spherical codes.
-- Background: R. A. Rankin (1955); P. Delsarte, J. M. Goethals and
-- J. J. Seidel, Spherical codes and designs (1977). The quadratic
-- lift and all polynomial estimates used below are verified directly.
theorem centroid {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ∑ i, ∑ j, inner ℝ (x i) (x j) := by
  rw [sum_comm]
  simpa only [sum_inner, inner_sum] using
    (real_inner_self_nonneg (x := ∑ i, x i))

theorem simplex {m : ℕ} (hm : 2 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ -(1:ℝ)/(m-1) ≤ inner ℝ (x i) (x j) := by
  by_contra! bad
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have row (i : Fin m) : ∑ j, inner ℝ (x i) (x j) < 0 := by
    let S := (univ : Finset (Fin m)).erase i
    have c : S.card = m-1 := by simp [S]
    have ne : S.Nonempty := card_pos.mp (by rw [c]; omega)
    have h : ∑ j ∈ S, inner ℝ (x i) (x j) < ∑ _j ∈ S, -(1:ℝ)/(m-1) :=
      sum_lt_sum_of_nonempty ne fun j hj => bad i j (mem_erase.mp hj).1.symm
    have pos : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    rw [sum_const, nsmul_eq_mul, c, Nat.cast_sub (by omega), Nat.cast_one,
      mul_div_cancel₀ _ (sub_ne_zero.mpr pos.ne')] at h
    rw [← sum_erase_add _ _ (mem_univ i), real_inner_self_eq_norm_sq, hx]
    change (∑ j ∈ S, inner ℝ (x i) (x j)) + (1 : ℝ)^2 < 0
    linarith
  apply (centroid x).not_gt
  simpa using (sum_lt_sum_of_nonempty univ_nonempty fun i _ => row i)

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

set_option maxHeartbeats 1200000 in
/-- Frame bound by tensor centering, also used in dimension five. -/
theorem frame {m d : ℕ} (hd : (0:ℝ) < d) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, inner ℝ (x i) (x i) = 1) :
    (m:ℝ)^2 ≤ d * ∑ i, ∑ j, (inner ℝ (x i) (x j))^2 := by
  let B := fun i a b => x i a * x i b - (if a = b then 1/(d:ℝ) else 0)
  have dot (i j : Fin m) : ∑ a, x i a * x j a = inner ℝ (x i) (x j) := by
    simp [PiLp.inner_apply, mul_comm]
  have pair (i j : Fin m) :
      (∑ a, ∑ b, B i a b * B j a b) = (inner ℝ (x i) (x j))^2 - 1/d := by
    calc
      _ = ∑ a, ∑ b, ((x i a*x j a)*(x i b*x j b)
          - (if b = a then (x i a*x i b)/d else 0)
          - (if b = a then (x j a*x j b)/d else 0)
          + (if b = a then 1/(d:ℝ)^2 else 0)) := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        by_cases e : a = b
        · subst b; simp [B]; ring
        · simp [B,e,Ne.symm e]; ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq',
          mem_univ, if_true, ← sum_div, ← sum_mul, dot, hx, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  have pos : 0 ≤ ∑ i, ∑ j, ((inner ℝ (x i) (x j))^2 - 1/d) := by
    simp_rw [← pair]
    rw [show (∑ i, ∑ j, ∑ a, ∑ b, B i a b * B j a b) =
        ∑ a, ∑ b, ∑ i, ∑ j, B i a b * B j a b from by
      calc
        _ = ∑ i, ∑ a, ∑ b, ∑ j, B i a b * B j a b := by
          apply sum_congr rfl
          intro i _
          rw [sum_comm]
          apply sum_congr rfl
          intro a _
          rw [sum_comm]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro a _
          rw [sum_comm]]
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    simp_rw [← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at pos
  field_simp at pos
  nlinarith

set_option maxHeartbeats 2500000 in
/-- Use a quadratic map into the five-dimensional space of traceless forms.
The first two tensor bounds give second and fourth moments. The cross term
is a sum of squared norms, giving the third moment estimate. -/
theorem moments {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    let t := fun i j => inner ℝ (x i) (x j)
    (m:ℝ)^2 ≤ 3 * (∑ i, ∑ j, (t i j)^2) ∧
    (∑ i, ∑ j, t i j) ≤ 3 * (∑ i, ∑ j, (t i j)^3) ∧
    (m:ℝ)^2 ≤ 5 * (∑ i, ∑ j, (t i j)^4) := by
  intro t
  have unit (i : Fin m) : inner ℝ (x i) (x i) = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have s2 := frame (by norm_num : (0:ℝ) < (↑(3:ℕ):ℝ)) x unit
  norm_num only [Nat.cast_ofNat] at s2
  refine ⟨s2,?_⟩
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  let y : Fin m → EuclideanSpace ℝ (Fin 5) := fun i =>
    !₂[r*x i 0*x i 1, r*x i 1*x i 2, r*x i 2*x i 0,
       (r/2)*((x i 0)^2 - (x i 1)^2), ((x i 0)^2 + (x i 1)^2 - 2*(x i 2)^2)/2]
  have dot (i j : Fin m) : inner ℝ (y i) (y j) = (3*(t i j)^2 - 1)/2 := by
    have e : inner ℝ (y i) (y j) = (3*(t i j)^2 -
        inner ℝ (x i) (x i) * inner ℝ (x j) (x j))/2 := by
      simp only [t, PiLp.inner_apply]
      simp [y, Fin.sum_univ_succ]
      ring_nf
      simp only [hr]
      ring
    simpa only [unit, one_mul] using e
  have unit' (i : Fin m) : inner ℝ (y i) (y i) = 1 := by
    rw [dot]; unfold t; rw [unit]; norm_num
  have s4 := frame (by norm_num : (0:ℝ) < (↑(5:ℕ):ℝ)) y unit'
  have s3 : 0 ≤ ∑ i, ∑ j, inner ℝ (y i) (y j) * t i j := by
    have cross (i j : Fin m) :
        inner ℝ (y i) (y j) * t i j =
          ∑ a, inner ℝ ((y i a) • x i) ((y j a) • x j) := by
      rw [PiLp.inner_apply, sum_mul]
      apply sum_congr rfl
      intro a _
      simp [real_inner_smul_left, real_inner_smul_right, t, mul_assoc]
    simp_rw [cross]
    rw [show (∑ i, ∑ j, ∑ a, inner ℝ ((y i a) • x i) ((y j a) • x j)) =
        ∑ a, ∑ i, ∑ j, inner ℝ ((y i a) • x i) ((y j a) • x j) by
      rw [sum_comm (s := (univ : Finset (Fin 5)))]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]]
    exact sum_nonneg fun a _ => centroid (fun i => y i a • x i)
  have cube (i j : Fin m) : inner ℝ (y i) (y j) * t i j =
      (3 * (t i j)^3 - t i j) / 2 := by rw [dot]; ring
  have quartic (i j : Fin m) : (inner ℝ (y i) (y j))^2 =
      (9 * (t i j)^4 - 6 * (t i j)^2 + 1) / 4 := by rw [dot]; ring
  simp only [cube, ← sum_div, sum_sub_distrib, ← mul_sum] at s3
  simp only [quartic, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at s4
  change (m:ℝ)^2 ≤ 3 * (∑ i, ∑ j, (t i j)^2) at s2
  constructor <;> linarith only [s2,s3,s4]

set_option maxHeartbeats 1200000 in
theorem poly {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (s : ℝ) (hs : s ≤ 223/500)
    (gap : (9/2)*(1-s) < (m:ℝ) * (1/5 + (5/4 - 2*s)/3 - s/4))
    (pos : (0:ℝ) < m) :
    ∃ i j, i ≠ j ∧ s ≤ inner ℝ (x i) (x j) := by
  by_contra! bad
  let t := fun i j => inner ℝ (x i) (x j)
  let F := fun u : ℝ => (1+u)*(u+1/2)^2*(u-s)
  have u (i j : Fin m) : F (t i j) ≤ if j = i then (9/2)*(1-s) else 0 := by
    split_ifs with e
    · subst j
      simp only [F, t, real_inner_self_eq_norm_sq, hx]
      exact le_of_eq (by ring)
    · have h : |t i j| ≤ 1 := by
        simpa [t,hx] using abs_real_inner_le_norm (x i) (x j)
      have h' : 0 ≤ 1 + t i j := by linarith [(abs_le.mp h).1]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h' (sq_nonneg _))
        (sub_nonpos.mpr (bad i j (Ne.symm e)).le)
  have up : (∑ i, ∑ j, F (t i j)) ≤ (m:ℝ)*((9/2)*(1-s)) := by
    have v := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => u i j
    simpa using v
  have ex (z : ℝ) : F z = z^4 + (2-s)*z^3 + (5/4-2*s)*z^2 + (1/4-5*s/4)*z - s/4 := by
    unfold F
    ring
  simp only [ex, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at up
  obtain ⟨s2,s3,s4⟩ := moments x hx
  have s1 : 0 ≤ ∑ i, ∑ j, t i j := centroid x
  change (m:ℝ)^2 ≤ 3 * (∑ i, ∑ j, (t i j)^2) at s2
  change (∑ i, ∑ j, t i j) ≤ 3 * (∑ i, ∑ j, (t i j)^3) at s3
  change (m:ℝ)^2 ≤ 5 * (∑ i, ∑ j, (t i j)^4) at s4
  linarith only [up, mul_lt_mul_of_pos_left gap pos, s4,
    mul_le_mul_of_nonneg_left s3 (by linarith : 0 ≤ 2-s),
    mul_le_mul_of_nonneg_left s2 (by linarith : 0 ≤ 5/4-2*s),
    mul_nonneg (by linarith : 0 ≤ (2-s)/3 + (1/4-5*s/4)) s1]

theorem certificates : ∀ m : ℕ, 2 ≤ m → (m ≤ 6 ∨ m = 11 ∨ m = 12) →
    ∀ x : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) →
    ∃ i j, i ≠ j ∧
      (if m ≤ 4 then -(1 : ℝ) / (m-1) else if m ≤ 6 then 0
       else if m = 11 then 2/5 else 223/500) ≤ inner ℝ (x i) (x j) := by
  intro m hm ranges x hx
  by_cases h : m ≤ 4
  · simpa only [if_pos h] using simplex hm x hx
  by_cases q : m ≤ 6
  · simpa only [if_neg h, if_pos q] using orthoplex (by omega) x
  rcases ranges with h'|rfl|rfl
  · contradiction
  · norm_num
    exact poly x hx _ (by norm_num) (by norm_num) (by norm_num)
  · norm_num
    exact poly x hx _ (by norm_num) (by norm_num) (by norm_num)

theorem to_distance {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i, ‖x i‖ = 1) (s : ℝ) (u : ℕ)
    (h : ∃ i j, i ≠ j ∧ s ≤ inner ℝ (x i) (x j))
    (hc : (250000 - (u:ℝ))^2 * (2-2*s) ≤ (2 * (u:ℝ))^2) :
    ∃ i j, i ≠ j ∧ (250000 - (u:ℝ)) * dist (x i) (x j) ≤ 2 * (u:ℝ) := by
  obtain ⟨i,j,ne,hij⟩ := h
  refine ⟨i,j,ne,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, dist_eq_norm, norm_sub_sq_real, hx, hx]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : (1:ℝ)^2 -
    2 * inner ℝ (x i) (x j) + 1^2 ≤ 2 - 2*s) (sq_nonneg _)) hc


-- Three-point certificates by @adamtaheri following Bachoc and Vallentin.
-- Source: https://github.com/adamtaheri/open-math-agents/blob/9d0da221e7c20a29b2012fe0733845265d40f89d/reductions/oeis-a084829.R2.lean
-- Credit: @adamtaheri
section
open RealInnerProductSpace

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

/-- Reflect the pole onto the third coordinate axis and give it zero weight. -/
theorem anchorPos {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (i : Fin n) (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (k : ℕ)
    (hk : ∀ u v t : ℝ, ∀ z : ℂ, z.re = t - u*v →
      Complex.normSq z = (1-u^2)*(1-v^2) → K u v t = (z^k).re) :
    0 ≤ ∑ j ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i,
      w (inner ℝ (x i) (x j)) * w (inner ℝ (x i) (x l)) *
        K (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)) := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let R := (Submodule.span ℝ {x i - e}).orthogonal.reflection
  let y := fun j => R (x j)
  have pole : y i = e := Submodule.reflection_sub (by simp [hx, e])
  have hy (j) : ‖y j‖ = 1 := (R.norm_map _).trans (hx j)
  have ip (j l) : inner ℝ (y j) (y l) = inner ℝ (x j) (x l) := R.inner_map_map _ _
  have height (j) : y j 2 = inner ℝ (x i) (x j) := by
    rw [← ip i j, pole]
    simp [e, EuclideanSpace.inner_single_left]
  have restrictSum {F G : Fin n → ℝ} (hi : F i = 0)
      (agree : ∀ j, j ≠ i → F j = G j) :
      ∑ j, F j = ∑ j ∈ Finset.univ.erase i, G j := by
    calc
      _ = ∑ j ∈ Finset.univ.erase i, F j := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hi, sub_zero]
      _ = _ := Finset.sum_congr rfl fun j hj => agree j (Finset.mem_erase.mp hj).1
  let f := fun j => if j = i then 0 else w (inner ℝ (x i) (x j))
  refine (harmSum y k f).trans_eq ?_
  refine restrictSum (by simp [f]) fun j hj => ?_
  refine restrictSum (by simp [f]) fun l hl => ?_
  obtain ⟨ha,hb⟩ := harmXY (y j) (y l) (hy j) (hy l)
  rw [ip j l, height j, height l] at ha
  rw [height j, height l] at hb
  simp only [f, if_neg hj, if_neg hl, hk _ _ _ _ ha hb]
/-- Unfold a sum over distinct indices as an unrestricted sum with a mask. -/
private lemma tripleUnfold {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, F i j l) =
    ∑ i, ∑ j, ∑ l, if i ≠ j ∧ i ≠ l ∧ j ≠ l then F i j l else 0 := by
  simp_rw [← Finset.filter_ne, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j
  · rw [if_pos hij]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hil : i ≠ l <;> simp [hij, hil]
  · simp [hij]

lemma tripleSwap {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, F i j l) =
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, F i l j := by
  rw [tripleUnfold F, tripleUnfold (fun i j l => F i l j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [and_left_comm, ne_comm]

lemma tripleCycle {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, F i j l) =
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j, F j l i := by
  rw [tripleUnfold F, tripleUnfold (fun i j l => F j l i)]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [and_left_comm, and_comm, ne_comm]

private lemma tripleOne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((Finset.univ.erase i).card : ℝ) = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]

private lemma tripleTwo {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) (hj : j ∈ Finset.univ.erase i) :
    (((Finset.univ.erase i).erase j).card : ℝ) = n - 2 := by
  rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  norm_num
  ring

private lemma tripleErase {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s)
    (a : ℝ) (ha : ((s.erase i).card : ℝ) = a) (g : Fin n → ℝ) :
    (∑ j ∈ s.erase i, (a * g j + g i)) = a * ∑ j ∈ s, g j := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, ha, ← mul_add, Finset.sum_erase_add _ _ hi]

lemma tripleKernel {n : ℕ} (hn : 3 ≤ n) (F : Fin n → Fin n → Fin n → ℝ)
    (h : ∀ i, 0 ≤ ∑ j ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i, F i j l) :
    0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
      (((n:ℝ)-2)*F i j l + F i j j) := by
  have h2 : 0 ≤ (n:ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ n by omega))
  apply Finset.sum_nonneg
  intro i _
  refine (mul_nonneg h2 (h i)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact (tripleErase _ j hj _ (tripleTwo hn i j hj) (F i j)).symm

lemma triplePair {n : ℕ} (hn : 3 ≤ n) (F : Fin n → Fin n → ℝ)
    (h : 0 ≤ ∑ i, ∑ j, F i j) :
    0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ _l ∈ (Finset.univ.erase i).erase j,
      (((n:ℝ)-1)*F i j + F i i) := by
  have h2 : 0 ≤ (n:ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ n by omega))
  have h1 : 0 ≤ (n:ℝ) - 1 := by linarith only [h2]
  refine (mul_nonneg h2 (mul_nonneg h1 h)).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tripleErase _ i (Finset.mem_univ _) _ (tripleOne hn i) (F i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_const, nsmul_eq_mul, tripleTwo hn i j hj]

private lemma tripleNegative {n : ℕ} {s : Finset (Fin n)} {f : Fin n → ℝ}
    (hn : 0 < s.card) (hf : ∀ i ∈ s, f i < 0) : (∑ i ∈ s, f i) < 0 := by
  simpa using Finset.sum_lt_sum_of_nonempty (g := fun _ => (0:ℝ)) (Finset.card_pos.mp hn) hf

/-- Sum the six permutations over ordered triples of distinct indices. -/
lemma tripleFalse {n : ℕ} (hn : 3 ≤ n) (F : Fin n → Fin n → Fin n → ℝ)
    (h : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
      F i j l)
    (hs : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      F i j l + F j l i + F l i j + F i l j + F l j i + F j i l < 0) : False := by
  have hneg : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
      (F i j l + F j l i + F l i j + F i l j + F l j i + F j i l)) < 0 := by
    apply tripleNegative (by simp; omega)
    intro i hi
    apply tripleNegative (by
      rw [Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin]
      omega)
    intro j hj
    apply tripleNegative (by
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi,
        Finset.card_univ, Fintype.card_fin]
      omega)
    intro l hl
    obtain ⟨hlj,hli⟩ := Finset.mem_erase.mp hl
    exact hs i j l (Finset.mem_erase.mp hj).1.symm (Finset.mem_erase.mp hli).1.symm hlj.symm
  simp only [Finset.sum_add_distrib] at hneg
  rw [← tripleCycle (fun i j l => F j l i), ← tripleCycle F,
    ← tripleCycle (fun i j l => F j i l), ← tripleCycle (fun i j l => F i l j),
    ← tripleSwap F] at hneg
  linarith only [h,hneg]

/-- The Gram determinant of three distinct or coincident unit vectors is nonnegative. -/
private lemma gramThree (x y z : EuclideanSpace ℝ (Fin 3))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    let u := inner ℝ x y
    let v := inner ℝ x z
    let t := inner ℝ y z
    0 ≤ 1-u^2-v^2-t^2+2*u*v*t := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let R := (Submodule.span ℝ {x - e}).orthogonal.reflection
  have pole : R x = e := Submodule.reflection_sub (by simp [hx,e])
  have Y : R y 2 = inner ℝ x y := by
    rw [← R.inner_map_map x y, pole]
    simp [e,EuclideanSpace.inner_single_left]
  have Z : R z 2 = inner ℝ x z := by
    rw [← R.inner_map_map x z, pole]
    simp [e,EuclideanSpace.inner_single_left]
  obtain ⟨ha,hb⟩ := harmXY (R y) (R z) ((R.norm_map _).trans hy) ((R.norm_map _).trans hz)
  rw [R.inner_map_map, Y, Z] at ha
  rw [Y,Z,Complex.normSq_apply,ha] at hb
  dsimp only
  linarith only [hb, sq_nonneg (((⟨R y 0,R y 1⟩ : ℂ) * star (⟨R z 0,R z 1⟩ : ℂ)).im)]

private lemma weightedTriples {n : ℕ} (hn : 3 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (k : ℕ)
    (hk : ∀ u v t : ℝ, ∀ z : ℂ, z.re = t - u*v →
      Complex.normSq z = (1-u^2)*(1-v^2) → K u v t = (z^k).re) :
    0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
      (let u := inner ℝ (x i) (x j)
       let v := inner ℝ (x i) (x l)
       let t := inner ℝ (x j) (x l)
       ((n:ℝ)-2) * (w u * w v * K u v t) + w u * w u * K u u 1) := by
  refine (tripleKernel hn (fun i j l =>
    w (inner ℝ (x i) (x j)) * w (inner ℝ (x i) (x l)) *
    K (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)))
    (fun i => anchorPos x hx i w K k hk)).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_self_eq_norm_sq, hx,one_pow]

private lemma tripleTest {n : ℕ} (hn : 3 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (s : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hp : 0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
      F (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l)))
    (ht : ∀ u v t : ℝ, u < s → v < s → t < s → 0 ≤ 1-u^2-v^2-t^2+2*u*v*t →
      F u v t + F t u v + F v t u + F v u t + F t v u + F u t v < 0) :
    ∃ i j, i ≠ j ∧ s ≤ inner ℝ (x i) (x j) := by
  by_contra! h
  refine tripleFalse hn (fun i j l =>
    F (inner ℝ (x i) (x j)) (inner ℝ (x i) (x l)) (inner ℝ (x j) (x l))) hp ?_
  intro i j l ij il jl
  simp only [real_inner_comm (x i) (x j), real_inner_comm (x i) (x l), real_inner_comm (x j) (x l)]
  exact ht _ _ _ (h i j ij) (h i l il) (h j l jl) (gramThree _ _ _ (hx i) (hx j) (hx l))

private lemma azi0 (u v t : ℝ) (z : ℂ) (_h : z.re = t-u*v)
    (_g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    (1 : ℝ) = (z^0).re := by
  simp

private lemma azi1 (u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (_g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    ((t-u*v) : ℝ) = (z^1).re := by
  simp [h]

private lemma azi2 (u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    ((2*(t-u*v)^2 - (1-u^2)*(1-v^2)) : ℝ) = (z^2).re := by
  have h2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  simp only [h2, pow_zero, pow_one, Complex.one_re, h, g]
  ring

private lemma azi3 (u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    ((4*(t-u*v)^3 - 3*(t-u*v)*(1-u^2)*(1-v^2)) : ℝ) = (z^3).re := by
  have h2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have h3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  simp only [h3, h2, pow_zero, pow_one, Complex.one_re, h, g]
  ring

private lemma azi4 (u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    ((8*(t-u*v)^4 - 8*(t-u*v)^2*(1-u^2)*(1-v^2) + ((1-u^2)*(1-v^2))^2) : ℝ) = (z^4).re := by
  have h2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have h3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  have h4 : (z^4).re = 2*z.re*(z^3).re - Complex.normSq z*(z^2).re := harmStep z 2
  simp only [h4, h3, h2, pow_zero, pow_one, Complex.one_re, h, g]
  ring

private lemma azi5 (u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    ((16*(t-u*v)^5 - 20*(t-u*v)^3*(1-u^2)*(1-v^2) + 5*(t-u*v)*((1-u^2)*(1-v^2))^2) : ℝ) = (z^5).re := by
  have h2 : (z^2).re = 2*z.re*(z^1).re - Complex.normSq z*(z^0).re := harmStep z 0
  have h3 : (z^3).re = 2*z.re*(z^2).re - Complex.normSq z*(z^1).re := harmStep z 1
  have h4 : (z^4).re = 2*z.re*(z^3).re - Complex.normSq z*(z^2).re := harmStep z 2
  have h5 : (z^5).re = 2*z.re*(z^4).re - Complex.normSq z*(z^3).re := harmStep z 3
  simp only [h5, h4, h3, h2, pow_zero, pow_one, Complex.one_re, h, g]
  ring

/-- Change units so that all the polynomial checks below use integral
coefficients. The d^(2*k) factors are positive constants. -/
private lemma scaledSum {n : ℕ} (hn : 3 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (k : ℕ) (d : ℝ) (hd : 0 < d)
    (hk : ∀ u v t : ℝ, ∀ z : ℂ, z.re = t - u*v →
      Complex.normSq z = (1-u^2)*(1-v^2) → K (d*u) (d*v) (d*t) = d^(2*k)*(z^k).re) :
    0 ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase j,
      (let u := d * inner ℝ (x i) (x j)
       let v := d * inner ℝ (x i) (x l)
       let t := d * inner ℝ (x j) (x l)
       ((n:ℝ)-2) * (w u * w v * K u v t) + w u * w u * K u u d) := by
  have h := weightedTriples hn x hx (fun u => w (d*u))
    (fun u v t => K (d*u) (d*v) (d*t) / d^(2*k)) k (by
      intro u v t z hr hs
      rw [hk u v t z hr hs]
      field_simp)
  refine (mul_nonneg (show 0 ≤ d^(2*k) by positivity) h).trans_eq ?_
  simp only [Finset.mul_sum, mul_one]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  field_simp

/-- Two skew differences disappear under symmetrization. -/
private lemma skewCancel (F G H J : ℝ → ℝ → ℝ → ℝ) (s : ℝ)
    (hi : ∀ a b c, F (s-a) (s-b) (s-c) + G a b c =
      H a b c - H b a c + (J a b c - J a c b))
    (a b c : ℝ) (hp : 0 < G a b c) (hq : 0 < G a c b)
    (hr : 0 < G b a c) (ht : 0 < G b c a) (hu : 0 < G c a b) (hv : 0 < G c b a) :
    let u := s-a
    let v := s-b
    let t := s-c
    F u v t + F t u v + F v t u + F v u t + F t v u + F u t v < 0 := by
  dsimp only
  linarith only [hi a b c,hi a c b,hi b a c,hi b c a,hi c a b,hi c b a,hp,hq,hr,ht,hu,hv]

private lemma ck0 (d u v t : ℝ) (z : ℂ) (_h : z.re = t-u*v)
    (_g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    (1 : ℝ) = d^(2*0)*(z^0).re := by simp

private lemma ck1 (d u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    (let u := d*u
     let v := d*v
     let t := d*t
     ((d*t-u*v) : ℝ)) = d^(2*1)*(z^1).re := by
  rw [← azi1 u v t z h g]
  dsimp only
  ring

private lemma ck2 (d u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    (let u := d*u
     let v := d*v
     let t := d*t
     ((2*(d*t-u*v)^2 - (d^2-u^2)*(d^2-v^2)) : ℝ)) = d^(2*2)*(z^2).re := by
  rw [← azi2 u v t z h g]
  dsimp only
  ring

private lemma ck3 (d u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    (let u := d*u
     let v := d*v
     let t := d*t
     ((4*(d*t-u*v)^3 - 3*(d*t-u*v)*(d^2-u^2)*(d^2-v^2)) : ℝ)) = d^(2*3)*(z^3).re := by
  rw [← azi3 u v t z h g]
  dsimp only
  ring

private lemma ck4 (d u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    (let u := d*u
     let v := d*v
     let t := d*t
     ((8*(d*t-u*v)^4 - 8*(d*t-u*v)^2*(d^2-u^2)*(d^2-v^2) + ((d^2-u^2)*(d^2-v^2))^2) : ℝ)) = d^(2*4)*(z^4).re := by
  rw [← azi4 u v t z h g]
  dsimp only
  ring

private lemma ck5 (d u v t : ℝ) (z : ℂ) (h : z.re = t-u*v)
    (g : Complex.normSq z = (1-u^2)*(1-v^2)) :
    (let u := d*u
     let v := d*v
     let t := d*t
     ((16*(d*t-u*v)^5 - 20*(d*t-u*v)^3*(d^2-u^2)*(d^2-v^2) + 5*(d*t-u*v)*((d^2-u^2)*(d^2-v^2))^2) : ℝ)) = d^(2*5)*(z^5).re := by
  rw [← azi5 u v t z h g]
  dsimp only
  ring

/-!
For a pole and two other points, u and v denote the two heights
and t the mutual inner product of the other points. The weighted
kernel sum is nonnegative. Write a = s-u, b = s-v, c = s-t. For a
putative code of maximum inner product below s, these are positive.

After scaling the inner products to clear denominators,
the polynomials G below consist of squares with nonnegative weights
and a positive residual polynomial in a,b,c. To reduce the cost of
checking the identities for the larger codes, the nonsymmetric part
of F+G is written as two differences of polynomials H and J under
transpositions. Summing over all six permutations cancels them.
-/

set_option maxRecDepth 7000 in
set_option maxHeartbeats 100000000 in
theorem code7 (x : Fin 7 → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ 159/1000 ≤ inner ℝ (x i) (x j) := by
  let K0 := fun _u _v _t : ℝ => (1 : ℝ)
  let K1 := fun u v t : ℝ => ((t-u*v) : ℝ)
  let K2 := fun u v t : ℝ => ((2*(t-u*v)^2 - (1-u^2)*(1-v^2)) : ℝ)
  let w0 := fun u : ℝ => (1013 + 670*u - 4122*u^2 : ℝ)
  let w1 := fun u : ℝ => (- 652 + 4337*u : ℝ)
  let w2 := fun _u : ℝ => (1316 : ℝ)
  let F := fun u v t : ℝ =>
    ((7-2) * (w0 u * w0 v * K0 u v t) + w0 u * w0 u * K0 u u 1) +
    ((7-2) * (w1 u * w1 v * K1 u v t) + w1 u * w1 u * K1 u u 1) +
    ((7-2) * (w2 u * w2 v * K2 u v t) + w2 u * w2 u * K2 u u 1)
  have h0 := weightedTriples (n := 7) (by decide) x hx w0 K0 0 azi0
  have h1 := weightedTriples (n := 7) (by decide) x hx w1 K1 1 azi1
  have h2 := weightedTriples (n := 7) (by decide) x hx w2 K2 2 azi2
  refine tripleTest (by decide) x hx _ F ?_ ?_
  · refine (add_nonneg (add_nonneg h0 h1) h2).trans_eq ?_
    simp only [← Finset.sum_add_distrib, Nat.cast_ofNat]
    rfl
  intro u v t hu hv ht _hd
  let a := 159/1000-u
  let b := 159/1000-v
  let c := 159/1000-t
  have ha := show 0 < a from sub_pos.mpr hu
  have hb := show 0 < b from sub_pos.mpr hv
  have hc := show 0 < c from sub_pos.mpr ht

  let G := fun a b c : ℝ =>
    (17 - 24*c - 24*b - 24*a + 58*c^2 - 227*b*c + 58*b^2 - 227*a*c - 227*a*b + 58*a^2)^2 +
    (93*c - 108*b + 15*a - 39*c^2 + 35*b*c + 45*b^2 - 253*a*c + 218*a*b - 6*a^2)^2 +
    (- 71*c - 45*b + 116*a + 30*c^2 + 272*b*c + 19*b^2 - 106*a*c - 167*a*b - 49*a^2)^2 +
    a * (322 - 292*c - 292*b - 205*a)^2 +
    (42019301381710507/500000000000 + 5294442208101/62500000*a + 4513576699/50000*a*b + 3177105449/62500*a^2 +
      59014905*a*b*c + 4159789/50*a^2*b + 19390939/250*a^3 + 76586*a^2*b*c + 40751*a^2*b^2 + 77094*a^3*b + 69493*a^4)
  have pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)  :
      0 < G a b c  := by
    unfold G
    positivity
  have p0 := pos a b c ha hb hc
  have p1 := pos a c b ha hc hb
  have p2 := pos b a c hb ha hc
  have p3 := pos b c a hb hc ha
  have p4 := pos c a b hc ha hb
  have p5 := pos c b a hc hb ha
  have eq : F u v t + F t u v + F v t u + F v u t + F t v u + F u t v +
     (G a b c  +
      G a c b  +
      G b a c  +
      G b c a  +
      G c a b  +
      G c b a ) = 0 := by
    simp only [F, G, a, b, c, K0, K1, K2, w0, w1, w2]
    ring
  exact lt_of_lt_of_eq (lt_add_of_pos_right _ (add_pos (add_pos (add_pos (add_pos (add_pos p0 p1) p2) p3) p4) p5)) eq

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem code8 (x : Fin 8 → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ 49/200 ≤ inner ℝ (x i) (x j) := by
  let K0 := fun _u _v _t : ℝ => (1 : ℝ)
  let K1 := fun u v t : ℝ => ((200*t-u*v) : ℝ)
  let K2 := fun u v t : ℝ => ((2*(200*t-u*v)^2 - (200^2-u^2)*(200^2-v^2)) : ℝ)
  let K3 := fun u v t : ℝ => ((4*(200*t-u*v)^3 - 3*(200*t-u*v)*(200^2-u^2)*(200^2-v^2)) : ℝ)
  let K4 := fun u v t : ℝ => ((8*(200*t-u*v)^4 - 8*(200*t-u*v)^2*(200^2-u^2)*(200^2-v^2) + ((200^2-u^2)*(200^2-v^2))^2) : ℝ)
  let w0 := fun u : ℝ => (8638400000000 + 35456000000*u - 633920000*u^2 - 2496800*u^3 - 24660*u^4 : ℝ)
  let w1 := fun u : ℝ => (- 12216000000 + 120560000*u + 3148200*u^2 + 37345*u^3 : ℝ)
  let w2 := fun u : ℝ => (77080000000 - 305680000*u - 3009000*u^2 : ℝ)
  let w3 := fun u : ℝ => (430080000 - 1219800*u - 18105*u^2 : ℝ)
  let w4 := fun u : ℝ => (- 1555600 + 1691*u : ℝ)
  let w5 := fun _u : ℝ => (4503 : ℝ)
  let F (u v t : ℝ) : ℝ :=
    ((8-2) * (w0 u * w0 v * K0 u v t) + w0 u * w0 u * K0 u u 200) +
    ((8-2) * (w1 u * w1 v * K1 u v t) + w1 u * w1 u * K1 u u 200) +
    ((8-2) * (w2 u * w2 v * K1 u v t) + w2 u * w2 u * K1 u u 200) +
    ((8-2) * (w3 u * w3 v * K2 u v t) + w3 u * w3 u * K2 u u 200) +
    ((8-2) * (w4 u * w4 v * K3 u v t) + w4 u * w4 u * K3 u u 200) +
    ((8-2) * (w5 u * w5 v * K4 u v t) + w5 u * w5 u * K4 u u 200)
  have h0 := scaledSum (n := 8) (by decide) x hx w0 K0 0 200 (by norm_num) (ck0 200)
  have h1 := scaledSum (n := 8) (by decide) x hx w1 K1 1 200 (by norm_num) (ck1 200)
  have h2 := scaledSum (n := 8) (by decide) x hx w2 K1 1 200 (by norm_num) (ck1 200)
  have h3 := scaledSum (n := 8) (by decide) x hx w3 K2 2 200 (by norm_num) (ck2 200)
  have h4 := scaledSum (n := 8) (by decide) x hx w4 K3 3 200 (by norm_num) (ck3 200)
  have h5 := scaledSum (n := 8) (by decide) x hx w5 K4 4 200 (by norm_num) (ck4 200)
  refine tripleTest (by decide) x hx _ (fun u v t => F (200*u) (200*v) (200*t)) ?_ ?_
  · refine (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4) h5).trans_eq ?_
    simp only [← Finset.sum_add_distrib, Nat.cast_ofNat]
    rfl
  intro u v t hu hv ht _hd
  let G (a b c : ℝ) : ℝ :=
    ((((-56936000000)*c + ((-1078280000)*a*c + (-1619160000)*a*b)) + ((5607400*c^3 + 3809000*a*c^2) + (9370400*a*b^2 +
      2536600*a^2*c))) + ((6755200*a^2*b + ((-21007)*c^4 + 475*a*c^3)) + ((9428*a*b^2*c + (-4233)*a^2*c^2) + ((-51283)*a^2*b^2
      + 11132*a^3*b))))^2 +
    200*a * ((((-77736000000) + (-2031160000)*c) + ((-1547400000)*b + (893880000*a + 10285200*c^2))) + ((7538600*b*c + (13382000*b^2
      + 9759000*a*c)) + ((-2504000)*a^2 + ((-27812)*b^3 + (-49537)*a*c^2))))^2 +
    a*b * (((1429480000*b + (-1688680000)*a) + (2686000*c^2 + ((-7689200)*b*c + 6934800*a^2))) + ((2259*c^3 + (34930*b*c^2 +
      (-575)*b^2*c)) + (4462*b^3 + ((-4087)*a*c^2 + (-33849)*a*b^2))))^2 +
    (((((90514150753569437330904 + 389955506819612430432*a) + (23754901505019508512*a*b + (17717537984918399200*a^2 +
      44538426077988000*a*b*c))) + ((29602104350203136*a^2*b + 27044257370746688*a^3) + (820810394776000*a^2*b*c +
      (641282068091552*a^2*b^2 + 144164518445824*a^3*b)))) + (((80942466661904*a^4 + 2337172548000*a^2*b^2*c) +
      (4058007512000*a^3*b*c + (3187911846336*a^3*b^2 + 903010189056*a^4*b))) + ((1195930047232*a^5 + 2075280000*a^2*b^2*c^2)
      + (12985512000*a^3*b^2*c + (10734633312*a^3*b^3 + 3680320000*a^4*b*c))))) + ((((5791105984*a^4*b^2 + 3913920000*a^5*b) +
      (1502061216*a^6 + (8736800*a^3*b^2*c^2 + 9092800*a^3*b^3*c))) + ((14783600*a^4*b^2*c + 33437256*a^4*b^3) +
      (8210400*a^5*b*c + (28638000*a^5*b^2 + 2827200*a^6*b)))) + (((23068976*a^7 + 84304*a^3*b^3*c^2) + (71724*a^4*b^2*c^2 +
      (11269*a^4*b^3*c + 84854*a^4*b^4))) + ((30535*a^5*b^2*c + (31261*a^5*b^3 + 28219*a^6*b*c)) + (76165*a^6*b^2 +
      (47206*a^7*b + 30823*a^8))))))
  have pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)  :
      0 < G a b c  := by
    unfold G
    refine add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) ha.le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))) ?_
    positivity
  let H (a b c : ℝ) : ℝ :=
      (((((-2069823026102693670179328)*b + ((-46549147555058950116000)*b*c + 42041215229614188855808*b^2)) +
      (854799924099522240000*b*c^2 + ((-321411265820240076000)*b^2*c + 81276129096828735072*b^3))) +
      ((2313122185027587214432*a*b^2 + ((-2004286571328000000)*b*c^3 + (-464270489606880000)*b^2*c^2)) +
      (412640698043988000*b^3*c + ((-1539058884479848432)*b^4 + (-16181789492603148000)*a*b^2*c)))) +
      ((((-14462039943631210912)*a*b^3 + (2392109104000000*b^5 + 21161011562240000*a*b^2*c^2)) + (58007304244244000*a*b^3*c +
      (47617705950905472*a*b^4 + 31130629728076832*a^2*b^3))) + ((31442934760000*b^6 + (70239170160000*a*b^2*c^3 +
      44566476480000*a*b^3*c^2)) + ((-10267335040000)*a*b^4*c + ((-48095364960000)*a*b^5 + (-180996998036000)*a^2*b^3*c))))) +
      (((((-125773032072992)*a^2*b^4 + ((-235589303600)*b^7 + (-135050696800)*a*b^2*c^4)) + ((-540256412000)*a*b^3*c^3 +
      (32812444000*a*b^4*c^2 + (-56483072800)*a*b^5*c))) + (((-2827200)*a*b^6 + ((-62300294000)*a^2*b^3*c^2 +
      256412690400*a^2*b^4*c)) + ((-150426410800)*a^2*b^5 + (268446062472*a^3*b^4 + 441294049*b^8)))) +
      ((((-238294252)*a*b^2*c^5 + (1217507050*a*b^3*c^4 + (-20010184)*a*b^4*c^3)) + (312045945*a*b^5*c^2 + ((-28219)*a*b^6*c +
      (-47206)*a*b^7))) + (((-148229732)*a^2*b^3*c^3 + ((-434233602)*a^2*b^4*c^2 + (-217832968)*a^2*b^5*c)) +
      ((-123997589)*a^2*b^6 + ((-200481477)*a^3*b^4*c + 1141733451*a^3*b^5)))))
  let J (a b c : ℝ) : ℝ :=
      ((((5639503726662255033948000*c + (58486694587466329120000*c^2 + (-29940593606117900232000)*a*c)) +
      ((-646886931803328000000)*c^3 + (2337695814599044480000*a*c^2 + (-1672518101560480152000)*a^2*c))) +
      ((918748438400000000*c^4 + ((-12798666323456000000)*a*c^3 + (-16379648459611520000)*a*b*c^2)) +
      ((-2765719988813760000)*a^2*c^2 + (6349041220087976000*a^3*c + 2392109104000000*c^5)))) + (((9010284064000000*a*c^4 +
      (43452313392000000*a*b*c^3 + 72664019024000000*a^2*c^3)) + (7978475868480000*a^2*b*c^2 + ((-14436423640000000)*a^3*c^2 +
      (-9774614400000000)*a^4*c))) + ((31442934760000*c^6 + (88020029120000*a*c^5 + 75241984240000*a*b*c^4)) +
      ((-161867604280000)*a^2*c^4 + ((-12546122400000)*a^2*b*c^3 + (-164920095920000)*a^3*c^3))))) +
      ((((160792414560000*a^3*b*c^2 + (56050598760000*a^4*c^2 + (-235589303600)*c^7)) + ((-154704296000)*a*c^6 +
      (12135348000*a*b*c^5 + (-150426410800)*a^2*c^5))) + (((-440819033600)*a^2*b*c^4 + ((-431552683600)*a^2*b^2*c^3 +
      460945649800*a^3*c^4)) + ((-377664392000)*a^3*b*c^3 + ((-21474855600)*a^4*c^3 + 3741441600*a^4*b*c^2)))) +
      (((441294049*c^8 + ((-19956650)*a*c^7 + 5103081*a*b*c^6)) + (178070887*a^2*c^6 + ((-256759318)*a^2*b*c^5 +
      1878042742*a^2*b^2*c^4))) + (((-4021350)*a^3*c^5 + (766510771*a^3*b*c^4 + (-276766030)*a^3*b^2*c^3)) + (17918289*a^4*c^4
      + ((-9434784)*a^4*b*c^3 + 217802433*a^5*b*c^2)))))
  have ident (a b c : ℝ) :
      F (49-a) (49-b) (49-c) + G a b c  =
        H a b c - H b a c + (J a b c - J a c b) := by
    dsimp only [F, G, H, J, K0, K1, K2, K3, K4, w0, w1, w2, w3, w4, w5]
    clear * - a b c
    grobner
  let a := 49-200*u
  let b := 49-200*v
  let c := 49-200*t
  have ha : 0 < a := by unfold a; linarith only [hu]
  have hb : 0 < b := by unfold b; linarith only [hv]
  have hc : 0 < c := by unfold c; linarith only [ht]
  have p0 := pos a b c ha hb hc
  have p1 := pos a c b ha hc hb
  have p2 := pos b a c hb ha hc
  have p3 := pos b c a hb hc ha
  have p4 := pos c a b hc ha hb
  have p5 := pos c b a hc hb ha
  have h := skewCancel F G H J 49 ident a b c p0 p1 p2 p3 p4 p5
  dsimp only at h
  rw [show 49-a = 200*u by unfold a; ring, show 49-b = 200*v by unfold b; ring,
    show 49-c = 200*t by unfold c; ring] at h
  exact h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem code9 (x : Fin 9 → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ 8/25 ≤ inner ℝ (x i) (x j) := by
  let K0 := fun _u _v _t : ℝ => (1 : ℝ)
  let K1 := fun u v t : ℝ => ((25*t-u*v) : ℝ)
  let K2 := fun u v t : ℝ => ((2*(25*t-u*v)^2 - (25^2-u^2)*(25^2-v^2)) : ℝ)
  let w0 := fun u : ℝ => (14463281250 - 418875000*u - 91644375*u^2 + 5679825*u^3 + 224407*u^4 : ℝ)
  let w1 := fun u : ℝ => (- 7539843750 - 157328125*u + 55164375*u^2 + 828175*u^3 : ℝ)
  let w2 := fun u : ℝ => (- 2746875000 - 877984375*u + 19375*u^2 : ℝ)
  let w3 := fun u : ℝ => (621359375 + 70122500*u - 3434375*u^2 - 257962*u^3 : ℝ)
  let w4 := fun u : ℝ => (- 146421875 + 43588750*u - 3200700*u^2 : ℝ)
  let w5 := fun u : ℝ => (7662500 + 2160850*u - 103915*u^2 : ℝ)
  let w6 := fun u : ℝ => (- 33096250 - 359025*u : ℝ)
  let F (u v t : ℝ) : ℝ :=
    ((9-2) * (w0 u * w0 v * K0 u v t) + w0 u * w0 u * K0 u u 25) +
    ((9-2) * (w1 u * w1 v * K0 u v t) + w1 u * w1 u * K0 u u 25) +
    ((9-2) * (w2 u * w2 v * K0 u v t) + w2 u * w2 u * K0 u u 25) +
    ((9-2) * (w3 u * w3 v * K1 u v t) + w3 u * w3 u * K1 u u 25) +
    ((9-2) * (w4 u * w4 v * K1 u v t) + w4 u * w4 u * K1 u u 25) +
    ((9-2) * (w5 u * w5 v * K2 u v t) + w5 u * w5 u * K2 u u 25) +
    ((9-2) * (w6 u * w6 v * K2 u v t) + w6 u * w6 u * K2 u u 25)
  have h0 := scaledSum (n := 9) (by decide) x hx w0 K0 0 25 (by norm_num) (ck0 25)
  have h1 := scaledSum (n := 9) (by decide) x hx w1 K0 0 25 (by norm_num) (ck0 25)
  have h2 := scaledSum (n := 9) (by decide) x hx w2 K0 0 25 (by norm_num) (ck0 25)
  have h3 := scaledSum (n := 9) (by decide) x hx w3 K1 1 25 (by norm_num) (ck1 25)
  have h4 := scaledSum (n := 9) (by decide) x hx w4 K1 1 25 (by norm_num) (ck1 25)
  have h5 := scaledSum (n := 9) (by decide) x hx w5 K2 2 25 (by norm_num) (ck2 25)
  have h6 := scaledSum (n := 9) (by decide) x hx w6 K2 2 25 (by norm_num) (ck2 25)
  refine tripleTest (by decide) x hx _ (fun u v t => F (25*u) (25*v) (25*t)) ?_ ?_
  · refine (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3) h4) h5) h6).trans_eq ?_
    simp only [← Finset.sum_add_distrib, Nat.cast_ofNat]
    rfl
  intro u v t hu hv ht hd
  let G (a b c d : ℝ) : ℝ :=
    ((((-75946250)*a*c + 1959075*a*c^2) + ((-3327800)*a*b*c + (3422575*a^2*c + 1872300*a^3))) + (((-92126)*a^2*c^2 +
      151721*a^2*b*c) + ((-35465)*a^2*b^2 + (37206*a^3*b + (-73397)*a^4))))^2 +
    25*a * ((((-2241234375) + (35411250*c + 102558125*b)) + (270290000*a + ((-4335700)*b*c + (-8745325)*b^2))) + (((-3809925)*a*c +
      ((-9737350)*a^2 + 206119*b^2*c)) + (182655*b^3 + (95429*a^2*c + 101636*a^3))))^2 +
    a*b * (((((-5813546875) + 154945625*c) + (352843750*b + (-6768350)*b^2)) + ((5578350*a*c + 2267775*a*b) + (2820900*a^2 +
      (-123959)*c^3))) + ((((-198431)*b*c^2 + 107532*b^2*c) + (67122*b^3 + (-258811)*a*b*c)) + (((-86208)*a*b^2 +
      (-121778)*a^2*c) + ((-138134)*a^2*b + 30917*a^3))))^2 +
    a*d * (- 3860275*b + 326590*b*c + 94182*b^2 + 68091*a*b)^2 +
    (((((93446347501952510 + 4928509321801465*a) + (276599108291360*a*b + (117553226139385*a^2 + 6255524046550*a*b*c))) +
      ((32491812499440*a^2*b + 6979572313780*a^3) + (233510182925*a^2*b*c + (392474111190*a^2*b^2 + 368070103780*a^3*b)))) +
      (((122859664905*a^4 + 7152201280*a^2*b^2*c) + (11902867010*a^3*b*c + (11961091815*a^3*b^2 + 19638996084*a^4*b))) +
      ((14259571660*a^5 + 131904940*a^2*b^2*c^2) + (185583880*a^3*b^2*c + (885200475*a^3*b^3 + 236578402*a^4*b*c))))) +
      ((((333177132*a^4*b^2 + 470577022*a^5*b) + (520645890*a^6 + (4865705*a^3*b^2*c^2 + 13364790*a^3*b^3*c))) +
      ((5287191*a^4*b^2*c + 14025035*a^4*b^3) + (15355966*a^5*b*c + (15093416*a^5*b^2 + 8644025*a^6*b)))) + (((10395870*a^7 +
      477849*a^3*b^3*c^2) + (993147*a^4*b^2*c^2 + (971177*a^4*b^3*c + 1052397*a^4*b^4))) + ((473372*a^5*b^2*c +
      (446528*a^5*b^3 + 393837*a^6*b*c)) + (404818*a^6*b^2 + (393791*a^7*b + 444961*a^8))))))
  have pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {d : ℝ} (hd : 0 ≤ d) :
      0 < G a b c d := by
    unfold G
    refine add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) ha.le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg ha.le hd) (sq_nonneg _))) ?_
    positivity
  let H (a b c : ℝ) : ℝ :=
      (((((-228605277655792533930)*b + (-12012347378416940450)*b*c) + (26274434848481335040*b^2 + ((-192764145145687500)*b*c^2
      + 1701839212504979275*b^2*c))) + (((-1076780778269908670)*b^3 + (-4366215310854555870)*a*b^2) +
      ((-16638243712125000)*b^2*c^2 + ((-26841398266063850)*b^3*c + 17080087762831310*b^4)))) + (((92663629960641725*a*b^2*c +
      174577903633171385*a*b^3) + (3800528172008525*a*b^2*c^2 + ((-1718436743107360)*a*b^3*c + (-3187616073472754)*a*b^4))) +
      (((-1291373491679154)*a^2*b^3 + ((-56920187185550)*a*b^2*c^3 + (-127810766716080)*a*b^3*c^2)) + ((-907326889652)*a*b^4*c
      + (33899979967978*a*b^5 + (-37199521942592)*a^2*b^3*c))))) + (((((-42865788760229)*a^2*b^4 + (-2666525702500)*a*b^2*c^4)
      + (1846627275900*a*b^3*c^3 + (1844229821285*a*b^4*c^2 + (-969216110166)*a*b^5*c))) + (((-296295379875)*a*b^6 +
      (6243069248040*a^2*b^3*c^2 + 2364329317728*a^2*b^4*c)) + (1292683678584*a^2*b^5 + (1422199533714*a^3*b^4 +
      49194616658*a*b^2*c^5)))) + (((12715743385*a*b^3*c^4 + (-59316116580)*a*b^4*c^3) + ((-15075040140)*a*b^5*c^2 +
      (29801359489*a*b^6*c + 4505362884*a*b^7))) + (((-89237290174)*a^2*b^3*c^3 + ((-80319941630)*a^2*b^4*c^2 +
      (-21829942786)*a^2*b^5*c)) + ((-11572906752)*a^2*b^6 + (15822456309*a^3*b^4*c + (-11111841432)*a^3*b^5)))))
  let J (a b c : ℝ) : ℝ :=
      (((((-275733310145685802550)*c + 14250016208663375000*c^2) + ((-27992940294919818400)*a*c +
      (-354179374627312500)*a*c^2)) + ((4309190506943552300*a^2*c + 19631250229234375*a*b*c^2) + ((-34254364868000000)*a^2*c^2
      + ((-133106552462596450)*a^3*c + 1441282914156250*a*b*c^3)))) + ((((-297568799437500)*a^2*c^3 +
      7313613035383525*a^2*b*c^2) + (11987748265625*a^3*c^2 + 3040168442937500*a^4*c)) + (((-38413809458750)*a*b*c^4 +
      3837974855625*a^2*c^4) + ((-69959006755550)*a^2*b*c^3 + (27403410691250*a^3*c^3 + (-200942862563580)*a^3*b*c^2))))) +
      ((((871105234375*a^4*c^2 + (-41857927355000)*a^5*c) + ((-4049499077800)*a^2*b*c^4 + (-2181372915050)*a^2*b^2*c^3)) +
      (((-360963486900)*a^3*c^4 + 2354894831450*a^3*b*c^3) + ((-630616288900)*a^4*c^3 + (1669920900735*a^4*b*c^2 +
      (-404888124125)*a^5*c^2)))) + ((((-17462382350)*a^6*c + 15365833681*a*b*c^6) + (49194616658*a^2*b*c^5 +
      (64163905498*a^2*b^2*c^4 + 42906701589*a^3*b*c^4))) + (((-6662324526)*a^3*b^2*c^3 + 8487199876*a^4*c^4) +
      ((-94935895078)*a^4*b*c^3 + ((-7100438768)*a^5*b*c^2 + 13523544044*a^6*c^2)))))
  let R (a b c : ℝ) : ℝ := (15625-25*(8-a)^2-25*(8-b)^2-25*(8-c)^2+2*(8-a)*(8-b)*(8-c))
  have ident (a b c : ℝ) :
      F (8-a) (8-b) (8-c) + G a b c (R a b c) =
        H a b c - H b a c + (J a b c - J a c b) := by
    dsimp only [F, G, H, J, K0, K1, K2, w0, w1, w2, w3, w4, w5, w6, R]
    clear * - a b c
    grobner
  let a := 8-25*u
  let b := 8-25*v
  let c := 8-25*t
  have ha : 0 < a := by unfold a; linarith only [hu]
  have hb : 0 < b := by unfold b; linarith only [hv]
  have hc : 0 < c := by unfold c; linarith only [ht]
  have hr : 0 ≤ R a b c := by
    unfold R a b c
    linarith only [hd]
  have p0 := pos a b c ha hb hc hr
  have p1 := pos a c b ha hc hb (show 0 ≤ R a c b from hr.trans_eq (by unfold R; ring))
  have p2 := pos b a c hb ha hc (show 0 ≤ R b a c from hr.trans_eq (by unfold R; ring))
  have p3 := pos b c a hb hc ha (show 0 ≤ R b c a from hr.trans_eq (by unfold R; ring))
  have p4 := pos c a b hc ha hb (show 0 ≤ R c a b from hr.trans_eq (by unfold R; ring))
  have p5 := pos c b a hc hb ha (show 0 ≤ R c b a from hr.trans_eq (by unfold R; ring))
  have h := skewCancel F (fun a b c => G a b c (R a b c)) H J 8 ident a b c p0 p1 p2 p3 p4 p5
  dsimp only at h
  rw [show 8-a = 25*u by unfold a; ring, show 8-b = 25*v by unfold b; ring,
    show 8-c = 25*t by unfold c; ring] at h
  exact h

end

/-- Seven or more unit vectors force a positive off-diagonal entry. -/
lemma positivePair {m : ℕ} (hm : 7 ≤ m) (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ 0 < inner ℝ (x i) (x j) := by
  by_contra! bad
  have h (i j : Fin m) :
      (inner ℝ (x i) (x j))^2 + inner ℝ (x i) (x j) ≤
      (if j = i then (2 : ℝ) else 0) := by
    split_ifs with e
    · subst j
      norm_num [real_inner_self_eq_norm_sq, hx]
    · have a : |inner ℝ (x i) (x j)| ≤ 1 := by
        simpa [hx] using abs_real_inner_le_norm (x i) (x j)
      have b : 0 ≤ inner ℝ (x i) (x j) + 1 := by linarith [(abs_le.mp a).1]
      linarith only [mul_nonpos_of_nonpos_of_nonneg (bad i j (Ne.symm e)) b]
  have bd := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  simp [sum_add_distrib] at bd
  have f := frame (d := 3) (by norm_num) x (by intro i; simp [hx])
  norm_num at f
  have h₇ : (7 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [f, centroid x, bd, h₇, sq_nonneg ((m:ℝ) - 7)]

/-- First minimize the largest off-diagonal inner product, then the
number of ordered pairs attaining it. The second minimization only
uses the well-ordering of the natural numbers. -/
theorem minCode {m : ℕ} {s : ℝ} (hs : 0 < s)
    (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i, ‖x i‖ = 1) (hd : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ s)
    (low : ∀ y : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖y i‖ = 1) →
      ∃ i j, i ≠ j ∧ 0 < inner ℝ (y i) (y j)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ ∃ y : Fin m → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖y i‖ = 1) ∧ (∀ i j, i ≠ j → inner ℝ (y i) (y j) ≤ t) ∧
      (∃ i j, i ≠ j ∧ inner ℝ (y i) (y j) = t) ∧
      ∀ z : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖z i‖ = 1) →
        (∀ i j, i ≠ j → inner ℝ (z i) (z j) ≤ t) →
        (Finset.univ.filter fun p : Fin m × Fin m =>
          p.1 ≠ p.2 ∧ inner ℝ (y p.1) (y p.2) = t).card ≤
        (Finset.univ.filter fun p : Fin m × Fin m =>
          p.1 ≠ p.2 ∧ inner ℝ (z p.1) (z p.2) = t).card := by
  classical
  let W : Set (Fin m → EuclideanSpace ℝ (Fin 3)) := {z | ∀ i, ‖z i‖ = 1}
  have hcompact : IsCompact W := by
    have he : W = Set.univ.pi (fun _ : Fin m =>
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      ext z
      simp [W, Set.mem_pi]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_sphere _ _
  let P := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2
  have hP : P.Nonempty := by
    obtain ⟨i, j, hij, _⟩ := low x hx
    exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  let g := fun (p : Fin m × Fin m) (z : Fin m → EuclideanSpace ℝ (Fin 3)) =>
    inner ℝ (z p.1) (z p.2)
  let f := fun z => P.sup' hP (fun p => g p z)
  have hcont : Continuous f :=
    Continuous.finset_sup'_apply (f := g) hP fun p _ =>
      (continuous_apply p.1).inner (continuous_apply p.2)
  have hle (z : Fin m → EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
      f z ≤ u ↔ ∀ i j, i ≠ j → inner ℝ (z i) (z j) ≤ u := by
    dsimp only [f]
    rw [Finset.sup'_le_iff]
    constructor
    · intro h i j hij
      exact h (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    · intro h p hp
      exact h p.1 p.2 (Finset.mem_filter.mp hp).2
  obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn ⟨x, hx⟩ hcont.continuousOn
  let t := f w
  have ht : 0 < t := by
    obtain ⟨i, j, hij, hij'⟩ := low w hw
    exact hij'.trans_le ((hle w t).mp le_rfl i j hij)
  have hts : t ≤ s := by
    have hbound : max 0 t ≤ s :=
      max_le hs.le ((hmin (show x ∈ W from hx)).trans ((hle x s).mpr hd))
    rwa [max_eq_right ht.le] at hbound
  let count := fun z : Fin m → EuclideanSpace ℝ (Fin 3) =>
    (Finset.univ.filter fun p : Fin m × Fin m =>
      p.1 ≠ p.2 ∧ inner ℝ (z p.1) (z p.2) = t).card
  let R := fun k : ℕ => ∃ z ∈ W, f z = t ∧ count z = k
  have hR : ∃ k, R k := ⟨count w, w, hw, rfl, rfl⟩
  obtain ⟨y, hy, hyt, hyk⟩ := Nat.find_spec hR
  refine ⟨t, ht, hts, y, hy, (hle y t).mp hyt.le, ?_, ?_⟩
  · obtain ⟨p, hp, hp'⟩ := Finset.exists_mem_eq_sup' hP (fun p => g p y)
    exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, hp'.symm.trans hyt⟩
  intro z hz hzt
  have he : f z = t := le_antisymm ((hle z t).mpr hzt) (hmin (show z ∈ W from hz))
  change count y ≤ count z
  rw [hyk]
  exact Nat.find_min' hR (show R (count z) from ⟨z, hz, he, rfl⟩)

open Filter Topology in
/-- A nonzero tangent direction with nonpositive derivatives at every contact
breaks all contacts after normalization, provided the inner product bound is positive. -/
theorem spherePush {m : ℕ} {s : ℝ} (hs : 0 < s)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (hd : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ s) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) (ho : inner ℝ (x i) v = 0)
    (ht : ∀ j, i ≠ j → inner ℝ (x i) (x j) = s → inner ℝ (x j) v ≤ 0) :
    ∃ z : Fin m → EuclideanSpace ℝ (Fin 3), (∀ k, ‖z k‖ = 1) ∧
      (∀ k l, k ≠ l → inner ℝ (z k) (z l) ≤ s) ∧
      (∀ j, i ≠ j → inner ℝ (z i) (z j) < s) ∧ ∀ k, k ≠ i → z k = x k := by
  -- A short unnormalized step preserves every inner product bound.
  have path : Continuous (fun t : ℝ => x i + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  have safe : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, i ≠ j → inner ℝ (x i + t • v) (x j) ≤ s := by
    refine eventually_all.mpr fun j => ?_
    by_cases hij : i ≠ j
    · rcases (hd i j hij).lt_or_eq with gap | touch
      · have stable : ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (x i + t • v) (x j) < s :=
          (path.inner (𝕜 := ℝ) continuous_const).continuousAt.eventually_lt
            continuousAt_const (by simpa using gap)
        exact eventually_nhdsWithin_of_eventually_nhds (stable.mono fun _ h _ => h.le)
      · refine pos.mono fun t pt _ => ?_
        rw [inner_add_left, touch, real_inner_smul_left, real_inner_comm (x j) v]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pt.le (ht j hij touch))
    · exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨ε,hε,hstep⟩ := (pos.and safe).exists
  -- Orthogonality makes the new length strictly greater than one.
  let u := x i + ε • v
  have hu : 1 < ‖u‖ := by
    apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
    unfold u
    rw [norm_add_sq_real, hx i, real_inner_smul_right, ho]
    have quad := sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero hε.ne' hv))
    linarith only [quad]
  have hp : 0 < ‖u‖ := zero_lt_one.trans hu
  let z := Function.update x i (‖u‖⁻¹ • u)
  have move : z i = ‖u‖⁻¹ • u := Function.update_self _ _ _
  have fixed (j) (hj : j ≠ i) : z j = x j := Function.update_of_ne hj _ _
  have strict (j) (hj : i ≠ j) : inner ℝ (z i) (z j) < s := by
    rw [move, fixed j hj.symm, real_inner_smul_left, inv_mul_lt_iff₀ hp]
    exact (hstep j hj).trans_lt (lt_mul_of_one_lt_left hs hu)
  refine ⟨z,?_,?_,strict,fixed⟩
  · intro k
    by_cases h : k = i
    · rw [h, move, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
        inv_mul_cancel₀ hp.ne']
    · rw [fixed k h, hx]
  · intro k l hkl
    by_cases hk : k = i
    · subst k
      exact (strict l hkl).le
    by_cases hl : l = i
    · subst l
      rw [real_inner_comm]
      exact (strict k hkl.symm).le
    rw [fixed k hk, fixed l hl]
    exact hd k l hkl


/-- At a contact the tangent contact directions block motion to either side. -/
lemma blockedPole {m : ℕ} (hm : 7 ≤ m) {s : ℝ} (hs : 0 < s)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (hd : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ ∃ y : Fin m → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖y i‖ = 1) ∧ (∀ i j, i ≠ j → inner ℝ (y i) (y j) ≤ t) ∧
      (∃ i j, i ≠ j ∧ inner ℝ (y i) (y j) = t) ∧
      ∀ i, (∃ j, i ≠ j ∧ inner ℝ (y i) (y j) = t) →
        ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → inner ℝ (y i) v = 0 →
          ∃ k, i ≠ k ∧ inner ℝ (y i) (y k) = t ∧ 0 < inner ℝ (y k) v := by
  obtain ⟨t,ht,hu,y,hy,hd',hc,hmin⟩ := minCode hs x hx hd (positivePair hm)
  refine ⟨t,ht,hu,y,hy,hd',hc,?_⟩
  rintro p ⟨q,hpq,hc'⟩ v hv ho
  by_contra! h
  obtain ⟨z,hz,hzd,hzi,hfix⟩ := spherePush ht y hy hd' p v hv ho h
  apply (hmin z hz hzd).not_gt
  apply Finset.card_lt_card
  constructor
  · intro r hr
    obtain ⟨r,u⟩ := r
    obtain ⟨_,hne,hr⟩ := Finset.mem_filter.mp hr
    have h1 : r ≠ p := by
      rintro rfl
      exact (hzi u hne).ne hr
    have h2 : u ≠ p := by
      rintro rfl
      rw [real_inner_comm] at hr
      exact (hzi r hne.symm).ne hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,by rwa [hfix r h1,hfix u h2] at hr⟩
  · intro hsub
    have hm' := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (p,q),hpq,hc'⟩)
    exact (hzi q hpq).ne (Finset.mem_filter.mp hm').2.2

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

/-- Send the pole to the last standard basis vector and a second point to its zero meridian. -/
lemma makeNorth {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (i j : Fin m)
    (hi : ‖x i‖ = 1) :
    ∃ z : Fin m → EuclideanSpace ℝ (Fin 3),
      (∀ j, ‖z j‖ = ‖x j‖) ∧ (∀ j k, inner ℝ (z j) (z k) = inner ℝ (x j) (x k)) ∧
      (∀ k, z k 2 = inner ℝ (x i) (x k)) ∧ z j 1 = 0 := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let A := (Submodule.span ℝ ({x i - e} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ.reflection
  have he : A (x i) = e := Submodule.reflection_sub (by simp [hi,e])
  obtain ⟨v,hv,h₁,h₂⟩ := twoNormal e (A (x j))
  let u := NormedSpace.normalize v
  let b : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let B := (Submodule.span ℝ ({u - b} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ.reflection
  have hb : B u = b := Submodule.reflection_sub (by simp [u, b, NormedSpace.norm_normalize hv])
  have ne : inner ℝ e u = 0 := by
    change inner ℝ e (‖v‖⁻¹ • v) = 0
    rw [real_inner_smul_right,h₁,mul_zero]
  have fix : B e = e := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, ne]
    simp [e,b,EuclideanSpace.inner_single_left]
  refine ⟨fun k => B (A (x k)), fun k => by simp, fun k l => by simp, ?_, ?_⟩
  · intro k
    change B (A (x k)) 2 = _
    rw [← A.inner_map_map (x i) (x k), he, ← B.inner_map_map e (A (x k)), fix]
    simp [e, EuclideanSpace.inner_single_left]
  · have hz : inner ℝ (A (x j)) u = 0 := by
      change inner ℝ (A (x j)) (‖v‖⁻¹ • v) = 0
      rw [real_inner_smul_right,h₂,mul_zero]
    rw [← B.inner_map_map (A (x j)) u,hb] at hz
    simpa [b, EuclideanSpace.inner_single_right] using hz

/-- Increase every contact height at a pole to the common prescribed ceiling.
The horizontal contraction is the same at every moved point. -/
lemma liftContacts {m : ℕ} {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s < 1)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (hd : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ t) (p : Fin m) :
    ∃ z : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖z i‖ = 1) ∧
      (∀ i j, i ≠ j → inner ℝ (z i) (z j) ≤ s) ∧
      ∀ j, inner ℝ (x p) (x j) = t → inner ℝ (z p) (z j) = s := by
  let a := Real.sqrt ((1-s^2)/(1-t^2))
  let d := s - a*t
  have ht' : t < 1 := hts.trans_lt hs
  have hst : 0 < s := ht.trans_le hts
  have us : 0 < 1-s^2 := by nlinarith
  have ut : 0 < 1-t^2 := by nlinarith
  have hn : 0 ≤ a := Real.sqrt_nonneg _
  have ha : a^2 * (1-t^2) = 1-s^2 := by
    unfold a
    rw [Real.sq_sqrt (div_nonneg us.le ut.le), div_mul_cancel₀ _ ut.ne']
  have ha1 : a ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ ut
    rw [ha]
    nlinarith
  have dn : 0 ≤ d := sub_nonneg.mpr ((mul_le_of_le_one_left ht.le ha1).trans hts)
  have opp : a^2*t*(1-t) ≤ s*(1-s) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+t by linarith)
    linarith only [congrArg (fun r : ℝ => r*t) ha, mul_nonneg (sub_nonneg.mpr hts)
      (sub_nonneg.mpr hs.le)]
  have self (i) : inner ℝ (x i) (x i) = 1 := by simp [hx]
  let f (i) := a • x i + d • x p
  have cross (i j) (hij : i ≠ j) : inner ℝ (f i) (x j) ≤ s := by
    have h : inner ℝ (x p) (x j) ≤ 1 := by
      simpa [hx] using real_inner_le_norm (x p) (x j)
    unfold f
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have e : a*t+d = s := by unfold d; ring
    linarith only [e, mul_le_mul_of_nonneg_left (hd i j hij) hn, mul_le_mul_of_nonneg_left h dn]
  let z i := if inner ℝ (x p) (x i) = t then f i else x i
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i
    unfold z
    split_ifs with h
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [← real_inner_self_eq_norm_sq]
      simp only [f, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        self, real_inner_comm (x p) (x i), h]
      unfold d
      linarith only [ha]
    · exact hx i
  · intro i j hij
    unfold z
    split_ifs with h g
    · simp only [f, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        self, real_inner_comm (x p) (x i), h, g]
      unfold d
      linarith only [opp, mul_le_mul_of_nonneg_left (hd i j hij) (sq_nonneg a)]
    · exact cross i j hij
    · rw [real_inner_comm]
      exact cross j i hij.symm
    · exact (hd i j hij).trans hts
  · intro j hj
    unfold z
    rw [if_neg (by rw [self]; exact ht'.ne'), if_pos hj]
    unfold f
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, self, hj]
    unfold d
    ring

end SmallCodes


namespace Ten
open SmallCodes Finset

abbrev V := EuclideanSpace ℝ (Fin 3)
noncomputable def cap : ℝ := 215769 / 535769

def three {α : Type} (f : α → ℝ) (b : ℝ) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f i = b ∧ f j = b ∧ f k = b

lemma transfer {α β : Type} (f : α → ℝ) (g : β → ℝ) (b c : ℝ)
    (s : β → α) (h : three f b)
    (map : ∀ i, f i = b → ∃ j, s j = i ∧ g j = c) : three g c := by
  obtain ⟨i,j,k,a,d,e,hi,hj,hk⟩ := h
  obtain ⟨u,rfl,hu⟩ := map i hi
  obtain ⟨v,rfl,hv⟩ := map j hj
  obtain ⟨w,rfl,hw⟩ := map k hk
  exact ⟨u,v,w,mt (congrArg s) a,mt (congrArg s) d,mt (congrArg s) e,hu,hv,hw⟩

lemma poles (x : Fin 10 → V) (hx : ∀ i, ‖x i‖ = 1)
    (hd : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ cap) :
    ∃ w : Fin 9 → V, (∀ i, ‖w i‖ = 1) ∧ (∀ i j, i ≠ j → inner ℝ (w i) (w j) ≤ cap) ∧
      (∀ i, w i 2 ≤ cap) ∧ three (fun i => w i 2) cap := by
  have hs : 0 < cap := by norm_num [cap]
  have hu : cap < 1 := by norm_num [cap]
  obtain ⟨t, ht, hts, y, hy, hy', ⟨i,j,hij,hj⟩, hblock⟩ :=
    blockedPole (by decide) hs x hx hd
  let T := fun q => i ≠ q ∧ inner ℝ (y i) (y q) = t
  obtain ⟨k,l,hjk,hjl,hkl,hk,hl⟩ :=
    threeTouch y i T j (by simpa only [T, and_assoc] using hblock i ⟨j,hij,hj⟩)
  obtain ⟨z, hz, hz', raised⟩ := liftContacts ht hts hu y hy hy' i
  obtain ⟨w, hw, hw', north, _⟩ := makeNorth z i j (hz i)
  refine ⟨fun q => w (i.succAbove q), fun q => (hw _).trans (hz _),
    fun p q hpq => (hw' _ _).trans_le (hz' _ _ (i.succAbove_right_injective.ne hpq)),
    fun q => (north _).trans_le (hz' _ _ (i.ne_succAbove q)), ?_⟩
  apply transfer (fun q => inner ℝ (y i) (y q)) _ t _ i.succAbove
    ⟨j,k,l,hjk,hjl,hkl,hj,hk.2,hl.2⟩
  intro q hq
  have ne : q ≠ i := by
    rintro rfl
    change inner ℝ (y q) (y q) = t at hq
    rw [real_inner_self_eq_norm_sq, hy] at hq
    linarith
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq ne
  exact ⟨u,rfl,(north _).trans (raised _ hq)⟩

/-- The stereographic radius is scaled so that the highest allowed
latitude has parameter one. -/
noncomputable def den (u : ℝ) := 160000 + 375769*u^2

def coords (x : V) (u θ : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ -Real.pi ≤ θ ∧ θ ≤ Real.pi ∧
  x 0 = 490400*u*Real.cos θ/den u ∧ x 1 = 490400*u*Real.sin θ/den u ∧
  x 2 = (375769*u^2-160000)/den u ∧ (x 2 = cap → u = 1)

lemma coord (x : V) (hx : ‖x‖ = 1) (hz : x 2 ≤ cap) :
    ∃ u θ, coords x u θ := by
  let z : ℂ := ⟨x 0, x 1⟩
  let u := 400 * ‖z‖ / (613 * (1-x 2))
  have h : 0 < 1-x 2 := by unfold cap at hz; linarith
  have u0 : 0 ≤ u := by unfold u; positivity
  have eq : ‖z‖^2 = 1 - (x 2)^2 := by
    have hh := EuclideanSpace.norm_sq_eq x
    rw [hx] at hh
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hh
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    nlinarith only [hh]
  have ux : 375769*u^2*(1-x 2) = 160000*(1+x 2) := by
    unfold u
    field_simp
    nlinarith only [eq]
  have u1 : u ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ h
    unfold cap at hz
    linarith only [ux,hz]
  have hu : (1-x 2)*den u = 320000 := by
    unfold den
    linarith only [ux]
  have nd : 0 < den u := by unfold den; positivity
  have hu' : ‖z‖*den u = 490400*u := by
    change ‖z‖*den u = 490400*(400*‖z‖/(613*(1-x 2)))
    field_simp
    linarith only [congrArg (fun t : ℝ => ‖z‖*t) hu]
  refine ⟨u, z.arg,u0,u1,(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _,
    ?_,?_,?_,?_⟩
  · rw [eq_div_iff nd.ne',← hu',mul_right_comm ‖z‖,Complex.norm_mul_cos_arg]
  · rw [eq_div_iff nd.ne',← hu',mul_right_comm ‖z‖,Complex.norm_mul_sin_arg]
  · rw [eq_div_iff nd.ne']
    unfold den
    linarith only [ux]
  · intro he
    have : u^2 = 1 := by rw [he] at ux; unfold cap at ux; linarith
    nlinarith

/-- For a fixed cosine this is concave in each of the two arguments
separately throughout the closed unit square. -/
noncomputable def gap (u v c : ℝ) : ℝ :=
  160000^2 + 375769^2*(u^2*v^2) + 2*375769*535769*u*v*c - 375769^2*(u^2+v^2)

set_option maxHeartbeats 800000 in
lemma polar {x y : V} {u v θ φ : ℝ} (hu : coords x u θ) (hv : coords y v φ)
    (h : inner ℝ x y ≤ cap) : gap u v (Real.cos (φ-θ)) ≤ 0 := by
  obtain ⟨_,_,_,_,x0,x1,x2,_⟩ := hu
  obtain ⟨_,_,_,_,y0,y1,y2,_⟩ := hv
  have dot : inner ℝ x y = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have du : 0 < den u := by unfold den; positivity
  have dv : 0 < den v := by unfold den; positivity
  have e : (inner ℝ x y - cap) * den u * den v * 535769 =
      320000 * gap u v (Real.cos (φ-θ)) := by
    rw [dot, x0,x1,x2,y0,y1,y2,Real.cos_sub]
    unfold cap gap
    field_simp
    unfold den
    ring
  have t := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) du.le) dv.le
  linarith only [t,e]

def Ordered (u θ : Fin 9 → ℝ) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ Monotone θ ∧
  (∀ i, -Real.pi ≤ θ i ∧ θ i ≤ Real.pi) ∧
  (∀ i j, i ≠ j → gap (u i) (u j) (Real.cos (θ j-θ i)) ≤ 0)

lemma order (x : Fin 9 → V) (hx : ∀ i, ‖x i‖ = 1)
    (hd : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ cap)
    (hz : ∀ i, x i 2 ≤ cap) (marks : three (fun i => x i 2) cap) :
    ∃ u θ, Ordered u θ ∧ three u 1 := by
  choose u θ h using fun i => coord (x i) (hx i) (hz i)
  let σ := Tuple.sort θ
  refine ⟨u ∘ σ,θ ∘ σ,⟨fun i => ⟨(h _).1,(h _).2.1⟩,Tuple.monotone_sort θ,
    fun i => ⟨(h _).2.2.1,(h _).2.2.2.1⟩,
    fun i j hij => polar (h _) (h _) (hd _ _ (σ.injective.ne hij))⟩, ?_⟩
  apply transfer _ _ _ _ σ marks
  intro i hi
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact ⟨j,rfl,(h _).2.2.2.2.2.2.2 hi⟩

abbrev bound : Prop :=
  ∀ x : Fin 10 → V, (∀ i, ‖x i‖ = 1) → ∃ i j, i ≠ j ∧ cap ≤ inner ℝ (x i) (x j)

lemma ofOrder (exclude : ∀ u θ, Ordered u θ → three u 1 → False) : bound := by
  intro x hx
  by_contra! bad
  obtain ⟨y,hy,hy',hz,hm⟩ := poles x hx fun i j hij => (bad i j hij).le
  obtain ⟨u,θ,ho,ht⟩ := order y hy hy' hz hm
  exact exclude u θ ho ht

end Ten

namespace Ten
/-- Fixed point scale for the shifted cosine, one plus the ordinary cosine. -/
def B : Nat := 4503599627370496
/-- Number of equal intervals of stereographic radius. -/
def D : Nat := 1024
/-- Angle units in one half turn. -/
def H : Nat := 1048576

def ticks : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, k =>
    if k < B then 2^n + ticks n (2*B - 2*(B-k)^2/B)
    else ticks n ((2*(k-B)^2+(B-1))/B)

def cornerTicks (x y : Nat) : Nat :=
  let a := 375769^2 * D^2 * (x^2+y^2)
  let b := 2*375769*535769 * D^2 * x*y
  let c := 160000^2 * D^4 + 375769^2*x^2*y^2
  if a + b < c then 3*H
  else if c + b ≤ a then 0
  else ticks 20 ((B * (a+b-c) + (b-1))/b)

/-- Pattern matching exposes the two grid indices before evaluating
the bound. Repeated corners can then share reduction in the kernel. -/
def corner (x y : Nat) := match x,y with
  | 0,0 => 3*H
  | a+1,0 => cornerTicks (a+1) 0
  | 0,b+1 => cornerTicks 0 (b+1)
  | a+1,b+1 => cornerTicks (a+1) (b+1)

def rect (i j k l : Nat) : Nat :=
  min (min (corner i k) (corner j l)) (min (corner i l) (corner j k))


abbrev Box := Nat → Nat × Nat

def halfBox (b : Box) (i : Nat) (right : Bool) : Box := fun j =>
  if i = j then
    let p := b i
    let m := (p.1+p.2)/2
    if right then (m,p.2) else (p.1,m)
  else b j

def edge (b : Box) (i j : Nat) : Nat :=
  rect (b i).1 (b i).2 (b j).1 (b j).2

/-- Visit the marked indices in decreasing order. Nine denotes the
empty path. At the end add the closing edge if the path is nontrivial. -/
def walk (b : Box) (mask : Nat) : Nat → Nat → Nat → Nat
  | 0, i, j => if i < j then edge b i j else 0
  | n+1, i, j =>
    if mask / 2^n % 2 = 0 then walk b mask n i j
    else if i < 9 then edge b n i + walk b mask n n j
    else walk b mask n n n

def readTree : Nat → Box → Nat → Nat
  | 0, _, _ => 0
  | n+1, b, t =>
    if t = 0 then 0
    else if t % 2 = 1 then
      if 2*H < walk b (t/2%512) 9 9 9 then t/1024 else 0
    else
      let i := t/2%8 + 1
      let r := readTree n (halfBox b i false) (t/16)
      readTree n (halfBox b i true) r

def start (a c : Nat) : Box :=
  fun i => if i = 0 ∨ i = a ∨ i = c then (D,D) else (0,D)

/-- Every leaf supplies a nonempty checked tree. The upper cuts keep the
kernel's working memory bounded by checking subtrees separately. -/
inductive Covered : Box → Prop where
  | checked (n : Nat) (b : Box) (t : Nat) (ok : readTree n b t = 1) : Covered b
  | cut (b : Box) (i : Nat) (l : Covered (halfBox b i false))
      (r : Covered (halfBox b i true)) : Covered b

/-- Store each bit string together with the kernel proof of its replay.
Keeping the numerical data in declarations allows sequential elaboration. -/
structure Block (b : Box) where
  depth : Nat
  bits : Nat
  checked : readTree depth b bits = 1

theorem Block.cover {b : Box} (x : Block b) : Covered b :=
  .checked x.depth b x.bits x.checked

open Real

lemma roundedUp (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) ≤ (d:ℝ) * (((m + (d-1)) / d : ℕ) : ℝ) := by
  have e := Nat.div_add_mod (m + (d-1)) d
  have r := Nat.mod_lt (m + (d-1)) hd
  exact_mod_cast (show m ≤ d * ((m+(d-1))/d) by omega)

lemma roundedDown (m d : ℕ) : (d:ℝ) * ((m/d:ℕ) : ℝ) ≤ (m:ℝ) := by
  exact_mod_cast Nat.mul_div_le m d

lemma underSub (x y : ℕ) : (x:ℝ)-y ≤ ((x-y:ℕ):ℝ) := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show x ≤ x-y+y by omega)

lemma Bpos : 0 < (B:ℝ) := by norm_num [B]

lemma ticks_le (n k : ℕ) : ticks n k ≤ 2^n := by
  induction n generalizing k with
  | zero => simp [ticks]
  | succ n ih =>
    rw [ticks,pow_succ]
    split
    · exact (Nat.add_le_add_left (ih _) _).trans (by omega)
    · exact (ih _).trans (Nat.le_mul_of_pos_right _ (by decide))

lemma upperBit (k : ℕ) (x : ℝ) (hk : k < B)
    (he : (B:ℝ) * (1+cos x) ≤ k) :
    (B:ℝ) * (1+cos (2*x-π)) ≤ ((2*B - 2*(B-k)^2/B : ℕ):ℝ) := by
  have hkr : (k:ℝ) < B := by exact_mod_cast hk
  have hs : ((B:ℝ)-k)^2 ≤ (-(B:ℝ)*cos x)^2 :=
    pow_le_pow_left₀ (by linarith only [hkr]) (by linarith only [he]) _
  apply le_trans _ (underSub (2*B) (2*(B-k)^2/B))
  apply le_of_mul_le_mul_left _ Bpos
  have hf := roundedDown (2*(B-k)^2) B
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hk.le,Nat.cast_ofNat] at hf
  rw [cos_sub_pi,cos_two_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hs,hf]

lemma lowerBit (k : ℕ) (x : ℝ) (hk : B ≤ k) (hp : 0 ≤ cos x)
    (he : (B:ℝ) * (1+cos x) ≤ k) :
    (B:ℝ) * (1+cos (2*x)) ≤ (((2*(k-B)^2+(B-1))/B : ℕ):ℝ) := by
  have hs : ((B:ℝ)*cos x)^2 ≤ ((k:ℝ)-B)^2 :=
    pow_le_pow_left₀ (mul_nonneg Bpos.le hp) (by linarith only [he]) _
  apply le_of_mul_le_mul_left _ Bpos
  apply le_trans _ (roundedUp (2*(k-B)^2) B (by decide))
  rw [cos_two_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hk,Nat.cast_ofNat]
  linarith only [hs]

/-- Each step doubles the angle and, on the upper half of the range,
subtracts π. Rounding the new cosine upwards only weakens the bound. -/
lemma ticks_sound (n k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hp : x ≤ π)
    (he : (B:ℝ)*(1+cos x) ≤ k) : (ticks n k:ℝ)*π ≤ 2^n*x := by
  induction n generalizing x k with
  | zero => simpa [ticks] using hx
  | succ n ih =>
    rw [ticks]
    split
    next hc =>
      have hn : π / 2 ≤ x := by
        by_contra! small
        have hcos : 0 ≤ cos x := cos_nonneg_of_mem_Icc (by constructor <;> linarith [pi_pos])
        have : (k:ℝ) < B := by exact_mod_cast hc
        linarith only [mul_nonneg Bpos.le hcos,he,this]
      have ht := ih _ (2*x-π) (by linarith) (by linarith) (upperBit k x hc he)
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) n]
      linarith only [ht]
    next hc =>
      rw [pow_succ (2:ℝ) n]
      rcases le_total x (π/2) with h | h
      · have hcos : 0 ≤ cos x := cos_nonneg_of_mem_Icc (by constructor <;> linarith [pi_pos])
        have ht := ih _ (2*x) (by linarith) (by linarith)
          (lowerBit k x (not_lt.mp hc) hcos he)
        linarith only [ht]
      · have ht : (ticks n ((2*(k-B)^2+(B-1))/B):ℝ) ≤ 2^n := by exact_mod_cast ticks_le n _
        exact (mul_le_mul_of_nonneg_right ht pi_pos.le).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))

def score (a b c : ℕ) : ℕ :=
  if a + b < c then 3*H
  else if c + b ≤ a then 0
  else ticks 20 ((B * (a+b-c) + (b-1))/b)

lemma score_sound (a b c : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (h : (c:ℝ) + b*cos x ≤ a) :
    (score a b c:ℝ)*π ≤ (H:ℝ)*x := by
  have hc : c ≤ a+b := by
    have t : (c:ℝ) ≤ (a:ℝ)+b := by
      linarith only [h,mul_le_mul_of_nonneg_left (neg_one_le_cos x) (Nat.cast_nonneg (α := ℝ) b)]
    exact_mod_cast t
  rw [score, if_neg (not_lt.mpr hc)]
  split
  · simp only [Nat.cast_zero, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) hx
  next bad =>
    have bp : 0 < b := by omega
    let k : ℕ := (B * (a+b-c)+(b-1))/b
    have up : (B:ℝ)*(1+cos x) ≤ k := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < b by exact_mod_cast bp)
      apply le_trans _ (roundedUp (B*(a+b-c)) b bp)
      rw [Nat.cast_mul,Nat.cast_sub hc, Nat.cast_add]
      linarith only [mul_le_mul_of_nonneg_left h Bpos.le]
    rcases le_total x π with hπ | hπ
    · have hs := ticks_sound 20 k x hx hπ up
      rw [show (H:ℝ) = 2^20 by norm_num [H]]
      exact hs
    · have t : (ticks 20 k:ℝ) ≤ (H:ℝ) := by
        exact_mod_cast (show ticks 20 k ≤ H from ticks_le 20 k)
      exact mul_le_mul t hπ pi_pos.le (Nat.cast_nonneg _)

noncomputable def pt (x : ℕ) : ℝ := x / (D:ℝ)

set_option maxHeartbeats 600000 in
lemma corner_sound (i j : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (h : gap (pt i) (pt j) (cos x) ≤ 0) :
    (corner i j:ℝ)*π ≤ (H:ℝ)*x := by
  have e : corner i j = cornerTicks i j := by
    cases i <;> cases j <;> rfl
  rw [e]
  apply score_sound (375769^2 * D^2 * (i^2+j^2)) (2*375769*535769 * D^2 * i*j)
    (160000^2 * D^4 + 375769^2*i^2*j^2) x hx
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  unfold pt gap at h
  unfold D at *
  norm_num at h ⊢
  linarith only [h]

lemma gap_comm (u v c : ℝ) : gap u v c = gap v u c := by unfold gap; ring

lemma end_gap {l x r y c : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (h : gap x y c ≤ 0) :
    gap l y c ≤ 0 ∨ gap r y c ≤ 0 := by
  rcases eq_or_lt_of_le hl with e | hlt
  · left; rwa [e]
  by_contra! bad
  have t : 0 < (r-x)*gap l y c + (x-l)*gap r y c :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr) bad.1.le)
      (mul_pos (sub_pos.mpr hlt) bad.2)
  have d : 0 ≤ (r-l)*(r-x)*(x-l)*(1-y^2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hl.trans hr)) (sub_nonneg.mpr hr))
      (sub_nonneg.mpr hl)) (by nlinarith)
  have u := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hl.trans hr)) h
  unfold gap at t u
  linarith only [t,u,d]

def Within (x : ℝ) (b : ℕ × ℕ) : Prop :=
  pt b.1 ≤ x ∧ x ≤ pt b.2 ∧ b.2 ≤ D

def Inside (u : Fin 9 → ℝ) (b : Box) : Prop := ∀ i, Within (u i) (b i.val)

lemma point_range (n : ℕ) (hn : n ≤ D) : 0 ≤ pt n ∧ pt n ≤ 1 := by
  unfold pt
  have dp : 0 < (D:ℝ) := by norm_num [D]
  exact ⟨by positivity, (div_le_one dp).mpr (by exact_mod_cast hn)⟩

lemma pt_mono {i j : ℕ} (h : i ≤ j) : pt i ≤ pt j := by
  unfold pt
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

lemma bin_le {x : ℝ} {b : ℕ × ℕ} (h : Within x b) : b.1 ≤ b.2 := by
  have t := h.1.trans h.2.1
  unfold pt at t
  exact_mod_cast (div_le_div_iff_of_pos_right (show 0 < (D:ℝ) by norm_num [D])).mp t

lemma rect_sound (b d : ℕ × ℕ) {u v x : ℝ} (hu : Within u b) (hv : Within v d)
    (hx : 0 ≤ x) (h : gap u v (cos x) ≤ 0) :
    (rect b.1 b.2 d.1 d.2:ℝ)*π ≤ (H:ℝ)*x := by
  have aux (i j : ℕ) (hi : i = b.1 ∨ i = b.2) (hj : j = d.1 ∨ j = d.2)
      (hk : gap (pt i) (pt j) (cos x) ≤ 0) :
      (rect b.1 b.2 d.1 d.2:ℝ)*π ≤ (H:ℝ)*x := by
    have le : rect b.1 b.2 d.1 d.2 ≤ corner i j := by
      unfold rect
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) pi_pos.le).trans (corner_sound i j x hx hk)
  have fix (i : ℕ) (hi : i = b.1 ∨ i = b.2) (hk : gap (pt i) v (cos x) ≤ 0) :
      (rect b.1 b.2 d.1 d.2:ℝ)*π ≤ (H:ℝ)*x := by
    have hp := point_range i (show i ≤ D by
      rcases hi with rfl | rfl
      · exact (bin_le hu).trans hu.2.2
      · exact hu.2.2)
    rw [gap_comm] at hk
    rcases end_gap hv.1 hv.2.1 hp.1 hp.2 hk with k | k
    · exact aux i _ hi (.inl rfl) (by rwa [gap_comm])
    · exact aux i _ hi (.inr rfl) (by rwa [gap_comm])
  have v0 : 0 ≤ v := (point_range _ ((bin_le hv).trans hv.2.2)).1.trans hv.1
  have v1 : v ≤ 1 := hv.2.1.trans (point_range _ hv.2.2).2
  rcases end_gap hu.1 hu.2.1 v0 v1 h with k | k
  · exact fix _ (.inl rfl) k
  · exact fix _ (.inr rfl) k

lemma edge_bounds {u θ : Fin 9 → ℝ} {b : Box} (ho : Ordered u θ) (hb : Inside u b)
    (i j : Fin 9) (hij : i < j) :
    (edge b i j:ℝ)*π ≤ H*(θ j-θ i) ∧
    (edge b i j:ℝ)*π ≤ H*(2*π-(θ j-θ i)) := by
  have h : 0 ≤ θ j - θ i := sub_nonneg.mpr (ho.2.1 hij.le)
  have h' : 0 ≤ 2*π-(θ j-θ i) := by
    linarith only [(ho.2.2.1 i).1,(ho.2.2.1 j).2]
  have t := ho.2.2.2 i j hij.ne
  exact ⟨rect_sound _ _ (hb i) (hb j) h t,
    rect_sound _ _ (hb i) (hb j) h' (by rwa [cos_two_pi_sub])⟩

lemma walk_segment {u θ : Fin 9 → ℝ} {b : Box} (ho : Ordered u θ) (hb : Inside u b)
    (m n : ℕ) (i j : Fin 9) (hi : n ≤ i.val) (hj : i ≤ j) :
    (walk b m n i j:ℝ)*π ≤ H*(2*π-(θ j-θ i)) := by
  induction n generalizing i with
  | zero =>
    rw [walk]
    split
    next h => exact (edge_bounds ho hb i j (show i < j from h)).2
    next h =>
      have : i = j := le_antisymm hj (show j.val ≤ i.val from le_of_not_gt h)
      rw [this, sub_self,sub_zero,Nat.cast_zero,zero_mul]
      positivity
  | succ n ih =>
    rw [walk]
    split
    next => exact ih i (by omega) hj
    next =>
      rw [if_pos i.isLt, Nat.cast_add]
      let k : Fin 9 := ⟨n,by omega⟩
      have hk : k < i := show n < i.val from hi
      have a := (edge_bounds ho hb k i hk).1
      have c := ih k (le_refl _) (hk.le.trans hj)
      change ((edge b k i:ℝ)+(walk b m n k j:ℝ))*π ≤ _
      linarith only [a,c]

lemma walk_bound {u θ : Fin 9 → ℝ} {b : Box} (ho : Ordered u θ) (hb : Inside u b)
    (m n : ℕ) (hn : n ≤ 9) : (walk b m n 9 9:ℝ)*π ≤ H*(2*π) := by
  induction n with
  | zero => simp [walk]; positivity
  | succ n ih =>
    rw [walk]
    split
    next => exact ih (by omega)
    next =>
      rw [if_neg (lt_irrefl 9)]
      let i : Fin 9 := ⟨n,hn⟩
      have h := walk_segment ho hb m n i i (le_refl _) (le_refl _)
      rwa [sub_self,sub_zero] at h

lemma walk_ok {u θ : Fin 9 → ℝ} {b : Box} (ho : Ordered u θ) (hb : Inside u b)
    (m : ℕ) : walk b m 9 9 9 ≤ 2*H := by
  have e : (walk b m 9 9 9:ℝ) ≤ 2*(H:ℝ) := by
    apply le_of_mul_le_mul_right _ pi_pos
    linarith only [walk_bound ho hb m 9 (le_refl _)]
  exact_mod_cast e

lemma split_inside {u : Fin 9 → ℝ} {b : Box} (hb : Inside u b) (i : ℕ) :
    Inside u (halfBox b i false) ∨ Inside u (halfBox b i true) := by
  by_cases ex : ∃ j : Fin 9, i = j.val
  · obtain ⟨j,rfl⟩ := ex
    let m := ((b j).1+(b j).2)/2
    have h := hb j
    have hm : m ≤ (b j).2 := by
      have hv := bin_le h
      dsimp [m]
      omega
    rcases le_total (u j) (pt m) with v | v
    · left
      intro k
      by_cases p : j = k
      · subst k
        simp only [halfBox, if_true, Bool.false_eq_true, if_false]
        exact ⟨h.1,v,hm.trans h.2.2⟩
      · have ne : j.val ≠ k.val := mt Fin.ext p
        simpa only [halfBox, if_neg ne] using hb k
    · right
      intro k
      by_cases p : j = k
      · subst k
        simp only [halfBox, if_true]
        exact ⟨v,h.2⟩
      · have ne : j.val ≠ k.val := mt Fin.ext p
        simpa only [halfBox, if_neg ne] using hb k
  · left
    intro k
    have ne : i ≠ k.val := fun h => ex ⟨k,h⟩
    simpa only [halfBox, if_neg ne] using hb k

lemma zero_tree (n : ℕ) (b : Box) : readTree n b 0 = 0 := by
  cases n <;> simp only [readTree, if_true]

/-- A point in a box forces the verifier to return zero. No assumption
is made about the data supplied to the verifier, even on failure. -/
lemma tree_sound {u θ : Fin 9 → ℝ} (ho : Ordered u θ) (n : ℕ) (b : Box)
    (hb : Inside u b) (t : ℕ) : readTree n b t = 0 := by
  induction n generalizing b t with
  | zero => rfl
  | succ n ih =>
    rw [readTree]
    split
    · rfl
    split
    · exact if_neg (not_lt.mpr (walk_ok ho hb _))
    · dsimp only
      rcases split_inside hb (t/2%8+1) with h | h
      · rw [ih _ h,zero_tree]
      · exact ih _ h _

lemma covered_sound {b : Box} (h : Covered b) (u θ : Fin 9 → ℝ) (ho : Ordered u θ)
    (hb : Inside u b) : False := by
  induction h with
  | checked n b t ok =>
    have e := tree_sound ho n b hb t
    exact Nat.zero_ne_one (e.symm.trans ok)
  | cut b i _ _ l r => exact (split_inside hb i).elim l r

lemma start_inside {u θ : Fin 9 → ℝ} (ho : Ordered u θ)
    (a c : Fin 9) (hz : u 0 = 1) (ha : u a = 1) (hc : u c = 1) :
    Inside u (start a c) := by
  intro i
  unfold start
  split
  next h =>
    have hi : u i = 1 := by
      rcases h with e|e|e
      · rwa [show i = 0 from Fin.ext e]
      · rwa [show i = a from Fin.ext e]
      · rwa [show i = c from Fin.ext e]
    norm_num [Within,pt,D,hi]
  next =>
    have hh := ho.1 i
    norm_num [Within,pt,D]
    exact hh

def turn (a i : Fin 9) : Fin 9 := ⟨(a.val+i.val)%9,by omega⟩

def mirror (i : Fin 9) : Fin 9 := ⟨8-i.val,by omega⟩

def atIndex (a : Fin 9) (r : Bool) (i : Fin 9) : Fin 9 :=
  turn a (if r then mirror i else i)

lemma turn_ok {u θ : Fin 9 → ℝ} (ho : Ordered u θ) (a : Fin 9) :
    ∃ φ, Ordered (u ∘ turn a) φ := by
  let L (i : Fin 9) : ℝ := if a.val+i.val < 9 then 0 else 2*π
  let φ i := θ (turn a i) + L i - θ a - π
  refine ⟨φ, fun i => ho.1 _, ?_, ?_, ?_⟩
  · intro i j hij
    have h : i.val ≤ j.val := hij
    dsimp only [φ,L]
    split <;> split
    · have t : turn a i ≤ turn a j := by
        simp only [Fin.le_def,turn]
        omega
      linarith only [ho.2.1 t]
    · linarith only [(ho.2.2.1 (turn a i)).2, (ho.2.2.1 (turn a j)).1]
    · omega
    · have t : turn a i ≤ turn a j := by
        simp only [Fin.le_def,turn]
        omega
      linarith only [ho.2.1 t]
  · intro i
    dsimp only [φ,L]
    split
    · have t : a ≤ turn a i := by
        simp only [Fin.le_def, turn]
        omega
      constructor <;> linarith only [ho.2.1 t,(ho.2.2.1 (turn a i)).2,(ho.2.2.1 a).1]
    · have t : turn a i ≤ a := by
        simp only [Fin.le_def,turn]
        omega
      constructor <;> linarith only [ho.2.1 t,(ho.2.2.1 (turn a i)).1,(ho.2.2.1 a).2]
  · intro i j hij
    have ne : turn a i ≠ turn a j := by
      intro he
      have t := congrArg Fin.val he
      simp only [turn] at t
      apply hij
      exact Fin.ext (by omega)
    have e : cos (φ j-φ i) = cos (θ (turn a j)-θ (turn a i)) := by
      rw [show φ j-φ i = θ (turn a j)-θ (turn a i)+L j-L i by unfold φ; ring]
      dsimp only [L]
      split <;> split <;> simp only [add_zero,sub_zero,cos_add_two_pi,cos_sub_two_pi]
    rw [e]
    exact ho.2.2.2 _ _ ne

lemma mirror_ok {u θ : Fin 9 → ℝ} (ho : Ordered u θ) :
    Ordered (u ∘ mirror) (fun i => -θ (mirror i)) := by
  refine ⟨fun i => ho.1 _, ?_, fun i => ⟨neg_le_neg (ho.2.2.1 _).2,
    neg_le.mpr (ho.2.2.1 _).1⟩, ?_⟩
  · intro i j hij
    apply neg_le_neg
    apply ho.2.1
    change 8-j.val ≤ 8-i.val
    exact Nat.sub_le_sub_left hij _
  · intro i j hij
    have ne : mirror i ≠ mirror j := by
      intro he
      have t := congrArg Fin.val he
      simp only [mirror] at t
      apply hij
      exact Fin.ext (by omega)
    rw [show -θ (mirror j) - -θ (mirror i) = -(θ (mirror j)-θ (mirror i)) by ring,cos_neg]
    exact ho.2.2.2 _ _ ne

lemma reindex {u θ : Fin 9 → ℝ} (ho : Ordered u θ) (a : Fin 9) (r : Bool) :
    ∃ φ, Ordered (u ∘ atIndex a r) φ := by
  obtain ⟨φ,hφ⟩ := turn_ok ho a
  cases r with
  | false => exact ⟨φ,hφ⟩
  | true => exact ⟨_,mirror_ok hφ⟩

/-- Up to where we start around the circle and which direction we use,
the six unmarked positions in the three gaps have seven patterns. -/
abbrev patterns (p : Fin 9 → Prop) : Prop :=
  p 0 ∧ ((p 1 ∧ p 2) ∨
    (p 1 ∧ p 3) ∨
    (p 1 ∧ p 4) ∨
    (p 1 ∧ p 5) ∨
    (p 2 ∧ p 4) ∨
    (p 2 ∧ p 5) ∨
    (p 3 ∧ p 6))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 20000000 in
set_option synthInstance.maxSize 8192 in
lemma rearrange : ∀ i j k : Fin 9, i ≠ j → i ≠ k → j ≠ k →
    ∃ (a : Fin 9) (r : Bool), patterns (fun t =>
      atIndex a r t = i ∨ atIndex a r t = j ∨ atIndex a r t = k) := by
  decide +kernel

lemma sufficient
    (h1 : Covered (start 1 2))
    (h2 : Covered (start 1 3))
    (h3 : Covered (start 1 4))
    (h4 : Covered (start 1 5))
    (h5 : Covered (start 2 4))
    (h6 : Covered (start 2 5))
    (h7 : Covered (start 3 6)) :
    bound := by
  apply ofOrder
  intro u θ ho hm
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ := hm
  obtain ⟨a,r,hz,hp⟩ := rearrange i j k hij hik hjk
  obtain ⟨φ,hφ⟩ := reindex ho a r
  have top (t : Fin 9) (h : atIndex a r t = i ∨ atIndex a r t = j ∨ atIndex a r t = k) :
      (u ∘ atIndex a r) t = 1 := by
    rcases h with e|e|e <;> simp only [Function.comp_apply, e, hi, hj, hk]
  have cut := fun x y => start_inside hφ x y (top 0 hz)
  rcases hp with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact covered_sound h1 _ _ hφ (cut 1 2 (top _ p) (top _ q))
  · exact covered_sound h2 _ _ hφ (cut 1 3 (top _ p) (top _ q))
  · exact covered_sound h3 _ _ hφ (cut 1 4 (top _ p) (top _ q))
  · exact covered_sound h4 _ _ hφ (cut 1 5 (top _ p) (top _ q))
  · exact covered_sound h5 _ _ hφ (cut 2 4 (top _ p) (top _ q))
  · exact covered_sound h6 _ _ hφ (cut 2 5 (top _ p) (top _ q))
  · exact covered_sound h7 _ _ hφ (cut 3 6 (top _ p) (top _ q))


/-!
The integer data below describe seven trees. The reader consumes each word
from the least significant bit onwards. A low bit of zero uses the next
three bits to select one of the eight noninitial indices for a bisection.
The two subtrees follow in order. A low bit of one uses nine more bits to
select the vertices of a cyclic subsequence. The verifier recomputes every
separation bound, including the integer roundings, then requires the sum
to exceed a full turn. A final one bit marks the end of a successful word.
The upper levels use explicit binary cuts to limit verification memory.

The numbers of terminal boxes, in order, are 1150, 4128, 3456, 4585,
33547, 36167 and 10050.
-/

def w1 := start 1 2
def w2 := halfBox w1 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r2 : Block w2 :=
  ⟨19,0x4ef5be6f1fcef7bfefc7bf296f7bf1efca43bdeffbf1efcafbeefe7bf09fa27d290ef7beb6fbbf9efca3bdefafbeefe7bf09f427ea9207f7bfefcbbfeffbfab6fecdbeefefbf1efca47bfefcfbd1fccfbeefe7bf09fa27d2907f3bdefadbeefe7bf290ef7bebefbbf9efc27d09faa486eca6beaf2fcef6bf5fcabf5fed7fb21afd7f35f57f3210ef6bf5fcd7d1fcc8d7e5fe57f05f817d210ef37dafebf2afd7fb5fec437ddff7f2dfd7fb5fec4a86bfafcdbd6fcc83bdafebf35f47f31dff7f35f47f32a35f97f95fc17e05f484a2fcef5bf6fcdbf6fedbfb17fdff37f5ff31a3afd7e5f897fbb5fcd7d5fcc843bd6f5bdb6fcdbd1fcc8d7e5fe57f05f817d210ef3bcef3bcef63be8ef6883be8ef63be8ef3be9a0bf6bf5fcd7d5fcc4d7e5fe57f05f417e1229bb32f4fd6f77e1af77e9dfa845bddf877c5f8845bddf77ddf4a86bdefa7bea16f77ddfa877c5f884c4fd6f7be1af77e9dfa845bdef877c5f8845bdef86bdefa7bea31ba3f9bedf8f7f5fcb7ea126fb7e2df17e2126fb7fdf77f2a39fdbf2efa89bedfb7ea2df17e213a3f9beef8ebf5fcb7ea126fbbe2df17e2126fbbe3afdbf2efa8e63bdefadbeefe7bf28df77ebdfb7f9dfca77edfd7fb1dfaf7edfe77f2921afebf36f5bf31efa7bcefaa83bdefa7bc9faa77ddf47f31dfa77c9faa877d5fc37e85f417e210ff5fdffca3fcffa3fea1bf6fd7fcc7fe9ff3feaa0ff5fdffca3fe1bf5ff0ffa863bdefadbeefe7bf28ef7bebefbbf9efca3fdffa7fcffaa686bfafcd7d5fcc77e9df37eaa10ef7be9ef27ea8ef7be9ef27ea8ef7be9ef27ea9a1df57f0dfa17d05f8846eca873ecf37cff3fcff463fd90ef3fd8ff643fcff7ffffcbff3fecffb191dff7f33f4ff13f6c3fcff3fcbf2fda8ff6a3fd9119effbf3ff47f11f4c3fcff3fcbfaa3fd198ff64a37cff3fcff4643bcff63fd90df3fcff3fd190ef3fd8ff64a8ecd3d5f5fdbf65fd916f6fd97f645fdbf6fdbf4a66fddf6fe8bfa67fdbfa6fe919ef6be9afc5fd7f627d29bf6fe997f64c57d7f6fd7f6645bd7f65fd91cf73dcf73dcf873f1cf8aa73f1cf873f1cf73f2295f5fdbf645fcbf627d12b23a5f9febf69fd926fafda7f649febfefdbfca6aff9f4ff0bfa6eff3fcafe91aefebeb9f27eaabfafe9a7f64e97e7fafe7f6649be7f69fd92cff3eb4ff3f3cfcae81fdffbffffec6fdbfc6ff2b7ffff2ffe7ff290bf6febbfaff9bfca6febfcffb1bfaefebfe6ff2919dff7f3df4ff31bf6fdbf66a6fcbfa2fda9fffff33f4ff31bfa6fcbfaa467bfefcfbd1fcc6bfafcebd1fccaefebfe6ff09f427ea9bf6fd1fcc6fe9bf27ea99bf4ff0bfa0fd83f4641fc7f61fe1df77d3fcc6fdbf6fd9a9bf2fe8bf6a77ddf4ff31dfa6fcbfa2fdaa187f3fdffadfeffe7ff290ff7febbfaff9bfca63fdffadfeffe7ff28ff7feb7faff9bfca687fdffcffd3fcc6fe9bf2fea991ef7bd1fcc7bdefc7bf2bbfaff9bfc27e89f4a7bdef47f31efaffeffe7ff09fa27d2a0ff7fe9bf27ea87f43fdbfa6fc9faa1fd18ff7fe9bf27eaa19bf4ff0bfa0fd03f6648ecae3d9f6fcff66fd91af3fd9bf646fdff677dff3fe11ef867bddf83fd9bf64c67dbf7fcff8647bddf86fd919f6fdff3fe191ef77e1bf64caea7ebf3fdabf64abcff6afd92bfbfdadfdfcff48bbe1aefb7e0ff6afd93a9fafeff3fe192efb7e2bf64e3f8fe3f8fe3eb8fee3eb338fee3eb8fee3f8feaca7ebfcfd92bf4fd91f44cea2fcff5fd7fc5ff23bf5fe5f8ed7f35f57f3210ff3fd18df3fcff3fd990ff3fcff663fd20ff1bda18ef5bf6fcdbd1fcc8dfe7fe5ff05f817d20ff63fc3f6642fcff63fcdf3fe07f8663fdbfd7f35f57f30ff683fcff3fd98ff83fe190ef3be0efa3fdb7f9ff97fc17d05f883fc3f664aecc7f3f5fdb3f64cbd7f6cfd933fdfdbdfebeb6f86dbf5f85fdb3f64ec7f3fdfd7f864dbf5f8cfd931fcff7f5fe1936fd7e33f64ec4fd7f7fe1bf77e9dfa845fd7f4657dff6fe91ef85fc6f6865bdef877c5f885fd97f0fd9913f5fd97f77cbfa1fe1997f6fddfa87fdbfa5fe1916f7be17f677c5f885fc3f664ce8fe7fbfe3bfd7f2dfa849fe7f4697effafe92ef89fc6f6869beef8b7c5f889fda7f0fd9923f9fda7fb7cbfa1fe19a7fafedfa8bfebfa9fe1926fbbe27f6b7c5f889fc3f664e1fcff7feb7fbff9ffca43fcffa3fea0ffefe7fe5ff21ffa3fcff8a81fcff87fd7fc3fea0ff5fdbfca3fe1ff5ff0ffa84637cff7fd3fc6477dbf4a7fcaf62bea8ff1fe06f6863bdefa7bc9faa3bdefa7bc9faa87fd7fc3fe85f417e20ff3fc9faa3fe0ff17e218ff2fe87f80fd03f664eca86,by decide +kernel⟩
def w3 := halfBox w1 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r3 : Block w3 :=
  ⟨19,0x47f2fd3f8fc7f3fdffa3fea0bf3fe8ffa81fcff86fd7fc3fea18ff7feb7faff9bfca6fd7fc7fe8ffa81fcff86fd7fc3fea193b2a0df57e5f1fcdf6febbfaff9bfca637dbfa6fcbfaa61fcdf77eb5faff9bfca637ddfa6fcbfaa681fcbf2fd1bfaefebfe6ff299dff7d3fcc6fdbfc6ff29bf2fea987f1fc7f1fc7f41fe07f4661fe07f41fe07f1fe118df77e9bf2fea9a13b299fa7cbf3fcff83fe18df3fe0ff862fcff5fcff88637cff83fe1a8bf3fd8df3fcff883fe18bf3fd8df3fe0ff86a4ecc7d3f5fcff85fe195f3fe17f864fd7f7fcffa8677dbfa5fe1b13f5fd9df6fe97f864fd7f677dbfa5fe1b13a3f9fcff89fe1a5f3fe27f868fe7fbfcffa86b7ebfa9fe1ba3f9fdadfafea7f868fe7f6b7ebfa9fe1b907f3fdffadfebfe6ff298ff3fda0bf7fd7fc677e8ff37e2a0df77e9bf2fea8ff83fc7f8861fcff86fd7fc3fea07f3fe1ff5ff0ffa81fcff87fd7fc3fea118df3fe1dfa6fcbfaa3fc7f8864eca86,by decide +kernel⟩
theorem trial1 : Covered w1 := .cut w1 3 r2.cover r3.cover
def w4 := start 1 3
def w5 := halfBox w4 2 false
def w6 := halfBox w5 4 false
def w7 := halfBox w6 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r7 : Block w7 :=
  ⟨19,0x1e5db77bdef7bc899d77de1f7866ddef67bc2f6627ddf77bdef7bdf77bda08a1bb77ddf766ddb77dd99b7aede779de2778ec8e7ddf769de39ef7ddef6268f5def7bc9d775df78875ebd777def27de2376ec6e7bdef28ddb9f77fdef2887de19f77ddf7613e21ef7df77c7bda69e87ddef6867bdef60bd98b1b77ddef7bca19d77de1f7866ddef7be19ef0bd989b77ddf77dda19d77de1f7866ddef7be19ef0bd98b2bab7bbeefbbc89ad7dde2f786adeef6bbc2f662bdf77ddf776c8ddfb7ddf177c8fdf77cddf1a3d7d5f357ebbeef24ddb377ddf22f786bdf7713e22efdbe36f13e21aefbbd82f662eadef7bbeef286b5ef78bde1ab7bbeef86bbc2f662e5f97e5f97e5eb97ee5eb3397ee5eb97ee5f97eacadef7dde1af75de13766bdf7713e236f0bd990fc43c8b3a8f73bfeffbdeffa4bbb6fcdbeefbbfefe43f0b36ffbf3befec265df77cddf77eddfb16fdbf36f5bf336fdbe69eedbf36f5a7309a3b7ddfb79de7789de3a3b779dfa778eddf77dde233775df1778cddff7fdda26f9a4bb77cddd77cc68f5ff7f5fdffbcbf788ddb9bbeffbca37e8ddbb57d5f578ddf5fdbcb6f2dde23766eedde376ecdbf6fdbfb6fe24dd937ccddf778dfbb77cddd37cc8dde77e5df07781dda18f75df77cddd0fcc8ddf779dfbb775df304f213e21f7ddf37743f31efdbf36f43f30ef23bc9b6f9a7969c8dbe69e5a704f813ca18ef3be36f9a7969c83be02f20bd988f73de0f7aedfb79dfbb77ddf7788cddd77c5de33b7ede77eeedf3775df1778ca83bcef83be8ef3ddeffbf2effbfbefec623dcf73dd8f7a83bdeffbf36f5a7309a0ef7bfefcbbfefefbfb08ef3dcf7a3bcef8628a27bfef9a78b77cddd77cc86f5df78ddbbd7f5fbd7ecdbf6fdbfb6fe24df1376cf5df78ddbbd7cfbfef24df1376ca3bcff3fe18ef3bc88ef3fd8ef3bc8aa3779df977c1dd8778863dcf783deb77dde77eeddd77cc13c84f883dcef67bfefc5a720f73de8ef67bfefc5a722b6f9a7969c13c84f8863bcefa3be16f3be06f880bc82f662aeccdf6fdbf6f226d5df78dde1b37dbdb6f0bd98b77fde3b7fddf7a6f5ea3d7ede9f78dde1b777dc4f88dbdef87bc4f886dbf6f60bd98bb37ddff77dea1bd7edeb7786cdf6fdbe1b6f0bd98b37ddff77dea1bd7edeb7786cdf6fdbe1b6f0bd98bb1775bdef7be96f5be16fcbbf77ebdaaefaa6b8aa9ea267ddf7686ddf77ddf78867ddf77de21f76a7dcd78a875ed7b5ed78bdedf7bcaef27de23766eebde376ea7bdef7bc88b7a2dda9f787dc778865ddf787dc4f887bdef23ea9ef87bc4f8867bdafa5be02f20bd989777de1f76ddf7a3dea21f75bf6fbbea9aeaa789f78a7ddf77de21f7a7dea19d775e9d7c7de2efbbeefebbf88b762dea9f71de219777de1f713e21efbdeef623ea9ef87bc4f8867bdef2bea9ef1be202f20bd98b3a779beef7beb6febf3afca26bdef768adff7ddf1bd7abdcd78a8b5fd7aedcb7aabde2f71de21a77bde2f713e22effbc8faabbe2ef13e21aefabea6f80bc82f6629def78bdfb75df0f7a88bdf77edf2bf7ddf2f7a86b5fd7abde3b72deaaf71de21a77bde2f713e22effbc8faabbe2ef13e21aef7bcafaabbc6f880bc82f662e3dcef7beeffbfb099f77df1f7ca7dd775bf6f26bdfabf7c7ddf7aca3ddf7afdef7e7df28ef7be9ef3bea9efbbf6fec7be9ef3a6a89a1b77dff79dfa1bb7dddb3f755e157cc7dcf7a35e2a1d7f5f3d74df31d7f5f3d74df329effbeefe7bf08b762dea9f77dd37cc7de9f72deaa1f75df0f7a1dd8778863ddf7a7dc8faa3ddf7a7dc8faa87ddf75df31f73dea84f213e21ef7bd0fcc7ddef623ea9ef5a70e9a13c84f8867bdef4bf31ef2bea8ef3be06f880bc82f662eca,by decide +kernel⟩
def w8 := halfBox w6 5 true
def w9 := halfBox w8 6 false
def w10 := halfBox w9 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r10 : Block w10 :=
  ⟨16,0x19ded7edeb57edf3b7ca6b5fb7aedcb7aa69ded7ebebaf23ea9bafcbf2afa0bd82f262b5fb7edfb76cad5fd7cf5f2ad7edfb7caedcb7aa6b5fb7ebdabd7f5f08faab5fafaebcafaa0bd82f262e9ded7f5eb57edf3b7ca6b5fd7aedcb7aa69ded7f5ebaf23eaa77bdff7aedc8faa9bc9aeffbebaf23eaa6f29bc9a1ad7ebeaafa0bd82f262b5fd7ad5fd7cf5f2ba1d7f5f2d7f5fd7f5f33bd7ec6dfb7cedfb7eedfb1afebf3af6bf33afebea9eeebf3af6a7309ab57edfb76ddeb76bdeb76addad7aeaedf77bdfabb7adeb76a68eedfb76b5fad7aef5f3d775f329d7f5f3d74df33b7ede37eeedf3b74df32bb7adf9b7c2dd8b7aa675fd7cf5d0fcc6dfb7cedd0fccebea9e6a71abb7edeb7eeeddb7ccebea9e6a7188fa23cabafebe2feeebd2fcc6bdafa2bea82f60bc989f7bdff7ec7ddf7c7df2b77ddef7eefdf3f77df329f7bdff7ec7deb77bdf9f7ca875fd7cb5fd7f5f37ccef5fb1d7f5f3d7f5fbd7ec7bdeffbf1e9c28ad5fb7adeb76aeabea92eedf3b76df3299d7f5f3d74df31d7f5f3d74df31d7f5f3d74df322bb7adf9b7c2dd8b7aa67ddf743f31f77df1f7caedfb7adfbbb76df308f223ea9f77dd0fcc7debf7bdf9f7c23c88faa875fd7cf5d0fccf5ee9e7a72bafaa79a9c23c88faafbfe9efbd0fccfbeefe7bf2bafaa79a9c23c88faa86ebfaf8bfbbaf4bf31af6be8afaa0bd82f2628e,by decide +kernel⟩
def w11 := halfBox w9 7 true
def w12 := halfBox w11 8 false
def w13 := halfBox w12 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r13 : Block w13 :=
  ⟨22,0x57775ed757d6f5be09f7bdd6f5dee95dee96a62bde3a9efb5dd775dd7875f1d78ae275e1d7cabed7abe896fabcae9ba5aa9aaa5aa92ba60ba99d7b5ed7eb5e16f5ddf7ba6e9aa626beafa75ee9aaa5aa9a26bbef7ba58a39d7b5def7ddf7ba6989afaa49b9f77beefba789a2b2b0b9ef7ddefba499d7875f2d7e275f2afbbee92abea926aa78ad7eae7beefbbeefba78bae9e28adbeafabfb96f8d5f57abfbb57cdbf77abfafa628adeaf6abeaf25dea96aa58ae98aa6baa9ae2abea92ea675ed757d5fabcaaf226bed775ea9ae6bd89d7875f2afabea9e2aaa589d76bdaf26fd9afabea9e22aceb5ed7b5e1d775e1d7cabeafaa48ab76aee877eafaabc9afabeaa9228dfa376eaabeaf2abea92eadf8b7a2dda997775ed7b5ef7abda9f7ba6ae9aa69ae98ba4bae92eba7ab57abfab7abdaa9eeaa788fa23ca9777def7bdfaf7eaddeb7aa7bab7e23ea96f267beefbbfaefeaabea9eabf88faa5bc96f268675eafaa7aa9ea6be82f60bc989d775dd775dd7875f1d78aa75f1d7875f1d775f22977d5eafabfab7abdaafabc977aa5aa96ea70ae98aa6baa9a2eabea92e6d5eafaa4bab7e2dd8b7a65df57adeaf6aa7baa9e6abdafa623e88f22ac,by decide +kernel⟩
def w14 := halfBox w12 5 true
def w15 := halfBox w14 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r15 : Block w15 :=
  ⟨16,0x5d76ddafd5daf6be9b76ddb766df29af6bf1af6be9afca6275daf6ddb766df1af6be9afc62a8e6bdafa6ddd76be99d786dea96aa5aaa9e2aa7b899b76bdaf6ddb7c6bdafa6226cad5d775deb7adf999778abeafeadeaf6abeaf2adea96aa58aa9aeaa689b575deb76abdb7ea5aa9a265deb76addad7aaed5d77addaf7aabdb7ea5aa9aabe89ba357eddb766bdafea489af7addab76b5eabb57dfd776ddaf7a2abdafea4aafa26e8cceadeb76abea926b5fad7aea75daf6fdbfa66bdaf226bdbf66bdaf22cad5eafaa4bab7e2de8b76a675db76df3af6ddb76dd9b7ca6bdafa6ea4ba9ceaa79ab57adeb7adeab76eadeaf6aa79bab7addaa96b5fb88fa23ca9d76beaaf6be8afaa0bd82f262,by decide +kernel⟩
def w16 := halfBox w14 7 true
def w17 := halfBox w16 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r17 : Block w17 :=
  ⟨27,0x57775f5755d5755d5755d5755d5755dd76ddb76aadeb766dea9aaa5aa9eea6beafaa7a9b57adea96eaa7aa9628c8c8c8cc55d5755d5755d5755d575ddd775ed7aa7aaab7aa7a99d775dafaaabea9ea65deafaa79aa9eaa58b23232321d76ddb7adeb7eaa799aab7addab7aa7aa9eaa5ba9d7abeafeaabe9d7aa6aa9ae6adeafaa79aa9eaa58b21b775db7a6adeb766dea9aaa5aa9eea6beafaa7a9b57adea96eaa7aa96275db76dd9af6aadeb766dea9aaa5aa92eabea9e6a86ddaf6d5eb7eabd9b7aa5aa96aa4ba9d76deb76abd9b7aa5aa96aa4baa3317775ed7b5f9f7aa5aa9aaa4aa9eeaadea9ea675eafabfaaafa75ea9aaa6b9977abea9e6aa7aa96275dd7b5df7aa5b9af6a75f1d78a5deb7aa79aafaa79ab1775def7adeae9aa6b96f266b5eafa75ea9aaa6baa92675d77adea9e6abea9e6ac875dd78adeb76abd9776df2a96aa5aa92eac8aa4baa9ead5eb7abdaa9eeaa788fa23ca99d7abea9eaa7a9afa0bd82f26,by decide +kernel⟩
def w18 := halfBox w16 2 true
def w19 := halfBox w18 4 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r19 : Block w19 :=
  ⟨23,0x175f5757d5fabc895755d5755d5755d5755d576bdafa6beafaa7a8a3232323315755d5755d5755d5755dafabe9afabea9eaaa58b23232321afabe9afabea9ea2c86bdafa6beafaa7a89af6bc9afabea9e2a86bdaf6be8b31afabeaafabf9d7aa6aa9aeaa589af6bcaafabea9e2ac6bdd7abea9ea2abeafaa78a9d7abeafaa78ab21af6bc9afabea9e2ac8aa58b95fabc9afabeaa9228dfa376ead5eafaa4bab7e2de8b76a,by decide +kernel⟩
def w20 := halfBox w18 4 true
def w21 := halfBox w20 4 false
def w22 := halfBox w21 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r22 : Block w22 :=
  ⟨21,0x1d5eafabf95755d5755d5755d5755d57abeafabcbab7adea96eabea9e628c8c8c8cc55d5755d5755d5755d57abeafabcbab75dea96eabea9e62c8c8c8c8abeafabcbab7adea96eabea9e62c8abeafabcbab7adea96eabea9e62abeafabcbab7adea96eabea9e628adeaf6abeaf2adea96aa58aa9aeadeaf6abeaf2adea96aa58aa9ae8ccabeafabcbab75dea96eabea9e62abeafabcbab75dea96eabea9e62cadd775bea926eabeafaa4b9ab75dd6faa49baafabea92e6c8abeafabcbab7abd977aa5aa96aa6b8ab7abdaafabcab7aa5aa962aa6bb2b75deafaa49baafabea92e6abeafabcbab7abd977aa5aa96aa6b8b2322a9a2eabea92e,by decide +kernel⟩
def w23 := halfBox w21 6 true
def w24 := halfBox w23 6 false
def w25 := halfBox w24 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r25 : Block w25 :=
  ⟨23,0x55f6bdafcabe8aafe55d5755d5755d5755d5755dafabdafabe8aaf6abfa9d76ddb76a6dea96aa6aa92aa7a9d7aa6aa9a6aa78a3232323315755d5755d5755d5755d775bd6f266beafa65ddd775ea9aaaa699d7aa6aa9a6aa78b23232321b76bdaaf5deb76abd8aafea6beafa675db76dea966aa5a977addaa96aa7aa96aaa78b21af6ddaf6abeaaf6abfa9d76ddb76aa5a9b7adeaa96aa7aa96aaa789af75db76ddaa96aaa789b76bdaafaabd9b7adeaa96aa7aa962aa7aa1af6ddd76be989afabe9b7aa5aa962aa7a9d76beafa6dea96aa58aa9ea8cc5dd6f5bd6f2266bdaf2abe99d75ddf7aa5aa9aaa7aa926aa5a977aa5aa96aaa789d775daf7dea96aa5aa9e275f1d78a75f1d78a5dd6fabc9aaf65dea96aa58aa9eac5dd6f7dee9aaa6899d76bea92aabea92a675d6f5bcaaf65dea96aa58aa9eac875dd78abd776df2af6abd89776df2a96aa7aa962aa7ab22a9e2,by decide +kernel⟩
def w26 := halfBox w24 8 true
def w27 := halfBox w26 8 false
def w28 := halfBox w27 2 false
def w29 := halfBox w28 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r29 : Block w29 :=
  ⟨32,0x15dd6f5bd6f226abdaf6bcaafabcab997775ed7b5f9d75dd5755ed75bd6f255d5755d5775d77adea9e6aa5aa92aa7ab2321d755dd7c75e2ab75dea96eaa5aa92aa7ab0ba1af6bcad7b5f9d775e2b76dea9aaa5baa96aa4aa9eae2c5bdafaa68aa92eb5ed7eaa7aa9e286a75d776dd9af75d57b5ed7e6ddb76aa5ba1b7adea9e6ca75ed76ddb766df2a96ea8265ddb766bea926e5ddb76adeb7aa5baa92aa79aa9e2ac75d77b5d6f5bc9775bed775ee9aeaa6aa9e2675dafaa4aaa9aaa79ad7ba7aa9aaa5aa9e275d77adea9e6aa5aa92aa7ab1d775f1d7c5deb7aa79ae9eaa5aa1d7add77aa5baa96aa4aa9eac75dd7cba6a96a82e5bd6f2aa4bad7aa7aa9e275dd76ddafb5ea9e2aa4aa9e6aa75f31aa3aab75deb755d6fabea9e28aa6aa92aa6aa92eaa79ab7add9775dd77add6f5bd6f22aa4b99778c65de1afabea9e2aa6aa926e5dd6faa4aa926aa79778aa5bab7aa7aa9eaadeb76aa7aa9aaa78b177add6f5bd6f62aa4aa9aaa4baa9e68ea675ed7b5f9d76bed755ed78eaa7aa96aa7aa962aa4a9d76bed7abea92eaa7aa96aa7aa962aa4ab1d76bed7aa7aa9eaa589afb5ea9eaa7aa962caa4aa3aaafabf957abeafaa7baafaa4aa9eaa58a2afabea9eeabea92aa7aa962cabeafaa7baafaa4aa9eaa58aafabea9eeabea92aa7aa962c8aa7aa9aaa5aa92ea6275dd7b5daf75dd775e1d7ca275f1d78ea75f1d78aabd775bd6f5bd6f6226abeaf26e5deb7adeb765ddb7adea9ea66bea9aaa49bab7aa7aab7addaa9e2adeb766ddb76dda9af6beaa926eadea9eaadeb76aa78b177addafaa6aa92aa6aa92e65ddb7caddaf6beaa92e6adea9eaadeb76aa78b21b76dd9b7c6bdaa9aaa4aa9eaa6aa92ee6abeafeabdafabebaafaa4aa9eaa58aa9eaa6aa96aa4b98ab1775bd77bddf775d6fb5ee9eba78ae92a75f1f78aeadeb75bea92aa4baa9eea626b5dd76bdd76bdafcb5ea9eaa7aa962aa4a8abaafabeaf2eabeafeabeafaa48aafaa7aa92eaa7aa9aaa5aa92e2a675d77add6f5deb75bd6f25be2a92aa4baa9e62e6abeafabcbaafabfaafabea9226beafaaa4baa9eaa6aa96aa4b89ab21d775e2af5ddaf5beaf2a66beafa6e5deb76ddb76ddb76a6df1ab7aa7aa9eae6abeafe6bdafaa48aa9aaa5aa92e626bdb76bd9af62d5eb7abdb9b76ddb76ddb7a6a66bdafa6bf2a9a6e2c5deb75bd6f27ddb76ddb76a6df1ab7aa7aa9ea2e6abdafabebaafabf9af75ea9a2aa6aa96aa4b899af5ddaf66bd89776deb76ddb76de9ba9aafabf9d775e2a9ae62c8ac,by decide +kernel⟩
def w30 := halfBox w28 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r30 : Block w30 :=
  ⟨26,0x155d5755d5755d5755d5755dafabd6f6deb75deb76eadfa89af6beaf2a66beafa6ea75db76ddaab7add9b7add77addbab7ea6ddafadea9e2aa79ab7aa7aa9ea6ddb7aa69aa9aaa789ba9d775daf6bc9af2a6bdaaafabf9af6bea922aa7aa9aaa5aa92ea628c8c8c8cc55d5755d5755d5755d575dd6f5bc99afabeafabcba997775dd7b5db775db7a6eaaadeaf5dd6f6dea9a266bea9a6eadd776dea9a6eadea9e625ddb766bdaa9aaa4aa9eeadea9eaa7aab7addaa9eaa6aa9e2ea675dd7b5daf75dafaa4aaa9e2aa49af6eaaabeafeabdafabebaafaa4aa9eaa58aa9eaa6aa96aa4ba98b23232321b76bdaaf5bd775de17782abd576bd6f5bc9af6a86bf2afa26ea6beafabeaf2ea675db76dd5775eb76ddb76de9baa1b7c66aadeb765dd7785de15755eaf6bdb76dd9af6aeaddb7aa6bab7aa798a1b76beb7aa789b1afaa6aa92aa7bab7aa7aa9eaadeb76aa7aa9aaa78b157abdafaddb7aa6baa96aeaddb7aa6bab7aa798b2af5ddb7adea9ea66bea9a6eaddb76ddaa9aeadea9e62adeb766beb75dea96eaa5a9b7aa6aa962ec86ddb766bdaa9aaa4aa9eeadea9eaa7aab7addaa9eaa6aa9e2adeb766bdb76dd9af6a6dea9aaa589b76bea926c6bdb76dd9af6a6dea9aaa589b76bea926c8e6dea9aaa5aa9eeadea9eaa7aab7addaa9eaa78b21ba9d775eaf6beafabf8aaf2abdad78e6bdafadeaf6aa7aa9eaa58aa9e6bd8aa92eaaabeafe55dafabea92aa7aa962cabdafabebaafaa4aa9eaa589afabea92aa7aa962c8aa7aa9aaa5aa92ea62c86beaf55daf6bdb7adeaaf62ac6beafa6bd776deb7a6abda8a1af6bdb7ade9af62ac6beafa6ea6ddd76de9ab7add9576ddb7adea9b76ddab7aa7aa9ea66ddb7adea9b76ddaa9aaa798b1b75ddb7ade9a9b76ddb76dda9ab7aa7aa9ea66deb75deb76eadfa9b76dea9a6aa6aa9e6286ddb7adea9b7adea9eaa7a99b76deb7aa6dea9a626ddb7adea9b7adea9eaa7a99b76deb7aa6dea9a66deb7aaa5b8a33a9d76bdaf6be89af26bdafac6bdaaafabf9af6bea922aa6aa96aa4ba989af75dd76ddaf6bc9af26bd9a9d7875f28aaf6ddaf6abd776deb7a6abd8a9afabe9bab7add9b75ddb7ade9a9b76ddb76dda9b7c6adea9eaa7a9baafabf9af6bea922aa6aa96aa4b98aa1af6ddd76be989af6ddaf66bd8b57adeaf6e6ddb76ddb76de9a99af6be9afcaa69b8a9d76bdb76bd9af62d5eb7abdb9b76ddb76ddb7a6a66bdafa6bf2a9a6e2a8cc,by decide +kernel⟩
theorem r28 : Covered w28 := .cut w28 5 r29.cover r30.cover
def w31 := halfBox w27 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r31 : Block w31 :=
  ⟨6,0x157eaf57daf6bf2afa2e2,by decide +kernel⟩
theorem r27 : Covered w27 := .cut w27 2 r28 r31.cover
def w32 := halfBox w26 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r32 : Block w32 :=
  ⟨1,0x757,by decide +kernel⟩
theorem r26 : Covered w26 := .cut w26 8 r27 r32.cover
theorem r24 : Covered w24 := .cut w24 8 r25.cover r26
def w33 := halfBox w23 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r33 : Block w33 :=
  ⟨1,0x5d7,by decide +kernel⟩
theorem r23 : Covered w23 := .cut w23 6 r24 r33.cover
theorem r21 : Covered w21 := .cut w21 6 r22.cover r23
def w34 := halfBox w20 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r34 : Block w34 :=
  ⟨1,0x577,by decide +kernel⟩
theorem r20 : Covered w20 := .cut w20 4 r21 r34.cover
theorem r18 : Covered w18 := .cut w18 4 r19.cover r20
theorem r16 : Covered w16 := .cut w16 2 r17.cover r18
theorem r14 : Covered w14 := .cut w14 7 r15.cover r16
theorem r12 : Covered w12 := .cut w12 5 r13.cover r14
def w35 := halfBox w11 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r35 : Block w35 :=
  ⟨1,0x757,by decide +kernel⟩
theorem r11 : Covered w11 := .cut w11 8 r12 r35.cover
theorem r9 : Covered w9 := .cut w9 7 r10.cover r11
def w36 := halfBox w8 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r36 : Block w36 :=
  ⟨18,0x175ed73ddd7f5fd7f5f3bd7ecb5fd7ef5fb19d7f5fd7f5f3bd7ecf5fd7ef5f937c4ddb18f775fd7f5fd7cef5fb3d7f5fbd7e43f10f2c675fd7ca7bd7eccbf2fc4bf302f60bc989d7f5f2d7f5fd7eef5fb1d7f5f3d7f5fd7eef5f93764df319d7f5f3d7f5fd7eef5f90f243f31d7f5f32fcbf12fcc0bd82f262a3dfd7f5fd7f5fd7ec3bf6fdbf69e228ecfbfe927bcef875dd7f5f31d7a7bfe9282ef5feff5f6f82ccef5fd7ebbcef8b5ed7f5fbad7abbeeffbf90fc282cf5feff5fef82f5f3bbd7ec6f5fd7f5fd7ef5fd7cbf2fca48b376f5ea3b3b3d7f5f3d7cbf292cc8dfa376ecbf2f2cbf292ef5f937c4ddb18f7f5fd7f5fe9ecefa60feef5fe9ef5f90fc43cb0f77dff7dde33f7fdfbf7e43f30ef267bf6fdbfb6fecfbfefefbf90fcc3bc8ef2686f5fe98bfbb2fca7b29eccbf2fc4bf302f60bc988f775fd7cb5fd7f5fbbd7ec675fd7cf5f2fca4bbd7e4dd937cc63ddd7f5f3d7fa7bd7e43c90fcc3ddf7fdf3f7fdfbf7e43f30ef267bfefcfbfefefbf90fcc3bc9a19d7f5f32fcbf12fcc0bd82f262a8ec,by decide +kernel⟩
theorem r8 : Covered w8 := .cut w8 6 r9 r36.cover
theorem r6 : Covered w6 := .cut w6 5 r7.cover r8
def w37 := halfBox w5 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r37 : Block w37 :=
  ⟨18,0x4f75de773ddf7fdf1f7ca5ddf7c7df28f77dff7c7df2bf7bdf9f7c23e88f2a23ddf7addef7e7df28f77debf7bdf9f7c23c88faa287dff7cbdff7fdfab77ecddef7efdf1f7ca7dff7cfdd0fccfdef7e7df08fa23ca88f77deb77bdf9f7ca3ddf7afdef7e7df08f223ea8a1bb29b7adcf76df77cadf77eddfb21b7ddf3775df320f76df77cddd0fcc86df77cddd77cc13e04f2823ddb7edf2b7ddfb77ec86dfb7cddd77cc83ddb7edf37743f321b7edf3775df304f813ca0a8f75dd776ddf377ddfb77ec8edfb7edf277eeddf77eddfb3775df320f75dd776ddf37743f323b7edfb7c9dfbb77dddb3775df304f813ca08f73dcf73dcf763de8f76883de8f763de8f73de9a1b7edf3775df31b7edf3775df304f813c8a29bb3375ddf77de9f7a86ddf7a7dea1777ddf7a7dea1f77de9f7a13e04f2825ddf7bddf7aa86ddf7a7dea1777def723eaa1f77de84f882c5ddf786ddf77dea9f7a85ddf787ddf77dea9f7a13c84f8825ddf786ddf7a7dea31ba77bddf7abdea2b77deaf7a89def77deaf7a8fdf77cbde84f813ca0a77bdff77df2a3b7ddf2f7a89def77dc8faa8bdef7a13e20ba77bde3b7ddf2f7a89def78fdf77cbde84f213e20a77bde3b7ddf2f7a8e63ddf7fdf2f7ddfb77ec87ddf78a5dff7bdfa3b7c7ddb7aca6dfb7cddd77cc7de9f73deaa0f77dff7cfdd0fcc87ddf78a7ddf7823ea9f7fdf3f75df31f7a7dcf7aa13e04f2823ddf7addef7e7df28f77debf7bdf9f7ca3ddf7afdef7e7df29a1b77debb7cddd77cc7dcf7aa83ddf7a7dc8faa3ddf7a7dc8faa3ddf7a7dc8faa687dff7cfdd77cc7dcf7aa13c84f8826eca8,by decide +kernel⟩
theorem r5 : Covered w5 := .cut w5 4 r6 r37.cover
def w38 := halfBox w4 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r38 : Block w38 :=
  ⟨15,0x4ff5fe7f1fc7f1fc7f1fc7f3fd7f7ff2a18a18bb29bfafcbf2fcbf3fcbf2fcbf6ff7f5ff3298a298bb33f4fd3f4fd7f6fdffa8c62e8fe3f8fe7fafeffa8e623fdffadfebfe6ff29bf5ff0ffa3fea07f1fd8ff86fd7fc3fea18ff3fe1ffadfebfe6ff29bf6ff17fc7fe8ffa83fd7f7ff28ff3fe8ffa3fda1bfefd7fcc7fe9ff3feaa18bb2a1dfb7cdf37cdf37cdf37cef77fdf4ff31aa0aa0bb35f57d5f57ddf57d5f57d6fd7ebfe6c82ac82e97e5f97edfd7fdfcae8277edff7fb1bf6fdbf66ad7edfe77f1dfca77ddf4ff31bfa6fcbfaa61fc7f837cff877eb5faff9bfca637cdf877e9bf2fea9a1df77f2dff7fbdfec6fdbfeff3bf6ff31ab5fd7fadfef7f1dfca77ddfcf7d3fcc6ffbfcefd3fcca6fdbfa2fea98ff7feb7fbff9ffca3fdffadfeffe7ff2a1dfb7fdfec77ddfc77f1ff8ad7fbfcaff9bfca677fdf4ff31df77f1dfc77e29bf6fe8bfaa682ecae7d9f67d9f67d9f67daf73dff86ca2ca2ea7e9fa7f9fa7e9fa7eafbfd3f66ea2cea23fcff3fd7f6682fcbfa2fe8ff6837cdfa37e8ff83fe18ff2fcbfa3fcff66837cdfa3fe0ff86a3fcff63fd7fdff37f5ff31a3bf5fe7f8edff17f5fe33ff9ffb7fc5ff1a3df7fe3f6ed7f37f4fd93fcc3fd7f5ff17fc883fe18ff6ffbfc5fd7f8c6ffbfc5fd7f8ca83fcff83febff9ff97fc863ffdf8ff93fc63ffdf8ff93fc6a3fe17f3fe07f886a2ecc7f1fc7f1fc7f1fcbf4fdfe1bb0bb097f7fe1bf77e9dfa877dbfa3fe17f865fdbf77ea1df6fe97f86c5fd7f67fe1ffafdff3fe9a5fe877ea1df77e9bfa7fe17f865fdbf7fea17f7fe1ff3fea19df7fcbfa2fda9ff87fc7f886c2e9feff8eff5fcb7ea2dfafe8ff89fe1a7fafedfa8b7ebfa9fe1ba7f9fdaff8eff5fcb7ea2df77eabfabfe27f869febfbfea27fbfe2ff3fea1adfefcbfaabfe2ff1fe21b88ff7feb7fbff9ffca3fcff3fd9a0ffefe5fe57f21dfa3fcdf8a877ddf4ff31dfa6fcbfaa3fe0ff1fe218ff7feb7fbff9ffca3fcff7fe9ff3fea9a1bfeff3bf57f31ff3fe8df8a877fdf4ff31dfa7fcbf62fea8ff7fe9ff2feaa0ff3fe07f8862eca86,by decide +kernel⟩
theorem trial2 : Covered w4 := .cut w4 2 r5 r38.cover
def w39 := start 1 4
def w40 := halfBox w39 2 false
def w41 := halfBox w40 3 false
def w42 := halfBox w41 5 false
def w43 := halfBox w42 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r43 : Block w43 :=
  ⟨19,0x73fd7f5fd7c8933ff3c9fa17e133f24cffd723e84f82d7d33f42cff3f2d7f5f77e1dfd7e2093efe7c9f4af7e35f17d23ffe7e9df8d7e093f7dfc8f2af5e3df13c84f88cff5f77e35f844cfd0bb5fe7fe7a8d7fcf27e85f84f7f9fad7e09377f5e3cf13e235fd7e133f42d7f9ff9ea36ff7e35f17d23dfe7eb5f824ddfd78f3c4f88d7f5f84d7c1f442ec4fd3f4fd3f42c7feffbff97f5fdff823e897fdfeffe7fe08fa24adfeffbfd7f23caabb2ffbfeba9df77e9dfa877dbf73dcf813e09df6fc4f284efdbf73dcf813e0bb27fe877dff7fea29ffa8257ddf877ddfa37ea1df77e95f57e15fcb7f5fb7f88faab7e99ae2a67a9df877ddf877e9dfa8247bddfbbeefbbdff287d3ba1fe4a77c9fa27d29df77ddf44877c5f817d21df7fdff2477ddf227e89f4a77e1df17e2091f7bdeffbdef9e2ebfe0f2eabfeffebff88fa23ca9d7b5edfb24bac9ea77c8f2a877ddf77ea9dfa13c84f8877ddf23ea9df877c4f88477d9fa57e01f407c9097f77e1bf7fe9ffa877f7fbfeffbfeaf9eaebfeffaeb7ddfa8a77fbf6fdcf73e04f82efdbfee4bb3a7fe87fe9df3fe2a09df57f5fb7e99aea6789df8a77ddf77e21dfa77ea11ef7bf2df27e89f4a77ddf27d2a1df17e05f487fedfb7fadfe27e89f4a77e1df17e2091f77df2ffbffaffe23e88f2a75dd7a75f2dfb7e88fa23caa1df77e9dfa13c84f8877edfb7fadfe23c88faa77e1df13e211df77c9faa77c5f8807c81f442ce8fe3f8fe3f42ebff7ffff2adf77eadfa8effffadff2ffa8297edf8f7d5fc37ea2df77eb5fe7f39fcab7e3dfd7f2dfa824bbfefafbc9faab7edfb7d122df17e05f48bffffae7c9faab7e2df17e2092f7fdebf723eaad7f5ebd723eaa3dfd7f2dfa13c84f88b7fdf23eaadf8b7c4f884b7e9fa97e01f407c90a7fb7e39fdff2ffa8b7f5ff7f2b9fd7d7f8cffcffaa82b7f5fe7f2bdfd7f2dfa84bbfefafbc9faab7edf27d2a2df17e05f48bff9f27eaadf8b7c5f8824bdff7afdc8faab5fd7af5c8faa8f7f5fcb7e84f213e22dff7c8faab7e2df13e212df77c9faab7c5f8807c81f442e37ddff7f2dff7fbdfec277ddfc77f29df57f7fd7d0adfeaf7f1df77eb28df77fdfcb7f5fed7fb09dfaf7edfe77f2a3bf77e7f8e7febbfffeb3df5fe17fcc77cff83feabdf97f95fc37ebdf967959c3668921effbf3ef47f31dffbe1fe47f129df27d09faa37ddfa77c9faaf7e1fe47f09fa4877d5fc37e85f817d21dff7d1fccffe1fe47f11df7fdff24af7edfe77f09f427ea8df37c9dfa77c9faa877d5fc37e85f417e2091f7fdf3f743f31f7fdf3f743f32bffbff9ffc23c88faa75fd7cf5d0fcc75fd7c72729df77e88f223eaa3dff67bdf57f31df37ea84f813ca1df77d0fccf7edfe77f08f223ea9df5670d9a13c84f88477ddf47f31df27ea8df37e05f8807d01f242ec,by decide +kernel⟩
def w44 := halfBox w42 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r44 : Block w44 :=
  ⟨18,0x1e9dbf77ddf77c891bf7bddf77d221fe17e11bf246fdf7eddb76ddbf44e883f84f8277d1bf426fdbf277ddf77ddf6fdbf477e9df4828f7ddf77fd92ce967a093af77ddf86bdaf6fc9bf22ebdef57e1bf287d3b139df77e21f4e77c5f486fdff77e09df824eddbfee71b76ddbf46fd13b7ee60f2ec2e6fdbf483cb9bf6fd04f286fddf77e1df8446fd0b1df6fdbf277ddf24877def77e05f847fddf877e091f777dd773e0a1d7a6fdbf413ca1df77e11bf4277dbf6fdbf4277ddf77c8921ef77ddf4877c5f487fddf877e091f777fd7f5fc9ee83f8a1bf6fd1bf413e04f2877ddf8477c1f442caeafedfb7edf224affafbbf5f8c47f05f84afc92bfedef7adeb7afd12310fc13e0adf4afd0abfafcadfb7f5fd7f23dfd7f35fc824dbf6fed7e2dfd7e11f4cb7c5f48b7eff4d7e2df824edf77d5e3357eafebf443cb2bfafd04f28afedfd7e2df844afd0badfafebf2b7edf248b7eefb7e05f84bfedf8b7e092f7b7ed7b3e0a2d7aafebf413ca2dfb7e12bf42e9fa7e9fa7e9eba7ee9eb33a7ee9eba7ee9fa7eacb7f5f59e22dfb7cb5f847f11744b7f5f13e235f07d110fc43c8b3a8bf2fcbf2fd0abbfee5bf6fd1bfaee60fe2eedff5f8cd7effbffffe43f0affad7f5fc8cdffffcd7e3bbfeceffb99ffbb5fdff4f28cd7d7f85ff3208df57f5fcd7d5fcc8f7e5fed7f15fc8f7fdf77fd92eed7f35fb7edff7f90fc2cd7fdfcef7fb35fd7e59eed7f35f5673235ff7e259ed7f159c824fbfdffbfefffca1f4efbe93bdf87fa1f4e57d5fd7d21fe48d7f6fdbf6fdfca1f4eed7e21fe4cd7d1fc47d30df37c85f4837cdf837cdf837e8df437cdfa82dff7f287f91fc457d5f2d7f35f47f3235f97f95fc17e05f4824edfb9edfb7cedebb983cb8bbb983fa0f2eddf7fddf79e2edfe0f2ed5f5fd24bb49e8cd7f59ed7f90fc43cb35fee75fced665feed7d5fcc13e04f28f7fdf83fbb5fcd7f5fed7f90f243f335f967959c8d7e59e56704f813ca10df37e35f967959c837e01f407c908ff2fcdf437ea0dfa6ffbfcdfd7fcc83fdfffff2fffffbffec2f7fdff6659eeef7f35fd7f5fcd7fb5fecc877fdfcb7fd9ef7fb2bbfee67feeeffb9eeffb35f5fe17fcc8237cdf837e8df77fdfcb7fdfef7fb09dff7f35f567320df77fdfcb7fdfef7fb08df77fdfcd7d59cc28a277fdf9678b5fcd7d5fcc8437cdf2fbfefe87f91fc437cdfaf7e1fe47f1235f97f95fc17e05f4837cdfa77fdfcd7f1f447f30df82ffe1fe47f10df37cdfa28d7e5fe57f05f417e2093f77fe0f2efdf37fdffb7fe43f10f2cf5fdff24bbdf83ca0feef5fdff24bbc9ecd7f5fc43c90fcc8f5ddf83cbbd7cf7fd9ef7f90fc43cb2bbfee75fceee65feed7d5fcc13e04f2877fdfcdff5f443f30df437c9dff7f159c877fdfcf7d0fcc37d0df277fdfc56722b5f967959c13c84f88437cdfa37e15f37e05f8807c81f442aec,by decide +kernel⟩
theorem r42 : Covered w42 := .cut w42 6 r43.cover r44.cover
def w45 := halfBox w41 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r45 : Block w45 :=
  ⟨19,0x179ee73fcff3fcff3fd0908ff7bfeffbfb21fe47f10ff243fdf7fdff7ec83f90fc23fd0ff4279fe7cb9fe7f9fbbe7ec7bfefcffd1fc47d30ff3fdfffff3ff47f328ff42247dff7cffd0fc43cb0ff3fdfffff3ff43f328ff2443fd0abe7f9fff3ffffffff9e242ec7fcffffdfffe4b90bff3fff942cebfcffbfefffff1f47f31090be7ffff92eef9fb3effbfeffbfffc7d1f44ecec7ffffc87d38ff3fc91f4c3fcff7ff7fdffb7fecfffffefff91fcc83fd0893f7fdffffdff9e2ecfe60fe83cb8ff3fd10f2c3fcff77f5fd7fb5fecf7fdfef7f90fcc37ca0ff2443fd09e7f9f2e7f9fe7eef9fb1effbf3ffc7f11fc47d30ff3fc9fffff3ffc7f11fcc3fd0891f7fdf3ff3fd10fc43cb0ff3fd1fffff3fffffbffe43f30ff2443fcff7ffff47f32a01f407c90aa3b3675fd7f5fd7f5fd09097f7bf6f5bd6f5fc8baa1fe27e917f245fdf7ddd775dd7f44ea83f88fa25fd17f4279f675fd7f45fd7f5fdff5fd9fca4267ff9e650b10b97f5fd17f5fd9fc5fdffa669399ca678a99e42ead9d7f5fd17f5fd7fde4b29fa7e992e4a6690b97f5fc97fa6492e7eb9eba9efdbd7f5bd6f67c99f22467d9fe4513397f67f21f4ea5fd7f227d297f5fdff67e99f67e89faac5fd0891f7ddd7f5dd775fd17f442fe7f97fd38922cebe60f2ea5fd7f423ca97f5fdff67eb7fa67a9fe23eab17f2445fd0b1e75fd7f5fd7fbfeffbe7b9090ae777dffb7edfb67890ba2ff5fd7fbe4ad9842ea5fd7f45fd7fdfe9fe4dfe9fe7e917f5fd17fca7e99e4a66b89097f5fc97fa64929feb9eba9ef5feef5bd6f5fc97f22e4bbeef7beffa7c9f44aee85feff887d3a97f5fc89f4a5fd7f7feffbffaffeaa7e9fea7f89faa85fd0891f75fef75dd775fd17f44e2bdeffbdef9e2e8be60f2ea5fd7f423ca97f5fddfb7edfeb7faa9fa67a9fe23ea95f285fc9117f4279de779de779e1e7c79e2a9e7c79e1e7c79de7c8ad9d7fa7e9fe45ff79cdfe9f45fe9f4be69942b66299aea6690b97fbe4a9fa64929feb9ebb7fa7fa9fedfe99ea7f889fa25d117f5fd17f4be7b7fdfe9f4a67ba99e4a7d9fa423e88f22ac8e9fe7f9fe7f9fd090a7ffbfef847f09fa49fc927ffdff7843f08fa29fd27f42b9fe7fff9f4cad9fe7cf9f2aeffbfefcae7c9fa27d2a7f9feffe7eb9f27eaba7f4224bdff7fdf2bff23e88f2a9fe7fbff9fae7c8faae9fc9127f42eb9fe7ad9fffe7d33e7cabbfefae7c9fa27d2a7f9feffffeb9f27eaa27f4224bdff7affc8fa23caa7f9fedff7eb9f23eaa5f289fc9127f42b9fe7ad9fe7cf9f2ba1e77fd9fe7f9fa67b892be7f9eb2e7f9fe7f9f33be7f9fe7ccf9fabe7d9f3b367dff7fe7e99a42effd9fe7c92e7eb9ebbe7cf9de7cca7bfef67e1f4eafbf3ff47d11fcce7e9fe67f09fa27d29ffffd1fcc67f9fce7d1fcc67d299f67e89faa7ffffcffd1fcce7e99e6672b9fa7f99fc27d09faa2247dff7be60f2eafdf3ff43c90fccffef9e7e708fa23ca9fffff3ff43f33ffbff9ffc23e88f2affff9effd0fcce7e99e6672b9fa7f99fc23c88faa44ffff9effd1fcce7e99e667299f67e89faa07d01f24279fe7cb9fe7f9fe7ccef9fb1e7f9f3e7f9fbe7ec77dff77fdfc76710a2b67dff7fe7e99a42efff9f4cfff9fe7c929feb9ebbe779f329effbf3ef47f31effbf3ef47f31effbf3ef47f322b9fa7f99fc27e89f4a7ffff47f31ff7fc9ff8a67d9fa27ea9fffff3ff47f33ffbe79f9cae7e9fe67f09f427ea8891f7fdf3f743f31f7fdf3f743f31f7fdf3f743f322bffbe79f9c23e88f2a7ffff43f33ffbff9ffcae7e99e66708f223eabfffe7bff43f33ffbe79f9cae7e9fe67f08f223ea913fffe7bff47f319f67e89faa07d01f2428eca,by decide +kernel⟩
theorem r41 : Covered w41 := .cut w41 5 r42 r45.cover
def w46 := halfBox w40 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r46 : Block w46 :=
  ⟨20,0x5f7bdcf73dcf73dcf73dcff7dff743f30aa12a13b3775dd775ddf75dd775dd7fdddf7bdeb88fa23c8b212b213a779de77bdf77fdf2ba11f7fdf2f77deb77ecddef7e7df1f7ca7dff7cfdd0fccfdef7e7df08fa23ca88f73de1f7addef7e7df28f73de1f7afdef7e7df08f223ea8a07f1fd1f77debf7cfdef7fdf9f9acddfb377ddfaf7efdf1f7ca27ddf7afdf3f743f33f7bdf9f7c23e88f2a23fdffadfeffe7ff28ff7feb7fbff9ffca47def7fdfb1f77df1f7c7de2b77bdef94efdf3f77df3289f7fdd0fcc7ddf7c7df1f78afdff7bdfbbf77df308f223ea8a13b2bb76ddb76ddb76ddb775dbfedfb9927a4929dfb84f813c8a3293293ab7adeb7edeb7adeb7b5f77ddf177c5de23a933a93b76ddb7a6debb77ddf7788cadeb7aadebb7eedfb3b7ede77eeddf3775df323b7ede0feeddf77dde23377ddf778843f10f2cedfb79dfbb77cddd77cc13e04f2823dcf7a6ddf7aedf2b7bdeb77eddfb21b76debb7cddd77cc83dcf7a6ddf7aedf377dde10fcc86ddb7aedf3775df304f813ca0a8bf2fd3b7edfbb7ee51b76dfb7cedf31bfee60fe24eeddf76ddb7edf33b9967923abb77ddf77ddf77d653a3b77d653a3377dde2b7adfb7eedfbabfbff5f8eff90fc24cbdf77ddf775de3322bb7fdf778eeedfb3b7edfbb7ee5277eedff77ddf7fde793b49e2cddf77c5df320bb7edfbb7edf20feeddf77ddf77ddf59d24934f2e8ed27a3377dde377ddf7788eedf90fc43cb3b7edfbb7edf277eeddf49ed27b377ddf177cc13e04f2823fcff6ffbfcdfd7fcc886ffbfcdfd7fcc83fcff6ffbfcd7d5fcc886ffbfcdfd7fcc843fdf7fdf2f7fdfbf7ec23fdf7fdf2f7fdfbf7ec2aedfb76ffb983f8bbf77ddfffe4a77e8eaeedfb7eedfbf7acddf77ddd778ccddf778eddfb23b7edfb949dfbbb7edfbb7eedeb377ddf177cc827dff7cddf77eddf90f243f31f7fdf3f743f32bb7edff7a83fbbb7edfbb7efdeb377ddf778eddf90f243f323b7edfb7ceedebb7edebb7c9dfbb77ddf177cc13e04f282a4eccdf37cdf37cdf37d5f97fdea3b13b11f77ddf7bde229775df177c7de29b76df1b7c7de9f7a87ddf77def788a7ddf7823e88f2a7ddf7a7de84f813ca09f75dd77c7ddf788a6ddb7c7de9f7a87ddf77ddf78823c88faa7ddf7a13e20b13f4fd1f77de1f7bdef7bdef7b653a3af7b653a2af7bdf9775ddf787de217fdfeffe7fe08fa24addef7bdef7bdfaabb2f7bdeb9f7fdef7e8bdfa29f77de9b76ddf7a7dea9bf73dcf813e0921f7eddb76ddf7aa6fdcf73e04f824e8c7ddf7a9de39f7bdef7ebdfaa9f7a827ddf787def7bdef7bded9b2492cf2e8eb27a29f77de2f77def78ebdfa08fa23ca9f77deaf7b27ac9ea7de84f813ca097f7fdffa86fdffa7fea17f77ddfa86fdffa7fea11f75ff77bdef723eabaf7bdeb897fddef7bdc8faaebdef7ae2ca7ddf7a7df3f7bdef78ebdfaa1f7eddbf73dcf813e0ba77e87dfb7eddbff24a4f8ee9dfa31f7abddf7a3deaa09f7bdef7ebdf88f223ea9f77de9f7cbdef7bde3af7e23c88faa87ddf7c7deaf77de8f7aa13c84f882c4ebdff7addef78edf2bb7ddf1f7abdea2f7fdebf723eabf7ddf2f7a13e04f282bdf77edf2bb7ddf2f7a8bdff723eaaf7bde84f882e8fe3f4bdef78fdebf7ddff7cfddf7c8aedf2bb7edf377cfdeaf7a82bdef78fdebf723eabf7ddf2f7a13e04f2829feffbfea3bfdff2ffa89fedfb7ea39fdff2ffa84bdf77fdf2af7fdebf77df2a3b7fdd77c5de33f7afdcf7aa82bdff723eaaf7fdebf723eaa3f7fdd77ccfdcf7aa13c84f882e47dff7cbdff7efdfb1f77ddf788a7df77fde2b7eaedf1f76deb2bb77de778eedf3775df31f7a7dcf7aa87dff7cfdd0fcc7ddf77de229f77ddf78823c88faa7dff7cfdd77cc7de9f73dea84f813ca09ffbffffec7feb7fbfebfae7fdbfaca6ffbfcdfd7fcc7fe9ff3feaa1dfb7fdfec77eb5fb7edfae77ddfaca6ffbfcdfd7fcc7fe9ff3feaa11f7fdf2f7fdff7dde33bf7ec7ddf7fdf3f77df322b77fdff7bdfaa3f7bdfab7aefddf7c6deb2bb7fde77e9de3bb7cfdd7785df31ff7dff7c7270a9f77de8f7aa827dff7cfdd0fcc7ddf7fdf1c9c8afdef7e7df3f7bdf9f7c823c88faafdff79dfbbf75df31f77de8f7aa13e04f2824eca8,by decide +kernel⟩
theorem r40 : Covered w40 := .cut w40 3 r41 r46.cover
def w47 := halfBox w39 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r47 : Block w47 :=
  ⟨18,0x13fd7f9fc7f1fc7f1fc7f1fcff5fdffca428428eca6febf2fcbf2fcbf2fcbf37dbfdfd7fcc842a42aeccfd3f4fd3f4fd3f4fd5f67dffa842c42ce8fe3f8fe3f8fe3f97e9fbfea10b90b8ff7feb7faff9bfca6fd7fc3fe8ffa83fcff87feb7faff9bfca6fdbfc5ff1ffa3fea10ff3fe1ffadfebfe6ff29bf6ff17fc7fe8ffa87fefffffb1ffa7ff7faff9bfcaa6ffbfcdfd7fcc7fe9ff3feaa10bb2a1efbbcef3bcef3bcef3bcdf7bfef47f312a0aa0bb36f5bd6f5bdef5bd6f5bd5fdbdefa7eb89fa27d1320ab20ba6f9be6fbbf6ffbf2ba09effbf2ef7beb6fecdbeefe7bf1efca7bfefcfbd1fccfbeefe7bf09fa27d290ef3be1efadbeefe7bf28ef3be1efafbeefe7bf09f427ea9207f1fc9ef7bebefcfbeeffbeb1fecc7fb36fdbfa9fee7f19fca47bdefafbf3ef47f33efbbf9efc27e89f4a43fdffadfeffe7ff28ff7feb7fbff9ffca27beeffbfb1ef7bf1efc7be2b6fe7f29fe67f291effbd1fcc7bdefc7bf1ef8afbfefbbfbbef7bf309f427ea920bb2baf6bdaf6bdaf6bdaf67dcf77c5f484ca2ca2eabeafabfafabeafabe9fb3f5f84ea2cea2ebdaf6be9afaedbf5f8cabeafaabebafeebfb3afebe6feedbf36f5bf323afebe1feedbf5f8cdbf5f847f11f4cd7e5fe57f05f817d210ef3be9afebf2afd7fb5fec37ddff7f2dfd7fb5fec4a86bdafaebf36f5bf320ef3be9afebf35f47f31dff7f35f47f32a35f97f95fc17e05f484a2fcbf277d5f8d7f35fb7f5f8c7fb3afec37d5fd7f35f57f320bdf97fb5fc57f213afebfbafebf21feedbf5f8cdbf6fedbfb5f847f11f4cd7f5f97fbb5f57f305f817d210df37cdf37d210df37ea8df37c8dfa26ffbfcdfd7fcc6ffbfcdfd7fcc2f7e5fe57f121effbf36fdbfb6fe47d11fcc7bfefcfbd1fcca77fdfcd7d1fcc77f5fcd7d1fcc877fdfcd7d1fcca8d7f5f97fbb5f57f305f417e2128bb32fcbf2fcbf2fcbf1fd3fdf17e213b0bb09ef5bd6fc5bf29df77ddf2486bdafc6bf1efa7bea1ef7bc9faa77e1df17e211df5bd6fc77ddf48a6bdafc7be9efa87bdef77e09faa77c5f884c4fd3f277d6f57e15fca7f95f2a77e1df77e8dfa847bdefa7bdef827ea9df77e9dfa877c5f88477d5f57f15f2a77e1bf77d1efa77cef8a87beefbbfaefe27d09faa77edf27eaa1df77e85f884c2ebbf6ffbf2adfb7edf248ebf6fc7beaefa8bbdef27eaadf8b7c5f884b7f5ff7f2b9fdbf2efa8bbfef27eaadf17e213a3f8fcadfd7d9fcab7e3df57f0dfa84bbdefafbc9faab7ddfab7ea2df17e212dfd7fdfcab7e39fd7d6f8cfbcefaa8bbfef27eaadf77c9faa8b7edfa17e21389dff7f2dff7fbdfec7bddf8a77f6ff7e2dfeaf7f1df77eb2baf7be6f8eebf36f5bf31efa7bcefaa87bdef47f31efa7bc9faa77ddf47f31dfa77c9faa877d5fc37e85f417e210ff7feb7fbff9ffca37ddfa77cdfaa86ffbfcdfd7fcc7fe9ff3feaa0ff7feb7fbff9ffca37ddfa77cdfaa86ffbfcdfd7fcc7fe9ff3feaa09dfb7fdfec77eb5fa7f99fca37ddfaf7edfe77f28df77e9df37ea8a3df97f95fc37ea11effbd1fcc7bebefbbf9efc27d09faa77fdfcf7d1fcc77e9df27eaa1df77d5fcc77cdfaa17d05f8842eca84,by decide +kernel⟩
theorem trial3 : Covered w39 := .cut w39 2 r40 r47.cover
def w48 := start 1 5
def w49 := halfBox w48 2 false
def w50 := halfBox w49 3 false
def w51 := halfBox w50 4 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r51 : Block w51 :=
  ⟨18,0x7c777dff47bddf27dd91f77bd8ff477d09df77c9ff47ffc77bdff2fc5ba17e47dd91f77dd9ef63fd1df42c77ddf27fd1ff7bdff67fcff6285f91f7647ddf767bd9ff477d09ff77ddf77d099ff47ffc77bdff2fc5ba17e0dd911f77ddf7467fc2f60bc99ff47fc1f442caeb7eff4bbedf2bdd92f7bbd8ff4b7d0adfb7caff4bffc7bbeff6c7cb117c4bdd92f7bddaef63fd2df42eb7edf2bfd2fff1eefbfdaff3fd8b117c4bdd92f7bddaef6bfd2df42f1fc7f1fc7f1ebc7ef1eb33c7ef1ebc7ef1fc7eacbfeff4fd9aff4bfd1744bfeff0bd9aff07d110fc43c8b3a8ff3fcff3fdffcff33f4e730ff462623fddff7f13fc6f7fdfcff296cefff3fc8ffa2f6ecfd3fc4bdb098ff3fcff2243ff2ffbcff3fd1ba1fe47f10ff3fcff443fd88ff0dd190ff7dff7c43f0bf7fa60feecdf3fca4bb29ec3ff3f643f10f2c6fffff8ffbb3fcbdb33f4ff30ff40bd82f263fd0ff07d108ff3fdfffff33fbff3fecffb3189dff7f33f4ff13f6cf7fd98bfbbdff67bdfeccfd2f64bf3098ff3fcff3fcff6ffbfccfd3fcc2fd29899fffff139c6243ffef87f91fc43ffff87f91fc463ffff87f91fc43fcff2623fcff20dd191f7fdf3ff43f10f2cfdfe983fbbf7fffe92efdfb33fcff10f243f31bfffe63feecfd3fcc0bd82f263fdfffff139c6ffe39e4e702f60bc990ff3fd01f442aecd7f7f4dbfb76ddd9377dbd97f4d7d0b5fd7cb7f4dffafdfdbf6225e937764ddfb76dbd97f4d7d0bb5fd7cb7f4ebf7f25d2b7764ddfb76dbdb7f4d7d0b7fe7fbfa6dfd37febc97a0dd91377eddbaf0bd9b7f4dfc1f442ec5fdbfafe9bfa65fddf6fdbf6a8ff8bfa66fdbfa77ddf477f1afa7bdafa6be82f6266fdbfa8bdb9bf2bda8997f5fd7f2245fdefdbd6f5bd6f67c8b3a97f5fd0a17e25e91bf6fdbf446fc997f0dd1917f7df775dd775dd7f44cea83f88fa26deb7afea92eaa7a9bf23ca99bf6fdbfaa6fe82f60bc997f45fc1f4425fdbfafdbfaa66fddff7ddf77f1ef7bf0b89bf6bcaa3fe66fcbf6a65fd7f6fdbfa67fdbfa6fe98917f7bfaf5bdaf66bf3a9afc87f89fa45fdff67e89fa426fdbf27d29bf266fc3f60dd191f76ffb75ddb766df3a0fe2a6df37fae7abfe23e88f2a6ddb7a6df2bfafe88fa23ca99bf6fe9bfa0bc82f665fdbf66fc2f6645fd7f407d10b3a7fafdbfaafe9a7fe7d3fc2fe9bdfcfd2f6cebebaf2bea89a7f9fe7f2249ffafefc917c25e92bfafebf44afc9a7f0dd1927fedd0fc23e8ab7edebb723ea9bbfcff2bfa0bd82f269fd27f07d10a7faffbf6ff29b9fcfd3f6cafcbf6a69fe7fafebfa6eff3fcafe98927febd1fc27e927fefd1fc27e90abfafc9f4aafc9abf0fd837464bdfb7aedc8faaadfb7aedc8faa6eff3fcafe82f20bd9a7fafdabf0bd9927f9fd01f442e1fcbf6febbfaff9bfca67fefffffb1bf6ff1bfcadffffcbff9ffca6ffbfcaff3fecffb1bfa6ffbfaff9bfcaa6277fdfcf7d3fcc6fdbf6fd9a9bf2fe8bf6a6ffdf6bea2fe6f7fafacefd2f64bf31bf2bd8afaa261fcbf6fe9bf2fea99ff4ff1bfa2fe99ffbffffec6feb3fbff9ffca6febfcffb1bfa6fcb9aa67ffffc4e71bfa2e698907f1fcbaf87f91fc27e907f2fdbfa2fe9bbf87f91fc27e9187f1fc7f41fd8bbf87f91fc27e90bf2fc9bfa6fc9faa621fc7f26fd3fc2fe883f60dd191f7fdf3f743f31b7edf3b743f32bbfaff9bfc23e88f2a6dfb7cedd0fcc6dfb7c6a729bf6fe88f223ea9bbfee7bbf4ff31bf2fea82f60bc99ff7fd0fcc6febbfaff9bfc23c88faa6fd39c2e699bf4e70b9a0bd82f2641fc7f66fd39c2e6987f607c81f442eca,by decide +kernel⟩
def w52 := halfBox w50 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r52 : Block w52 :=
  ⟨18,0x7e779de779de779de77bdf77fd0b29b29bae7b9ee7f9ee7b9ee7bbeff43c8ba9b3a98ff3fcff3fc8ff6423bcef63bd8ff243dcf763dd8ff43fd087f3fd0ff7ffffcbffffefffb109effbf3ff47f11f4c3fcff7ffffcffd1fcca3fd0891f7fdf3ff43f10f2c3fcff7ffffcffd0fcc3fca8ff23fd910ff42a3fcef3bd8ff3fc890f73dd8ff43fd08ff7bfefc3ff1f447d11fcc7bfefcffd1fc47d3190ff3fd0ff63fcff3fd0ff3fd18ff4a7ffffcfff1fc47f30ff3fcff4463fd0908fffde0fe43f08fffde0fe43f098ff43fcff63fd01f407c90a9bb367d9f67d9f67d9fa7dbf7f23c8abb1bb197f5fd7f5fc97f6425bd6f65bd97f245dd7765dd97f45fd087f5fd17f7fd7f5fdff5fd9fca425fd99f7fdff7fd99f4a2cadfd7f5ff792ca7e9fa64b9299aea67a909efdbd7f5bd6f67c99f22467d9fe4513397f67f21f4ea5fd7f227d297f5fdff67e99f67e89faac5fd0891f7ddd7f5dd775fd17f442fe7f97fd38922cebe60f2ea5fd7f423ca97f5fdff67eb7fa67a9fe23ea97f2c5fc97f6445fd0b17f5bd6f65fd7f2245dd7765fd17f425fdef7bd9f67c9f44aa5fd9f427d29ef7bd9f67c9f44aa5fd9f427d29917f5fd17f65fd7f5fd17f5fd197f4c7fd9f67f2b7fa7fa9fe27ea97f5fd7f4465fd09097f7df77ddf7983cbbaa0fe23e897f7df77ddf7983cbbaa0fe23e8997f45fd7f65fd01f407c90b1ba7f9fe7f9fca7f6429be6f69bda7f249de7769dda7f49fd087f9fd27fbff9fe7f2b7fe7f39fca42bbfeffbf2b9f27e89f4a9fe7fbff9fae7c9faae9fd0892f7fdff7caffc8fa23caa7f9feffe7eb9f23eaa7f2e9fca7f6449fd0ba7f9be6f69fe7f2249de7769fd27f429feeffbfefcae7c9f427eaaefebfafcae7c9fa27d29927f9fd27f69fe7f9fd27f9fd1a7f4ebff9fae7c9faa9fe7f9fd11a7f42429fff743f08fa29ffb743f08fa269fd27f9fda7f407d01f242e61fdffbffffec67f9fce7d9fccadff9fca7f99fca47ffffcbfffffffab7fecdfeffefff1ffca7ffffcbfffffff3bffece7f9fa67bb9fce7d99ccadff9fa66bb9fca67999ca427bfef67e1f4eafbf3ff47d11fcce7e9fe67f09fa27d29ffffd1fcc67f9fce7d1fcc67d299f67e89faa7ffffcffd1fcce7e99e6672b9fa7f99fc27d09faa2247dff7be60f2eafdf3ff43c90fccffef9e7e708fa23ca9fffff3ff43f33ffbff9ffc23e88f2affff9effd0fcce7e99e6672b9fa7f99fc23c88faa44ffff9effd1fcce7e99e667299f67e89faa07d01f2421fc7f41fdbeffbe1feefbf39f47d11fcce7e9fe67f09fa27d2bafebe1feeebf3bf47d11fcce7e9fe67f09fa27d29907f7ffffcbfdf9adffb37fbffbffc7ff289fffff2fffffffeadffb37fbffbffc7ff291bfeff2ff6e6bbfecdfeffefff1ffca6ffbfcbfdb9aeffb37fbffbffc7ff2919fffff3ff47f319fe7f39f47f319f4a67d9fa27ea9fffff3ff47f339fa67999cae7e9fe67f09f427ea890bf77fe0f2efdf3ff43c90fccffeffe7ff08fa23cabb76fe0f2eedf3bf43c90fccffeffe7ff08fa23ca9bfffe7bff43f33ffbff9ffc23ea87f2ffff9effd0fccffeffe7ff08faa1fc93bfee7bbf43f33ffbff9ffc23e88f2a64e7f9f87fbb9f47f319f67e89faa07d01f2426eca,by decide +kernel⟩
theorem r50 : Covered w50 := .cut w50 4 r51.cover r52.cover
def w53 := halfBox w49 3 true
def w54 := halfBox w53 4 false
def w55 := halfBox w54 6 false
def w56 := halfBox w55 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r56 : Block w56 :=
  ⟨16,0x1f5ed7b5fad7ecedfaf6ad5f57ed5fbd7cf5f2bd7f5d37ccedebb72dea9bd7f5d0fccedfaf6aedfaf623e88f2aebf2fcabe82f60bc98bafb5ed7eedfaf6acd5f57ef5f3d7caf5fd7ede937ccedcb7aa6edfd7edfaf6a43c90fccf5fd7c23eaad7abebafaebcafaa0bd82f262e97e5f49de7f4eded7adeab7ecedebb7edf1b7caaffbfaefdbfc6ff291bd7f5f3d7f5e92fccebebaf2bea98a779dd3b7edd0fccedebb723ea9bafcbf2afa0bd82f262aff3ff7f2adfefebbf2fea9a7fafebfa6b7fbfaefcbfaa64edeb7adfabf4cedeb77eddbd7ceddd7acaf5fd7ebebd7eebe92f64bf33afaebcafaa62edfb7edd10fccedebb7edf08faaebfaf4bf33af2bea82f20bd98b91af7ddb7aebfa975dd775dd7ca4aa6bb98bd7ebeb3d7b7ef7b5ed7b5fd7aa462f5fd7cecebfafebf33afeaebfafcecf5f5fddfaf62aedfaf6ddf77cddd2af6bdeb76abdad7aeaeeddafebc9ad7eb5ebbd7cf5dd7ccaf5fd78dfbbd7cf5d37cc6bfafcebd2fccefe3fe4ff19af6bcbafcebd2fcc2aedeb7e6df0b762dea99f76debafebe0fee6edfaf6cf5fb7a43f33b7edeb7eeeddb7ccebea9e6a7188fa23cabafebe2feeebd2fcc6bdafa2bea82f60bc989bfeff2bfeffbbfec6fdbf6fd9a9bfdffbf6b7fabdfcf7ddfcca77fdfcf7d3fcc6ffbfcefd3fccaebeafe6bf0bf62fea987f1fc7f1fcff6febbfaff9bfca621fd189bfaff3fec6febbfaff9bfca677fdfcf7d3fcc6ffbfc6ff3bf8ff93fc6a6fcbf62fea991f7fdf2f7fdff7cefdfb1b7edf3b76df32b77edf77bdfabab7bdebbf7cfddf7cca7ffffcbffffefffb1bfeff1b9cadffbfdfeffeaeafeffaefff3ff7ff3293b7eddd76de9b74e6fd3bb7ceded7adeab74afd337eccdfb1b7edf3b76e731bfeff1b9c4aedfb7adfaab7e6df29bd7ea62f68bfbbd7cebfafeebf92f64bf31af6bcbafcebd2fccaebeafe6bf0af62bea989f7fdf3f743f31b7edf3b743f32bb7adf9b7c23c88faa7dff7cfdd0fcc6dfb7cedd0fccaedeb7e6df08f223ea93b7ede0feeedf3b743f33b7adf9b7c23c88faa6ebfaf8bfbbaf4bf31af6be8afaa0bd82f2624e,by decide +kernel⟩
def w57 := halfBox w55 7 true
def w58 := halfBox w57 8 false
def w59 := halfBox w58 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r59 : Block w59 :=
  ⟨17,0x157d5f45dd7f4edeb7a75db7a6df1b76dd1b76ddb76a6dd19b7cadeb7add2b7addab746eaae75db7a6df1b76dd1bf6dea9a266df2b7addaab9eaeadfb76ddaab7adfbab7ea6febfafebfae4bbab9eaaffbfaaffabfea4675ddf6bdef66be8bd775daf6bcabb2aafabc9afabeaafabf9afaa69afcaa6baa962aa5ba9df75daf6bc2f66af5dd76bdaf0bd9abb0aafabcabfabdab7ae7aa962aa5ba9df6fdbfa7bdafa0bd98abfafdbfae4bb9af6bc9a911d775dd7c6fd11af6bdafc2a6beafaaa4aa2fe8bdbaafaa7aafe2be8af6a625dd774edeb7a75db7a6df2b7add9b76dd1b7cadeb74a6dea9a6df2a9a6aa4baa92ae75db7a6df2a9a83fa0f2e6deb7adeb9aa4aa92eeaa7a92b7add2b7aa7bab7e23e88f2a66bdafaabea9eaa7a9afa0bd82f2626fd7fafdbfa6a77dbf6feaaafabfaafe2fd8bfaa65fdbf6fe99df6fdbf6aafcbfa2fda991b76ddb76dda99b76df31b76fd1bfc4ddf77adeb76adeaf7aeeadef7ae5ff7fdfeb9bfebbaf9e24edfb76adeb7eafd3ab7e6a77daf6be9af67bd89df6bdafc6bd9ef62c6bdaf6bf0aaafaa7aafe2bd8afaa626ddb76ddb76a66ddb7cc6ddb746df13775df77edeb7add2bb2b7adf9bab7add3ab7add2b7aa7bab7e623c88faa6bdafc6beaaf6be8afaa0bc82f662c,by decide +kernel⟩
def w60 := halfBox w58 3 true
def w61 := halfBox w60 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r61 : Block w61 :=
  ⟨16,0x5d775f3576fdaf65ddb766dd1b76df1b76ddb7a66df29b746bdaf6bf1af6be9afca2662e6fdaf65ddb766dd1af6be9b76df1b746bdafc66dea966dd2a96aaa78aa9e62e6ddaf6bfafebfa9eeea6a9eaa7b889b2b57d5f15f5fd7fafd997f4abd8977ddeb7bdeab76e5deb7adf991ab7abdaafabcab7aa5ab74aa58aa9aeaa698b5f5febf6bfeaaf6eddd77adeb7bdea9977adeb7bdea993bafabe9afea4aa9aeaa698b5fefeffaabdbb77edfb76bdeb76bdeab9afebfa9e2aa698b33ab7addaafaa49ad7eb5eba9d775f1af6bf1bf6fe99af6bdafc22aabeaf2abea92eadf8b7a2dda99f75ddb766dd29b7c75dd7cebdb76df3b76dea96ea6dd1af6be9ba92ea73aa9ea6d5f57c5dd775dd3b7ccadeb7add39ab7abdaa9e6eadeb76aa5ad7ee23e88f2a75dafa6beaaf6be8afaa0bd82f262,by decide +kernel⟩
def w62 := halfBox w60 7 true
def w63 := halfBox w62 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r63 : Block w63 :=
  ⟨22,0x15dd7745dd1d775f1d7cd5f57cd5f15755d5755db76ddab76dea9aaa5aa9eea6beafaa7a99b76bdab7aaa7aa962c4cc55d5755eb75ddb7aa69b9afabeafeaa7aaafaa7a9ab7aa7aa9624c46ddb76de9ab75dd77aa59aa96ea6beafabfaaafa6bea9aaa6b99b7adeab7aaa7aa962c46ddd76ddb76a6adeb766dea9aaa5aa9eea6beafaa7a9b57adea96eaa7aa9626deb76ddb76aa6ba9afabea9ea66deb7aaa7aa96246ddb766bdb57adfaaf66ddb7aaa5aa96aa4ba9b76deb7aa79a9afabea9ea64ccadd776ddb76deaaa9a6e6deb7aabdaafa6dea9aaa5aa92aa6b9ab7aa7aa9626deb75dea96ea6ddb7a6bdaafaa7a9ab7aa7aa962cadd776deb7a6aa4bab7abd9b76deaa96aa4aa9aeaa499b76ddaf66adeb765deb76aa5bab11b7addb7aa6ba9afabea9ea6adea9eaa589b76de9afabea9ea6c6ddb76adeb766deb7aaa5ba9b76deb7aa7a9b1312a92ea65dd7745dd1d775f1d7caa69a0fe83cb9775dd1774d5eafeadeaf6aa7b9977addaa96b5fb88fa23ca9d76beaafaa7a9d76beaa9a8bfb9afa0bd82f26,by decide +kernel⟩
def w64 := halfBox w62 2 true
def w65 := halfBox w64 4 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r65 : Block w65 :=
  ⟨18,0x55f57d15f475dd7c75f2afabc95755d5755daf6be9afabea9ea2c4cc55d5755dafabe9af6beaafaa7aaa9624c46beafa6beafaa7a8b11af6be9afabea9ea2c6beafaabeafe6bea9aaa6baa9626beafa6beafaa7a8b1afabeaafabf9afaa6aa9aeaa589afabe9afabea9ea2c46bdafa6beafaa7a8b12a96ea257d5f457d1d775f1d7c6beafaaa4a8a37e8ddbaafabfaafaa78ab7e2de8b76a,by decide +kernel⟩
def w66 := halfBox w64 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r66 : Block w66 :=
  ⟨25,0x157d5f457d1775dd177475dd7c75f357d5f357c55d5755d576beaf6beafa6dd77adda9afabe989afabe9ba9b76ddab76dd77adda9b76ddb7a6adea9eaa7a99b75deb76aadea9eaa798ba9d76ddaf6be99af6aabeafe6bdb7aa6aa96aa78aa9aaa5aa92ea62c4cc55d5755d5fadd776ddb7adeb76aadea9baaf6beafae62add776ddb7adeb76aadea9baaf6deb7a6beafa62abdb7ade9afabe9b89b76ddb76ddaa9af6bea9a266ddb7aa5a9afaa698bab7abdab7abea9eaa4baa9eaa6aa96aa4ba989311b76bdab75beaf65ddb7cade97746bdaf6bdafa2a6bf2afa62ea6beafabeaf2ea66ddb76de9ab75ddb7cade977455db755db7caade91b76deab7addab1b76ddb76a6df2b7a46ea75db746bd9d7cabdb7adeb7abdb9ab74abdba9d76dd1af675f15755db76dd9af6c46ddb76de99af6c6ddb7a6bdaf6bf2992baafabf957addafabeaa92e46beb7aa7aa962caddafabeaa92e4aa7aa9aaa5aa92ea62c46beaf6beafa6beb75deb76eadfaaf6a26ddaf6abdb7adeaaf62a46bdaf6ddb76dda9af62ac6beafa6ea6ddd76ddb76a6adeb766deb75deb76eadfa9b76beb7aa78aa9e6adea9eaa7a99b7add77addbab7ea6ddb7aa69aa9aaa7989b76deb7aa6ddb76adea9eaa7a99b76deb7aa6ddb76aa69891b76deb7aa6ddb76adea9eaa7a99b76deb7aa6ddb76aa699b7adeaa96e26ddb76ddb7adda9a933a9d76bdaf6be89af26bdafac6bdaaafabf9af6bea922aa6aa96aa4ba989afabdb76bdab76beaf26a6beafa6ea6deb76ddb76adeb7adeb7466aea75db76bdafa66bdaaafabf9af6dea962aa6aa96aa4ba9891af75db76bda89af6bdb76bda9af62d5eb7abdb9b76ddb76dea9a6a66ddb76de9b1af6be9afcaa69b8a9b76ddb76de9a9af6be9d76beaafabf9b76bd9af6aa6ba8993315fadeaf65ddb76ddb7aaabeb75dd2afabfaafe62adea99afabe9b8ab75ddb76ddb7aaadeb7addbab7e5deb764adea9baaf6deb7aabdaf6beaafae62abeb76beafa6e26deb7aabdb76bdaafae6cadeb76ddaf6be9ab7ae646ddb76ddafaa49aa9af6bdafaaa6899b76dea9aa6bea9a626ddb76dea9af6bea9a266ddb76dea9afaa698b1b76ddb7aa6bdb76bdaa9a266ddb76dea9afaa6989b76ddb76bdafa6a6c4eadeaf6adeb7aa7baa9eaa6aa96aa4ba9895f6ddaf6abd776ddb76ddaab7a6abdba89b7add776ddb76ddaab7a6ea6ddb7a6beafabfa99b76de9af6bdaf6bf2a9bab7abd9b7adea9eaa7aaa9aaa5aa92ea62c57d5fafeaf66fd7fafda9afabe9b88ab75ddb7ade9bab7addb7ade9ab7ae6ddb76ddb7aa5a9a9b76ddb76a4adeb76add2a96ae626ddb76ddb76a6adeb765deb7657eaf26ddb7aadeaa9626eac46beaf6deb7adda9afabe9ba9b7addb7adeb76aea6ddaf6be9ab7abd9b7aa6aa96aa4ba989b76de9af6be9b76bd9b7abea9e6a26c6ddb76adeb766deb7a6deafaa4a9ba9b76ddb76dda9b1313a9895f57d15f45dd7745dd1d775f1d7c55d5755d576beafadeaf62abdaafea6ddb76adea96a75ea9aaa69aa9e2c4cc55d5755d5f6ddb7aade9afabe989b76deab7a6dea96aa6aa92aa69aa9e24c46ddaf6adeafabc9a9afabe99b76ddb7a675dd7aa6aaa9a6adea96aa5aaa9e2c46bdb76bdaafaabdaafea75db76ddb766aa5a9b7aa5aa9aaa4aa9eaa5aaa9e26beb76beafa6abda9b775ea9a6adea96aa5aaa9e246bdd76ddaf6aaa789afabe9b76ddaa9aaa4aa9eaa58aa9ea6ddb7adea9af6be9d76beaa9a264cc57db75ddb76de9a9af6adeaf6a26dd776ddb7a6a6dea96aa6aa926adea96aaa7895f6ddaf6adeaf6a26ddb76deaa966adea96aaa78b15f57dbf6bdabfabda889b76deab7a6ddb76aa6aa9a6aa789b76ddafaa4a9ab7abea926ac46beb7abda9b76dea966adea96aaa789b76de9af6be9b76bdaa9a26c6ddb76adeafaa49a9312a9ea62e57d5f457d1775dd1774d5f57cd5f15755d5755eafabeaf2eadeb7addbaafaa798b13315755d57abeb7abdbab7adfaafaa7989312afadeaf6eadeb7eabea9e62c4abeafabcbab7adea96eabea9e62abeb7abdbab7adfaafaa79892b7abdaafabcab7aa5aa962aa6bab7abdab7abea926e4ccadeb76adeafaa49bab7addab7abea926ec4aa6b9897fabd977addaa962b5fad7aea,by decide +kernel⟩
theorem r64 : Covered w64 := .cut w64 4 r65.cover r66.cover
theorem r62 : Covered w62 := .cut w62 2 r63.cover r64
theorem r60 : Covered w60 := .cut w60 7 r61.cover r62
theorem r58 : Covered w58 := .cut w58 3 r59.cover r60
def w67 := halfBox w57 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r67 : Block w67 :=
  ⟨10,0x1d5f57d5f57d5f57cdf97edcb76a6ec4ec4,by decide +kernel⟩
theorem r57 : Covered w57 := .cut w57 8 r58 r67.cover
theorem r55 : Covered w55 := .cut w55 7 r56.cover r57
def w68 := halfBox w54 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r68 : Block w68 :=
  ⟨19,0x7d775dd775dd775dd76dddff5fe9fa7a2fee0bd82f226ca4ca4eb5ed7b5fd7b5ed7b5eb7b7f2fcbf0937c4dd9ba933a93d7f5fd7f5f3d7aec75dd7a75ebd7ceb5ed7ab5ebd7ef5fb3d7f5fd7f5f3d7aecf5fd7c8dfa376ef5fd7ef5f937c4ddb1bd7f5fd7f5f3d7aecf5fd7c83fa0f2ef5fd7ef5f90fc43cb3d7f5f29ecf5fd7c8bfbb2fcbf12fcc0bd82f26275dd7af5f2d7b5ebd7f5fbbd7ec75dd7af5f3d7cbf292ef5f93764df319d775ebd7cf5fd7f5fbbd7e43c90fcc75dd7af5f32fcbf12fcc0bd82f262a37cdf43dcff4f5fd7ef5fd7f5fdff5fd942ecf5eb3ffe739ce4ecf5dd775fd7cf5f33bf9fe7ffc8e7b93d7f5f3394cef5ed7b5f37ecdfbb33fcfd39cc4f5fd7ecfd3b37ec6f5fd7ef5fd7f7fd9e4cbf2fca78b3296ecf5fd94f5f29cc8bfa2f6ecbf29ecbf92f64bf3188f73dd3d7f5fbd7f5f374f5ff7ca5b3394ca4bb292ecfa729c83fbbd7cdd337ca7bb37e43c90fcc6f5fd7efa62feecbf29eca7b32fcbf12fcc0bd82f2623fddff7f2dfcffb3fec677fdfcf7f3fc4ff318ff3fdfffff33f4ff3199dff7f33f4fd93fcc647dff7cbdff7efdfb0ff7ffffcbffffefffb093d7f5ddff660fe2ef5ddff660fe2eaef5fd7ef5fbd7acb7ef7cdf374df318adfbdf37cdd37cc62acdf37ecfd3b37ec6f5fd7f6522feef5fd7ef5fbd7accbf29ecbf92f64bf3189f7fdf3f7fdfbf7e43c90fcc7dff7cfdff7efdf90f243f313d7fa60feef5fd7f5ebbd7eccdf374cdf29eecdf90f243f31bd7fa7be98bfbb2fcbf12fcc0bd82f262a4ec,by decide +kernel⟩
theorem r54 : Covered w54 := .cut w54 6 r55 r68.cover
def w69 := halfBox w53 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r69 : Block w69 :=
  ⟨16,0x17def73dcf73dcf73dcf73fdf7fdd0fcc264a64aecddd775dd775dd775ddb75ff77be6f92e23e88f22a64c64ce9de779de779de77adf37fdf299399387f7dff7cbddf7addfb377bdf9f7c7df289f7fdf3f743f33f7bdf9f7c23e88f2a27ddf7afdf3f7bdff7efdff7eacddfb377ddfaf7efdf1f7ca7ddf7afdf3f743f33f7bdf9f7c23e88f2a261fdf77debf7cfdef7fdf9f9acddfb377ddfaf7efdf1f7ca27ddf7afdf3f743f33f7bdf9f7c23e88f2a21fff77dff7be7abbf7cfdef7fdf9f9addfb3377ddf794ebdef94efdf3f77df328bf7fde0feefdf3f743f33f7fdef7eefddf7cc23e88f2a264eca,by decide +kernel⟩
theorem r53 : Covered w53 := .cut w53 4 r54 r69.cover
theorem r49 : Covered w49 := .cut w49 3 r50 r53
def w70 := halfBox w48 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r70 : Block w70 :=
  ⟨19,0x11fddfb7cdf37cdf37cdf37cbf77fdf4ff3190a90abb35f57d5f57d5f57d5f4fd9f6fcbf6a642c42ce97e5f97e5f97e5f8fe9f6fcbfaa642e42e1fddfb7fdfec6fdbf6aefebfe6ff299df77d3fcc6fe9bf2fea987f6febfcffb1bfaefebfe6ff299df77f3df4ff31bf6ff1bfca6fcbfaa646ffbfcaffdfefebbbfecd7f5feb7fbdfc77f29df77f3df4ff31bfeff3bf4ff329bf6fe8bfaa61fdbfaff3fec6febbfaff9bfca677fdfcf7d3fcc6ffbfc6ff29bf2fea990bb299efbbcef3bcef3fcef3bcef7bfef47f318a918abb36f5bd6f5bd7f5bd6f5bdafdbd7fa7d389fa27d298b118b3a6f9be6f9fe6f9be6fabfef27ea98b918b87f7bfefcbbdefadbfb36fbbf9efc7bf291effbf3ef47f33efbbf9efc27e89f4a41fdef7bebefcfbeeffbfbeffbfab36fecdbf6febbfbefc7bf291ef7bebefcfbd1fccfbeefe7bf09fa27d29187f7bdefafbf3efbbfefac7fb31fecdbf6fea7fb9fc67f291ef7bebefcfbd1fccfbeefe7bf09fa27d2907f1fc7f1fc7f21fd87f2441fd87f21fd87f1fd893effbe1feefbf3ef47f33effbeefeefbdefcc27e89f4a462ecaf3dcf73dcf73dcf73d9f6bdff64ca2ca2eb3ecfb3fcfb3ecfb3e9fbfd1f44ea2cea23fcff3fcff43fc990df37c8df23fd18ef3bc8ef23fd8ff641fcff63fdfffff2ffcffb3fec6477fdfccfd3fc4fdb0ff3fdfffff33f4ff30ff6a3fd8ff24467bfefcffd1fc47d30ff3fdbfeff33f47f30bf4a3fd198ff64a37cdf23fd0ef3bc8ff3fd98ff643fcfff7e3fe4ff18fff7e3fe4ff18987f3fd8ff63fc91effbf0ffffe91f447f31effbf3ff47f11f4c23fcff3fd0ff3fd08ff4a7ffffccfd1fcc3fcff3fd108ff4663fcff23fd03f60fd1928bb34fd3f4fd3f4fd3f1fcbf7f64ec2ec25fdbf6fdbf24657d5f257c97f465bd6f25bc9bf65fd91bf1fd7f46fdbf46a6fddf6fe8bfa67fdbfa6fe919ef5bdaf66bca9afc5fd7f627d29bf6fe997f64c57d5f25fd16f5bc97f6fd997f645fdbf77dbfa2fe9987f6fd97f65fc91af6bc9afcdfd7f5fd97f2afdbabfe27e89f4a6febf27ea99bf6fe83f664c2e9febfafebf24697e5f297ca7f469be6f29bcabf69fd92bfcffbfcaaff9f4ff0bfa6eff3fcafe91aefebeb9f27eaabfafe9a7f64e97e5f29fd26f9bca7fafd9a7f649febfe7d3fc2fe9987fafda7f69fc92efebebaf27eaabf6fc9faa6afebfa0fd993887f2fdbfaefebfe6ff299ffbffffec6fdbfc6ff2b7ffff2ffe7ff29bf6ff2bfcffb3fec6febbfaff9bfca6477fdfcf7d3fcc6fdbf6fd9a9bf2fe8bf6a7ffffccfd3fcc6fe9bf2fea919effbf3ef47f31afebf3af47f32bbfaff9bfc27e89f4a6fdbf47f31bfa6fc9faa6fdbf47f31bfa6fc9faa666fd3fc2fe83f60fd1907f2fdbfaefebfe6ff299dff7f3df4ff31bf6fda8bf2fda9dff7f3df4ff31bf6fda8bf2fda8987f2fdbfaefebfe6ff299ff4ff1bfa2fe987f2fdbfa6fcbfaa67fd3fc6fe8bfa6247bfefcfbd1fcc6bfafcebd1fccaefebfe6ff09f427ea9effbf3ef47f31afebf3af47f32bbfaff9bfc27d09faa26ffbfcefd1fcc6fe9bf27ea9bfefd1fcc6fe9bf27ea999bf6fd3fcc6fcbfaa0fd83f4642eca64,by decide +kernel⟩
theorem trial4 : Covered w48 := .cut w48 2 r49 r70.cover
def w71 := start 2 4
def w72 := halfBox w71 1 false
def w73 := halfBox w72 3 false
def w74 := halfBox w73 5 false
def w75 := halfBox w74 6 false
def w76 := halfBox w75 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r76 : Block w76 :=
  ⟨16,0x6ebb6ed7f5dd555730123ebfae2b6bfafebfaeab3ebfafebaafaf23eb6aeb2babf6fdb4eefbbad6d37bd6d35b45ae323ebeaf6bdaf323b3dbf5dd5045af16b8cfaebeb3aeaa2ebfaebeb26eabdbf6d1bccf6ebdb26eaa3dbd6f2dba16d05b884baedbf5d55c48f6fd74afafeb821eabdbf6d5bccf6cdbaaf5d55c3569047811c23d7f5d17ccf5c97aaf5f57cb5e8578805d017040bafebafaf6bfaf1ebcaafaedbb5dd5557013ebacfafebfaeabebcfaf2a3abeaf3abefaebdbf6fbd775413eba5af16b8cfacebaa8bafebafac9baaf6fd7f5c11b446f33dbaf6c9baa8f6fdb56f33db36ea85b416e212ebfaebeb21eabeb75507041f33ebfaf087aa8fadd55af33eb3aea847011e23d775517cc75497aab5ed7a15e2017405c103bd5f55ef77dd748f543ebceef56ebb6ed7554123d5ef56b3ebfaf3b3d5daf6ddd75540ef562bd5bafaabaefadebc6aeb2bd5eefbded43bd54faea3d59afa6b8ef57ebe5ae16bcc755ebc3ae0ebaa87afebcfad1bcc7afebcfad1bccafafebbafbbeb7af309b426eabdff7e1feef7d1fcc755d7c27d09faa757d745f31d525ea821d5f6d5bcc755dbc36ea85b416e213ebfb7bed81fb9d541c107ccf56d5e757087021eabd5f579d55af31d53aea847811c21d5f5d17cc75497aa75555c3568578805d017040e,by decide +kernel⟩
def w77 := halfBox w75 7 true
def w78 := halfBox w77 8 false
def w79 := halfBox w78 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r79 : Block w79 :=
  ⟨21,0x5eb7ae9ebcbaeeb8dbf7fdff7fffe2136fdbf6fbbe97ae0dbf3beffbc97aafbe3ef8840def7bdef7bbef7ba6d2bb7504def3bfbfec87aafee3fb884daf6bbafaeb8dae97ea5f897421c097aadaeeba56bb3bebfac97aafae3eb8840abb6d50bb6f5b5502fdbd42fb8a552ebabafaabad5bafaebaefaf6fdef6bdafeb8840abb6eddf6974bbe2efabbfaaad5bd6f5bee087aaa55283ad5bafaebaecaf55df75d1d7c76fd54b5683bdbf552d5eb56ebeea8f57bbf6fbbf6d3db4846fdbf7fea9df975df49fe213bdef7bd0f75133bdef43dfef65f477ea7f884f767d8f7527f8e0eefb5e7edfb11e21fba7eeabdbed65b496f9dba11c047884f565596e27b889ee383bd5f56121db76d1d7b54126be9ae3bd5eefbdef7bdf75103b5ed7b547ee9fbaaed703bd548f55d7f5426b8e9afa6b8ec76ff59efa1d7b5411db7ee1d775c132ad5baf8eb83aeaa1eb7ae9ebcbaeeb8bb6d50eb56ebee26d09baa75dd7cf761fe4f57d5e0b56d1e26d09baa875fd50f56dbea16d05b8847adeba7af2ebbae2d5eb57887021ea9db76e9dbcf5fd5ef5792db3552d5eb57887a21c2a3dbf57d5aef552d59afbad53aea847011e23d5f57ad525ea9d775e8578805d017040,by decide +kernel⟩
def w80 := halfBox w78 7 true
def w81 := halfBox w80 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r81 : Block w81 :=
  ⟨10,0x5fb76e2dbb56dd0eb77abd5f5c2d5ef57ad5baed78b57a07e0a4baeeb8b6cd548b57ad5e21e8870a76ddba76d2dbb57ad5eab54dbaab5655e3569047811c22d5b5617eeb5497aab5655e75e8578805d01704,by decide +kernel⟩
def w82 := halfBox w80 1 true
def w83 := halfBox w82 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r83 : Block w83 :=
  ⟨9,0x5ebbb6ebb56f54e0bb6d5086fa1b4eabaeeb8bb6d50eb56ebee26d09baa75ddf4b57d5e0b56dd4b47ad50ab56d1e26e89b4a8b56d596fb9dba16d05b88,by decide +kernel⟩
def w84 := halfBox w82 3 true
def w85 := halfBox w84 5 false
def w86 := halfBox w85 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r86 : Block w86 :=
  ⟨4,0x1b56ebe3ae8eb8,by decide +kernel⟩
def w87 := halfBox w85 6 true
def w88 := halfBox w87 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r88 : Block w88 :=
  ⟨5,0x1b6ed5ebeef5e8b552d59afa6b8e,by decide +kernel⟩
def w89 := halfBox w87 6 true
def w90 := halfBox w89 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r90 : Block w90 :=
  ⟨6,0x5db76e9db475ed5049afa6b8,by decide +kernel⟩
def w91 := halfBox w89 8 true
def w92 := halfBox w91 5 false
def w93 := halfBox w92 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r93 : Block w93 :=
  ⟨7,0x6d575ed508f5fd5076ea55e16e05b48,by decide +kernel⟩
def w94 := halfBox w92 3 true
def w95 := halfBox w94 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r95 : Block w95 :=
  ⟨16,0x7bfeffdf44effbf7feabdfefddfeffdf487fe9ffaaf7fdf44840eefbb7ee9fbaaf6fbbeefbbeefdb4aeeef3dbf6d3dba4e76e847811c2101bf6fdffaa77e5d97d27f8846ffbdef5ffa9fe383bdc7fdff9fe21ffa7feabdd9765f89fe21df97e111df77ea7d897527f8e076fbbeefdb44ef7bd0ef7c5076d24580e87eddb4aef7bdef7fdaa491427be11e23c5f16047807edfb11e21fba7eeabbbef7bd0ed43f5a9ee39fb7ec47887ee9fbaacf55dba9765b491425b476ea5b896f9dba11c04788476ddba76d27595521fba95527b8e0e,by decide +kernel⟩
def w96 := halfBox w94 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r96 : Block w96 :=
  ⟨27,0x5bfefdffaa77fbfefdffa7feabdf77d1213bfeffbfeffbf77fbfeffbf77fbfeffbf97d383bfc84eff3fff7d2a478e08a4e0eff39ffefdffeffbfffe478e0eff23a1ffa7feabdfeffbfefe5f4eeffbfeffdfeffdf4840eff2bbfeffbf97d2478e0eff3bf77e5f89fe3bbf77fbf91c229df97e2478e0effbf77e5f891e3832bbf97fbdfa97e25fe4e0effbfeffbfeffbf77ea47897d382b8339dfeffdfeffbf11c03bfcf7d27fe8e87fe9ffaa8f7fdff7d3df77fdf8af7d25fee8440eefbbeeddbeeffba11e04708a4f6fbbeefdbaf6d123fbaeefbbeefbbef7fbf1e047809143bbbc4eef1fbff4470871c2babbbeefbdeefbbf6fbd11c21384780eef2bbbef7bbeefbbf6ebdba96e3904780eeef3bfeffdf97e47884eeffdfefe47084ef7dd4f7ea478e0f6fc5f1e23dba11e03bbeffbdf7ea4780eefdb4f6e84780eca4f1447811e04700eefbbeefbdeefdba11e02450eeef2933bbb76fbff1c4780eff047084effbff7fbff1ea47884eeffdff1c4788477fdff1e22478e0f6fc7811e03bbeffbd0f144780ec76fbff7ebdf477ebc7091e047084e71c4780eefbff144780eef1dbf7fc7091e047084f143b3dbfefc788aa411e23dbf1604780eeefbbeeddbeefbb76fbf11c23dba4eeef3c5011e04708a4ece7edfb11e21fba7eeabdb76ebbbeeddbaaeef3bbeefbb76fbff7e5fe411c04708ae4eef3bbf6ebdb476eabbbf6fbfeffdf491e3bfcf7e8478011c04708aeffbff765f897e383dbeee5be8f6e5b896e384780eefdb96e25b8ecf6e5d91e04708af1447811e04700f6e5b896e13bbbeefbb96d3bbbcf6e5d97d247811c22bdb11e047811c03b1db77fc711e23dfa11c0470876eabbb76e5b8aeef1db96e25b84f6e5b896e3bdba96e5bee4eeefbb76eabbbeeddbeee5be8a4eefdbeee5be8a96e5be4eeefbb96e5be4ec76fbff7d3dfa11c04708f6d1dbaaece76e847811c23dbf6fdbf6d3db4f6f3db496e5b496fa5b4eef6e9dba11e047084406fdbf7fe9ffaa77e5d97d27f8846fdbf77dbf7fea7f89ffa291df6fdbf77e9df447fddf4a9f7a1bfefdffa7fea7f8a6ffbdeffbde77e5f897e3bfc97e5f8ea40eff1bf77d27f8ef5df47fe9df49fe5f49ffa03bfefddf97e5f8840c77fff9fe22a927d9765f849fe3a7fe9fe27fe806fdbfc77dbf6fddfa77d127de87febbdef7bfeffdd9fe383bdcff7dd4aa49ffa7f89ffa031ff7fe7f887fe9ffaa77ddfa9765d89fe21df77ea5d844076ddb4ef7bdef7bdff6a93bbdef7bdff6a91bbef5fbaaef7bdef781dbf77bdef7bbd917823fd76d2a29381bb7ee7d8a6eddba76d1dba9765d89f62127d97527d8ee6edfb7efc5887eeabbbeeddbef7c5f1603c5084e6eddba76d3bdef7bdf7693bc5091624508eeedbb76e9db4ef7c5091624508ec76ddbf163c588a46edbb76e9db447eea458e0ef7bbef783bdef7bd76fdd9f6229027d97527d8eeeedbbef7c50a6eddbef7bd0f14213bdf17c580c76fc5f1622939bb6eddba76d11fba9163831dbef7bd9765d8eeef7bdf77bdef7dba48ef7383ddef65de975225d9763b825def77c50f17c58876ddbc76d1dba76d1dba9163bdbf17c588f75dbaf142458ecf14245e0ef7bdef7825def6fc5f1623bbcf77c509163bc50917831db76f1db476ea9db76fddf1425be876ea1db476ea55e76e9213c511e02759553a1db76d3bdeefbdf17c580e0ef7bdef67dee06edbb76d11fba91603bbbef7bdf1424580ec76fbdeefbdef14025d9143bbb976450ec76ddb476f2bddf77c50076ea55e484f142759553a31fb7ee9fbc76d29db76d1db476e91fb76d2bbdef7bdef7c511e0293bbc0ef7bfef7bbdef7dd9761383bdcaef7df9762a5d97e125de4ef7bd977933bdef645e0ef7dd4f76bc50aef7bdecef7bdef7a45009765b84ef725def769245804ef7fdaffe9dfef7ddf1603bdcff6a3bdcf753fda77d13c5f1e03fdaa9fe7d97d25f4491e247e91c247811c23bdef43bdef7bd00ff5df4f143bd97d1c7a91e04708a4c9f67d9142450ef7025d96e25b449f7a7d891e39fb7eeaa5d96d25b896d1245e91427be11c047880e,by decide +kernel⟩
theorem r94 : Covered w94 := .cut w94 7 r95.cover r96.cover
theorem r92 : Covered w92 := .cut w92 3 r93.cover r94
def w97 := halfBox w91 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r97 : Block w97 :=
  ⟨4,0x5db76e9db475ed504,by decide +kernel⟩
theorem r91 : Covered w91 := .cut w91 5 r92 r97.cover
theorem r89 : Covered w89 := .cut w89 8 r90.cover r91
theorem r87 : Covered w87 := .cut w87 6 r88.cover r89
theorem r85 : Covered w85 := .cut w85 6 r86.cover r87
def w98 := halfBox w84 5 true
def w99 := halfBox w98 6 false
def w100 := halfBox w99 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r100 : Block w100 :=
  ⟨6,0x6d7f5ead5eb5fad5f6cd54b57aebea0,by decide +kernel⟩
def w101 := halfBox w99 5 true
def w102 := halfBox w101 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r102 : Block w102 :=
  ⟨3,0x6d5bafaeba,by decide +kernel⟩
def w103 := halfBox w101 8 true
def w104 := halfBox w103 6 false
def w105 := halfBox w104 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r105 : Block w105 :=
  ⟨7,0x6edbd6d540bf6f50bee2954baeaebea,by decide +kernel⟩
def w106 := halfBox w104 8 true
def w107 := halfBox w106 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r107 : Block w107 :=
  ⟨18,0x77fdff7f7fe2137fdfdff88dfeffdff7fdfe9fe40aefff7fbff7fdfeffe7e9037fcbffababff8ffe21036fdbdef87be236fbbeef8a5e97aa5f897425eabbeffbc97aafbe3ef8804def7b7ee1fb88deefbbee37bdeefb8edef7bdee9b4e4def2fbdeefbeabee237bbee29bea6d3937bdef7ba6d2fb8e4c21e8870aefeffb21eabfb8fee2136bbaf6bdaeeb8edaf2bbebbafa377ddf77ddc377fde087a0e8e5e97a5ea97eee5e897a4254397425eabebbafb97a25e936bbaeeb21eabaeb356a087a0dafebdaf6bdafeb88daf38950e5d097421c097aa8cbaeeb8a5e97ea5e8950a5d097421c097aabae95aeefafebbaf897aafae3eb8840,by decide +kernel⟩
def w108 := halfBox w106 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r108 : Block w108 :=
  ⟨26,0x57fdfdff88dfeffdfeffeae7ff7fdfeffeea7fe1ff884dfeffdfeffeae7ff7fdfeffeea7fe1ff88dff7fdffffdff7fdff7fbff7fdff7fa7f9037fcaedff3ffbffa39fa40ea840dff2ffdff7fa7f937fdff7fdfeffdfeffeae40dff237fdff7fa7f89da40dff37fbfe9fae7e937fbff7f2742a2ffa7e89da40dff7fbfe9fa276903237fa7d2ff8a7ea9f4e40dff7fdff7fdfeffa7eb9faa7f9021032ffbffa9f4eaefffffdff7ffff9fa40bff7fdfc8700dff2ffee7d2affeeaa7fe1ff8840dbeefa5e97e25eab9ef7bc97aa7be1ef88dbfefdbfef825e8974a8bbf6fdbeef8bbfbabef8dbf6fdbf77a5f97a25e9237fddd2ffa7ea9fadff297a5e9229725e93b6fdbf6fdde9725e9023b03b6fddf9740dbf36ffbe2efefbe2efee7e9fee7d0974adbf7fddd2f7a5e97aaebbf97a25e9033beffbf97aa88e5d097aabbf97a25e9036fdbfefdbf6fdff770fdff7e5eaa377fdf97a8cbbf97a25e903b97425e8974a80cbbe97a5e897aabbe97aeefbfefbbf897aafbe3ef8804deefbdef7bbee237bcbef887a21c2b9fb7ec87aa7ee1fb88deffbdeffb821e8870a8bef7bdeefb8befbabfb8def7bdef77def7bbef7721c2b9087a0def237bddf7bdef7bbee2fb8a6e93887a04dff7fbfe9fa7eab937fbff7f2742bb77bdfaf78256902fb3d4f5aabee087a0dff7fddef78256902fb3d4f5aabee087a0c8e3d487a21e88700def7bdef77bef7721c2afb821e8095048ec4edef7bdef77fecf5a21e809504def3937bcdeefbdfcfd21e837fc21c2bb7fdfffffff9faa84dffff3f6a2f7bdcf5aa256902fb3d6887a0def7fddff7825682fb3d6887a04cbef7fbfe2ffebfe0f502568870ae4def7bddefb3d6887a04def2fbdfeff83d4095a21c2b930f521e83bfbfecf5aa8821eaafb3d6887a04def7bfef7bdef7bbef7fddd0870aefeffb3d6aa0f521e837bfeffb3d6a8f508c4e21e8870a84cbeefb8def7bdeefbdfeffa7d3887021c2a3937bcdeefb8befafb88deefbdff7fbff89dadff2ff821e8087021c2a37fdfef7a5ea97a40bef7ba6d2afba6ea9ba421e837bbee9baa6ea9ba4cbee97a5e8870a83d487a21e88700bee9baa6eb937bddf7bdee9be421e837bcbef7fa5d0870a8bee9baa6eb8f521e887a21c0132fbbfeff21eaaff821c0870abee237bbee9ba8def2fba6ea9baebee9baa6e92fb8a6e9b44e4def7bbee237bdeefbdee9b4a8edeefbdee9b4a8a6e9b4e4def7ba6e9b4e4cbeeffbfc87aabfe2ffe21c0870abee2132fbbefafbebefa9ba6d29bea6d12fb8e21e8870aefeffbbef887aafee3fb884baeebedaf77ddf77ddf774040efaf77ddf7740ddf774ddef7ddf774ddc9540a40efafebfae2ebee8a8daf6fbbfb97adaeeb8bafa97e5ea836fdaeeba5eb833bebe5f97a5fb97a0e5d2a136bdef7bbef773d4f5a03d42b936bbae2ebeddf77ddef78e43d4095a2542937bdaeebdaeeb82568950ae4cefacf53d68f5aa8daf6bbae2ebeefae095a40dafebdaf6bbaeebddf77ddd00f50a5d2b6bcaedaf3ebbafa3aa32ebddf77a5e97a44ddf77bdf77ddef78eaddf102f7dde974a5faa97a5e9102974bdcf503d4f5aabaeebebae2ebebae095a4def77ddef78e3d4f5a04daeebebafaeb8256930f502550377ddd377ddf77a5e97a4040a5d37bddcf53d68136bbae2ebe256936bdaeebbacf5aa8ec3d409540cbaeebebae22ebbaef73d429b4abae2aebebae2974bae3ab8f521e8395a5792b6bbaeebdaf6bbae2eb8bafa974ebaeebebae2ebe821c2a954aecfaeebe8baeebebae3bebbafa377ddf77ddcf521e83a377c0ddf77ddd377ddef7a5ebb77c408ddef7a5ea297a5eba974eddf77a5e97aea5d3b377ddc9540ddef7ebde0f508ddf773d423377ddf7742540377ca5e97aea5d2f78e25683b77fde3f78bdf77bdcf5a0fde2b77cbdfbf78bdfb8f53d683f788e5f97a5fa97eee5eb974254397a21c2b97e5f9702540297a5ea97eee5d397a25e9377ddf77ddef7256a3b77c21e83b77fdcf5a21e8377bdcf5a0fde2f7efde397a5fb97a21c2ba377fde297a5ea97eee5d397a25e933ebf5e2297a5fa97aa5fbb974254097421c097aa40,by decide +kernel⟩
theorem r106 : Covered w106 := .cut w106 7 r107.cover r108.cover
theorem r104 : Covered w104 := .cut w104 8 r105.cover r106
def w109 := halfBox w103 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r109 : Block w109 :=
  ⟨3,0x1baeeb8bb6d50e,by decide +kernel⟩
theorem r103 : Covered w103 := .cut w103 6 r104 r109.cover
theorem r101 : Covered w101 := .cut w101 8 r102.cover r103
theorem r99 : Covered w99 := .cut w99 5 r100.cover r101
def w110 := halfBox w98 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r110 : Block w110 :=
  ⟨7,0x6ed77edda75ed5a48b6ef5b563aebb57ad58407addb75ed5f578122edb562efb5e3ad50ae,by decide +kernel⟩
theorem r98 : Covered w98 := .cut w98 6 r99 r110.cover
theorem r84 : Covered w84 := .cut w84 5 r85 r98
theorem r82 : Covered w82 := .cut w82 3 r83.cover r84
theorem r80 : Covered w80 := .cut w80 1 r81.cover r82
theorem r78 : Covered w78 := .cut w78 7 r79.cover r80
def w111 := halfBox w77 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r111 : Block w111 :=
  ⟨25,0x1dafdbf5fd7048eafebafaea36bf6e3db16e2136bf6fd748f6fd7411e04708dafd78f5c578805d017040fafebf6fd7f6fd7f5c1012a3ebfae36bdafeb88daf36fdbfefdffef25e92bef8fbe2037bdeffbfec87aafee3fb884daf6bfaf77fdf97a8e5d0950e5d097421c097aa8efafeb25eabeb8fae21036bdafeb8fae233abdbfafdb848af6fdb4eafabfaeababceffbfeffdf440f5d3bbf6fbb76e847811c213d7f5c470840eafabfaebebaace8faffbf6d2abeba8fafebfae09baaf6fd7f7d3d70afafdb8a8f7fd7016e213dbfafd7f6fd74a84fafeb8f6fd74821e8870af6fdbaf5fd7a4fae847811c23ebfafd7825eabd78f5c578805d017040edafebf6fdb4a8eafebafaea36bf6fdba8f6c5b884dafebf6fd74a8fafeba11e236bf5e3d715e2017405c1036bfafebfae2a3abfaebeba8dafdbf6ea3db16e2136bfafdbf5d2a3ebfae84788dafd78f5c578805d017040ec,by decide +kernel⟩
theorem r77 : Covered w77 := .cut w77 8 r78 r111.cover
theorem r75 : Covered w75 := .cut w75 7 r76.cover r77
def w112 := halfBox w74 6 true
def w113 := halfBox w112 7 false
def w114 := halfBox w113 8 false
def w115 := halfBox w114 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r115 : Block w115 :=
  ⟨21,0x1f57d57bfed7bfed0fb4381efa6fdbfeff33bd9765d097fb81df77ddf4f74029df77d3dd77e5d0f7f25fee0f7e5fef7425fe8477ddf77fdd004a7bdd78f5fd795fbbd7cf5f33d575e55095e3d7c85d257ee0f565595fa57ee95fa1d775dd70f5f3d7cc75ea923d5f5783bbeff57d5f5fba3d50cdaf6b8bbeffbfeffbffffee84bbeeffbfbaefbbf6fbbd550c8b5d02efadbf6f45f33efee840beefbbeffbeebeefbded75c84beeb7bded07ccfefba12ebbafebefafbaebdaeeb55633aebadaf6b45f33ebeedaf6be557221033ebbbefbbaeebbafebee840cad6f554d6f57554135fd5d357e55416bc5ae3323edf543558ed57abceafbb3abed7adf5413badeb43b5d55026b89afbbbbed7b554d566be9ae3bb5d553559afa6b8eacd576be5ae16bcc8fafeb86fbbeffd4336bdae36dd543b55dafb91b446f33ebfae1beefaf3ebfb7d50efaf91b446f32badf561f487fbbd5f753d1ecd5757e47d11fccf57d585fbb5545f302355d565beed575be56f305b816d213ebfae07eefafebefafb36bdae355ed57907041f33ebfae07eefaf3ebf57bebe41c107ccaeafddf553bd581c207eeeafebaf57c50eeb7b35b555355ed57907c41c323bbd6f3b5d573b554d566beed556bcc11e04708f57d5ed5517ccd5655e5570578805d017040,by decide +kernel⟩
def w116 := halfBox w114 6 true
def w117 := halfBox w116 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r117 : Block w117 :=
  ⟨10,0x1eafb5ef43554ed5607081fbb5bd575d0ed77b55daf578d57a07e04cdaf6b8d6d5548d57b55e41f1070ceef5bced755ced553559afbb555af3047811c2355d5617eed5517ccd5655e5570578805d01704,by decide +kernel⟩
def w118 := halfBox w116 1 true
def w119 := halfBox w118 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r119 : Block w119 :=
  ⟨10,0x1eafadf57f54d5603badeb73ad0d5421b486fbb6ddaf55dd53836dd5421be86d3b55d75351ed542336bdae36dd543b558d57abee46f11b4cd575596fbb55d6f95bcc16e05b48,by decide +kernel⟩
def w120 := halfBox w118 3 true
def w121 := halfBox w120 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r121 : Block w121 :=
  ⟨9,0x1eafaded755f56103badeb73ad0ed755409ae26beed6f55edef75e8d553559afa6b8ecd576be5ae16bcc,by decide +kernel⟩
def w122 := halfBox w120 5 true
def w123 := halfBox w122 7 false
def w124 := halfBox w123 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r124 : Block w124 :=
  ⟨3,0x755eafbabc,by decide +kernel⟩
def w125 := halfBox w123 8 true
def w126 := halfBox w125 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r126 : Block w126 :=
  ⟨4,0x76dd543edf5433558,by decide +kernel⟩
def w127 := halfBox w125 8 true
def w128 := halfBox w127 7 false
def w129 := halfBox w128 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r129 : Block w129 :=
  ⟨7,0x75bd5d5504d7f574d5f95505af16b8c,by decide +kernel⟩
def w130 := halfBox w128 5 true
def w131 := halfBox w130 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r131 : Block w131 :=
  ⟨18,0x6ffbff7fbfefffffbb212ffdfeffbffffeec8bfefffffbb7fdffaffbfd7d80dfeffdfdfdc0bfeb7f8cfffbffeec840bbf6fbbf6fe47f1174c8bbfeffbd17ccfbfbefeedbf6fedbfaefbbf6fe8bbeefbbd6d080bbeb6fbbf6f8cdbfbaefdbf96d8554202efbbeef55436fe80adbf917c45d32012fbdeefbdef907cc8beffbfed07ccfefbfbeedef7be5d575c41f337b5d72212ebdaeebbaf6be8baeb23ebdae3af7bdef7bdc2f7c5f917c4e87d5755d7175887d7107c04551f5045f32ebdaf6b45f3236bc5f3917c4faf6b8757107c0baeebdaeebbaeebfafba2eba4551d5045d107045f33a2bebfad17ccfafbebeedaf6bedaf9755d6175c455155045d107045f336bdaf955c8840,by decide +kernel⟩
def w132 := halfBox w130 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r132 : Block w132 :=
  ⟨26,0x13feffdfe22ffbffffeedfeffbffffefffbb7fdfe23212ffbffffeedfeffbffffefffbb7f5f42322ffbfeffbff7fbfeffbff7fbfeff5f602ffac8bfebffdfe391fdc0ce840bfebffffeffffdfdc0ccfffbffeedfeffbfeffbfeffdfeffdfe32012ffae4bfeffbfeff5f611dc40bfeaffbff7fbfd1d4ce4dfd7dc5f507cc0bfeffdfd7dc477102b92ff5f437fe5f717d080bfeffbfeffdfd7dc7f72ffa5f603902b7fdfeffbfd1f44bfeb7f87f4333ffefffbb37fdff7fdff3b7f85f4322102efbbfefefbfbb6fbbeefdbfbaefadbe36fe47f1174c8bbeefdbeeffbf917c45d33a36fbbeefdbfb6f88cfbfaefbbeefbbef7c5f17c45f111540bbea2efafbff745d33174e0ebbeefbdeefbbf6fbdd174c8045f12efaebbef7bbeefbbf6fedbf96dc0845f102ffbff7f5f51dcc80bff7fbfd1d4c8bdf778ddf915c04dbf17c5f336fe45f12ffbfef7ddf915c04dbf17c5f336fe45f12ba31745f117c45d12efbbeefbdf6fbdd174cdbf917c445503a282efdbeffc7d1fc4bfe9174c8bfeffdfeffc7f91dcc80bff7fc7d1fcc8ddf77c5f3115c04dbf17c45f12efbfef7fdf915c4dbf17c45f102b6fbff7fedfe37fec5d115c45d3202efbbef7dbf17c45f102efadbeffdffb1744571174c80ac5d17c4dbf17c5f33ba117ccdbf17c45f102efbbeefdbeefbbf6fbfef7045d323efc5f17ccec5d17c4bbf6fbdf77e457117445d3228117c45d33a02beffbd17ccfbfbefeedbf6febbeefbbf6fbff7f5f4211f445d33a02efabbf6fedbe36feebbf6fbfeffdfe11dcbfeb7fe47f1117445d33affbff775d7175c04dbeef5b4336f5b716dc045f12efdbd6dc5b716dc0adbd754571174cec5d17c45f11744dbd6dc5b7202efbdeefbbd6d8045f12efadbeff5d41174cedbd6dc5b7231745f117c45d102b6fdff1f47f337fe45d1174cdbfbaefdbd6dcebbeb6f5b716dc8dbd6dc5b7036fe5b56d0080bbeefdbfbaefbbf6fbbd6d0ce8bbf6fbbd6d0ce5b56d080bbeef5b56d080adbf7fc7d1fccdffb7f845d1174cdbfb82b6fe45f1174cdbf6fdbe36f8dbe16d5b436f8554036fedbf917c45d322012fbbeffbefefbb7b5d575841f322fbbef7bbeffbe41f1070ce8deefbbef7bedee233fbebeefbfefbfbe7d73afbbeef75d5f5c41f03affbdc37f5f717dcbfe9755d70397541f022fbbeefbbdd7541f013a292fbfefb7b8fefb7b87f57d87f41070cbeeffbdc3775d575cc8dedf5c41f012b7bfedf5ccee87d4107ccdedf5c41f012fbbeefbdeefbbfef74fdff77d733af7dddf5c8adedf5c41f011f5041f1070ce84afeffb41f33fbefefbb7bdef9755d7107ccded75c884daf6b8bafebbdef7bdd033ebeebdef7bdef7bdd01036bbdef74bdf77bdef74bdd1540c40fafebedae3b3a2ebfafebc5f33ebeebbeefdbef7c5f17c4c5d3202ebdafb6b8bdef7bdf77e80c5d115cc5d302efbaf6bbaf6be4573174c80adaf6bc5f317cce84bafeb7d73aebdafb6b8daf9755d71f5c7d4322ebbaf6bedae23ebe457102ebbaf6bbaf6bdaef7bdd7500c5d1750cbaeb22ebafaf6b8ece8adaef7bdef7ddef7bdf77e8cbde8112f7ddd75c0ddef75d41758c5d575c040ddf174c5f17ccdaf6b8dafb6b8daf915c0bbef7bdf77e8c5f17c40baf6b8dae36be45702b17445d51540bdef74bdef75d575c040bbef7c5f17c40baf6bedae115c0baeebdaf6bc5f33a2b17445d51540adaf6b8dafbb6bdaf77c5d16d0cdafb36b8daf9550dafa3231745f11d5556032ebdaf6bbaeebdafb6bedae15508daf6b8dafb6b8e45d31550c8afaf6b8edaf6b8dafa3ebdae3af7bdef7bdf1745f13a2f7a4bdef7bdd2f7bdf775d722f7a40ebdf775d739755d7217508bdef75d575c85d422af7bdd1504bdf778ddfb174ebdef7c5d3aaf7bdef7045512f7addd75c85d4377e8457122f7fdfbf7eddef7dddf5c0fdfb2f7adde3f7edde2317c5f13f7ee7d5f55d6175884571154454115c45d31f57d515445511755d7175887d41f5c41f02f7bdff7c5f117c4ebdef7bdf774573a2f7a45f12f7ddf17c4fdfb778fdf9f55d6115c45d33a2f7fdf9755d7175887d41f5c41f02bebfafb9755d6175c55621154454117441c117cc40,by decide +kernel⟩
theorem r130 : Covered w130 := .cut w130 6 r131.cover r132.cover
theorem r128 : Covered w128 := .cut w128 5 r129.cover r130
def w133 := halfBox w127 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r133 : Block w133 :=
  ⟨3,0x1daf6b8d6f5548,by decide +kernel⟩
theorem r127 : Covered w127 := .cut w127 7 r128 r133.cover
theorem r125 : Covered w125 := .cut w125 8 r126.cover r127
theorem r123 : Covered w123 := .cut w123 8 r124.cover r125
def w134 := halfBox w122 7 true
def w135 := halfBox w134 8 false
def w136 := halfBox w135 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r136 : Block w136 :=
  ⟨4,0x76dd5636fd5e3b550,by decide +kernel⟩
def w137 := halfBox w135 7 true
def w138 := halfBox w137 8 false
def w139 := halfBox w138 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r139 : Block w139 :=
  ⟨7,0x755ed7554efd7d54f57255881fa070e,by decide +kernel⟩
def w140 := halfBox w138 1 true
def w141 := halfBox w140 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r141 : Block w141 :=
  ⟨16,0x5ff7fdff7ffffcc84ff5ff7fdffffdffff43bffcfff3213fdff40381ef7bdeffbf3efcc8fb5ef7bdef7bfed0c87bebedfb43edc08fbf217e85d3811bf6ffbfcc6fddf77fdfc97fa11dfaf7fdf97fbbdfcf7f33bdeff25fe97fa13bdeff27d9f7a5f897e25feeef65de00eb5ef7bfed0077ddf477ddf4f54251e48eebfad0c77ddf77fdfcc094525f897fbbd1f47a17e4ebfaf95fbbafcebf31ef77ddf475d3d7c95fa3d7f5e57eef5f3d7ccaf57d7c9765d09452550f57255e95e3d5c85d257ee0eb7afceb42579543bafc954257e848,by decide +kernel⟩
def w142 := halfBox w140 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r142 : Block w142 :=
  ⟨27,0x13fdff7ffffcc87fdfffff31ff7fdff7ffff7fdff7fffd7fdff7fe7d0847feb81ffaffffd0c9ffa13b0211ffafffff7fdffffe7fe847febbbffcfff3213fd7fdff7ffffcfff321ff7ffffcfff31ff7fe7d087fdff7fffd7fffd0e047feb1ff7fdff9f4271e847fe9ffff67de9ffa1ffffdff9c53b3fd9f7a71e847fdffff67de9c7a12b1ff9f63fdc9f7a7d80847fdff7fdff7fdfffff271e9f4213212bffff5ff7fe1f447febfd09fe3bbffcfff3213bfdff7fd0ff7fd0ff7ffff7b3fd09f6213801ef7bfefcfbf31ef7bfef7bfefc85fa174ec0fb5ef7bfedcfb403befc7bdef7bdef77feff47a1fe494521efa07bebeff7e1f4ef453231ef7bddf7bdeffb5df87d38221fe47beb1ef77def7bdeffb73edc9b7a021fe487be9ff7fffd9f67dee087fffd7fe714e077fdd0f77251e84fb7d1f47bbedc87f91ef7fddff77251e47bfed0fb721fe48ac0f461fe87fa17447bdef7bddf7bfedc87f9251487beb02a1effb5fffc61fe47fea1f4e07fdffff5fffff27fee087fffdfc61fee0f7fdff47ba51e84fbfd1e87f91ef7fddf4f461fe48afb5ffff73fd0ff73d14947a1f4e08f4617e47bddff461fe47bebed7ffd14947a1f4e0f4522beffbfd1eecc087fbbedf47a17e487bdef7bfef7bdeffb5df87d3bedc087bebd1485fa174ec08afbfef85fbbefcfbf323edfbf1ef7bfefcc7be9ef7bdeffb5ff7fe7d8087d2174ec807be9effb73ed0fb731effb5ff7fffd09c79ffaff721fe487d2174ec7fdfff765de977a13ed7be6d8efb66de9b7a21fe47bfed9b7a6de8afb65d977a1f4ecf461fe87fa1744fb66de9b7821ef7bdef9b421efafb65d97425de87d3b3ed87fa1fe85d122bedff7fd87fbbfdc87d2174efb731effb66dec7bebed9b7a6de0fb66de9b7a3edc9b66d88087bdeffbf31ef7bfed7be6d8ec07bfed7be6d8ec9b66d8087bdef7be6d808afb5ffff43fdc87d2174efb43edcc8a8fb7217e85d3bedfb7edfb43ed0fb6bed09b66d09b6255088fb73edc85fa174e0046fdbfeff3bfcc6fdbfefdbfeff25fe97e3b03bd6fdbfef73bd00effbd0ce7fdfffff3ffc9ffb1ff77dff77e3fd9f7a7de7fea5d97fa3011ffa7fffd09ff9dff743dfcf7427f9f425f8e47fddff765d97fb812bffffe7feecc097e5d97f825fe897e25feeef65fe97fa11bf6febbd6fdbfef73bd00eeff1df77ddf77fdd97fa11dfaf7fdd0cc097e25feeef65fe97fa12bbfefe5feeeff35fcc4ef7bfc9f67de97e25f897fbbbdef725de00eb7ad077ddf77ddff7f3021df77ddff7f301df77fdfcc77ddf77e13dff75df77e1df94613bdff7433b0211afebe5fec6bfadceb43afc9765fe97fb825f97425fe886bfafebfd1eeebf31ef7bfed77fd1f4793d14e086bfadceb41df77ddff77023d14947a514e87bdafeb73ad077fd14947a514e8aebfadf47bd1eec06bdafeb73ad00ebf251e8477ddf77e11df77ddff7fdd97fbb0125f97425fe887bdaf77fd14c6bfad77ddf4f45381dff47d1e4aebfd1f47bb021af6bfadceb403afc947a12bad77ddf9765de8877ddff75df77fddc0e77ea13dd77e5d89743a5d977a2125d8f77d14f47d1eeeb7adaeb43adceb43adc947a3edf47d1eef77ddcf45251e8af452518477ddf77e125d8fb7d1f47b9efaf77dd4947a3d1494612badeb6bad0eb733adeb7ddf4526d8eeb73bad0eb72558eb70383d185f925795423badeb41df7bddff47d1e48477ddf77ddf8846bdafeb403afc947921ef77ddff45251e48aeb5df7bddf8f45125d94521ef77e5148aeb7ad0eb6b3ddf77d144fb725580e0f4525795423abafebf3afaeb433adeb43ad0eb703afd5431df77ddf77fd187f9301dfa477ddf77e1df77fdd9778211dfac77fdd977b25d977825d8077ddf976029df77e518477fdd0f773d14c77ddf8a77ddf77e251449765de077ea5d8f770251e4077fdfcf7f3df77fdff4791dfaf7f39dfaf743dfcf7403d1f4793dfcc97e5f97425d0097fa5f894525fe87d39df77d1df77ddf44f7fdd0f451df9743dfc97fa1f4ec0a97e5f97d251477e925d977a5d0097e25fe97fa3dfd7f325d97425de954025f8945257885d257ee48,by decide +kernel⟩
theorem r140 : Covered w140 := .cut w140 6 r141.cover r142.cover
theorem r138 : Covered w138 := .cut w138 1 r139.cover r140
def w143 := halfBox w137 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r143 : Block w143 :=
  ⟨4,0x7adeb73ad0ed75540,by decide +kernel⟩
theorem r137 : Covered w137 := .cut w137 8 r138 r143.cover
theorem r135 : Covered w135 := .cut w135 7 r136.cover r137
def w144 := halfBox w134 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r144 : Block w144 :=
  ⟨5,0x76def75dcd5f55e48d6fb5d573b6bd57b55840,by decide +kernel⟩
theorem r134 : Covered w134 := .cut w134 8 r135 r144.cover
theorem r122 : Covered w122 := .cut w122 7 r123 r134
theorem r120 : Covered w120 := .cut w120 5 r121.cover r122
theorem r118 : Covered w118 := .cut w118 3 r119.cover r120
theorem r116 : Covered w116 := .cut w116 1 r117.cover r118
theorem r114 : Covered w114 := .cut w114 6 r115.cover r116
def w145 := halfBox w113 8 true
def w146 := halfBox w145 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r146 : Block w146 :=
  ⟨19,0x1bafabaeedbb6e92d7b5e3ebb5eebb6ed7b5e92032dbb6edb84b6ead7f5ed75562d7ac048eaed7baedbb5fd7a480d6f5bd6d3357d5d55c048d5fabf6fd74d6f5748c0ece04f6fd7f5fd77570012b2bbb6edba4b6ead7b5e2d7ab5eebb6edba5552155c0b5dd555702ad7b5ed70eb5ead7ab6edbe555155c5551d5a05572155c04c8eaeafebebfaff5f44d5d302bbeef5bdee35b4c4d6f574d6f574d5d35b555155405563155840eaf5bd6d357d6f57404daf6bc8ceeaebbd6d357b5dd505560137bd6d35b45ae233abf6fdb4f5fd77540137bd6d35b45ae232babf6f5b8d5f5bd5d0136bdaf233ab35bd6d357554116bc5ae322ebeaed7b7edf84b5ed7b5e0032d7b5d550046f11b4cb5edf4b5ed700a8eaf57554335bc16e05b484baebbb6edba4b6ebd7f6fdb8f5d3abeb6dd54b5d2dbd6f955455521550c7541d5ac557123abaeebbf6ebbbead6f5bd6fb135bd5d155c4cd6f5b455516bcc11e04708baed7b5ea357d5f357c15e2017405c103abeafabeafabaeafbabacceafbabaeafbabeafab2ebaeedfb6edbb6d2012bfbef5bd6f35bc80b6eadfd7f5fcd7f22dbd6f5bc8d6fafbb6d155855435bcd6e3013adbb6faad7b5c2d7d5f57ced5f22d7ab5ed70d5ed7d5d55c0d5fb357eeb5ed7eabaf5b55715548daf6bee756955c0d5f57d5fb35b55715547568355e5572155c048d6f5b4d6fb5bcd5d55045af16b88baed7b5e2d70b5ed7855402357d5c211bc46d12ebaef5b555070ceb6eadbd6d55ceb6e95584555235b55735bc55504788bad558d5e0174441f10700ce,by decide +kernel⟩
def w147 := halfBox w145 6 true
def w148 := halfBox w147 8 false
def w149 := halfBox w148 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r149 : Block w149 :=
  ⟨15,0x1eaf6bd6f5bd6f357448d6f6bd6f57484ecbaeebbeefbdef975c4dad55c5571550488baeaebdaf6b557322ebdae36b8eeaef5b555070ced6d55c55711554841f1070ceaf5bd6fb57d5f9335b55735bc55516bcc11e04708faf6bcdafb578bad558556155845f3357d5f0578805d01704,by decide +kernel⟩
def w150 := halfBox w148 1 true
def w151 := halfBox w150 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r151 : Block w151 :=
  ⟨15,0x7abdaf6bed5f5f4d5f5700d5f5f4d5c3a32ebbaeefb5c2d7b5c36b557155c55500222afd5f57c0d5f570557155008baf6bdaf6bdae11bcc46d322ebdae36b8ed5f57d5c1174cd5d55c08ebaeebbbf6bb5ed705541174c0dafa3aafabf57eeb5ed78d5e02d7b5d5580556155008a46f11b4ceaf5bcd5f570c16e05b48,by decide +kernel⟩
def w152 := halfBox w150 3 true
def w153 := halfBox w152 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r153 : Block w153 :=
  ⟨8,0x1eaf5bdef7bc8d6f5b44d6f7b8d5f5704ecd6f5b4d6fb5bcd5d55045af16b8c,by decide +kernel⟩
def w154 := halfBox w152 5 true
def w155 := halfBox w154 7 false
def w156 := halfBox w155 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r156 : Block w156 :=
  ⟨20,0x1baeebbfeefbbf6fbbeefbbeefd5ed7d5f955cb5d32155c0b5d202eface04beefbdeefbbef7bdef975c5d4175c84beeb3936bbaf6bb5f6bbad558cb5d02eba554336be8baeb36bebaed7b5ed780b5d1550554155c8baeaebdaeebdad75555322eba55433b57d5d550cd5fad7556357e5571550c55422eb556155845f32ebdaf6b45f117c45d1174ced5d55c5542117c455507c0baed7b5f57e55702d74554155055722bb1023aafafedfd7f5fcd7f212d7b5e357d5f357c840aeebbb6eadbd6edbd6f5bd6d315508ce4b6eb5bd6f35bc8beedb4d6e35b8d6f312d7b6edbb6d35be55722d7b5ed7084b5d0357d5f155c8daf5bd5d22dbbad55845551558cd6d55c5552155c0d5ed7d5f57c8b5d2dbd6fad74d5f955c55615540556335bd6f3575571155c0eb5ed7b6edbb6d22d740b5d02ebdafb5bd5d155c85570357d5f57ecd6d55c5550155c8a5571035fd7f5fd7d335fecbfedfbfedfd7f5fce40d7f135f8d7e3357d5f57d5c3357ecbbed7b5c357d5f57d5c03574ce0d5e357cd5e3135bd6f5bd6f5bd6d335bed6e1335becaeefbbfed745d415585542dba4d6e135be55735b855435bccdaf6bed56357d5f57cd5fb578554357ec5543155c40e8,by decide +kernel⟩
def w157 := halfBox w155 6 true
def w158 := halfBox w157 8 false
def w159 := halfBox w158 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r159 : Block w159 :=
  ⟨22,0x75fd7ebfd7d335fecd7f7fdff5fdff7f8dfe35f8d7fb5fc044d7e035fcd7e3357d5f57d5c3357ecdbf6fdbf6fced5e35fd5d35fd7f5f4d5d03574d5fb57c0d5f5704b5f57d5f570ceb5d2b578d5f357d5f570ce0d5f57d5c0103578d5f3578c4d6f5baef5bd6f5b4cd6fb5b84cd6fb2bb5f57d5f75f8554357e557115d8554135b8554135be55735b855435bccdaf6bed56357d5f57cd5fb578554357ec5543155c40,by decide +kernel⟩
def w160 := halfBox w158 5 true
def w161 := halfBox w160 1 false
def w162 := halfBox w161 3 false
def w163 := halfBox w162 7 false
def w164 := halfBox w163 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r164 : Block w164 :=
  ⟨28,0x1baeebbaef7bdef7bdc1175c0b5ed7b5c01175555022ebae8baeaf7bdef740bdef7bdef7ddef7ddd75c8bdeb38112f7bdd7580bdef7ddfb77e5d72377bdd758cddf975c0408bdeeb5d602f7bdef75d60117508cbaf6bbbeebbaf6bbded7b5c12d7455433a02ebacebbed78b5f57bded74d5ed7b5e1550b5eb22d74ce0b5ed7b5c22d74d5ef7ddfad74b5eb57e5572d7455633b57d5d55ccd5f955c008baeefbad5580baebaefb5e2d75541558055715508c4baf6b5d6eb5561339755d51554855702ebbdef7bdef7ddf975c045d702d7b5ed7d5f955c0557011755d51554557022baef5541558554117ccb5ed78b5ed7b5c2d7b5c22d7aeb5d02eb55615585570117c455507c0baeb6bdaef7bdef745d4036beddf775d5036be8ccdafaf7bdef7bdef7ddd75c8bde975ce0445d5755d61175c0bdd7505d62f7bdf77ddd75cce45d4175bdd758ddfb77e5d711750845d717508cdaf6bbaf6bdaeefbded740b5d2f75552d745540332ebadafa36bed5d5508ccdafaefbbef7bdef75d602d7b5ed78044b5ed7045b7202ebbaef75d575c455522ebae554155c55602ebbbef7b5d02d7455422aefbbeefbbf6f85b703a2f7ddd75c8bbf6fdbeef5b632efacebdf775d73af7bdd377ddd75cce40d5d755553212efdbf6fbbd6d8cbbeb3ad7d5eefb5c1558ceb5ead74d5f57d5c357e5573383575572116d5b416dc5b63036b5d5754c5d736bdad55cdafb155c45d5755d7115548554155c55602efbdf775d7175c8bbef7bdd03575d5554c557212efb5f57bbd558ce0d5d55c8457102ebdafb6be5d72ebdaf955c5561155055715580aebbeefbbf6fedbf96dc0eb5d2efadbf6f5b716d0cebbed78554357ed5f955c55521755d61554d5f955c5561554055715508c4dad75dad55c45561550c557036bdaeebdafb77ddd7540dafa3336bebdef7bdc2f7bdef7ddfb91755d601175c8bdef75d41175c5d60336bdaeebdafb5755423336bebbeefbbef7d5ed755432d7a4b5d16dc80eb5f57bbd558cd5fbad7d5f955c5561554055722ebbaf6b5d5554ce5542ebae557155855603136b5d76b55711558c55702b6bdaf6b8dae36bedafaf7bdef74ddf975c4bbf6fdbd6dccebbd6d05b636fe5b70116d5b616d085d56d5b416dc45b601550cddef75d63377bdd7505d63136b5d7175c0dbf6f8dbfb6febbeefdbfb96d5b616d085b56d05b716d80cdaf6b5573155c04adad75555321550ce5d57585d71154554117ccd5f57b5ed755402ebadafb578c45d3357ed5fad7b5ed708d5f17ceb5ed78d5fad7a554115c55601154d5f917c45d117445f336b557155c045f115541f02ebdaeebdae336bebdef7bdd11750cdaeebdae336beb5ed7b5e01550c45d575455502ebdaef7b5d155055433aa36bbdf775d722f7bdf77eeddd75c84dad75c5d717580baf6fbbd6d0c554236bdbeef5b616d045d31550cedad55c84bdef7ddd75c84bad7585d602ebdaeefdbd6dc0bbe9550cedad55c84a554339755d6175c455155045f32d7d5f5745f117cceb5ed78d5f5745f117cce0dad55c5570117c455507c0aebdef70b5ef7bdd2d740b5e92d74ddef75d41755d575848cd5f57ebdf77bdd758ceb5f57b5f57e5543392d7b5e1550d5f955c85d6d7554357e557115580cbded74b5f57d5d55cce0a4d5ed7d5ed7d5f9558ceb5e9550c4ebdef7bdd7580bdeb77e5d722f7ddef7bdd7580bdeb3ad7b5c357e557212d7d5ed7b5c1558ce4b5ed78abdef74b5d2d7ad5f955c5560357e5d555855532d7554357e557122d7b5e2f7b5d3575d5558555322d7b5e2bad74a5d5755d611758bded74b5f57e55722d7ad5f57cd5fb95504b5ed78d5f955055512f7bded744b5d1755552d740a55715580d5f575543357ee5d555455615545571550cb5d558554357e55711550554155c8,by decide +kernel⟩
def w165 := halfBox w163 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r165 : Block w165 :=
  ⟨28,0x1baeebbaeebdaeebbaeebbdef75d402efbbeefbbf6fdbd6dcc5b702efae0bbe836b5d76b557155c45543155c045d555408e8baeb3a2ebadaeebbdef7bdef7bdef704040ebdef74bdef7bdd3775d7175c040daef7bdef70bdef74bdf775d722f7a0445d57545d7033a2ebbbeefdbef7bbef7ddf17ce045711154c80baf6bedae2ebbaef7c5f17c45d422ebaebdd750bdf77e457115445d42115ccbaf6bedae115c40baf6bbaeefbdef740c5d2ebdafb6b845711540ec8aebbef7bdef7bdc12377bbef7bdef74ddfa0377dde3b2efbbf6fbbd6d8ce8bdef745d575884570115cc4dbeefdbeefdbf6f5b4323174cdbfa36fc5f3b115c40daef7bdef70daf6b8e4dad75c85d432f7bdd17505d6175c5d41758cdaeebdaeeb5d63174c5d422ebadad754553236bdae36b8e4553115c40bbeefbbef7bdef7ddef75d633912efdbfb6fe457102036bbaf6b5d722ebdae36b8e5d432f75d417505d6336bbaf6b5d7174cdaf95508baf6b8dae39154c457102b6bbbf6fbbeefdbfbaf7bdd17505d601154c8bdef7ddf915c4ddd75c8ddf17c5f3377e4571036bdae36be5d7115c0c5d17c4bbf6fbbef75d60115445d322f7ddd75c8ddf17c5f3377e457111540daf6b8daf975c45711540ace84baf6be5d717585d717505d62ebbaf6bedae3b6b55721550457102ebbdef7bdd036bbdef74bdd7545d7033aefbaeebdad7545533a02ebadaeefbdef74bdf77ddfa377e457111540dad75cdaf975c5d4175845502efbdef7ddf915c445502f75d417505d611540ace45d76b557155c408acebaef75d507c08baeaebbdd755d71f5c0ebdef7bdef7bdd117504573917508bdd17441c32ebbdef745d4175457322b9154454117ccbaeebdaeebbaf6be8baeb174454117c45f117445d33a2ebadaf17454117c45f117445d33917c4bad558daf955c41f02ebbaeebbaeebbaeebdaeef5b4155045d107045f33a2ebae8baeba2ebaea8e,by decide +kernel⟩
theorem r163 : Covered w163 := .cut w163 5 r164.cover r165.cover
def w166 := halfBox w162 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r166 : Block w166 :=
  ⟨22,0x1baf6bdaeebbaf6be8baeb6bdaef7bdef70ddf82d7b5ed75560357e04bded7b5c12ad7b5f57e045d555455502d75541357d5d5500d5d15508cdafb22ebdaeebb5ed7d5f82d74554236bec8adad55c556036bdae3b322ebdae36b8e,by decide +kernel⟩
theorem r162 : Covered w162 := .cut w162 7 r163 r166.cover
def w167 := halfBox w161 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r167 : Block w167 :=
  ⟨22,0x6fbbef7bdeefbbef7bbef7b8cdef975084beeb37becdefafbbeefbbef7bbed758c84beeb7bdeeff5f417505d61750cce5d575c41f317541f02fbbeefbdef7b5d73175c5d4212fbaea4e5f57d0beefbdeeff5d41750c4beeb97dbff7fbfd7d8cebfe9755d60377e5d7117508beefbbef7b5d7212fbaeadef7bee5d7117505d4175c8c84,by decide +kernel⟩
theorem r161 : Covered w161 := .cut w161 3 r162 r167.cover
def w168 := halfBox w160 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r168 : Block w168 :=
  ⟨28,0x6efbbeffbfeffbfeffdffb7febfeffbfeffdfeffdfe337fc840bfebaffadfeff5f57d00dfd7d08ce5f73210136fdbeefbbeefd5f57c880bbeb36fecdbfaefbbeefbbeefdbf6fdbe336fc88bbebaefbbf6fbfef7bdf77ee4bbf6fbbf6fecebded74d5f57bbd55855432d7ad5fb3a132efbdeefbdef7b5d116dcebbe93975555216dccb5ed7b5c2102efaebfeffbff7fbff7f8cdff202ffaebfedf8bded7d5ed7b5c3578b5eb155ce804b5ed7b5e012d7ab5d357bff7fdfeffdfe337fecebfef7bdd7580bde9377eddf975c0bbed70d5f57bbed70d5e3357eceb5f57ed5f955c04bbeffbdef704b5d02b7fd7f5fd7f39357d5c117d555155408b5f57d5d55cceb5eb5784ce5f5554d5e1550d5f1554c80bbf6f8554117ccb5ed7b5e0117c4bbeefb5ed70855702d74a80bbf6fbbeefdbfbb6f8cdbf6f8c8bbeefdbeefbbeefdbeef5b4336fe5b7203b202efadbf6fbbeefdbfa2efbdeefbbf6fbbd6d0ce8bbe936fbdeefdbd6dc84cdbfb82efdbd6dc8bbd6d85b416d80dbfa2efbbeefdbeef5b433a2efadbeefdbd6dc845d336fee0bbf6f5b722ef5b616d05b6036fe840bbeefbbeef5b6036fe80accebbeefbbd6d080bbeaefbbeefbbd6d80bbeba2efbbd6d05b711545b6016d5b4202efbbd6d5b4202b917ccdbf6febbeefbbeefdbfb6fe5b7202efaebbeb6fdbeef5b436f8ccdbfbaefbbf6fedbfbb6fbbd6d0cdbfb6fe5b722efbbf6feeadbf96dcdbeef5b432efadbfb6fe5b716d5b4236fe5b70036fdbe36f8dbfb6fcdbf6fdbf3a17d5551558554357e557155408c5b56d0dbe155045f322efbbf57b5f57e45f117c45d1174c80bbeb6fdbd17cced5ed7b5c3578d5fb57e45f117c45d1174c845f102efbbeefdbf6fcdbf22efae8bbeefbbeefbbeefdbf96dc0bbeba02efaedbf6febbeefbdeefbbd55804bbebad74bbeb6f5b56d0ce0bbf6fdbf3b6fdbf6fce8bbd6d05561550d5f955c5550232efdbe155045f322efdbf6f45f33b57b5f57e45f117445d32117c40aec480,by decide +kernel⟩
theorem r160 : Covered w160 := .cut w160 1 r161 r168.cover
theorem r158 : Covered w158 := .cut w158 5 r159.cover r160
def w169 := halfBox w157 8 true
def w170 := halfBox w169 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r170 : Block w170 :=
  ⟨32,0x6afafebfafebfd7ebfd7effbfedf84d7e33adfad7e35f8cd7f10392afabf57d5f57ecb5ed78d5e32d7d5e10357d5f57cd5fad7d5ed7b5ed700d5f5708ceb5ead74d5f5708d5e3574cce0abed7d5f57d5c3202b57d5f2357d5f5700d5d357cd5e3102bbaeebbd6f5baef5bed6fb335beaeedbaeedbaef5bb6f5b8cd6f135bc8eb6ea2dbad6f5b484beefbb5edbd6f5bb6ed7b6ed7554201333adba048d6ebbd6ebfaef5baeedbd6e11550ce0ceb6eadfb5c2dbb5edbb5d55085570135bb5ed70d5d550855433adbd6ed755433a812bbd6f5bced5f57d5f57ce554012322fbbeed7b5d550048aff574aeebbaeedbd6e139550d6f3adba555035b8d6f232fbbeedbd6f5b55733adba48d6ebbd6d55ce5551550c8bed558556155c554302dbb6edbb6edb4848ad6f5bcd6f23b35bd6ebbd6fb5beccd6fafb5561558554155c55615505573035bd6f2135baef5bbef5bdef5b8cd6f15508ced6f5bd6efbd6e35b8cd6fb35becbeef7beefbbdf77bdd750cebdd750def975c0485d7012fbabfefbbef7bbeefb55523175c5d423afba5d702ffbff7fbfeffdfe17d08c5f70037b5d5758c5d703afbbff7bbed758c5d703aadfb5f57b5ef7b5d03575542335755433ad7a0b5ed78b5d5580b5eb57e5571550557012175556035faff5fd7f5740b7e935fed7f357d5f57ce4d5e0357caeeb7d5d15505542dba4d6f955c555357855435be557155c055423135bdeefbdfd7508cd6f5bcd6faffdfeffdfe33affabfef7ddd75ce45f6f75d4377e5d71201750dff5fd7d137f5f7574d5e11550d5f955c055423135bd7f5f55411550c85d575556115580cebef5bd6fafbd6e35bd7d550ce554322fbbeedbb6d1235bbef7bbfef705d433afbad6edfbfed74d5f955c055432175556033b5bd6f35beb7ed74d5e357d7d550ceb6d554d6e35be55735be55701550c84ad6f5bd6d3235b557155c0d6e3392bbaeedbd6f5bcb6f5b8d6e1550c8d6f5bc84d6efbb6f5bd6efbd6e333a2dbd6efbbeedb84ceb6edb4d6f5bd7d5505541550cce84b6edbb6e12b5b557155c0d6f5bd6d3235b8ce4adef7fdff5f8554155cb5e935f8554135b8554155cd6e1550d6f31357d6f574b5f578d5e35bb6f5beb5ed7d5fadb5551558004d6f57554123357d5f5755703135bd5d235bd5d38335bd5d3b2d7b5f57b5f578ced5f2d7ab5d22d7b5ed7b5ed708b5d03ad7ab5ed7b5f57b5f578ceb5eb57c80b5d357b5ed7b5c357e5572d7ab5d0357554233ad7b5c2955c8b5ed7840d5f57d5c357ed5f35780d5d357c8b6edbb5edbb5d02dba84b5d2dbd6edbb6edb84ceb6eadbb6edb84d6f5bd6f155cceb6edb4a8b5ed7d5fb57e557035bb5d550cd6fad75541550c84b5ed7d5fb57e557013ad7b6edbb6e12d74eab6edb55612d755615504d6f5b5571554d6fb3adbb6f5beeb5d55855412955c0b5f57b5d550ceb5ead74b5ed75560357e5572d748b6d55455635be55715540b6edbb6e12d74ad5f575543357ee55715508b5d5585541155855703357d5f155c8d5f57d5f575543032d7d5e1550cd5f57c84daf5bd5d236bdae35bd6d55c5551558554335be555315585541554cd6d55c5552155c0d5f57d5f57d5ed7b5c3578b5eb578cd5fb5740cd5e357ed5d3357eb5ed7b5ed7080b5d357b5f57b5f578ceb5ead7b5ed780b5d2d7ad5f955c0b5ed704d5d5508ceb5f57b5ed7b5e02d74ceab5d357d5f57ced5d22d7b5c2d7d5d55ceb5ea2d74b5ead7d5f9550b5e955855715540d5f57cd5fb955c55615540d5d5504d5e3357d6f575571550c555357e5563155c55501558cd6f5bcd5d55c455703b57b5ed7b6edbb6f5be84b5d00357d5f5755403235bd5d3b2d7b5ed70d5e22d7b6ed748b5d2dbb5d55045561554055715580cd5f57c55722d7b5f57d5f20357d5f2136bd6f5748daf6b8b6d558d6f9554c5561550555335b557155485570357b5ed78b5ed70b5f57e55722d740b5d357d5f2357d6f575571550c555357e5563155c55501558cd6f5bcd5d55c455703a955c40,by decide +kernel⟩
def w171 := halfBox w169 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r171 : Block w171 :=
  ⟨27,0x1baeebbfeefbbeefbbeefb5e002d74ebbe812fbbeefbbeefbbeefbbeefbbeefbdef7bdeef75d41750c5d433175c8484beeba12fbae4ebee92ebbaed7daf6bbaf6becbaeb36bebaed7b6ed7bad558055712d7455703aebabeedbd6ed7b6ed74055433adba4b5f6bb5ed7055436bec557012d7b5d55004b5d5505541554cebaeebb5edbdad55c4b5d155c0ebaebab2d740daf6bbaf6bec5542eba555336bebed554555155c55415545571550555302236bbaed7b5ef7bded784b5d02d7ab5d036bdaefbdefaf7beef740b5d55084b5ed75560117555615540b5d5504cdafb2fbbdd2d745d55540bdd758b5d155055715505552155c5541554cbaf6bdaedbb5d2d745543336beb5d5505541554c8a08daef7b5d2f7b5ef7bdd2d7408b5d22d74bded7bded7404bdf77bdf775d722f7acebded7d5f5755733a12d7b5e1357bdf57d5d55cc8b5d357ecd5f9755d615585553022d7b5ed70840baf7bbdd750c5d736bb5d550c557117555502fbdaed75543155c55412a36bbeef7b5d15504bae97555521550ceb5ed7b5c155805541357bed7545561554d5fb155c554155480b5ef7b5d2d7bdef7b5e12d7408b5d02ebdaefbbad5584bae955055533b57bdd7505561554d5fb155c554155480aceb5ed7b5e357557155c004daeeb55636be5553155c55415540cebaf6bbaed7baed7daf6bc55703aebabaeb6bbeedb4b5d357e5572d7a5541554ceb5d036b557155c554155408ceab5ed70b5ef7b5d2f7b5d5508b5d22d7aeb5d2f7b5d5504b5d15580b5ed705561550ceb5ed70ab5d1550554155cc4088,by decide +kernel⟩
theorem r169 : Covered w169 := .cut w169 5 r170.cover r171.cover
theorem r157 : Covered w157 := .cut w157 8 r158 r169
theorem r155 : Covered w155 := .cut w155 6 r156.cover r157
def w172 := halfBox w154 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r172 : Block w172 :=
  ⟨11,0x7abdaf5bd5f57d6f5bcd5f57d5f357ec40048daf5bd5f5bd5f5704048ec,by decide +kernel⟩
theorem r154 : Covered w154 := .cut w154 7 r155 r172.cover
theorem r152 : Covered w152 := .cut w152 5 r153.cover r154
theorem r150 : Covered w150 := .cut w150 3 r151.cover r152
theorem r148 : Covered w148 := .cut w148 1 r149.cover r150
def w173 := halfBox w147 8 true
def w174 := halfBox w173 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r174 : Block w174 :=
  ⟨28,0x1bafabaeebbaef5baeedbaeedba8ad6f5bcd6fb9550c444aaeabaaeabaaeabaaeabaaf5bb6f6bbad558c4d6f5b5553235b55723357d5d55cc4d6d55c55502babababbaabaaeabaaeabaaeabaaeebb6edb48d6f5bd6d155cc8d5ed75563135bd5d155c55503abababab6bd6e2dbbaeebabae92dbb6d35b557155c48cd6f5bd6d155cc8d5eebb5e15585541558c4d6f57455715540ead6eabd6f5bdad55c55615504ced6edbd6e335bbad5585563136bd6e155c0ad6f5bd6d55c4ced6d55c8cd5f575573135bd5d155c0d6f574daf5b8b6eeb556135b55521550cd6d55c8d5d55c455432b5bd5d35bd6f5bd6f31357d5f11550ceebaedbb6edb448d6f5b4b6d558555155cc8baed78d5d55c84eaf5b5553155c55503abd6f5b4d5d32ebb6edb5551235bd6d155c8baed7855611550ceb6edb4b5d3abd6f3574b6edb85551554554323abb6edb4b5d35bd6d155c55521550ceaeafabad6f5bd6f935bebaf6beb6d55485541558cd5d55c455433a95504caeebbaeebbaeedb55612bbadba55615505571155441f1070c8eaebbd6f5bcd6f935bd5d155c4caef5b455516bcc11e04708baf57557155c8d5f57cd5f0578805d01704,by decide +kernel⟩
def w175 := halfBox w173 1 true
def w176 := halfBox w175 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r176 : Block w176 :=
  ⟨22,0x1bafababeafb5f57800aaeabaaeabd5f57d5d55c0ceaeeaaeabaaeabaaeabaaeabb5ed78d5ed7556303abababaad7d5e357b5ed785561554c0ead5f57cd5f57557303ad7b5e2d7d5d55c80d5f570b5f578b5d5580ceb5ed7b5e02b57b5ed78d5e0357d5c3ba95540cabf570b5f578d5e1550046f11b4c8eaf57554335bc16e05b48,by decide +kernel⟩
def w177 := halfBox w175 3 true
def w178 := halfBox w177 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r178 : Block w178 :=
  ⟨23,0x7abaff57d5f12bbaef5bd6f112abaaeabaaf57d5f57557033abbaabaaeabaaeabaaeabaaf57d5f57ccd5f5b5571554556303abababab57d5f57ccd6f574d6d55c5551558c0ead5f57cd5f5bd5d303b57d5f570cd6f5b55533575571035bd5d35bd5d550cd5d550455633b5bd5d357d5c35b5551554055633abd5f57cd6d55c55501558cead6f5bcd5f57c4ea5561032bfd5d2bbd6d155405af16b8c,by decide +kernel⟩
def w179 := halfBox w177 5 true
def w180 := halfBox w179 5 false
def w181 := halfBox w180 7 false
def w182 := halfBox w181 1 false
def w183 := halfBox w182 3 false
def w184 := halfBox w183 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r184 : Block w184 :=
  ⟨1,0x555,by decide +kernel⟩
def w185 := halfBox w183 7 true
def w186 := halfBox w185 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r186 : Block w186 :=
  ⟨14,0x6d7d5edbb5d35780d5d357c8baedbb6edb4455522db5551558554155c5552155c0b5ed70d5edbd6e2d74d5e03574d5f22ebb6edb555115548b6f5b85551558554155c5552155c0eb5eebb6d554855702d7d5e2dbb6d1558554155c5550155c8b5eebb6d554855702d7d5e2db5551558554155c5550155c8eab5ed7b5e0357b6f5bd6d22d74d5e03574d5f22ebb6edb555115548b6d5585551558554155c5552155c0b5edbb6e2d74b5d0357d5d550c55722ebbaf6bb6d554555323aebab6f5b557155c554115548d6d5545571554855703ad7baedbb6d1554855702d7d5f5708b6d55455615505571554055722ebb5edbb6edb84557155408d5f57554335b555155c5550155c8eae,by decide +kernel⟩
def w187 := halfBox w185 6 true
def w188 := halfBox w187 8 false
def w189 := halfBox w188 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r189 : Block w189 :=
  ⟨25,0x1b5f57b5eb7b5d2d740b5d3578c8d6f5bb6edb4d6f5b48cd6fb2dbb6edb88b5edbb5d2dbb6edb88b5ed755601201335bd6f2bbb6ed7b5f57d5d550080d6d55c557035bcb6ea35b84b5ed7b5e03578d5d550557155c556155c04aeedbb6edb48b6eb5bd6f575541550ccd6f5b4c8d6f5bcd6f212d7b5ed7d5e203578d6d55c557013b22d7b5ed7b5c20357b5f57855432102d7d5ed7d5e322dbb6edb84d6f5bcb6ed7b5d55004d6f5bd5d135745542322d7b5c357b5f57855432102b5bd5d2d7b5ed780d5f57b5ed70d5e35780d5d322dbd6edbb6d2dbb6f5bb5ed755401550ceb6e92322d7b5edbb6e2d7b5e1002d7b5c35bd6f575543335beb5d558554302135baeed74b5d357b5f578b6f5b855535740ceb5ead74d5f57d5f3b5748aeedbb6e12dbab5d550455635be557155405561550c8b5ed7d5f57e557203575572102d7d5ed7b5c3578c8b6edbb5edbb5ed704084d6edbb5d5508b5ed7045561550c8b5ed7b5e03575572102b3ad7d5e2d7b6edb8b5d22d74b6ed7b5c115585550155855702d7d5e2d7b6ed745560155855702ad7b5ed780d5f5708b6ed74b5ed78b5d5505560155c8b5d2dbb5d550455615540556155c0b5f57d5c22dbb5edb556012d75541155855702bb357d5d550c55722d7d5e2d7b5c357557202d7d5e1550cd5f57084d6f5bb6edb4d6f5b48cd6fb2dbb6edb44b6edb8b6d554556155c554115505572335bd6f155c8daf6b8baf6bb5d550c55436be8d5f5b5571554c5542335b55722eb556155855715505563136bdae35b5571554cd6d55c855702dbb6edb84d6f5bc557236bbaeebabaeb36bb5d5505543235b55722eb5561558556312dbd6d55c4dad55c556135b5572155c0ad6edbb6edb8b6edb8d6f955c4554135bd6d554c55721558cdaf6b8d6e357554155c556155c5541558c4d6f5b5571155c0d6edbb6edb555211558cdaf6b8d6e2d755415585541558c4d6f5b5571155c0aed5f5755731550555155c55615504d6d5545571554855702d7b5ed788b6edb4b5d35bb6edbd6e2335bb6ed7d6d55c0eb6ead7554231357b5d550c480b5ed7d5e22dbb6d2d7455603357d5d550c55722d7b5ed780d5f57084baedbdaedbd6f9554dafb155c5541235bd6d554c55722d75541558554135b555155c5552155c0a,by decide +kernel⟩
def w190 := halfBox w188 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r190 : Block w190 :=
  ⟨26,0x6abb5eb7adeb740b5d22bbb6edb8aaf5bb5f578b5ed78aaeabb5edbb5d22bad7b6ed748a0d5f57554315505572033ad7d5f57c8b6ed74d6f5bcb5f578554155cc80aaaed7d5e2d7b5e1550556155c0eb5f578b5d550556155c0ac84b5eabd5ed7d5e2d7b5c15580ceb5ed7d5d55c80ad5d550c840eb5ed7b5e22dbb6edb4aeedb4b5ed7d5ed75563155c0d6f5bcb5f57855433adbb5d28122dbb6d35bd5d15508c8b5ed7b5ed7b5c202102ad7adeb7b5f57840b5f57848b6edbb5edbb5ed704084d6ebbaeebbb6edbd6e2dbad6e21112d7d5f5708b5ed78b6edbb6edb488b5d5584b5edbb5d22835bb5ed7b5c22dbb5d15580ced6f5b5573155c80b5ed7d5e22dbb5ed7b5e0135bd6d55cc557202935bd6ebbb6edbb6e235b84cd6fb5bb5f578b5ed755422dbb5d1558055602d7d5e2d7b5d558055602b5bec4cecaeedbb6e35b84b5f578b5d558554155855702d7d5e2d755415585570292bbb6ebbb6edb84d6f2dba8d6e12d7b5c3578b5d558554155c556155c04ec8b5ed7b5e0357b5f578b5ed7b5e015580b5f578b5d5580ad5f57b5f5785543357ececb5f57855432102d7b5ed7b5c222dbb6d35bb6ed7b6ed7404b6f5bd6d22d7d5e35bd6d55ccd6f955c048cb6ed7b5d55004b6f5b8d5d15508c8b5ed7b5f57557155c80840aeaaed7d5e2dbb6edb84b5d155855703ad7d5e2dbb5d155855702ad7d5e2dbb5edb556012d75541155855702d7d5e2dbb6d2d74556155c0aecd5eabd6f5bd6d3357d5f13abbd6d357d5d55004d6e357d5c12b57d5f5b55535740ce55735780d5f22d7b5ed7d5f57088557035784aaebbb6edb8aaf5bb6edb45561550557155855433adbb6edb84d6f5bc557235b557155c0a557212ebaaed7d5eabd6edb5551558ceb6edb555229554c557035b557155455703ad7b6edbb6e1155cb5d02dbb6edb48555155c0a557235bd5d55c55431554556155c554155c84baedbb6d15548aed5545552155c0eb6edbb6d35bb6f5be55532dbd6e155455432155c8baedbb5d550455722d7b6edb855515540556155c554155c84b6eeb55612dbb6d1558554155c5552155c0ab6edbb6edbb6e12135baeedbb6d5588556135bb6d5545561550cd6f955c55611550c55722ebbaedbb5d5504baeb6bb6ed755412d7455433a22ebad6f57d6f5b5571035becb5ed785543357d5f570c557135b557155455702d7d5edbb6d35b8d5d3155c0d6d55c555155c0adaf575543357b5d558c5541550ce8d6f57455715508bad5585561558c4b6edbd6d55c84bad558556155c554135b5571554855702dbb6d35bb6edb55612bb555155485543155c8baedbb6edbb6ea12d7b5c155048d6f57455715508bad558556312ebb6d5548d6d55c5552155c0aeb5ed7b5c21550555155c55615504d6d55c557155455615505571554855702d7b6ed74b6edbb6edb484b5ed7048b6ed7455630357b6f5b8d6e357d5f57d5f3955004d5d550455735780d5f22d7b5c35784b6eebb6ed75541155c554212dbb6edb556212d7b5d5500556155c5541550455722ebbad5588556135b557155c5551558554155c5552155c0a,by decide +kernel⟩
theorem r188 : Covered w188 := .cut w188 8 r189.cover r190.cover
def w191 := halfBox w187 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r191 : Block w191 :=
  ⟨22,0x1aaeabaaeabaaeabaaeabaaed7b5edbb6d2d7455720357d6edbd6e135b8d5f570455735780d5f22d7d5e12dbbaedbb5d5504557155084b6edb4b5d55855412dbb6e15540557235b5551554556155055722d755415585541558455702babababbaabaaeabaaeabaaeabaaed7d5edbb5d35780d5d357c8baedbb6d22db5551558554155c8bad5585561155c0eaeaeaeab5ed7b6edb4b5d155c80d5f5bb6f5b8d6e1357d5c1155cd5e0357c8b5f5784b6eebbaeaeba4b6edb4b6ed7455615504b6edb85550155c8b5d55055415584d6d5545551558554155c5552155c0ea,by decide +kernel⟩
theorem r187 : Covered w187 := .cut w187 8 r188 r191.cover
theorem r185 : Covered w185 := .cut w185 6 r186.cover r187
theorem r183 : Covered w183 := .cut w183 7 r184.cover r185
def w192 := halfBox w182 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r192 : Block w192 :=
  ⟨15,0x1aeebbaeebbaeebbaeebbaeebbb6edb8d6e113babbadbd6edbb6eb5b8d6f3a2b5bc444,by decide +kernel⟩
theorem r182 : Covered w182 := .cut w182 3 r183 r192.cover
def w193 := halfBox w181 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r193 : Block w193 :=
  ⟨7,0x6bfabeafb5ead7ad5e357c04,by decide +kernel⟩
theorem r181 : Covered w181 := .cut w181 1 r182 r193.cover
def w194 := halfBox w180 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r194 : Block w194 :=
  ⟨27,0x1eaebfabf57abeafabed7aad5f83012bbaeebbd6ebbb6ebbb6ea2b5bd6f35beec444aaeabaaeabaaeabaaeabaaf57d5ed7b5f5bd5d202d74d5e3335bb6f6bbaedbbaedb848c4d6f5bd6f5bd5d5504554313235bd6f5b4c8cdaf578daeebb5f6b557015508cd5f575541550c8cd5f5755732102babababbaabaaeabaaeabaaeabaaf57b5f57b5f578b6f5b8b5f57840b5f5784c8cbaedbb6d235bd6edbd6e335bb6d5545563135bb6f5b8cd6d55c40c8bafabd5f2d7b5ed7b5e0155c0b5ed780cb5d2357d5f57055715585551550c840eaeaeaead5ed7b5edbb6d2d7480d5eabd5f57d5eabd5edbb6d35b8b5f5784cad5e3357e0ceb5f578b6f5bd6f5b4c8d6e2d7b5e357840d5f57d5f57b6f5b8b5f5784cd5e3357e0ceac8b5f57d5f570c84cdaf5b8b6eebbaeaeba4b6edb4aaf5baaedbb5edbb6d155804ad6ed7d6f5748b6d55455602dbb6e2d755412b3b5b555155c554033adbb6f5bb5d550554321292335bd6f5b4aaf5bd6ebb555335be555155855433adbd6f5bd6d3235b8d5f5755431550d6f955c55612db55635b8555035bd6edbd6e335be555155855433ab323abdaf578cbaeebabaeaabb5f57d5f155c0d5d55c0eb5f57b5f57d5f955c05563155cb5d0357557155cb5d02d7d5f57c557035755703aa3357d5f57d5fb155cc840ead5f57d5f57b5edbd6e2d740d5e3357ed5d03578ccd6eabd6f5bdaeebd6f57daf5bd6f2012335bd6f236bbaf5b5552335bd6f20133b5bb6f5b8cd6eebdaedbb5f6bd6e2ebdaf9558c04c8d6f5bd5d5504d6fb23135bb6f5b8cd6eebdaedb5553235b55723102b5bd6f6bdae35b84ced6f5bd6d3233abd5f2abdaf6bd5eeb556033357d5d550c8d5f57d5d55c0c4d5f6b5571558c0edaeebb5f6b557023357d5d550c8d5f57bad55855603136bd5e2eb5561558c0adaf578daf6b8d5f575573233b575572310357d6fabd5f10357d5ed7d6f5748d5fb5740d5e336bd6e2dbbaedbdaed7baedb555201550c4baeb6be84d6f5bd6f5755411550cd6f92335bd6f5b4c8daeebb5f6b55701550baeb6be8cd5f575541550c8d5d55c840cad5f57cd6f574d6f6bd6e35b84daf57d5f235784ceaf5bdaf5b8d6e136bd5f57c8d5e13283bad7d5eabb6ed74d5edbd6e357408ab5f578b6ed74d5f5bd5d3203ad7b5edbd6f5b48b5d022ad7d5e1322ebb6edbb6d1235bd6d2abb6edbd6e22dbb6edb84d6d55c557212dbb6f5b88b6edbb6e11558557102adbd6f5bc8b6edbd6f5bc8557135b557212dbd6f5bc8d6d55c557103adbb6f5b88b6edb4d6d55c557212dbb6f5b88b6edb4556102dbd6f5bc8b6edb4d6d55c84d6f5b55712dbd6e1554c0eac8bafabb5ed7b5ed7080b5c3abd5f570d5c33aebb5f57e8acb5ed7b5ed70855702d70b5ed7b5f5755702155c0b5ed780ebaed7b5e22b2d748d5f57d5f32d7d5d5505571554557015585551550c840eaf57eaf5bfaf578d5e13abeeaeb3abeeae832d7b5c357b5f578b6edb4b5d35bd6f357480b5f5784c8baedbb6edbb6e11235bd6d2dbb6d2db55615544d6f5bc55522dbb6e15585550322ebb5ed7b5f5755720155c0b5d5580b5f57d5f155c0d5d55c0eb5d2d7b5c2d70b5ed7b5c02d708b5d2a357d5f57ec55721033ad7baedbb5ed7a480d5fabd6f57d5f1302d7b6edb8b5d2d740b6edb8b6edbb6d558484b5ed75562155840c8eaed7baedbbaed7b5ea1202d7b6edb8b5d2d740d6f5b4b6edb8b6edb455613357d5f57ec55710233ababeaeb57b5ed7b5e03578cbaedbd6edbb6f5bd6f2135bec48d6f5bd6d322ebd5ed75541550c8d5d55c840d5f5bdaf5b8d6e136bd5f57c8d5e103ad7baedbb6d357b5d550b5c32d74480d5f57cd6f5bd6d3357557102357d6eebd6e35b84baf57d5f2357840eacea40c,by decide +kernel⟩
theorem r180 : Covered w180 := .cut w180 7 r181 r194.cover
def w195 := halfBox w179 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r195 : Block w195 :=
  ⟨1,0x6eb,by decide +kernel⟩
theorem r179 : Covered w179 := .cut w179 5 r180 r195.cover
theorem r177 : Covered w177 := .cut w177 5 r178.cover r179
theorem r175 : Covered w175 := .cut w175 3 r176.cover r177
theorem r173 : Covered w173 := .cut w173 1 r174.cover r175
theorem r147 : Covered w147 := .cut w147 8 r148 r173
theorem r145 : Covered w145 := .cut w145 6 r146.cover r147
theorem r113 : Covered w113 := .cut w113 8 r114 r145
def w196 := halfBox w112 7 true
def w197 := halfBox w196 8 false
def w198 := halfBox w197 6 false
def w199 := halfBox w198 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r199 : Block w199 :=
  ⟨18,0x17afabf77d54f543d5cf56b9df6fddf46fddfa77ddff765d97fbb1dfa84c077e9d775c1d775dd775fd595657eec875d1d7a0c875e91bb76ddb76d211fb6efb5c957a1dbaf57d5f57bd5cef56558e4c76ddbcaf57d5957a3d5f57b3d50f57bd5a40e8eafbd6ffbd06fdbfcef7bd77e5d9fe22bbdce0a4ef73bbed53b5ed7b5ed5db9567b88aeed43b5c4aeed701afeb7adeb4383af6bdd7a9563badc75dd7f561d7a8f5655e80aeb7adacf57d59563bd5f562bd54f563d5c04e6fdbf6ffbd977825de976103bd6fe5d4ef425de97e3b1df6fe5d077d25d897fa3bd77ddf497e39dff771df4aca6bfad6bdd7a9542578ec75e5595fa29d79563adc9579d7a956011bbed65596e3b1dbf5655ec6efb5c9553b5c96fa2bb59579dba9563b5c9579255409afa6b8e87afd575dd7875c217eef75df887f93d5f57823d5f563d5875e55895e255e955255096fb85b816d211ebf6fd5f6fdde0ef57d5ef57a07e81c3bd7f57bd5e48eafbbed7bb54f553bb5957a55e956245095526bee11e04708f57d5ef5655e805d017040,by decide +kernel⟩
def w200 := halfBox w198 7 true
def w201 := halfBox w200 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r201 : Block w201 :=
  ⟨18,0x17adbb76ddba476ebd5f5fd7a0f57d5eb56bbd5e48eafab6efb54f57d584ee6efb5ed7b54e6eddb95613b5c957a558954393d5f57a558957a5544ef6fbbeefbbed539dba411c23d5f57d5e11c211bb76fb5ed6554ef56a55e11c211db6eddba76d0470876d2ad595613ababeafbbf6ebd54ea6efb5ed7b5ee46efb576e558e476dbb76e9db411c21db4aaf57d5a95793b1bb76ea554957a55891425549afb847811c21eb75dd7a8f5655e9578578805d01704,by decide +kernel⟩
def w202 := halfBox w200 1 true
def w203 := halfBox w202 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r203 : Block w203 :=
  ⟨8,0x17add777ddf84f55d7f543bd5e075ddf475dd700a86bdd775e01d775e2bd5957a55e016e05b48,by decide +kernel⟩
def w204 := halfBox w202 3 true
def w205 := halfBox w204 5 false
def w206 := halfBox w205 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r206 : Block w206 :=
  ⟨15,0x5af6fdbf77ea5d8475e558956101af77dbf97521d7956101df77d1d74aa6bdbf6fdbf77e5d80c9779dfa97611d79562558406bddf6fe5d4875e5584077ddf475d2ab1bb76dbb6ef1dba95625be8a6eddb76f29db95625584957a55076ea5589579255409afa6b8,by decide +kernel⟩
def w207 := halfBox w205 8 true
def w208 := halfBox w207 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r208 : Block w208 :=
  ⟨20,0x1eafabeffaf75ebd784eefbb76fbbf6fbbf6d23db84eef2293d5f563d5840ea6bdbfef5bf6fdbf77fbd6fe5d4e977a2bbd6ffbd0ec97610391af6bf3ad75fadeb7ad75ea558eeb739d748a0eb71af75dd76bfadeb79d7a0957a1d74875ebadeb4255e957a55875d201d775dd795622558955229af75fad957a2badeb41d775e558875ea558e0ceebfd70957a55e75e2101bbed7b5e6efb576fd5956255e8ed42558e476ddb4ed7b5ed6554e4ed425d95425549543a2bbb5ed7b5ed7b5e4ed43bb3b5ed7a559ee3bb59567b8ec84f57d58f56bb5ed7d59562bbb5ced43d548f553d5f57d5957a3d5cf56bd50f55255e8f56a558e956101df6fdbf77dbf6ffbfef7a5de40877e901df77d2a1bf6ff1bf6ff1bf6ffbfef7a5d9fe3abbd9767f8ec0effbdf7e5d8a0977a5de97611021d775daf75fd589578221d7a6bfaff54255e0f56a5589579d7475e211bb76ddbed7b5ed53a3b5cf569db76d3d576ea558957a5508e8476dbb76e9db4876d29bb6efbdeefbded7b5e0e06ee55476ea558eeee7be9ef84788eefb5e956458e11e011bbed7b5ed7a55e9ee3932bbbed7a559ee3bbdeefb5e0ed43bded43b5076ea5589163a559ee3abbbed7a559ee3b3b5f6fbb96d1dba96e255eed725508a957a55e9561123d5f57d5a957a255840ae,by decide +kernel⟩
def w209 := halfBox w207 7 true
def w210 := halfBox w209 6 false
def w211 := halfBox w210 8 false
def w212 := halfBox w211 1 false
def w213 := halfBox w212 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r213 : Block w213 :=
  ⟨10,0x176ddbab553d5f57d58f56a55e76ea255e95522558,by decide +kernel⟩
def w214 := halfBox w212 3 true
def w215 := halfBox w214 5 false
def w216 := halfBox w215 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r216 : Block w216 :=
  ⟨28,0x16edbbef7bdef7bd0e0ed7b5ed7b825d9543913bdeefbde0ef7bdef65d4eeef7bdef5dbef7dd97613bdc8ae0ef7bdef425de4ef5dbef65d48a76fbd97521dba976383811bb76ea5d89765d04977bbbdeefbdef65d4e40ef65de9753a5de86eddbeedbb6eddbef7b595783b50957a2bbded7b5e0ed4313a2bbbed53b576fbded43d5ed6554957a13b5ced422bbb5ed7b5e4ed73b5076fbd76ebb5076ea558ed73b50955229dbf56558876ea558ee46eddb6ee5548a957a554eeefbbed53b5957a554e95611bb9552554e957a029bb6efbded425d9543913bdef7bdef4383bdef425d974125de9763bb5ed7b5ed7b54e956139bb76dbb95522a55e9562554e0ac957bbb96fa5b496fa5be11e23bbed53b5ed7b5eed7b5e4aed43bb5c6ee5549552558e95784780ed5bbed655e49563bbded41bb76e5ded655e08a9765d095412558eaed7bded7b5e0ec957bbd91425be96f84788ed7b5957ba55e11e031db76fbdef7bd977b81db76d2bdd9765d0e76e9221dbaef7bdef7bdef7dd97613bdc9762b8025d9765d409763bbd977a5d4ef7bd76fdd96e22825de977bd9753dda76ea5b809779025d8977921db9765d4897639db76dbb76ddbeefbded43bb50976550954255ee8876e93bb6efb576ea55e4ec76ddb4af5655e48876ebbbeefbdef7bd9753bb5ed6554e00ed7b5e0eefb5ec96e13bbbeefbbeefdb496e3bbbca4ef7dd97613bb76fdbeee5b48eef22bbd76e5d8aef7bd076fdd96e2283bd5976550840eeddbf6fbb96d23bbc8aed5dbeee55e96d22bb50ed71dbf6e55e76ea5b88aef565584096e5be96e25b48eeefbdef43bdf6e5d954225b840eefb5ef6e558491603b2a5def5db9762a5d409763b576fd595622a55e9560255e9552558eeefbbeefdbaf6ea5b8eeef2bb50eef1dbf6e5b896fa2bbb955255ef569dba96e255049765d49541dba96e25549543a558957921db76e558955255e8956383bdef7dd97613bbdf77bdef65d4977925d884ef5dbaf753bd97525d48e076e5d975225d8eeeddbeefbdeefb540ed43bbbc8af57bbed655e4ed5db96e2a5549543a5588476fbdef43b50f56a1dbaef7b5095525b8957a1dbf5625584e76fd5956255e89563831dbf6ddb476ebdbc76ebbdef7bd076ea5d80eeddbf6e5b88aeee5be96d1dba96e383bbeefdbaac96e5b496f925d96e5be96e025b4e876e5d76e5580876d1dba76ea558e76e5d95421255e8a957a5d96d25b891425be96f8478876fd5ed7b5f56a55eef5520470876e9dbaed7b595793d5f162bb59551dbaed7255e9162554e9141dba11e047011c0478876e5589563a55e11e03bdef7bdef4381dbf77bd977a5d488aeeddbf6fbbeefdbaf6eaa3bbc8af6fb576e558a84ed7d5476ebb59553d5a9562381dbf565d9542255e76ea2558e957a5d96d25b891425be96f84788ed7b5ed793b576fd511e22b9db9562558e95784780caef7bd0ed7bdef43b50e0ed73b50f77bd977a5d9765d4048f55dbaef7dbef65d48aed7dbed7d5a957a283b5ed5255eed71dba956125ded655ef6ea55809553a3d5ed7dbeee554957a2a303d5ed7dbed7d5a95522a55e8ed702bbdef7bdef65d4e0ef71dfa97613bdf7fbdef65d4eef722bb5ed79d7a956103b5f6fb5957a5548a0ed7b54cef7bd0ed43d5a9563b5c9553bd5a97655495423b5957bd5a9560125d9765d409753bded43b5f56a5584ed71dbf561dbaa95783b59553d5a957a55009562554eed7d5ef7b50976554954122bbded7b5e09553bb5ed7d59563ab3b5ed6554e0c76fd5957a1dbaa97655096d255096e255e8ed6554957bd5a9560255e957a5584,by decide +kernel⟩
def w217 := halfBox w215 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r217 : Block w217 :=
  ⟨29,0x16edbb6ef1bb6edbb76fbdef7bd977b825deeefbbeefbbeefbb76ddb96e225b8eeef293bbbcae6edbbc76fbd977a5d4977a2a5d86edbbc76dbbef5bb76d24580977aa5d9565b8096fa5b84914255e8a91603bbb6efbd76e5d8e9761dbed65596e3a55e891602bb255e0846eddbef65deeefbdeefb5e0e9578213291db76d3bdef7bdef7bdef438383bdef5dfa9763bbd76fbdef7bbdef43bdf765d84eef70229dbef65d4977a1dba9765d88e049765d097625d8977a5d4e6edbbceefbb76fbdeefbd76fc58ae9160245084e6eddba76d1bb6efbd76e458097793bdf164580caef65deef5dba916245009779245886eddba76d24580eeedbb76e9db4ef7bdeef645091782458876ddbf16224580ecaeefbdef7bdef7811dbeefbbef7bd0f6e93bdb76d2a3bbeefdbeee5b48eef293bdef425d96d12458e916201dbeeddbeeddbf6e5be8f6f13c508f6e91dbf162a24580e76fbdef7bde76ddb476ea81db976125de89765d914025b8977a5d4876dbb76fbd91425de914225de476e5d914211db76d1dba76d2a450891603bbbeefbb76fbdeefdb96e3a458091422939dbef7bdef43dda0977a3bdef425de97521db6efbd76e4580ef725de476e5d914211dbf1645e8a914224580ec76fbbf6fbbeefdbaaef7bd096fa5b4e914213bdef5dba91603dd97613dbf17c58876ea4580e76ddba97625d49163bc511e03bbef7db97613dbf16245809143bdd96fa5d89162450ec8a46edbbc6eddba76d2a5d95655804957a458e0ef7bdef7bdef7bde04e0ef7bdef4025de9753bbbeeddbeefbdf6fc5891602450eeef2291bbef7bde76fc5891603bd76fc58916032bbdef5db97625d8e076fbbed5dba4f76a5d9143a450891603bdeefb5ef56a4580c76fbd977a5d4977a4508a4e6edbb76e9db4a76e5584957a458e0c8a46edbbc9765d9542558957825584e6edbbef7bd96f847804ef7bd976478e0ef7bdef7bd914025de9162825be4ef647e11c2291bbef7bdef7bd96d384780a4c9efa4509ef847886edbbc6edbb6eddb6edbbc6ef1dbaf14245e11e047811c0470846eddbeefb5e917847811e047011c213291db76d3c5917847811e047011c2291bb6ef25549163847806efbb6edbb76e5d6ee55408a4e76fbdeefbdef41bb76fc58aed5dba49160383bdef425deef5bb76ea458076e5584957a4580e8aef7bb76fbbef7b50e8a0ef7bded7b5e076fbdef7b540957a4588a0ec975db95625580957a558eef64509efa7be11e23bb6edbb76e93b5091639dbf1447811e047011c22bb5ed5dba9163b2559163847804ca,by decide +kernel⟩
theorem r215 : Covered w215 := .cut w215 3 r216.cover r217.cover
def w218 := halfBox w214 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r218 : Block w218 :=
  ⟨22,0x16eddb76dbb76dbb76dbb6edbbc76eaa11dba8476fd5ef7bdef7bddaeed7b5ed6554ef56b83b5ed7d5ae0ed7b5f56bb3d5f5655ee4ed7d5408f569db9765508955255e9542550e84ed5bbef7bd0ed413b50e76fd5ed7d54ed6554957a5509543a23d5a4c76ddbc956255095539db76d2a211db6eddba76d21db4a,by decide +kernel⟩
theorem r214 : Covered w214 := .cut w214 5 r215 r218.cover
theorem r212 : Covered w212 := .cut w212 3 r213.cover r214
def w219 := halfBox w211 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r219 : Block w219 :=
  ⟨23,0x177dbf6fddf6fdbf77dbf77ddf77d2121dfa9779021dfa4077ddf4a86fdbfc6fdbfc6fdbf6ff1bf6fddf9765d484077ddfefe5fe97fa5f488a6fddfefe5fe8aeffbde77ddfefe5fe97d222831df97625d8e977a5d97627f88ef5dfefe5de8a77e5d89763a5de9765d89fe232825f97f9bfefddfefe5fe8eff2a5d975383bdc97fbf77fbf97d22bbfc9765f4eeff1dfa97e025de477ddf4a976025de977a5d8440875dd76bdd775dd775f1d7a75d0255e875e9d7408875e9af77ea5f97e5f97fa574f5f1d7a95e025de9550255e9551d7a0956255e75d1d7884,by decide +kernel⟩
theorem r211 : Covered w211 := .cut w211 1 r212 r219.cover
def w220 := halfBox w210 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r220 : Block w220 :=
  ⟨29,0x7afebfbfeffbfeffbf77e9dfaeffbfefddfeffdf48f7e103bfcaeff3dfefe5f97fbbdf97f922a5f88e40475dd7f5e1d7a8f7fd7f7fdf4f7d3d74f5f1d7af5e383d7475e1d7484e0eefbb76ddbeeddbeefdb48ed43dba4eef23dba876ebbbeefbbeefbbf6fbfef7bdf76a83bbf6fbbf6ea2bbded41dbf6fbb96d255e8ed73dba8a408eefbfeefbdef7b50096e2bbbc0a97e550496e23b5ed7b5e40eeeef2bbbeefdbf6fdb48f6e13bbcaeffbf77fbff7d23df84eff2bbfef7bb7ed5d7ed7b5ef553b5c89562b903b5ed7b5e40ed73b50f6fbf77fdfeffdf48f7ea2bbfef7bd9753bbdc0f7e9dfa9763bbbed51dbf6fbb96fbdb48f6ea2bb5f569dba956383bbeffbfef403b50ecf7fd775fd78af5f03d5f5783dbc97e5509543d5ce4ed5dbf6e5588aed73d5408a97e55096fa5b496e25508e4eefdb496f84788ed7b5ed7904780eefbbeefb54ef6e13b50ce4eefbbeefdbeefbbeeddbeee5be8f6ea5b84ea84eeef1dbf6fbbeefdba4eefbfeefbbf6fbb96fa2903bbc76fbdeeddb96e103bbc8f6eabbbbf6e5b84eef3bb96d25be96d3bdba4eefbbeefdbeee5be8a4eef1dbeeddb96e13bbc11c23dbaaeeefdb96e13bbceee5b496fa5b4ef6e903bbbeefbbeee5b4eeef3dba4ec88aeefbb96e5be4eeef3bbeefbbeee5b4eeef293bbeee5be96e245096d3a5b96f93bbbeee5b96f93b284788eefbbf6fbbf6e847811e047011c213bbbc76fdb11e2284780ef6ddbaeefbbf6eabbbeefbbeefdba76ea5b8e4eef2bbbc76fdbeee5bef6d223dbaaeeddba76e847811e047011c03bbeefdba76eabdbeee5be8f6e9dba96e13bbeefdbaac76ea5b8f6fbb96fa3bbcf6e9dba96e25b96f91dba96e3bb576e9dba11e047811c04700eef6fdbf6d3db4f6f1dbaf6e3db76fdb8af6f13d5097e55096fa5b476ea5b89542550ee48f6fdb496e5b496fa5b4e11e047084eefbbeefbbeefdbeee5be8aed413bbbcaef6fbbeefbbeffbbeee554e0eef2bb50eef1dbf6e5b88aed65540eef6fdbf55dba96e2550eef54123dbf6e5beef6d047811c2132a393d5f57abf57a3d5a8f6fdbf6fdb8af553d7f543d7f5fd70f543bd5075ebd58ef5fd5ecf57d5e0f553d58f6fd5957a2bbd5f5655ee0f57d5f6fd58aef5433bd54f563d54840,by decide +kernel⟩
theorem r210 : Covered w210 := .cut w210 8 r211 r220.cover
def w221 := halfBox w209 6 true
def w222 := halfBox w221 8 false
def w223 := halfBox w222 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r223 : Block w223 :=
  ⟨27,0x16edbb6eddb76dbbed7b56eddbaed73b9b776ddba9560255e954255ee4876ea3b5ed79bb6efb56dfb56ee554e0ed42558e4a6edbf6dc3b576fb5957a55e89563811db76d1bfed5bfed7b59553bb5c4e0ed7b5e06ffb595781bf95425504957ba2bb5ed51bf9552550e956255e8ed7b5f565589563a558e0aed7b5ed5bf6ffb5ed793b5c0ed42bbb509563b39bf6ddd775ea558a09542558957a550956255ee8ed7b5e76ddb95622558e0476fb576fbded43bded7bdef43b50e4ed4122bb5ced43bded5dbed7bded43a283b5ef7bded503b50e76fbd77fbdf765d848aef73bded5d7f565588aed7103b5ed501dbef5d7f5655884ed43d5a876ea5d975255495423a293b5ed5dbef7b50ed422933b5ed7b5e40e6edbb6eddb6edbfed655e09563b50957922929db76dbf6ff1dfaef7b54ef7bde955383b5ed6554e0ed425d95525509543a1dba86ffbd0ed43bd9753b50957a558954125d9552550e956255e954211db6eddfef65de89763b576e558e95603bded7b5e0c976550e476e5def7b50957825d9541255e8aed7b5957a554e95781db9765d0955255076ea2558957a55048aed5bbef5bbed7b5e4ed702bbb5ed7b54e76fd5976554954222558e476fbded425d9765500e76fd595622558957922bb5ed53b576e558476ea558e0ceed7b5ed53d59562558ee076e5d954255495421dba956255e9543a291bb6efb5ed79db76fb56ee554e957a550876ea3b5957a55e9542558957a5508e476fb5ed7b54ef7b50ed7d5a76ea5584ed73b50eed439db76d25d9552550957a550876ea558957a550e8a4c6efb5ed7bb5ef7b50ef7b595793b504aed73b50ef7b595783b509553bbb96fa5b4957a2bb50957a55e95611bbed655e95793213d575fd50ed7d54f551d76ddb7075ebb5ed7d5aed655e9553b81d7f5655e048f57d5f56558e80f57d5ed7b5ed6554eed43bd5f5793d5a88cf5655e475fd5cf542ba1d7f542a1db75d1db76d1d775c1d795625508955255e75ea5508955255e8eed7b5ed7b5ed7b5e4ed43abb5ced43bb5f57b5f5522bd58ed73b5ed7b575fb5f5522bb5c956393b50f57b5ed7b5e75ea558ed72550ef5655e48aed7b54c9563bb5ed7813b56ddb746dfb5ed7903b5ceed41b775db76dfb5957903b5ed655eec8a6ddb775dd78956103b5ed5d7a9563b1d775e5589562293b5ed5d7f565588aed711d7ed5d7a95521d7a956383b5ed7d5a75ea558e0aed7b5ed7b54eaced5d7ed655e8aed73b50ed7b595539d7a956255046de5509553d5a9562550eed7b59553bb50c75fd5957a1d7aa95611b76dc1b795413b5955255e0ed5b7ed425549543b1d775e55895421d7aa9552558eed655495782558ef57d5f57bd5af563d54f573bd50f56255e4957a1d7f5655e895613d5f57d5f5655e8e8ed7d54957a1db9562554957a558ef56558957901db76fd5957a13d5f57d5f57b5ed7bd54f5523d5af573d50e8f553d5af5423d5aed7b5ed7b54e4ed43d5ed7d7ed7d548aed73b5ed6554eed43b5cf5ea558eed7b5e0f5655e48aed7d5ed7d548aced43d5f57d58af573d504ed7b5eed7d59562bb5c4ed43b5ced7d5a957a5549562550ed739d7f561d7aa95625549543bd5957825548f55d7f56558957a255076ea55489562550e957a1d7f5425584af57d5f57b5f553d54e8f56a1db75d3d5f57d59562255e95423d5a955255e8eed7b5ed53b5ed7a554e9563bd59579255e8f55d79563a5584ed7d5f5613d54f56558957a554956381dbf55d7954393d5f6ebb5ed7bd548ed43d54f57d5957bd5a89563a55e875fd5095612b25584,by decide +kernel⟩
def w224 := halfBox w222 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r224 : Block w224 :=
  ⟨32,0x16bdbf6fdbf6fdbf6fddf6fddf6fdbfef5bf6ff1df77e5d88aef7bdef43b3bbdc9779025de8aef5bf77fbd977a2bbdce9765d4ec8effbde977bbdc977a5de77e21010291af6bdd775daf75e9d7a8875e9af6bdaf6ddb7ebfad75db7f5655e4eb722558eeb739d79562558e75e111d775e1d7875d255e75e102bad6dfaded7ad95793adc9563a55e4f5655e9579d7475e12558ec0ebfafed5d7ed7d54840e6bdbf6dd1d7ed5b76dfb5095793b5ed6554ec9563bd595792101d76fdbf75fb56ddb7ed4255e4ed5b79553b3a011d76bdd76bdaf6dc1d74eb70255e8a75d3b5ed7bd595793d54957821229af75dbf75fadeb655ee848aed5d7ed7d54846ffb5475fb575e558a9552138339af6fdb7475e5584075dbf6fdd775ea558095791d7956122b9bf6ffb7ed655ee04ebfd506bdaf6bfad95782badc9579d78a95439d7475e11bf9552554956255ee875dd7875e13afeb7adeb7ad0ef55039af6fdb76ddb740475e5584075dbfef7b5077e5d89543a55e475e55848a75e55846fe55495525589579d748eca6fe554955255e9562554957a558e875dd784075daf75dbf75fdf9779d74875e255e475d229d775dd76fddfa75d1d74875ea1d7a86ffbdef5bf6fddf97612a5d8ef739df77e3bdef7bd9753825de8aef7bdef43b25d8e0edfbfefddff7fbff7d25fee897e12bbfced5d7ed7bded43bd5957923d5957a2bb5c0e6fdbf6fdb775e558aed7255e4ed7025d897791df9765d48aed7b54ed6554eed71d7a956255e0956393d7ebfd7f5fd50ef5f01d7af5e3d575fd58a0f5fd50cf5d3bd786bfadf54255e957bd5c075ea558954255e9551d7a9562558e49765549552558957ba1d775e101d777dbff7e5fe4875dd775e21d7aefddfeffdf48aeff3bfef5df9762bbdc097fbd9779dfa97e013bdff5fd70097e5f954255ef570255475ea578e4976554e8075fd7f5e57e0957a125d976554095539d775e1229af75daf6bfaf6ffaf95793adce976554e0075d22bafebfadeb4039d775dd7f5621d7a8ef7bded43bd9752550e95613d59579239d775dd7ef5d7475d1d7a957a55e8875ea25d9552554956255e8e75dd784075faf77dd749765748ef5fbfef7bdff54123d59765548e75fd7957a101d775e125d97655409552554e8ac75e55895639d748a06bdaf75dd775db7ed7b5957a55eec75d21d7475ea21d7aeb7ad6bfb595503badeb43bded5d79562558e475dd7895613abd595793b5955255e75d23adeb7b3a5d9552554957a558955255e9563a1d775e101d7ebfaf75fd7976574875d22bbaf75fb5f5d22badeb41d7f57bd955255488ae75dd784075dd76bfd5957821d7475ea1d7a9765d9550255495523bafebfade075dd7f55d79563a1d7475ea1d7a9765d9550255495523b1d79562558e75d228325f97e5f97fa57495e03dfc977a55409579d74956255e75d1d78840,by decide +kernel⟩
theorem r222 : Covered w222 := .cut w222 1 r223.cover r224.cover
def w225 := halfBox w221 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r225 : Block w225 :=
  ⟨21,0x7abeafbf6bfaf6bdd7ebdd7effbfedd03d74ebf3d748a75d23d780aebf011bbeedbbeefbbed7913b50aeef13abeafb5f57d584eef57d5f563d5aed7d5eefb5ed7bbd7f57923b5caed43d5f5793d54f54222babf6fd5eafd5e88acf57d584f57d5e840ee,by decide +kernel⟩
theorem r221 : Covered w221 := .cut w221 8 r222 r225.cover
theorem r209 : Covered w209 := .cut w209 6 r210 r221
theorem r207 : Covered w207 := .cut w207 7 r208.cover r209
theorem r205 : Covered w205 := .cut w205 8 r206.cover r207
def w226 := halfBox w204 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r226 : Block w226 :=
  ⟨13,0x17afdb6eddb76e939dbaf55d775e3d575dd775ea3d5f57d58f56a03d5ce0e75fd5f55d775f2d50ee0a46eddb76e91dba75dd7875e9d775fd5075ea3d5075dd7cf542a55e04e8,by decide +kernel⟩
theorem r204 : Covered w204 := .cut w204 5 r205 r226.cover
theorem r202 : Covered w202 := .cut w202 3 r203.cover r204
theorem r200 : Covered w200 := .cut w200 1 r201.cover r202
theorem r198 : Covered w198 := .cut w198 7 r199.cover r200
def w227 := halfBox w197 6 true
def w228 := halfBox w227 7 false
def w229 := halfBox w228 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r229 : Block w229 :=
  ⟨12,0x7abed7bdef783d5ed7d5484ed7bd0f575584ce7eff54f551bbed7b5e4ed7b5ec9552207e81c3babed7b5cf57d5c4eed655e957a55891425549afb847811c23abed7b5cef56558956217ee05d01704,by decide +kernel⟩
def w230 := halfBox w228 1 true
def w231 := halfBox w230 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r231 : Block w231 :=
  ⟨17,0x7abfb5afeb7adc08eb73d5fd7f5c4f57d58d572039eb7adef75c3d5f578221af75dd775c21afeb655e075ea558957a55480f57d58957a558954023ed7bdef7bdd708fb702174ef57d5f562174e06bfad75dd775c23d5c9562174e0eb5afeb73ad085d3bad0cd5655e08c7adeb7bfedcf54231af75dd775e201af75fd5957a03ad6bfadceb42174ef54333d5f57255808a86fa1b4e6bfd50eb73d506bfadc9542578957a55495425bee16e05b48,by decide +kernel⟩
def w232 := halfBox w230 3 true
def w233 := halfBox w232 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r233 : Block w233 :=
  ⟨16,0x7ab6bfadeb703adced7b5eed73b5ed7d54ed73bd54ed7b5af553255840e6bdbf6ffbdc977a5d84eb7ad06bfadc9543a558955255e956101afeb7ad957b83bdeb7ad957b93ad0cc6bdbf6fdbfef65de0aef725de97611afeb73adeb7255e09562554957a558406bfad6fe5d49552578e0ef7adeb655ee4eb43329bbed65596e3b3b5957bb5c9579255409afa6b8e,by decide +kernel⟩
def w234 := halfBox w232 5 true
def w235 := halfBox w234 8 false
def w236 := halfBox w235 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r236 : Block w236 :=
  ⟨20,0x5eb7adff7bdeffb5effb5effb43bede07bebb011fbfd73f5ef57d5ef5790231af6fddf6fdbf6ffbd77ddf974225d8ec77ddf77d22925de08475dd786bdd7eb7d5957a558e75d255e80eb7ad075dd775e5508075d25d955255095523b21d775dd775dd78075d2229d775e25595fa1d795657e8ae406edbb76e9dbf55db76ddbf57255e876ea3d50ec476e9bbed7b56eddb76e3d5c49563bb50eed71db76d2558956255e954393b5ed7b5957ba55e9543b1bbed5db9563b1db76d3d5f5655eef57255e84a87eddb49562558957b93d5f57bd5c75dd7f5655ec875e9d74f543bd50f57d5f56558ef56bd5cf553d509563bd5c957a255e40ef5bf6ffbd6fddff7425d80e4ef703bdef4339bf6fe9bf6fe9bf6fddf77e25d97fa31df9765fe8a47fddff765dec497625d897781039afeb7d575dd775c239d7af573adeb43d5f57255e9562554e8e0eb5afeb73ad0eeb431af6bddf7bddf75dd784894791af9543adc957a57e875dd7895657e885f901af75dd775e255895fa02b1d775e25595fa1df75dd78475d1df75d1d74f57255e95fa25595fa31d775e25595fa29d7f55d775c3d5c957a55875e9d74ec956255895780393b5ed5bbf57d5e95613bbb5c6edfbf5525584f57255e9562550957bbd5f57d5c9563a55e40c8,by decide +kernel⟩
def w237 := halfBox w235 6 true
def w238 := halfBox w237 7 false
def w239 := halfBox w238 5 false
def w240 := halfBox w239 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r240 : Block w240 :=
  ⟨20,0x1ed7b56efb5ed7b5ed6bb5ced412558eed73b504eeed71bbef727d9f67d9762550f56bd5c957925d8954125589543b5c4957a558954255eeeb7adcd543d5f57d5ef572558f573a5589543a55e4,by decide +kernel⟩
def w241 := halfBox w239 1 true
def w242 := halfBox w241 3 false
def w243 := halfBox w242 8 false
def w244 := halfBox w243 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r244 : Block w244 :=
  ⟨28,0x16bdaf77ddf77ddf48475dd775e2125d9552001df77ddf8477ddf77e5d08877ddf77fdd77fdd97781dfaec8477ddf77d25d8077fdd77e5d0ecf75df9743bddc977a12101df77ddf77e5d080477e5d8974239afeb725de9765d4097625de86bfad7bdaf6bfad77dd775e11d749563b1df75dd78475d2823b1ef75c1d7f55df75d3d575dd70956381d7a75d3b21d775dd78075e9d74f55dff771d74f57255e75e9d749543b3d5f5655eef57255e8807bdef75c1d79562550895781af95425508e6bfad6be550ec956255e9542131af6bddf75d25d9552001df77ddf77d211df77d25d975025d8977a1d775dd775dd708957821afeb5af9543b2558957a55084ca7be558954257895fba5595fa1d775c1d775dd7875dd780c75d21d7a6be550954255e8956217e475daf75e5580957a1df75d1afeb65d75e5584ec9765d49550255e8c75ddf75dd7848a77dd7495e257ee95657e875dd775e2255885f92badeb5df77ddf976213adeb433dd9765d48eb703bbadc77ddf77ddf77fdd97781dfa977b21125d9765d04977a1df97625d077ddff77dd977bb125d8975df9743ddcf7725de49760125de97603bad9765d0e977a3adeb5afeb7ad7bddf75d21d7477e55475d25588eeeb701ef6bdd7f57255808aeb7ad0cf565580eeeb71ef7bddf77ddf97421d775dd7084475dd7847bdd78a9b7821ef7bdef7bfed09b7a1efac077fdd97781effb7ed7be6d0e7bebb1dff765dec77ddf4f77dd977bb123d5976554e047bfedfb5ef9b439efaec75fd57bdd789543b1d7475ebd5f56558f57255eec8f5655e049b66d89b7a6d0e87bddf77d1dff565d9553a55e047bdd78f5655e0947922b25d77fdd977b25d049779d7f57d5957bb255895792558954255e87bdef7bfedcfb726de87beb1d747bebedfb66de9b63b1ef75c2558f573d5c957a55409765d09553d5c957a5509552255e95603badeb655e9542558e957a11df77fdd977821dff75df77e5d0976025dee077fddcf741df97425d0e84eb65d9743a5de87bfed7bddf77dd70475d21efaecf55ef75e558075fd5957b25509552255ee0f55df77d1d74f573bd5c77dd74954255e9563bd5f57a55e08eb7d5957a558e957a12badfb7ed0fb73edafb71df77ddf4f7725de47bfedfb66deec7be6d89b43edc9b7a11ef7bfedcca9b66d09b6025d9b66d89b7926d08eeb65deb655e4eeb43adceb7255e8eb65d955382558ec9765d0977a51495e257ee95657e8f57d575dd7f5725588f543a174ef573d5c75dd775e03d5f47b1d775c3d5c75ea558957a55089453d5c85fa17485d217eeeb655e957a255885f91df77ddf77d213ddf75df97625d0eec7bfedfb5ef7bfedcfb7339efaecf55d7f5655ece075fd50f571d79543d5c957ba13adf565d9553a558eb73a55e89765d0977a51495e257ee95657e875dd775e01d7f57d585fbb23d5957a55e8956217e4ac77ddf475ddf77d1d748475e9d74f75df97625d9765d040ef57d5c77fdd77e5d0ec75fd575fd5c9563b11d775c255875ebd5c957825d75e558f57255e495423bd575fd575dd709563b3a93d575fd575fd5c9543b2558e75e931df77ddf77e5d08477ebddc97781dff75df77e5d0877ebb1d775e3d5c957811d7f55d775e2550ec475dd70a77ddf475d3d5c9579d7a95423d5c97655095539d79563d5c9579025d9765d049741df75d1d7f57255e075ebd5f57bd5cc95611d775c3d5c95625544957a550875fd577dd7477e55095503b1df75dd78495421d775fd5957a329d775dd7084af57d59563bd5cc9765549542554957a558e75e5509563d5c95792558956255e0,by decide +kernel⟩
def w245 := halfBox w243 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r245 : Block w245 :=
  ⟨29,0x16bdaf6be9af6bdafeb5df77ddf77e2125d87bdef7bdef7bdeffb7ed9b7ba6de87beb021efac86bdafaeb5df97625d09763b25de6bdafaeb5af77dafeb4251e4976325d95655e4956255e09452558ec947921ef6bddff765de8977bad75e55957a2558e9479322a5584e06bfad77e5d87bddf75dd78489561382b03adeb41df77ddf77ddf77d21211df77fddc977a1dff75df77e1df77d1dff765de0877e93b3dd77e5d09763bddc9765dee8409765d4977a5de97625d086bdafa7bdeffb5df7bddff77d1ec894792514e086bfadceb41af6bddff7651e497601dff4651e4ac77e5d877fddc947a51449760251ee6bfadceb4251e487bdafeb73ad077ddf877ddf49461251eeeb7adf47ba51e48ac7bddf77ddf77e103dd7bddf77ddf4f77023ddf74339ef7bfed7be6d0e7beb01df77d25d9740251e8947b93ed7bfed7bfed7be6d8e7be83d14efb703edf47b3a51e48eb5df77ddf8f77dd0f77313ad977825d8e77e5d945125de97625d0eeb5afeb5df77d25d89453a5d80eb65d945383adeb43adceb432514e947921ef7bdeffb5df7bfdd977a251e49453b023ad77ddf77d3ddc497639df77d25d89743bad6bddfeb651e477ea5d80eb65d945383adf465d8ec9453a51e48aeb5effb5ef7bfedcc77ddf497625d08945381df77fddc94793dd97783ddf47d1eef77251e48eb7adc977a5d0977a3d185f91ef77fdd97783ddf47a51e494523dd97625de977a5148aec06bdafa6bfadceb4325d95655e40956251e8477ddf77ddf77ddf8408477ddf77d125d897421ef7bfed7bddff77d1e9479251487bebb01af77ddf8eb7d1e94791dfeb7d1e94792b1df77fdd977a5de84eb5df75fd5c0f7725d94522514e94791df75dd78f57251e4aeb5df97625d09762514ec086bdafeb73ad0ceb655e0956251e84aec06bdaf77ddf97621fe4077ddf9765fe8477ddf77ddf77d125d8947b125d8077e5f887d3b01df77ddf77ddf974221fe4c0a97e251497fb9af6bea5d976554957a5784957825fe86bdafa6bdaf6bfad6bdafa6bebadcf45255885fa17e85d2174e06bfad7bdd78956217e85fa17485d382b03adeb43d1946217e85fa17485d3b01af6bea55095fa217e46bdef6bdafeb65d6be5504ec08eb5df7bddf77d1effb7d1ec75fd5c09479211df77d25d877dafeb7251e4eb655e0956251e48ec77deffb5ef77dd748ec477ddf75dd784eb5df77dd704956251eec48a77e51495e257ee977ad957a55e4956255e95fa1d76bdafeb701d74947a3adf4617e85fa17485d3b1d775fd5c947a2a5595fa217e40ac,by decide +kernel⟩
theorem r243 : Covered w243 := .cut w243 1 r244.cover r245.cover
def w246 := halfBox w242 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r246 : Block w246 :=
  ⟨22,0x16bfadeb5afeb5afeb5af6bdafaeb73383adce0eb7d577ddf77e3ddc875dd775e5508f57211d775fd5c8475dd7f5722bd5f565588075dd704ef573ad976554e954255895525548e075daf77ddf475d01d748f57d575fd5075e550956255475d23bbd5c0aeb7ada957a55495423adeb433b83ad6bfadceb43bad0c,by decide +kernel⟩
theorem r242 : Covered w242 := .cut w242 8 r243 r246.cover
def w247 := halfBox w241 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r247 : Block w247 :=
  ⟨22,0x1ef5bf6ffbd6ffbd6fdbfef7bdef43903bbdc9760393bdc0ef7bd0ce6fdbfa6fdbfa6fdbf6fe9bf6ffbd9765d0e04ef7bd7fe7d897625d0eec6ffbd7fe5d8ec77ddf8f77dd77e5d89743bb12bbd977a5de89765de97fba5d97fa1dff75ff9763b3bd977a5de89765de97fba5d97fa2b127d9f61bf77fdd7fe5d8e77eb25d974211dfa9f5ffff5ff9f43b1ffa9765d0877ebddc977925d80ef7bd0c977925d897625de040e,by decide +kernel⟩
theorem r241 : Covered w241 := .cut w241 3 r242 r247.cover
theorem r239 : Covered w239 := .cut w239 1 r240.cover r241
def w248 := halfBox w238 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r248 : Block w248 :=
  ⟨29,0x17bdef7fdff7fdff7fffdcff71ff7fffd7fffd0eff781ffac7febfd7fe7d9f623fd9f603b27dee8404fb7ed7bfed7bfed0e75d3edc07bebbedcefb71ef7bdef7bdeffb5ff77ddff77311effb5effb73b1df75d3d5f55ef9542558e75ebd5cec04e7bddf7bddf77dd7449b7b1efa4c97655409b7b9d775dd7804887beb1ef7bfedfb7ed0efb781efac7fdffff5ffff43bfde07feb1ff77e1f775fd575dd78f541d7ae957b2011d775dd780475e9d74f55ffff7fd7fffd0eff73b1ff77ddf97421dfa4f773ddc977a1ef75c3d5f55ef75e3d50ef573b1d7f573d5c957a11ef7fddf77d11d748aff7f5fd7f5ecfd693d5f5613d5a9f65549553d5a8075fd5f5655eec75ebd504ec9f65549562550957a554e807bfed0956217ee75dd775e0217e47bdef75dd708f5781d74a807bdef7bfed7bdef7bfed7be6d8efb726de08ce087bebedfb5ef7bfedc07bddf7bdeffb5ef9b63b011efafb5df7bfed9b7811efaefb7321effb66de07be9ef9b426d89b423edc07bdef7bfed7be6d8ec07bebed7bfed9b781efa85d3bedcc87bfed9b781efa7be6d09b626d08fb70121ef7bdef7be6d087bebedc08aeec7bdef7be6d8087be9ef7bdef7be6d087beb01ef7be6d89b7a5149b4226d9b6021ef7be6d9b6022b217ee7bdeff55d7f57217e85f9d7475d3821efafb7ed85fbb217e48fb7edc7bdeffb731ef7bdef7bfedcfb726de807beb1efafb7ed7be6d8fb43bbedcc75fd5cf57217e85fa17485d11ef7bfedcfb733ed7be6d8efb73edc9b781ef7bfedccafb726defb5ef9b639efafb73edc9b7a6d9b603edc9b7a1d7f573d5c85fa17e85d2174488fb7edfb43ed0fb6bedcfb7bedfb7edecfb683d549f65549562550f57255e9552554880efb7ed09b66d09b62550885fa174e07bdef7bdef7bfed7be6d8ec75d021efac8fb5ef7bdef77def7bdd70847beb1d747bebedfb66deec75dd70488fb7edf57d5c957a55488f55039ef7be6d88fb4217e85d382b39201fb7eff5fd7f5efd73bfdfd7fdff43fd0fd43f5afd73f5e84fd43f5efd43a13d5f55ebf563bd5cefb7edfb7edecf543f5f553f5fd7f54f5523d54f573d5e8f57d58af57d584f543d5ef57d59563b23d5f5655884f57d5f57d5ec8f552a3d50f57bd50e40,by decide +kernel⟩
theorem r238 : Covered w238 := .cut w238 5 r239 r248.cover
def w249 := halfBox w237 7 true
def w250 := halfBox w249 5 false
def w251 := halfBox w250 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r251 : Block w251 :=
  ⟨32,0x5bb6edbbed7b56efb5ced73bbb5c6edbb6edb76dddb76fb56dddb95601dbae957a1dba8ed655e957a3b5e00ed7b5eed7bb509563b5e04c76db776dd776e558076ea55e895601db9562558954255e0957a291fb7edd7f55d7f5438121bb6fdb70ed5d76ddb775d2558075dd795422a55e8f565580e04ed5bf6ffb575db76ddd7495601d775dd708a8e40ed5bbed5bb6edb74ed41dba49563b3b5075dd7875e5580f5425584e0ec6efb56ffb576ddb9562383b1d7f55d7f54381df75c3d575fd5957b2550e084a86fdbf75dd79562101fbf551bb6edbb76e5584c76ea558957b25548ed43b5e0e6edbf6dc3b5957813b56fdbfed7b5c957925580ed655e0ec6fe550954255e9563a3b5ed7bb5e076ddb76ddb76d23d50486edbf6ddb76dc103b5957813b56fddf75d3bd977a554895603b595783b3b595781bf9542550957a5589543a2b3bb5ed5bbed73b5ceeed71bf9542550956255e9542558957ba3b5ed7813b56efb56ffb57ee5d8ed43bb5e95603b50eced7b5ed5bfef73b50ed43bb5ceed739bf77ddf6fdbfef65de0c9779dfa8ef7bde77ddf77e5d0849763b1df77ddf48a977a11f77fdffff5ff7fffd09f623a7de0c7fe9d7f55d777dd748f565580ef56558ec75e921bf6fdbf75fd5957b1d7a95601d7a4977a5d80ef65d9743b1d775c1d795421d7af57255e9561255e80fd5fb7edfbf5521fba4fd73f5ef57d5f57b13f5f552bd508f579bb76ddb4956255876e93b5c957a5549562550ed7255e957a03bb5ed7b56ffbdced43b509563bb5ceed73a5d9542550957a558e8ed7b5e04ed7bd6fffd97603bb5ed7b5eeed71ffff5ffff43b1ffa7fddff765dec77e927d77e5d8f7725de408ff7f5fd5127d9f65549563d5a49543d5c957a025d9542393b5fd7f595612558e09765d954125508ed655e0ec6efb56edbb7edbf76e558076ea25d9542113b50ec7edfb76ddb448f57d5f57d5eef5739df77dd7477e5d09552255e0f565580e8ed7b5ed5dff543d50f5725589563bbb5ce976550954255e9563a3b5ed7813b57efbded425d9543a3d57fddf8ff7d540ef565d9543a3d5f56558e04f57d5e09765d9541255095423b2bb5957a55e8ed43b11bb6eddbf57d56dfb50ed41dbaf573bbd5c76dbb75e5504876ddb477dd7f5655e957a03d5957a55e08cf56558075e5509562550e76ddb8ae8ed7b5ed5b775e558a9543bb50ed72558eeed725d9542550956255e9542558957ba3b5ed7813b57eddbf57d5976550ef543b21dbf55d7f543b1db76d3d5f55df9542550eec8f57d5e04ed7b56efd595613bb50ed73bb5c9765d954125509543a1db76ddb84f57d576fd5957a3bd50f573bd5c9765d954125509543a2bb5957a55e8ed43b12a7d9f67d976255095793fda976255049562550957a558954255ee4f57b5f551d7f543d50ed5b76dc3b5c75dd7f571d79562550884ed7d5956103bd5f57d5957a393d5f55d775dd775c21d74875fd580f573babd595603b5f56bd54c8eed7d54ce75dd775dd775dd78075d231d7a75d21d7f55d7f543b3d5e75e9d775dd7f55d7f543b1d7a957a01d74f55d775dd78f57255e75e9d748f565580ec75dd70a957a1d775e101d76ddb7075dd775e011d7a875d1b7ed5b76ddd7495601d775e5588aec6ddb7ed7b5e957811d775fd5c957a2bb5ed655e957bb01d775fd5f5655eec75e83d575fd5c9543bd5c957a11d775fd5cf57255e84c75dd775dd708ca75fd575e558ec75e9d7475dd795423d5c9579d7406de5549543d5c957a554875dd795421d74af57d59563bd5cc95781b76dd1b795501d795425584ed7b5957a554ec75fd575e550ef5731b775d2550f57255e95522a550957a1d795425584957a3d5f57d58f573d5ef543d5a8f553d5e95603baded43adeb43b5ed53b5957a554e9542558ed72554e9542558e957a3d5f57d5f56558e8e75fd509563bad957a550956255e84f57d5eed655e9552255e0eb7adf56558e0f57d5f57d575dd78f543d50ef573d5af5523bd50f573d54ef571d775dd775c201d74f55d7f55d7f543b1d7a75dd775c21d7475ebd5c957a1d775e13d595603b1d7f55d7f543b29d74f57d5f57b3d5af5501d775e1d7f5655ec75e81d7475e9d7f572558954255e9551d7a8f57d5ef573255e9542554875e55849543bd5ed7d5957a558e9553d5c9543a55e95522558eed7d54957833d5f57d575fd50f5423bd5ce75dd775c1d775e25508957a3d595603baded43d5f57d5957ba5589553bd5c9542558e957a1d7f57d5e0f5655e956255e84f57b5957a554895783adf57b5955203d5f571d775e3d50e75d3d50f57d59563d5ce957a2558eed7d54957832a55e4,by decide +kernel⟩
def w252 := halfBox w250 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r252 : Block w252 :=
  ⟨26,0x5af6fdbf6fdbf6fdbfef5bfef5bf6fddf6fdbfaef7bd977bb1df77ddf48a877ea5d8409763b1df6ffbd77e5d8ec77ea25d97422b9ff77e25d877ea5d897625dee4040c46bdafeb5d7eb5af75dafeb71d7a80e8eb739d775e1af6bdd76ddd76be5508475d255e80c6bdbf6dd1d7eb5d775e2558e957a103adeb41bf75ddf75dd775c21d7a08475dd7846fdd795611bf9552554095623b1d775c1df9541d748957a558e75dd7f5655e957a255e84c75dd775dbf77dd775e01d7a475d321d74957a2a3badeb5af6dfadeb7255e4956255409563badce6fdb7ed7b5c957b12554957a558955255e9563a1d775e3adeb655ee957a103ad75fd577dd7477dd777ddf475d201d740ec75e9d7477dd7f55d777dd748ec475ddf77dd70475d23d577fdd77fdd97783b1dfa77dd7f57d5957bb1d7a0475dd704f55dff57d5957b81d74f573bd5c9765d09542554e8ec075dd7f55df75d1d74ec0a75dd775e0121af6bdafeb5af6fdd775e1255e75d25580ec0ceb7ad6fdbfaef71df75c1df77e25508475dd7954211d7497655095525548eeb739df77d1d7477e5d075d25589579d7409765509552255e9562554e0eb5afef5df9763a5de75fd5957a255e477dd775e12a5d955203ad975df75d2558497655409563b1d775dd78954225584f565d97525509553d5ce957a55895503b1d76bddf6bdd775e01d7a4c875dd775c23d5f565d9542554ee957a03ad77dd749765d955123d5f5655ee957a5580ec75dd7075fd595783d5c957a12a1d775dd70f5655e957a213ad9765549542554eeb7255e95625548ec06bdaf75dd78eb7ad75daf954225589553badce75e5589562554957a5589553a03ad75dd775c1df75d1d7f573d5c95781d7a75d21d748eb7ad077e55095525589553badc957a55895523b029af75dd7875ddf75d1df75e558075d031d7a75d1df75e558475d2550875dd789542558ec75d2558956255e06bdd795625580ae40,by decide +kernel⟩
theorem r250 : Covered w250 := .cut w250 1 r251.cover r252.cover
def w253 := halfBox w249 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r253 : Block w253 :=
  ⟨21,0x5eb7adff7bdef7bdef7bdd780075d31efa047edfb7eff57eff57fdff7dc13f507eebf50ecfd43bf5e4c7ee91eb7add7f57d5e088f57d5f57bd5c75fd575dd775e21d7f56039d7ac75d3d5f5603d50f553bb1ebf57d57afd58eecaf57d5e0f57d58e4088,by decide +kernel⟩
theorem r249 : Covered w249 := .cut w249 5 r250 r253.cover
theorem r237 : Covered w237 := .cut w237 7 r238 r249
theorem r235 : Covered w235 := .cut w235 6 r236.cover r237
def w254 := halfBox w234 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r254 : Block w254 :=
  ⟨12,0x1eafed6bfadeb7023adcf57b5ed7bd5ed7b5ed73bd5f57d5ef57393d5a848ed7d5f57b5f56b554884c0e,by decide +kernel⟩
theorem r234 : Covered w234 := .cut w234 8 r235 r254.cover
theorem r232 : Covered w232 := .cut w232 5 r233.cover r234
theorem r230 : Covered w230 := .cut w230 3 r231.cover r232
theorem r228 : Covered w228 := .cut w228 1 r229.cover r230
def w255 := halfBox w227 7 true
def w256 := halfBox w255 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r256 : Block w256 :=
  ⟨18,0x17afab6edbb6efb576dbb76ea3b50eaed43b5c446adab6adabf57d5f5655ee8cacc6adab6afd5f57d595623ab2bb5f57b5957a3bd5f56558e4f5655e0caf57d5ef57b59553a33d5f563d5f565588ef57d5eca954139bbed5255481fa070e8eadbbed5bb6edbb955125589542bb5ce4ed7d54f55255e4e6ee55495526bee11e047087afab957a55e8f5e55e9578578805d01704,by decide +kernel⟩
def w257 := halfBox w255 1 true
def w258 := halfBox w257 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r258 : Block w258 :=
  ⟨17,0x5ebeadaf6bdaf75fad6bfadce75d231d7475e801ab6adab6afd5f57d5957ba32b31ab6adabf57d5f565588eaca75fd575e558e75d23d5f5655e80caf57d5ef57d5957ba33d5f563d575e5508ef57d58ca955039af75daf6bdaf9540255e75d31d7a8075dd70f542558086fa1b4e8eadaf75c2550e6bdd7095425bee16e05b48,by decide +kernel⟩
def w259 := halfBox w257 3 true
def w260 := halfBox w259 5 false
def w261 := halfBox w260 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r261 : Block w261 :=
  ⟨18,0x16fdaf6bdaf976554955255e9562554957a55800955255e956011bb6edbb9765509542558957a550956255e4495425589579255409afa6b8,by decide +kernel⟩
def w262 := halfBox w260 8 true
def w263 := halfBox w262 8 false
def w264 := halfBox w263 1 false
def w265 := halfBox w264 3 false
def w266 := halfBox w265 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r266 : Block w266 :=
  ⟨1,0x655,by decide +kernel⟩
def w267 := halfBox w265 5 true
def w268 := halfBox w267 6 false
def w269 := halfBox w268 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r269 : Block w269 :=
  ⟨17,0x7aded43adeb43b56de5509552558eed655e955255e95612558eed7b54ed655e9552558e0eb7b50ed7b5eeb655e95412558eceb7adeb783b5ed51b795425549563bd5957a55849563bb5ed53b5957a554956383aded43b5ed6554ef5655849563b2a558ef57d5957b93b5f553b5957a554956383b5f553b5ed7b5955393d595792558eced7b5f5513adeb7ad0eeb7d5956383b5f565584075fd5cf543b5955255e75ea55095522558e9563bd5f5655ee4ed7d54ed655e9552558e0ed7d54f553d5f57bb5f553d54957a2558eca,by decide +kernel⟩
def w270 := halfBox w268 7 true
def w271 := halfBox w270 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r271 : Block w271 :=
  ⟨25,0x1ed5d775db76dc1d775dd7004875ea1b76ddb76dc113b56dfb506ddb775fb5957a2a5584ed7b595538138239d775e3b5eb7adeed43bd546bdb76dd3b5ed7d5f5655ee4ed72558e75e5589562558e4f57d5e957903b5ed7b5e4f56558957a5589563bd5957901afed7b5f5513adcf551d7f57b5ed7a55488ed655e95525588f5655e4e75db795525549579d748956383b5ed7b5f55393d5475e558956382ba13b5ed7b5ed7b5e4eef57d5ef57b5f55255ee840ed7d5eb7d5084ed7b5ed5b7ed43b50e4ef57aded7d540eb7aded403b506bdd795601d7a9562550e9552558e84eed7b5ef57d5f5655ee840c75fd50ed7b5ed791b775dd786ddb76df01b775db76ddb704957a2bb5ed5d7ed655e8aed739b79551d7a956381213b5ed5b76dd3b5ed503b5ceeed7b5e75dd7f5655e075ea3b5955255e8e40e75fd5ed7b5ef553d54e6bfb50ed41d7ed7d546bfadc9542550e8aed73b50f55d79562bd5cf5411b76be5504ed655e09551d7a9562550e957a554e84ed7b5ed7d5f5625584eef57d5957a103b5f57d584ed7b54ed7b5eed7b5475dd786dfb5095523b50e4ef57b5ed7bd54f55255e84eed7b5ed7bbd5f56558e40c8a75dd76ddb7075dd775c01255e875ea1b76ddb76dd001b76ddb7046de55095525589578255e9561255e875dd7895611db76d1bb76fb5957a55e84f55d79561d7a9542255e4875e55846ee5549552558957a554876ddb4956255e9552558e075dd76ddb76dc01d775fd5095781255e875dd70a86ddb7ed4255e06ddb76ddb7404ed65549578255e9561255e875dd7895611db76d3b5f553b5957a5549553a1d795613b5955255e95521db76d2558957a5549563831d76ddb76ddd7956101d7a6de5509552558957a255e075dd7954225584955255e876ddb76e11d74f5655e9562554956255e95521d79562558e075db76dc3b575e5589563a55e075dd7954225584955255e876dd7f5411d74ed655e955255e95521d79562558e0caeed7b56dfb50ed411b7ed655e09553a558ef5655e4ed7b5957bbd5957903b5f553b5ed6554e9553bb5ed7bd59579033b5ed7b5e46dfb5ed655ee0ed7b54ed655e9553a55895792558ef57d5e95793b5f553b5957a554e0ed7b5ed53b5ed7a554e9563bd5957932a55e8f57d5957a1d79542558e95613b5ed7b5eef57d5956393b5f55255e8f57d59562255e9542558955255e9563bd5957a55e40ed7b5ed7bbd5f57b5eb5d79562bb50ed73bd54f543a11d76dfb5ed5d79563ba55e075fd575e550e8957923b5ed7b5955391b795425549563a55e875dd775c225584ed7d5ed655489563bd595613d5957a558957a554956383b5ed5d7f5625584e75db775ea550955255e89563bd575e558e95613b5f565584f56558957a5549563831d7f543b5ed79d7f5625584ed73b5075db79551d7a895425549562550e95521d776e55895502558eaeed7b5ed7bbd59579255e8f57d5875e5509563a5584ed7d5f5793b5ed7a554957a558ef5655e40c,by decide +kernel⟩
def w272 := halfBox w270 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r272 : Block w272 :=
  ⟨27,0x5ab6bfabeb79b76dd1ab75fb5ed7b546adabed5d7ed655e8956132bb56dfb50ed425584ceef57d5f5655e8957a5549563922bb5ed7b5ed53bbd5f57d5957ba131abed7b5955255e9563bd595792bb5f553b5957a5549563b21383b5ed7bb56afd5ed7b5ed7bbd595793d5957822bb5f57d5957a133d5957a3902baded7b5eeb7ad06bfad0ed7d5ed7d54e40eed7d546bfad0ed425549563a13bb5ed7b5f57d5e4e40ced5b76dfb56dfb5ed7839039d7eb7b5f5501af6bdafeb5af75db76dd25548aeb5b76dd2554ece000ed7b5ed51b775dd7956225584ed65540ed7b5ed6554e4ce75fb5ed7b5e46dfb509553a2bbd5f579d775e5588956393b5ed7b5ed7b5955393bbd5f5655ee4c075daf75daf6dfb56de554e4f5655e408075e9d7ed7b5ed655e46de5509553bbd595793b5f553b5ed6554e9553b1d7f572a022ba3b5ed7bd546bdb76bfb595781d78475d03b5ed6554957a558ef5655e4ed7d54ed655e9552558ec06bdaf6dfb5ed7a55e475d003b5ed53b5955255e9562558ef5655e40ae84ed7b5ed7b54eeed7d54f57b5ed7b59553bbd595793d595783d5ed6554ecf57d5ed7d54957a3d5a8a8ed7d54957a3903adeb43b5ed7b54e75fb5f551afeb7ad75dafeb41d7a8aeb7383b5ed7bd5957903a3b5f551afeb7b5955383b5957825549563a13bb5ed7b5f57b5f5539390329ab6bdb76dd1ab75db76dc2554957a558955255e8a75dd775db76dc2554957a21d7a957a1b7ed42554957a558957a1d795625584c957a558406edab75fb56add76de55095522bb575e5584ce957a3b5957a55e8ed7b59553a55e0aed7b5ed539d775e558075ea558957bbb5957a55e8ed655e0c956255e475fd5956255e89542554956255e956255e40a6ddb76ddb76dd0101af6bdaf6bdafeb5d79562558eca0c06add7ed5b76dc2554e957a3b5957a55e875e55895612bb5ed79d775e55889562558e75e5589561301af6bdaf6bdb76dd1d7956101b76dd1d7956130001d775fb5f56558e875ea55e8ed6554957a55e875e55895611d7ed7d54f55255e8ed655e955255e8c0a6be5509542554957a558e95613b56efb5ced7b5c957a55846efb56de5509543a5584ed73d5956255e95612a558eed7b59553a554957a55846ee5549552558957a5549563831b76ddb76ddb76dc125589578101d76bdb76be550495501d76de550955255e875ea5589550255e957a255846edbb6edbb6edb76dc3b5957812bb576db76dc255089563b1111d7f55d7f5655e0e9579d7a8ed7b54957a55e8f57d5957a255895781d7f57d5e957a3b5957a55e8ed655e0c46eddbed5b7ed655e09543bb5c957a11d7f57b59552255e957a3d5956255e0f57b5957a1d79542558ec4a75fd50956255e46ee554955255486ee5549552558957a554956381b76dd1b76ddb746ddd7ed7b5e957a10101b76dd1b775e558956255e40e6ddb746dfb5957a55e40957a1d76bdb76dd1d79562558495501d7ed6554957a1d7a95625540957a55e895613b5ed51bbed5db76ea558956393d5956255e95613bd5956255e4ed6554957a55486ee5549552558957a5549563832b9ab6bfb5f551b76dd2554956383b5ed7bd5957902baded7b5e9553bb5f55033b56dfb56de554e09563bd595793b5ed655eef5655e40ed7d54ed7b59553a554eed7d540ca957a3d56add7f55d79543a3d595602bad6bfad0ef543d50cf57d575e5509543a2bd5495639d79562558954255e9552558e95613b5ed7b5f5655e4e4ed7b595793b5c957a5509562554957bbd5957a55e8f5655e40ed7aded43aded7d5f57903b5f550393b56ddb76dfb50406ddb74ed4339b76dd1b76de55440eed5b76dc2554e957a1afeb5b775e55849552558e0ed5d795613adced6554957a554eed6554957a01afeb7ade75dd795622558e075fd5957a3b5955255e80a6be5509542554957a558e95613b5ed7bb5955255e95611bb9552554956255e9552558e0ed7b5e6ddb76dd13b5ed655e495782558eeb7ad06bfadeb783b595502558e6be5509542554957a558e95613b5ed655e4ed6554957a5549563833b5ed51b76ddb744ed7b575fd509561383b56ddb70ed41339b76ddb74075dd7956025584eed7b546de5509553a55e875dafeb7ad957b83b5957a5540957a55e895613b5ed7b54ef5655895611bb9552554956255e9552558e0ed7b5ed539b76dfb5095781d775e550895612558ef57b5f55255e875dd709563a5584ed7b595513b5955255e9552558e0caeed7d5f579255e8f57d5e75e5589562550957a5549563a5584ed7b54ed6554957a558ef5655e40c,by decide +kernel⟩
theorem r270 : Covered w270 := .cut w270 6 r271.cover r272.cover
theorem r268 : Covered w268 := .cut w268 7 r269.cover r270
def w273 := halfBox w267 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r273 : Block w273 :=
  ⟨25,0x5ab6adab6adab6adab6adabed7ad6bfb5957a55409563bb5ed655e9552558e09563bd5f5655ee4f57b5957a554956382b2b2b2b31ab6adab6adab6adab6afb5ed5afeb43b50e46bdb76dd3b5ed655eef56558957a5584957a558406efb595793b5955255e956255e40eed7d54957a3d5f579af9542550957a5549563a5584ed7b5955255e9563bd59579032b2b2b2bb5ed7adeb43b50e46afb56ddb76ddb74409563badeb7b5955039af9542550955255e9563a5584ed7b595793b5957a5549563831b76ddb76dc101afeb5b76bdb7049552558e06afaded6554eced7b5957bbad957a55e95613aded655e9553b281af9542550955255e9563a5584ed7b5955255e95611bb95525549552558e0ed5b76ddb7955102558eeb7aded65540e6be5509542554957a558e95613b5ed655e4ed655e9552558e0caeed7d54957a3d5f57bd5957a55e9552558954255e9552558e95613b5ed6554957a558ef5655e40caed5abeb7b50ed7b5eeb655e95412558eceb7b56de554eeb6550957a55849563bb5ed6554e0aed7b5ed655e4ec9563bd5f5655ee4f57b5957a554956383aded43aded5b76dc2554eeb6550957a55849563bb5ed655e955383adeb43b56de5509553bb5957a554957a55849563bb5ed655e9552558e0aeb7b50ed7ad957a55095613b2558ef57d5957b93b5f553b5957a554956382bb5f553b5ed7b5955393d595792558ecc,by decide +kernel⟩
theorem r267 : Covered w267 := .cut w267 6 r268 r273.cover
theorem r265 : Covered w265 := .cut w265 5 r266.cover r267
def w274 := halfBox w264 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r274 : Block w274 :=
  ⟨23,0x16edbb6edbb6efb5cc6edbbed5bb6edbb6eddbed5b7ed655e0eed43b5c957a5508956112aa558ecaed5bbed7b56eddb95613b509563bb5c9563abb509563bb5cca444,by decide +kernel⟩
theorem r264 : Covered w264 := .cut w264 3 r265 r274.cover
def w275 := halfBox w263 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r275 : Block w275 :=
  ⟨22,0x16fdaf6bdaf6bfad6bfadcec6bdaf6bdaf6bdaf75dd7ebfade6de554955255ee88ebfade957a1d775e1d784ebe55e9579d7475e2002ab2bad6bfad6bdd76bfad957b1d7a75d21d7a956025549563abadeb7b2558eca0004,by decide +kernel⟩
theorem r263 : Covered w263 := .cut w263 1 r264 r275.cover
def w276 := halfBox w262 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r276 : Block w276 :=
  ⟨1,0x7ab,by decide +kernel⟩
theorem r262 : Covered w262 := .cut w262 8 r263 r276.cover
theorem r260 : Covered w260 := .cut w260 8 r261.cover r262
def w277 := halfBox w259 5 true
def w278 := halfBox w277 5 false
def w279 := halfBox w278 8 false
def w280 := halfBox w279 1 false
def w281 := halfBox w280 3 false
def w282 := halfBox w281 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r282 : Block w282 :=
  ⟨1,0x655,by decide +kernel⟩
def w283 := halfBox w281 8 true
def w284 := halfBox w283 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r284 : Block w284 :=
  ⟨18,0x175dab76dd7475dd7876e5589550255e8a75dd76de550875d255e876dd7476ddb4956255e9552255e0c75dd775e55808a75e5584957a3d5f565588075dd7075dd76ddd749541d748957a1db75d1db9552558957a554895781d775db775d255075d255e8876ddb475d1d79562550956255e9552255e0c76dd7475ddb95625549578229d79561255e8f57d59562031d7f541d775dd7954203d59560255e8a75dd775e01d775db79552550957a554957a21db76d1d7475e5589542558957a554895781d775dd706de554954255e9552255e876ddb76e11d74f56558957a5548957831db75d1d775dd70876e558f57255e9550255e8a75e5584957a3d5f565588075dd7f5401db76ddb4876fd5957a11d7f5655e04ed7d5af551d79542558ed725549543a55e875e5584957a3d5f5655880c75dd70f541d7f543d5075dd79543d5c9579d7409542255e8ac,by decide +kernel⟩
def w285 := halfBox w283 6 true
def w286 := halfBox w285 7 false
def w287 := halfBox w286 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r287 : Block w287 :=
  ⟨25,0x5d7ed7b56ddb746dfb5ed5103bb5ce6ddd76ddd74846ddb76dd01d76ddb7ed5d79563b255e075dd79542121039d775dd775e02123b5ed79d776ddb875d23d506edb76dc1d775dd775e5588075ea55e8ed655e957a55e8076fd58956011d775dd780f5655e956255e957a3d5956011bb75dd775c01dbaf543d5f55d775e2550ee75dd78954255eef5655808ed5b795425509562550e957a11d775dd7f54203d50f5655e957a1323bd5f563d575fd5095623901d775dd775db775d1d748075d223d5f561d7f541db75fd50476ddb75d11d746efd595793d5c957a5548954255e8f5655848e0aed7d5475dd775e01b775dd76ddb7075dd70475ea213b5ed79b76ddb7a46dfb56ddb76dd02558ec75dd7f55d79563b1d7a86de550ed7255e840e75dd78f57b575e5584f5739d79542558e84075dd7f57d5e95782123d5f55d775e3d50f5423d54eed7d546edd7475d3d575fd506eddba95525548ec75e9d74f57d5957b3d5af5501b76ee554075e55849543d5c957a554895625509553a01d775dd7075dd7875dd70f57d5e6ddd7495439d748075d223d5f55d775e3d50f543d549562382bb1d775db775d1d74075d1b775dd78495425548957a3d595601d775dd7954223d5956029d775dd7806ddd7475dd7075e5589542255e075d1b775e5584954255e9552255e8f57d5895601d775dd7075dd789542255e8f565580aceed7b56ddb746dfb5ed5103bb5ce6ddb76ddb70446ddb76dd01b79552550957a5584956255e0eed7b5957ba55e8eb7ad06bfad75e558956383d5ed655eed72554e956039af9542550957a558eeb6550957a558957a13b5ed6554e95783b5ed5b76ddb744ed7b5f55255840eed7b54ce6ddb775d255846ddb76ddb704075dd709561255895783bb5ed7b54957ba55e8eb7ad075fd5075e55895425508e75e5509563bad954255e956255e84ed7b5eed655e495782badeb7ade06ddb76dfb5957813b5c6de554954255e9563a5584ed7b59553a55e0f56558957a550957a55849563bb5ed5255e0eb7adeb781b76dc1d7f5655e957a25584ed7b59553a55e075dd78954255849563bb5ed5255e0ac957a1d775dd788f57d5957a01d7f542558ef57d5957ba558955255e9542558957a13d5f56558eed6554957a554895781d775dd788f57d575ddbf5655ec75d1d7a8f543d548e075dd775e23d595603bb56ddd775fd5957a213b5f57b595523839d775dd7954201b79552550957a3bb5ed6554957ba55e875fd575e550e957a3d5956255e956255e84ed7b5ed53bd59561255e075dd7f57d5e95781d748ed7d595611b7ed7255495425589553a55e8f57b5957a554895782bb5f551d775e3d5f57a55e075e9d74ed5b79543b5ce9552550957a55489543bb5eb655e9541255e8c957a1d775dd78075dd789542558957a13d5f57bb5955255e9552255e0a,by decide +kernel⟩
def w288 := halfBox w286 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r288 : Block w288 :=
  ⟨27,0x5ab75db76ddb74075d21bb76ddb86afb575dd775c1ab6add7f55d79563a55e0ac75db775d1d7495782a23d5f57d59563a558954255e80ec75dd775dd7088f57d5f565588e0a6add775dd70956255e8f565580c75fd5075e558954255e8ae8475dabf55d775dd788f565580ec75fd575e558e0af56558e840c75dd775e21db76ddb46eddb475fd575fd50804875fd506eddb475d2550957a3a1d775dd7f56021029d76ddb775db775dd78484075dd775c2121db75ddbf56013b56edbb6eddb6efb56ddb709543b1db6ddb7095422a1111d775dd706ddd74f57d5957ba55e075dd775e55080a8ed5d775dd7806ddd7495423b23d5f563b5ed655ee957a01d775dd775dd775c20223d5f5655880a4ed5bbed5bb6ddd76de55080f5655804e4ed73b575dd775e55806ddd74954223d595601d7f541d775e550895422bb5f56b393b39bb6ddbb75e5584ed783b50475dd79542558957a3d595601d7f541d79562550957a291bb6edb775dd7895603b504475dd7075e550956255e957a3d59560133a1d7f543d575dd775dd7088f565580f55d795422bd5f55d7f542558ef573b39d7f542558e84075dd775dd708876ddb4f55d7f541bb76ddbf55db76d3d5cec76ea11d775e3d595601239d7f541bb76dd7954211d775e12550957a3a1d775dd775fd5080840ac6add76ddd795601d74957a3d5956031d775dd788f565580a75db775e558075e5584957a3d595601d775dd775c223d595602b39ab6bdb76dd1ab75fb56afb56de5549543b1d7f5655e0ae957a3b5957a55e875dd7954225584c75dd775c23b5ed655e4ed7255e956255e875e5584a957a558406edabed5b76dd2550956255e9542558eced7b5ed5b775d25509563bbb5ce6ddd749542558957bbb5957a55e8ed655e9578293b5f5655e9563a554954255e95611bb95525548957831b76ddb76ddb7404075daf75e9d775ea55895781af75db79551d74895781d7af5655e956255e0c957a1af9542550957a558957a11bb6edbb6edbb76fb5957a55e8ac4a46add7f55b775d2550e957a3b5957a55e8ed655e957831d775e3b5ed655ee957a55e8ed655e9578291bb6edbb6edb76dc3b5957811b76dc3b5957829113b5ed5d7f5655e8eed739d775c2558eed655e957a3b5957a55e0ed5d7f543d5095639d795625509563a931d775dd708954255846ee5549552550956255e9552255e0a6ddb76ddb76ddb704956255e0406bdaf6bdaf6bdb76dd1d79561031d7eb5b76dd2554e957a28003b575fb575e55848ed739d775c2558eed655e957a3d575e558e957a558475fd5f57a55e8ed655e957a1d79561281afeb5d76ddd795611d74875ea558e0ed7d575e550e9562558ef5655e95613d575e558eed6554957a2831af9542550e6be550954255e956255e84ed5bb6ddbb955025504ed5b795525509563bb5c957a55049563bb5f55255e95613b5957a554895781b76dd1b76ddb746dfb575dd78956390101b76dd1b775e5589561039b76dd1b7ed655e957a55840957a1d775c1af75fadeb7255e957a03d5957a558957821d775c2558e6be550954255e956255e84ed5bb6ddb70ed655e957825504f55d79542558ef57255e95412558ef5655e95613b5957a554895782b255e875dd775dd795602255e075dd775e01d7a9562554957a550956255e84f55abed7d56ee5548ef5655e4c76dbb76d23d54f552bd5f57b595525548ecf54255e8f553b5957a55e9552558954255e9552255e075ddb75d1db75ddbf56011d775c123d5f56381d76ddb76ddd74406ddb7075d29b775d2550e86ddb746ddb795410255e875dd786be550954255e956255e846eddb6dfb595782550957a11d7f5655e076e9d775c255895421d79542558e46eddb76e3b5ed655ee957a13b5f56558e75e5509563931d7954255846ee5549552550956255e9552255e075dd786ddd795611b76dc1d79561255895781d775c25584957a1db76d1db76ddb8475e5504957a1d795611bb95525549542558957a5548957829d775c1b76ddd7446ddb7075fb5f55255e84075db76dd1d740a875dd706de554954239b76ddb704ed7b59579255e0957a1d775dd7086be550954255e956255e84ed5bb76ddb956211d775e255049563bd595793b5957a554895781d775dd7086ddb775d25584ed7b59553a55e075e5509561255e8f55d7f5425589553bb5955255e9552255e0ac957a1d775c1d79542558957a13d5f563b5957a55e9552558954255e9552255e0a,by decide +kernel⟩
theorem r286 : Covered w286 := .cut w286 7 r287.cover r288.cover
def w289 := halfBox w285 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r289 : Block w289 :=
  ⟨24,0x16adab6adab6adab6adab6add775ddb76d1d748f5781af6ddb7475e558406edd775e5588f5655e956255e0475dd7095611bb955255489578255e875dd79542558957a13d5f561bb95525549562550957a3d59561255e0acacacacc6adab6adab6adab6adab75dd775daf9542255e876dd746ee5549552255e075e5584957a3d5f5655880cacacaca75dd776ddb475d23d5e06adb76ddb76dc101d76be550954255e846eddb6ddbb6dd02550957a11ab76dd7954229d775e558876e558956255e076dd775e25508ac475dd7095611bb95525549542558957a5548957831d76ddb76ddb704075e5584957a1db76dd7954121d775e11bb95525549542558957a554895781d76ddb76de5504075e5584957a1db76dd7954121d795611bb95525549542558957a5548957832a55e875dd79542558957a13d5f563d59562558954255e9552558954255e9552255e0ca,by decide +kernel⟩
theorem r285 : Covered w285 := .cut w285 7 r286 r289.cover
theorem r283 : Covered w283 := .cut w283 6 r284.cover r285
theorem r281 : Covered w281 := .cut w281 8 r282.cover r283
def w290 := halfBox w280 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r290 : Block w290 :=
  ⟨21,0x16edbb6edbb6edbb6edbb6edbb76ddb8ed7b56de5509543a558e957a3b5ed7bb5e076ddb89562550957b91332b31db6eddba6eddb6efb56eddb9562bb5c9543bb5c95792550957a31db76e2b255e8a444,by decide +kernel⟩
theorem r280 : Covered w280 := .cut w280 3 r281 r290.cover
def w291 := halfBox w279 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r291 : Block w291 :=
  ⟨24,0x16fdaf6bdaf6bdaf6bdd76bdaf6bdafeb5d76ddd775e121d7475ea5589553a55e00cc957a2b31af75daf75dd76bfad95781d74957a1d7a957a31d74957a31d7aa0004,by decide +kernel⟩
theorem r279 : Covered w279 := .cut w279 1 r280 r291.cover
def w292 := halfBox w278 8 true
def w293 := halfBox w292 8 false
def w294 := halfBox w293 1 false
def w295 := halfBox w294 3 false
def w296 := halfBox w295 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r296 : Block w296 :=
  ⟨23,0x175fd5f57d5ed5ab75ebb50ed73bd548f56ba1ab76dd7475dd7876dbb75fd576dd795423a55e04875dd775c210229d775db76ddd74075ea1d74876dd74ed5bbed71dbf57d56add7a95423b5f5533a11dbf55bb76d1d7f5413d5ce8ae76dbb6eddb6ddb7095423255e4876dd79562550957a11db6eddb76e11d795411db9562554e8ae75fd575e550e957a12031d775ddb76ddb8475d022b9d775dd775e021d7a48f55dbf553bb5f551ab76ddbf55bb9553a55e88f57d5957a55e84f57d5f56558e957a029dbed7b576e5584e76e5589553a3d5f5655e84f57b5f55255e80c76fd5476ddb76e13d5f5655884f57d59563a55e0f55dbf552558ec8ae8f57d5f565588e4075dd70f57d5f57a1d775db76ddb775d101d775c29d748876dd74ed7b5e76dbbed5db9563bb5c957921db76d1d79562550957a11db6eddbf5655e957a11d7954122bbd575e558e48075dd7ed7d546ddd746ddd775fd50957a101d76ddd7475d02b9d7488ed7d5476ddb475d3b5ed51bb76e558475e55095613bd5957923831db75d1d7f55db76ddb475e5504875dd784e08a75dd7f5655e084e8f57d5f57bb5f551db76d3d54f57d5c956255e95425548ef5655e48e0cf57d5875fd5075ddb76e1d7475d03d576fd548f55021d7f543d575ddb76e1d7475d03d5f5655e8f5503a33abd5f57bd5f57d5ef55d7ed5b775dd784ed7b59553839d775c123b5ed7b54ef5503b5ed7bd54c75dd78f573d50ae875dd7f54213d5f57d58e0f57d5f57a33d5f57d58eae8c,by decide +kernel⟩
def w297 := halfBox w295 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r297 : Block w297 :=
  ⟨25,0x5ab6adab6adab6adab6adabed5d7f543ad6bdb76dd1d7eb7ad0ed655e9552558e840eed7b5ed7bd5ed655e84e08e75fd5f561d7eb5af9543a3d5f5655e80e84f57b5ed7b5f565584eef57d595639202b2b2b2b31ab6adab6adab6adab6add7ed7d5475dd76ddb76dd01d748876dbbed5db76d1d79562550957a3921d7f55d79563a103bd575dd7f5655e08e48f57d5f57bb576dbb95523bd5f56558e4f57d59563823d5f5655e84e0cacacacaf55d7f55d776ddb475d2383bb5f57b5eb7ad0ed43a11abed5b76ddb76dc1039d7eb7adeb7ad00e6bdaf6bdd7eb5afeb43a55e8ac06add775fd5957823b5957a55e875e5584aed7d5957a55895639d775e558895613b575e55895639d795612b03a13b5ed5bb6efb5ed7b11ab76dd7f5655e08af57d575fb5f5523d5cf543bd5a8c46edbbed7b5ec4ed6554957a55046ee554955223bbb5ed7bd5f55d775c1d775e25508eeed6554957a5588e40c75db76ddb76dc101d76bdaf75dd78a06afaded5d795613b3d575fd575fd50e75e9d748f573a81af6bdd775e281d7954255895501af9542550ee848ed5db76ddb76d121bb6edbbed5db6eddb489563b291ab75fd5f57a55e8ed655e957a3b5957831d7f56558957a55e8ed7b5957ba55e075fb5957a55e8ed655e0ca48e75dd78f57d5ed7b54ed655e9553a21d79542558e84075fb56ddb76ddb775fb5957a101039d7eb7adeb7adeb783d5a0e6bdd76be55080ed655e955255e0e848ed7b576ddb76ddb76e13d5c486efb56ee554e475e558954255848eef57d575dd775c23bbd5ed7b59553a3d5957a558e840cae875fd5f57adeb43d50e86add7eb7adf565580e6bdd7a9562550e75e5584875dd78f57d58957a1d79561031d775dd76be550875ea55e95521d795601d775fd5957a1d7a957a554875e5580c8ae84ed7d5f55db76d3d548e6afb5ed7b56ee554eed72558eed655e4ed655e0eced5db76fd5957921bbed7255e95523bd5f57d5eeed7b5e957a13b5f56558e0ed7b5f55db9563bd5c9563bb595793b595783b2a3bd5f57bd5f5655e95625549543a1032bb5f57d5f55d76afb5c75d1d7a8f543bd5c8e6afaded43b5ed7bad6bfb5f57aded6554e8956103bb5ed7b54e04eceb7b56ddb7ed503b5ce75daf75ebd5f57d56afb5c95539d775c2a383adf55afeb43b5f5503d5a8ec8eb5af6bfad6ddb749553aa5580eeb7b5957a554956383ad6bfadeb783b595503ad957a5508ec84eed7b5ed7d5ed6554895639382bb5ed7adeb7ade0ed413b23bd575fd50eeb7d506afadeb7d56be55089563bbd5f565589563833ad75dd7f5655e08eb655e95421d795613bd5f56558e0aeb7d50eb7adeb783d5f5655ee0f57adf54255e8aece84ed7b5ed7b5ed793bb5cef57d5f5655ee840eb7b5075fd50eb7b56ddb76dfb5040ed7b54ce75dd78eb5af75fad957a1d7a95603badeb43b5957a554956383ad6bfad75e558956383b595503b213bb5ed7b5ef57b5957a1383adeb41d775e3b56ddb746dfb5ed5d749563903b56ddb70ed41339d775c1afeb655e0ed655495782123bb5f57b5ed7bd595612382baded43b5f57adeb7ad0ed65540eed655e084ec8ef57d5f561d7f543adeb43d50f55d7a957a5589552550e8e84f57b5ed7b5f565584eef57d595639202bd5f57bb5f553b5eb7adeed43b504f57adf543bd504eed7d54f57b5eb7adeed43b504f57d59563bd5048ea8cc,by decide +kernel⟩
theorem r295 : Covered w295 := .cut w295 6 r296.cover r297.cover
def w298 := halfBox w294 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r298 : Block w298 :=
  ⟨9,0x16edbb6edbb6efb5cc76dbb76e9bb76ebb5cc8a444,by decide +kernel⟩
theorem r294 : Covered w294 := .cut w294 3 r295 r298.cover
def w299 := halfBox w293 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r299 : Block w299 :=
  ⟨11,0x16fdaf6bdaf6bfad6bfadcec6bdd7eb5afeb73a31d7aa0004,by decide +kernel⟩
theorem r293 : Covered w293 := .cut w293 1 r294 r299.cover
def w300 := halfBox w292 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r300 : Block w300 :=
  ⟨1,0x7ab,by decide +kernel⟩
theorem r292 : Covered w292 := .cut w292 8 r293 r300.cover
theorem r278 : Covered w278 := .cut w278 8 r279 r292
def w301 := halfBox w277 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r301 : Block w301 :=
  ⟨1,0x5eb,by decide +kernel⟩
theorem r277 : Covered w277 := .cut w277 5 r278 r301.cover
theorem r259 : Covered w259 := .cut w259 5 r260 r277
theorem r257 : Covered w257 := .cut w257 3 r258.cover r259
theorem r255 : Covered w255 := .cut w255 1 r256.cover r257
theorem r227 : Covered w227 := .cut w227 7 r228 r255
theorem r197 : Covered w197 := .cut w197 6 r198 r227
def w302 := halfBox w196 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r302 : Block w302 :=
  ⟨1,0x7ab,by decide +kernel⟩
theorem r196 : Covered w196 := .cut w196 8 r197 r302.cover
theorem r112 : Covered w112 := .cut w112 7 r113 r196
theorem r74 : Covered w74 := .cut w74 6 r75 r112
def w303 := halfBox w73 5 true
def w304 := halfBox w303 6 false
def w305 := halfBox w304 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r305 : Block w305 :=
  ⟨16,0x6ebfafebcfaf2b6bfaf3ebcabafebfaf3ebcafafebcfaf09ba26d292ebfafebcfaf2bebfaf3ebc21e8870abafebfaf3ebcae5f97ce5f097aa05d017040bafebfafebacadafebcfaf2aebfafebfaeb2bebfaf09baa4bafebfafebacafafebc21eaaebfad95cae5f97c25ea817405c103aebfaeb6bfafebccfaf2aebfaebebfafebccfaf09b426ea92ebfaebebfafebccfaf087021eaaebfaeb97e5f397c25ea817405c102ebfaeb6bfaf3ebcae87affbfbf9504fb7ed07bdefcbb42efbb42ed0bafabbeb7aeebbaeaba3abebfaeb2ebfafebfaf33bebfafebccfafabebdaf3b36bdb775e5695a40efb7f5e5502ebebaebbebcfadebcca7afefe543ede5421beeafafebacfafeba46f3395e56ebeefadebcc26e89b4a4fafedefb607eefafeba41f33f5e552ede7b7087a21c2bf5fd617eefd517cce5695e657097aa05d0170407afebcbafebfafebccefafb1ebfaf3ebfafbebec7afebcfafebefafb22b6bdb775e5695a40efef954cfb7ed8fd79540faf2ebebaebbeb7af329ebfaf3eb46f31ebfaf3eb46f31ebfaf3eb46f322b95e56ebeefadebcc26d09baa4fafedefad07ccfaeede7b72bfbfd7af5e7d7395a57995c421c087aafaff5efad17cce5695e657097aa05d0170408e,by decide +kernel⟩
def w306 := halfBox w304 7 true
def w307 := halfBox w306 8 false
def w308 := halfBox w307 5 false
def w309 := halfBox w308 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r309 : Block w309 :=
  ⟨18,0x17adeb7adeb7ae1ebc7ae2a9ebc7ae1ebc7adebc8adad6fdf76ddb76d0e405ff6fbbeedabb6b936dcdf6fdbf6afdaedb6edbb6baed8dbf6d0a57a974a5ea95ea408db76d8cdef754dd6f5bd6a2f5aedd7375dd52ebdd6eba5692f58abd62375dd6336bbb695aa543aebbae2395ca5692f5bd6f58abb695aa54395c4b56295aea56903aedbb42ef8bb6af5a5502ebebaebb6b5beeda54974a8db736dbbe97a8db7295e0a543aeda56a97aa542ebee26e89b44daf7bdd7b754dd695ea5512954ebd6954a552ebee21e88700a,by decide +kernel⟩
def w310 := halfBox w308 7 true
def w311 := halfBox w310 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r311 : Block w311 :=
  ⟨16,0x17aeebbae2f5bf42f5bd512f5bf42d548ebb7ab6bdad7bdd5375dd52eba56a95aa54113b97bbd6f5a4bd6f54a56a9544edaeebbaeebbaf887aa21c2bb6bbafaebe8bd6f5bd50870ab5695a4e8daf6bdeeebdd7754a550870a4bae3a17b5eef588dd775ebd79375dd695e4a57a9544ecbd6954e21e8870a7aeebabae2f5edae95ea57a95e25eaaf5a56a17ee05d01704,by decide +kernel⟩
def w312 := halfBox w310 1 true
def w313 := halfBox w312 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r313 : Block w313 :=
  ⟨14,0x5ebbaeedbb6edabd403aedbaeedbd43822edbb62f5bd6021be86d3ab6bdad6fdbeef8a5e82eba56a95aa5503bb6bcdaeebbae95aaedaeebebafa216fbb69525d2a2eda56a95a0a543aeda56a97aa542ebee26e89b4a,by decide +kernel⟩
def w314 := halfBox w312 3 true
def w315 := halfBox w314 6 false
def w316 := halfBox w315 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r316 : Block w316 :=
  ⟨7,0x15beed0bbe2edabd69540bafaeba,by decide +kernel⟩
def w317 := halfBox w315 8 true
def w318 := halfBox w317 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r318 : Block w318 :=
  ⟨20,0x1daf6bdff6fdbeefdbf6fbbeef8a5ea974a5eb836fca804def7bbef7bdef7bdeefbdeefb8a6ea950aea6e93750e4def2a12ebdaeebdd6ebdae95eadd4136bca552aeb8edaf2aeb8daf75dae95e4dd42954a55295aedaf36bbaf6bbae97a542bb6bca552a2ebbd6954abae375a6fafb8a6ea954aa553b6ba5fa97e25eaa9525e936bbaeeb21e887a21c0870a8bd695aa553a95421e836bdd775bae295a4dd42954a55295aec8a40e85bd7fdf6fdbf6afdae45bd6fcdb6eddb6edbb6ed0aa553aa036dcbb6edabb6bb6fdb4295ea57a97aa405ef75dd7af5bd6af5ae4dd76ddb76d0bb6295aedd775dd53812f5bd6a95aebb6ed0db76ba578295ea57aa95a4dd7754bd695aebae95aa57a954a57a95a40bd775bd695aedd436dbb63750bae295aa57a9504a57aaedbb6af5a568295a48dd775db76ddb43b7504dd4136bbae2eda54295aea5692f5bd6f58abb695aa541295aeca56902edbb56fbf6efbb6ed0abbe2ede40abb62b7fdff7fdf6ffbf6a0102fde5bf6fdff750a5d295ea5d36dc0a5782ed8a56a9744bb6aedeabd6f55eef54abd62b7bdef754beefbbd69544bd42a12f5ebd6af5eabaeeb8b57af5bd6f5abd62f5ea552f58aa552a95a408e,by decide +kernel⟩
def w319 := halfBox w317 7 true
def w320 := halfBox w319 5 false
def w321 := halfBox w320 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r321 : Block w321 :=
  ⟨22,0x6edbb56fbf6efbb6ed0abbe2ede40abb62afdbfeffbfeffbffaffebffaff8bf69002fde45be9fa7e9fa7fa974bde297a0a77a9540a57a9540bb6295aa5d12edabb7aaf5bd57bbd52af58abeefbbeefba8bd7afdbd42fdbf6fd0bd412f50bee2f5a4bd6f540dd6fbbeef54a8dd432f5ebd6afbbd6954a84bd6f5a551012f5ebd6af5eabaeeb8b57af5bd6f5abd62f5ea552f58aa552a95a40,by decide +kernel⟩
def w322 := halfBox w320 8 true
def w323 := halfBox w322 1 false
def w324 := halfBox w323 3 false
def w325 := halfBox w324 6 false
def w326 := halfBox w325 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r326 : Block w326 :=
  ⟨28,0x76bdaf6bddf77ddf77040dd775dd510297a5413b6bc8edaf377ddf7740ddf77dde97e44ddf77ddef7ddef7a5ebb77ca840ddf77ddc2974eddef7dde97ea8bdf77a5faaf78a5e90103b77ddf7740ddf77dde97e40a5d3ab6bbae297aa5e970ea5d297a4daeebdef6bdaeebddf77a5503750a552a3936bca8def75edd6fbddf750bd775a57a954dd72bb750a84dd775dd53b750baf77bde3750dd72eb8a56b750a57aa2ebbd695aabae295a44edaf7bdae95e4daf237bdd7b75a55295e4a56a954eadaeebdae95ea8a55297aa579036bddf77ddf77ddef78a5e90297a40a5e9704dd775dd6eb8a569295a4a5503b237ba6d29bea5d097aaa5497a4def75edd775dd5375dd53b75c8dd4136ba57a95e2569295421e836bcbaeebddf77dde97440bae2f7a5e9704bae3aaaeb8ddf77ddf77ddef7a5ebb77ca5ea100297a5e97e0a5e9377a5d297eddf77bdef7a5eaa02974a5f77a5faf78bde297a0a5d38297aa5d3aaeba5e97eaa5e92ebbaf6bbaeebdef77dd413750a5e950a5429544aadaf2eb8ebae2f5a553aaaeb8def7bddf77dde97e4dd777a5f900375dd5029bae4daf6ba5e97a5e82950edaf22954a6ea95e4daf7bddf7504dd42954ecdef7bdef7bbefa9ba48eddef7a5ebb7bbeefbdee9beadef2a377bde97a8ddf770bdef7a5eaa012f7a5e950ae0deefbbef7ba6fab7bca8dd6fbdee954a6faa375cdd42fbbee954bee29baa84bd695ae0a6e9b4a6ea9bea4bae97a5c2a97abaeeba56aeb8aa568297a5e97a0a543a954a6ea95e4def77bde97aa5ebb7bddf7704bde97a542a97ae0def7bbef7ba6faa12f5a56b895a04daeeb8bae297adaeeb8a56a95e0a5529baa5793237bdef7bbee2fb8a6e923750def2fbbee9baa6d2a37ba57a954bd62fb8a6ea950ea5e97ea542fb8a6ea95ea541295aa553aaebbae95aa57a974aa56902ebbaf6bbae2f7a5e9704bae3aaaeb8ddf77a5d377ddf77bde20297a5f90297aea5f77a5d0297aa5f92aeba5e97eaa5e92ebbaf6bbae2f5a553aaaeb8def7bdef77bdf7ba5d2b77c0dd429bae48dd6fbdee9beabd62375bee29baa57a9504a56bb6bdaeeba5e950a8a5536bc8a6ea95ea5792aebbae95aaa5ea95e40cbaeebbafaebebae2eb8ddf77ddc2f78a5e837bbeefba6eaa37ba6d29bebee29ba40a6e9bea6d3a97a6e9b4a6e829be4a552af7dde97eabdf77a5d297ea0bae97aa5e92fbbefafb8bee37bdeefb88a6e9bea6d3a9ba6d29baa6f92aebbae95aaa569032eba5e950aea552a297a5fa97a254297425eaa9525e92ebbaf75dd69544daf2eb8bd7a8870abae2eb8dd775a5538f53d6a375a57aeb8dd70954256a95e42542eb821e887021c087aabae95a2569295421e836bbaf6bbafaaeb8ddf77ddc02974aa5e9704baf6bbafaaeb8def75a5792954aa55036bbaf77dd42954a5d2a33aebddef7a5ebb77ddef788bde97ae0bae97aa5ea97e4daefbdee9b4aa553aebbef7ba6fa9b421c2a954a8bae95ae0ddf77bde97ae0dae97ea5f936bbaf7bbee9ba4def2954a8bae95ae0ca552a297a5fa97a254297425eaa9525e9375beefb21e887aa8daf75ebaeeb21e887aa84bae95a2569295421e832377ddc375ddf770dd41375c0dd42f7dde974a5e97a5f83aaf5bde377bdf77a5faa377bdf75bde2974a80dd775ea552f78a56ba97dd6974bde297a0a5f92b77dd4375bdef7a5eaa1302f5dd6fbdd6f58a57aa375ca55282377ddf77dde97e40ddf2f78a5ebb77bdf77dde97e4ddf2a375dd52f78a56b8375bdf75a55295ea80dd775ecddf770dd4375cbde295aa5792f58a5e97ea542b75a552f58a5683b77dd7b77dd42f5a5e97ea542bb77dd7b23750ca5e97a5f8297eddf750dd6f58a5ebb75cbdef5abde229540dd695ebd62954a540377ddf7500dd4297a5429504ca56a95e4baef5a552aeb88a5e950a5fa950a6ea954add695ea552f58a5682954a55295ae,by decide +kernel⟩
def w327 := halfBox w325 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r327 : Block w327 :=
  ⟨28,0x1daf6bdaf6bbaf6bdaf6bddf77dde97440def7bdef7bbeefba6eaa9ba4def2137bc4bae97bae95aa6e829b4aa5690297a5c13a3b6bca8edaf2ebdaf77ddf77ddf77ddc10102377ddd377ddf774ddf77a5f90102ebddf77ddd377ddc377bde97aeddf100297a5c297a4a8edaeeb8a5ea97ea5ea974a5f936bdef7bbef77def77bdcf5a8425680950ae4daeeb8bafb6bdaf77bac95a0a5d3b6bc8dde974ddef7825689500a5d3895aadaeeb8baf895a04daeebdaf7bddf77043d436bbae2ebe256895048aec8def77ddf77ddd03af7def77ddf770bde392f7bdfa2b7bdeefbdee9bea8eddf770a5e97ee2569095aa0bef7bbef7bbeefba6d2b8f50abee3afb3d6a2895a04baf77ddf774baeebe80bae97aea5d2b77ddc2974a5fa97aa5d297eabaf6bbaf6ba5f8950aa5d3b6bcbae972542baebbafaebe82542895a04def7bdef77ddf77bdf77a5faa0037bbee2fb825681392ebdaeeba5ebb6bbafaebe8a5d2b77a5d2974a5faaebdaeeba5c950abae2974edaeebebafa0950a2568132ebdeefbdef7bbee2377ddc2974a5f90950aeddf77bde095a0bde97aebdcf53d6aaf78256812ebbafaeb8a5ea97a43d487a0deefbdef77a5f9095021c2bb77bde97aebdcf53d6aaf78256809504baeebebae297aa5e89504ca8edaf6bbae2ebe8bae97aea5d095a40daf77ddf7740baf77ddc297a5c297a4a8a5d37bdaf6bbae972542a3936bcbaf7bddf770ddef7bde3af78256809504bae97abae297aa5d297e254137bddf77bde095a02541377a5d2974a5f89504ca8bae97aa5e903b2a36bddf77a5d087a0edaf36bddf77a5f97a408ddf77ddf77ddc02974256a02974eddc97421c2b6bddf770a5d297a5eabb23974254097aadae95ebae297a25e936bdaeebdaf6bbae3b6bc3d4095421e887a21c0870a8edaf2eb3d495421e887a21c0870a8a5495a421e836bdaf6bdaf6bdaf6bbaf7ba6d297425d087025eaa3b6bc8edaf23b6bc8ce8,by decide +kernel⟩
theorem r325 : Covered w325 := .cut w325 8 r326.cover r327.cover
def w328 := halfBox w324 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r328 : Block w328 :=
  ⟨22,0x1daeebbaf6bdaeeb8edaf2ebbaf77ddf774bde1375dd777a5792f7840ddf77dd503375dd6f5840a5e950a541375a5502f5bd69544bd42954eabae2bb6bbaf6bdd775bae13750a553aeb8aecbae95aa5792ebbafa2abb6bbafaebe8,by decide +kernel⟩
theorem r324 : Covered w324 := .cut w324 6 r325 r328.cover
def w329 := halfBox w323 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r329 : Block w329 :=
  ⟨27,0x77bdeefbbef7bdef7bbeef5aee4def2afb8abee37bdef7bdef7bbeefbbefaafbaeedef237bdeefbdff77ddef7880deefbdeefb8a8ddf750beefbdee9bea552b75cbee2a382b7bddf7bddf77dd4029ba8def02297a543a9baadd775dd538137bc8dff7fdfeffdfeffeaa7eb937fc8dff7deddf75bdf75dd52f5edd72a95a8e40dd775dd790375cdd42fbdfeffbff7fbffaaff8a8dff77dde97e4ddf02f78bde297a4def754beefbdee9b4befaafb8a8dd6f58bee295a40def7fddf7740dd4132ffbf6ffbf6a02f5bd5029fa5429504edd6fbbee95aa8dd72f5e0a8a7e950a6fa9b4a6ea950ae4deefbea6d087aadd775dd79087a0def7bdef754ea6e93750ce4deefbdef7bbee22fbeabeefbeaedef7bbef7bdef7bbef7ba6d2afb8a6eb922b937bcbeefbdef7bbee3b7bddf7bdeefbdee9b4a8edef02fbddf7bbee9bae0abee2137bbee9baedee9bea6d29be4bee3b7bdef7bbef7ba6d2a3b7bcbef7bbee9bae21c2afb884deefba6ebb7ba6fa9b4a6f92fb8e04def7bdef7ba6f92fb8e4caa8def7ba6e9b4e4def37bdef7bdee9be4def23b7bdee9b4a6e8950a6f929ba6d3937bdee9ba6d3932087aabeefb8def7bdef7bbee2fb8a6eb937bc8def2fbbef7ba6d2fbeaabee237bdeefb8bee22fbdee9b4abee2fb8a6ebb7bdeefb88cbee29babef7ba6d2b7bcbee2fb8a6ea9ba6d3afb8a6e912fbbefafbebee2fbabeefbbeea3a9fa5429bea6d2fb8a6ea9504eaa6e9b4a6fa9b421eabb7bdeefbdeefb821e887a21c0870ae4def2fbbec87aa8bd77bdd52f5ebee2fb821e887a21c0870ae21e8137bdef7bbeefbabeebb7bc8edef7bdef7bdef7bbee29ba4def23937bc8beefb8def7bddf7bdee95e40def23750def2fba6e9b4a84deefbbeea2fbbeefba8edee9b4a6fa9b4bee29baa5413ab7ba6fa9b421eabb7bbeefb21eaa2f5dd6fb821e887021c2b887a04c8ae4,by decide +kernel⟩
theorem r323 : Covered w323 := .cut w323 3 r324 r329.cover
def w330 := halfBox w322 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r330 : Block w330 :=
  ⟨23,0x76fdbf7fdff7fdff7fbfe2ff8dff7fdff7fbff7fbffaa9fae40dff237fcbff7fa7e9f44bfe9f4ea8a7eab9012efbbf6fdbeefdbeefeabbe2974e0dbf2aef8abbe36fdbf6fdbeefa5e97eae0dbf2efbbf7fa7d2974a5fa974aa8a5e97a25eaa9725e936fdbf6fbbeefa5eaa97aa5d3836fc8c08a7e9f4dbf6fbbf7fa5d2974a0dbf229fdfeffdfe9fea8dff297a5f92f78a5e82974edbf6fdbeefa5eb836fc8cbbeef88a5e82974a5d297aea4e0,by decide +kernel⟩
theorem r322 : Covered w322 := .cut w322 1 r323 r330.cover
theorem r320 : Covered w320 := .cut w320 8 r321.cover r322
def w331 := halfBox w319 5 true
def w332 := halfBox w331 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r332 : Block w332 :=
  ⟨32,0x15bd7f5fd7fbf57f5feff5ff7fdf782fdea8df72fde4bf7aafda0845bd6fbbeed5beed8bb62aaed85bf6f5bf6d5beeddb6edeabb682edae8db73b6dcbb6ed0e0dbf6fdd76dbbeeddb775db775a553902aa36dc40ebb56fbbd7f5beef5bf6dbb782954a84a8db717fdd536ddd76ddd6954ea56902eddd7754bd6954ea552a36dbb775a552a31016fbbeeda8bd6f5bdef5a8a55103abb6fdbf75dd695440e5fef505bd6f5bf6dbb7822954a5ea36dca5412edebb6bab6fdbf6dbbeeda56aa36dc0ebb56fbbe95a8a542954aedbe97ea57a97aa5d2936fdb76ddb76d0e0ecbb6edabb6ba2aefbb56fbb62ed8aabb636fa5fa95ea5d297aa57a954a56a92edbb6b82ed5beefdbeefbbeefeabbea974ea8bbeefbbf6fbbfaedeabbe2aef8adbf77dbf6fddef7dde974a8dde974bbe297a40ea5e9036fcdff6fdbeefdbd6fa5c3aa97aa5d3a36fca5e917fdfeffdff7fbffa9f4eaa7e912efa5e97eaa5e9236fdfeefdbe97eaa5e92337ddd6f7dd777dd412f5a553aaf5a552a375c4ddf75edd695e4dd72f78a56a954a5e903a97a5f92fd5fd7fbf6f504df702ff8bf6af5bdef5a80bd792f5a5bd77bd42954a5536dc0bbe295aa54295ea552ed8a56a95a4a553a82efbbf6fbfe974eabbeedabbe37fbff7fbffaa37fcdff77bde97a80a7f77a5d2f78a5e8392974bfefdbf4029fa7e950a5782954bde297a4a5d3a82edbf6fda5502954aea5e97a5f8295e4a8dbeedbbe36fbb7aefbf6974a8a5d2bb6fdbf6ddb403aefdbeefdff774a5d2a36fcbb77ddff750bde297a4a5d2ba97a5f92a2efbb6aef8df7750bd7af5bf6954a8db6950a57aed8a56aed8a5692954ae0cbb6edbb42baeda56a95a4bb7aa016f5bf6dbbeedadb6edebb7a954aebb6edae0bb76fdbeefbbf6fbbfaaa3b6fbbf6fdbf6de0a8db76d0bbeedbf6954a552974aa8e0dbf6fdb7832efa56a97a4bb6edbb42baedea80cbbe9fa7e9fea5d297add7029dea550295ea55295aa57a954a5ea9017b5ed7bbd6f5bd62b75dd7af5eadd6f5e04bd6f5bd6af58dd6f5def75dd512f5bd53aa375cdd42f5bd53af5ebd42aa117bdd6f5bd6f54ae4cbd6f5aebd6f5bd512f50beeaf5ea4bd6edbd4375bd7af5ebb76dbb6375dd6f58db6950a579102edbd69540eabd6f5bd695a4a0bb6f50ebb6f5084abb6f508bd7ab75dd6f5dd6f5ea8bd6b75cdd43b75dd775dd7754edd412375cdd775dd6f5dd6f5ea8dd7295ae4dd42f5dd775dd52f58a56b75ca5412f5a553aa375dd53295aedd775e04bd6f5bd52f58bd6af5e4bd42f5aedb76ddd76ddd4136dce0dd436dbbf6ddb76de0a8db736ddb76de0bbeefbb6a95aa8db76d0cedd775bd62f78a5692efdd6954abbe375a552954ae0dd775bd62f58a56902375db76ddb7837508cdb76da57836dcdd695ea5502edbb695aa542eb8a8a569375bd775a552a375cdd4375dd695e4bd6295aa543b6da54295ebb6295aa54136ddb76de0dd432f5bd6954abd62295aa553b75a57a9540a57a95a4a57aaedbb42ebbafaedbb695aa54295ea552aeb8a542a95ea55295eaa5692f5bd6f5bd6954a4add6f5ea552af5a56baeba56a95ea55295ea56902f5bd6f5bd6f5dd7754bd7b75cbd7aaf58bd412af5ebd62f50abd6375dd775dd5393750bd775bdf75bd7aa375cdd777a5793750dd72f78a569375dd502f5a553aa375bd775dd695e4dd42a33750bd6f5bd6a2f50edd7754dd6f5a56a375cedd4375cdd6f58a55375ca57a95aa5412ebbd6aeb88a56a95ea5412f5a550295eabd6edbd695aa552a950bae295eaa56a9504a57aaedbb6af5a568295a48bd775dd76ddb76dbb638375044bd6f5bd69544aebb6f508bd7ab75dd7754bd7bb75db7750edd436ddd69540a57a9504a56a95e4a57aaedbb42ebbafb6da57aeb8a542a95ea55295eaa569375dd6f5a56b92f5a56baeba56a95ea55295ea56902f5dd775edd7754dd6eb8a56bb7504dd42f5a56baf5bb6f5a56a954aa542eb8a57aa95aa541295eabb6edabd695a0a56923295a40,by decide +kernel⟩
def w333 := halfBox w331 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r333 : Block w333 :=
  ⟨27,0x1daf6bdfd6fdbd6fdbf6fdbf6fdbf6fdbf6fbbeefbbf77a5d2974aa5d2aa97ae0e0dbf23836fc808dbf0117bded7bdef7bdd79137508def136bdaf75baeebdaeeb8adaf2aeb8daf75dbf75dae95e4a5683750a569236bcdbf6dbbf77db77504a552a36dc0dd6ebdd6954a552eb8aa5690375dd695440dd6954a5d2950a8daf6bdd76fbae95a0dd4295a48daf23292ebbaf6bbae2a954daf2aeb8dbe950a54297aa5d2950a56a954a4dd7754bae95aa56903baebdaf75dd777ddf75e0dd41375cdd412ebbaf6fbbe377dbf7704dd6954e0dd775a5790297a5fa9504dd69540abae2b6fddc3750a5e9504dde97edd42954a5ea974a543a95aa552950adaeebbaf6ddd43750a552aaeb8dd6954a5d2950aec4ebaf77ddc377dd777ddc37504edd43b750ddf75ddf75040ddef7ddef7a5ebb77ca8ddf75bdef7a5eaa38375dd782f7ddef7bde95aaedd42f58abde297a5fa97ea54293b75dd7754e04daeefdde974aa5eaebdd6954aa568297a5c136fbaf75a552a95aa5d033aeba5f77ddc29740daf297a543a974a8dd775a55295e4a5502eba5e970a5fa950bae2a95aa552950e4dd777ddc375ddf77dd7837504edd4136bbaf6fdae95e0daf2974a542a2ebdde974a5fa950bae2a95aa552950e4ca8dd775dd7aeba56a95a440baf6ba57aeb8a542a95aa5529504a8daeebdaf75daf75baeebaa569236bcdaf2ebdbf6d0dd42eb8a56b75ca552950a8dd412eba56a95aa5529504ea8cdd7754dd777ddc377dd6954edd43b75c8dd4377dd69540dd4295e4dee9b4a6fa954a8dd7754cdd42954a55295aa40ee,by decide +kernel⟩
theorem r331 : Covered w331 := .cut w331 8 r332.cover r333.cover
theorem r319 : Covered w319 := .cut w319 5 r320 r331
theorem r317 : Covered w317 := .cut w317 7 r318.cover r319
theorem r315 : Covered w315 := .cut w315 8 r316.cover r317
def w334 := halfBox w314 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r334 : Block w334 :=
  ⟨12,0x17aeebbb6f5bd6edbb6af5bd6f5abd6281103aebbb6f5bb6f5b550103a2edbbeefaebb6ed00bb6efebd6d5408ea,by decide +kernel⟩
theorem r314 : Covered w314 := .cut w314 6 r315 r334.cover
theorem r312 : Covered w312 := .cut w312 3 r313.cover r314
theorem r310 : Covered w310 := .cut w310 1 r311.cover r312
theorem r308 : Covered w308 := .cut w308 7 r309.cover r310
def w335 := halfBox w307 5 true
def w336 := halfBox w335 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r336 : Block w336 :=
  ⟨18,0x17af6b5bf6ddb70375dd7bebfd7edfd4139ebc7ae375daf6ddd795c0e4db76ddb7836dcdd775a57b95c40ea7af75daf6ddd795c0e4bb6edbb42af5bd695a40ebd5ebfb7f50bb6f50ea48a840fb7f5fd7f5e569103396f7beedbbfaed0a07eef5abb6f50bb6f50bd42eda5429504a57aa95e407ad6fbb42f5bb6f5040baeebaea87ad6fbb42f5dd7954a579016fbb42ed0bafba9eb7bfed0fd7f5e55101efbb42ed0bafbab1ebfb6edebd6edbd4102ebbaebaa33ab6b5bf6ddb7036dcdd775edd7375daf6ddb72950ea569375e5695a4cdd775dd52375cdd736ddb62950a56a950e571295aea56903aedbb42f5a5502ebebaeba9ebdad6fdb76dc0fb73ebfb7bf507ae36de543950db6ed8a542950ea552b954e570396f5bdefc7be32edbb6ed8a0bb6f50a56821be86d3ab6b5bf6da57836dca543aeda542950bafb89ba26d291ebdaf75df77de0dd775dd7913f5ff43954cebd695481c3ab6bdd775cdd69544ebb7887a21c2b6bdd775ce7ae95aa56a17ee05d017040,by decide +kernel⟩
def w337 := halfBox w335 7 true
def w338 := halfBox w337 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r338 : Block w338 :=
  ⟨24,0x5ebdad7b5ef75bd79116b5ad6b5ad6b5ad6b5ad6bdd775ebd775a57a9375a57823232323316b5ad6bbd6f5bd695a4a8c8dd6f5ebd775a57a95ea4bd6f5a552832375dd7b75bd695ae4dd69540bd6f54dd6f5edd695e4a8dd775dd79332f5bd6af5bd695aa4bd76bdd7af5e4bd6f548c8a5413af5a552070eadad7bbd5375bd7af5ea5513aede21e8870adadeba56a95ae7ae95aa56a17ee05d01704,by decide +kernel⟩
def w339 := halfBox w337 1 true
def w340 := halfBox w339 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r340 : Block w340 :=
  ⟨27,0x5ebdad6f5bd6fbb56fdb56fdb73b2edbb6aed88a55280016b5ad6b5ad6b5ad6b5ad6bdaeedebb7b6bdb76d0ebb6950a56baaedbd4295a4bd775a57aa95408c8c8c8cc5ad6b5ad6b5ad6b5ad6bbb76dbaf6ba57a82edbb6950aebb695aea552af5bd695aa0c8c8c8c8baeedebb7b6ddaf6bcdaf036ddb42eda56a95a0ebb6950a56baaedbd4295a4bd76ba57a95ea55295ea5528321ebdaf6ddb76d00ebb7ab6bdb76da5403b6da57a950a56ba9ebbb6950aa56936bdd7af5a56ba95407aeedbb42f50adaf6ddb69500ebb6950a56bb6ba57a95e0a552a1eb7afedbb7bf5bd78395a5792ab6ddb43750db695ea542950ea5529ebdb76d0dd42eda54295aa543a954a8ccbb56bbb6edbae95aa57a9540a8bb76dbb7aaeddae95ea57a954a0cbb6edbb695a0a8bb695aea552af5bd695aa0bb6f50baeededb76ba5782eda543a954abb695aebd695a0a552b2edbd42edbb6eda56a82f5a5682954a87adeb8bb6edbb602ed8daeeb8db6950ea55295eabd695a0a552b229540e5beedbb6aed80bb6f50a56821be86d3ab6b5bd6f5bd6f5bf6fa57832236dca57a954a5682950e5be950a542ebee26e89b4a,by decide +kernel⟩
def w341 := halfBox w339 3 true
def w342 := halfBox w341 6 false
def w343 := halfBox w342 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r343 : Block w343 :=
  ⟨5,0x15beed0bd69540bafaeba,by decide +kernel⟩
def w344 := halfBox w342 8 true
def w345 := halfBox w344 8 false
def w346 := halfBox w345 1 false
def w347 := halfBox w346 3 false
def w348 := halfBox w347 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r348 : Block w348 :=
  ⟨1,0x695,by decide +kernel⟩
def w349 := halfBox w347 6 true
def w350 := halfBox w349 5 false
def w351 := halfBox w350 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r351 : Block w351 :=
  ⟨13,0x76ddd42f5db6edbb43b750bd79295aedaf6ddb69500edb695ea54295ea55295aea569375bd7b6ba57a95ea5690375daf6ddb42950ea569375bd6f54edb6950a57a954a56a9504a56bb375db76dedd412f5bd6954aa56bb6ddaf6bbae95ae8daf036dbb695aa56a9540ebb6950a56ba95a4dd6f5a553b75a552954a57a95ea569036bdd76ddb695e0a56a9504ebd6f5a552aeda54295aa541295aec8,by decide +kernel⟩
def w352 := halfBox w350 7 true
def w353 := halfBox w352 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r353 : Block w353 :=
  ⟨25,0x775bd7755df750dd412f5eaebb6eddb76d0bb6ed0eabb62edeadb76ddb7bb75db7750db76ddb7bb75dd695e40e405bf6d5df75bd6f5a551392eda56a95a4bb6b6dcebb78375dd775e4bd7af5a55295aa56a95ea569016fdb76ddb43b6dcbb6edbd6954a552aaeda542baedbb6a95ae0dd775dd6f5ee4bd7aeda56a95a408ea4dd6f5bd6bb75dd775dd5392f5dd6f5ea552b90375db76ddb7812edbb6b75bd7b6ddd775a55102edbb6f500bd42954e4aedd775edd7754bd775bd7a954ae40cbb6f50dd775dd792f5bd775dd52f5ebd792bb6dbb76ddb436ddb6eddd775a5512954a8db703abb75dd76ddb7b75dd7811375dd52edbb6f5a552aaed8dd695ea5529382ed5bf750dd42f5dd6f5edb695ea5429504a8dd73750bd6f5a56a2f50e5bf6da57836dcdd69540a57aed8a56a9504a57a954ae4dd6f5bd6bb75dd6f5bd6295ae4bd695ae40dd76ddb775db775dd5013812eddd7754bd7b6ddd6954edd69540a57a9544aedd775bd7bb75dd775e4bd695ae40ca8bd6f5a552bb75bd7b75db76dedd43b6ddd69540a579295ea569375bd7b75a55295e40dd76ddb76de04bd6954edd6f5edd6954a57903375dd775e4db775dd695440dd775edd6954a579295aa553a95a4bd6f54a553b75bd7b75a55295e40dd76ddd76da5790295a4bd6f54a553b75bd7b75a55295e40c8a57aaedbb76ddb42edbb43aaed8bb7ab6ddb76d00db76dedb6950a57a95aa5502954a56ba95eabb6eda56aa95a4baeebedaeebdd6954aa552eb8ebd6eda56a950aa553aaeda56bb6ba57a95ea56a954a57aaebbafa95aa57a95a40db76ddb782edbb6a95aebaf6bdaf36bcabaf75a552954aebb695aedae95ea57a95eabae95aa57a95ea569032eddb76ddb7b6ddb7aed8a56829540bb6eda542a95aea57a954abaeebebb7af5a55295aa57a95aa55295ea55282eddb76ddb6950e0a55295eabaeebebb7b75a55295ea55295ea5528322eda54295aea569375bd7b75dd52f5a56b9375bd7a954abd6954ebd6f5a56aa954a54295aa57a954a57a95a40dd775dd7bb6ddb43750bb76ddb6edeeabb76ddd6eda569236dcdd6954ea0bd775a5528392f5bd6954aedd775bd7bb6ddb43750a579295eadaf6dbaf6dbb62950bae2a95aa5503aedbb6950aa56baeda54295aea569375dd775e4bd6954edd6954a57a954a57a95a40c,by decide +kernel⟩
def w354 := halfBox w352 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r354 : Block w354 :=
  ⟨26,0x56b5bf6bdb7b75bd796bbb775bd7b75dd796b5af75db6950ec8dd76ddd43b12f5bd6954aa55295ae4a8dd6f5bd6baeddb7750bb7aed8adb7750dd695ea55295aea4c5af75bd7b75a57a954a57a95a48dd6f5edd6954a57a95a4ca4e0dd775edd56bbd775bd7b75dd5295e4bd69540a8dd775bd695ae4cbd6954ae408db775dd7b6ddb416fdb4375dd6f5dd695eaa5692edbb6b75a57a954a8db7750c40edb76d0bb6f50a553a93b75dd775dd775dd53939033755df755def54e0edb76ddd76ddd775404e0bb56f5bd6fdb76dbb7b6dcbb7b800375bd6f54edd775edb76ddb6950eedd695e0dd76da543b12eddd775dd53b6ddd4295e4a8bb6eda56aa95ae4dd775bd7bb6ddd775dd7902edbb695aaa56b9302edbb56fdb76ddb7baede0abb62eddd6f5edd775a553b6da54295e4a579375bd7b75dd695e4a57932ed8a0a8aedb76ddd76ddd775404e05bf6ddb7aede0dd6f5edd695ea55295ea569375bd7b75a55295ea5693016fdb56fdb76de0bb6b6dcebb78375dd52f5edd695ea55295aa57a95a408ea4dd775bd7bb75dd775e4bd775bd7b75dd695e4a5792f5a550375bd7b75a57932f5bd775bd7a954abd62a2b75bd7a954ae40db76d0dd775dd53aeddb775db775040db56fbb43b75bd7aedbb695aabb6295a40eadb775dd695440db6edebd42954ea4edd775dd775bd695aa56b9390322f55aeed5beed0abd695a085beed0bd6f5a55102edebd69540cbd6f5bb6950a5412a295abd79396b5bf6bdb7af5a5538375bd7b75a5790236dbd6954edd775a57903375bd7b6ddd76da5790295ea569375bd7b75a55295e40db76d0bd6954edd775a579032295ea5ad6fdaf6de5aeeddb76d0a57a954a56a95ea552a2eddb76d0bb7aed8adb695ea57aaeda56a95a4ca55295ae0dad6bdd6ed5aeeddb6950a57aa36ddb6950ecaa5692eda56a95a4dd775a579295408db76ddb78375dd529540cebb6f5a56a954aa54295ea56a954edae95ea57ab6ba57a95ea5690236ddb76d0bb76dbb62950adb695ea542954aedb6950a57a954a569295aedaf6ddd69540edd76da57a950a541295ea56a954edae95ea57ab6ba57a95ea5690336ddb76ddb76de0e0bb56fdb76da57ba95e0bb76da54295ea552aed8a56a95e0a552bb6ddb76da57b8295eadb76dbb695ae0bb695aea56936bdaf6ddd69540daf2ebdb775a5503750a552a3bb6bcbb6f5bb6eda56812ed8add775ea552aeda56a95a4bd6f5a552a95aa55036ddb6ebbb6a95ae0dd775a57929540cbaef5a552af5dd695eaa552954a8ebb6f50a56a954edae95ea57a95eadae95ea57a95aa55295ea569036ddb42eddb76da57816fa542950ea552954aa56bb6bdb76ddb76dce0dd7754a5503aedbd4295aa553b6ba57a95eadae95ea57a95a40c8bb695aa56a950a57a954a56ba95a4dd775dd6f5a553ba95a4bd7b75dd6954ea552950a56a95ea55295ea5690375db7750db76ddb76d0e0dd77540e4bd76dbb7aedebd6f5bd695a8a55102f5a550295abd793b75db7750a579295eadb76bdb775a550295aa553836ddb76da57b8375dd69544a57a95aa5529540a56baeda56a95aa54295ea55295aea569375dd52f5edaf6ba57ba95ea57a95a40c,by decide +kernel⟩
theorem r352 : Covered w352 := .cut w352 5 r353.cover r354.cover
theorem r350 : Covered w350 := .cut w350 7 r351.cover r352
def w355 := halfBox w349 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r355 : Block w355 :=
  ⟨23,0x56b5ad6b5ad6b5ad6b5ad6bdd6f5db7750bd792f5aedaf6ddb43b6da54295ea55295aea569375bd7b6ba57a95ea569023232323316b5ad6b5ad6b5ad6b5af75dd56fdb43750e4bd56fdb6ede0bb7af5a550295abd793b75dd695e4bd7ab6ddaf6ddd69540a56a954e05bf6d0dd695ea55036da57a9504a56b96fa542950a57a954a56ba95a4dd6f5edd6954a57a954a57a95a40c8c8c8c8dd775db76d0dd4392f5bb76dbb7aede0bd69540a56af5e4edd775a5792f5eadb76bdaf36bc0db76d0db7750a57a9540db695ea541295aebb6950a54295ea55295aea569375bd7b75a552954a57a95ea569032375bd76ddd42f5e4bd6bb6bdb76ddb403b6da54295ea55295aea569375bd7b6ba57a95ea569036ddd42f5db6ededd42f5e4bd6bb6bdb76da5403b6da57a950a57a954a56ba95a4dd6f5edae95ea57a95a408dd76bdb6950ea569375bd7b6da54295ea55295aa541295aedd76bdb6950ea569375bd7b6da54295ea55295aa541295ae8cc,by decide +kernel⟩
theorem r349 : Covered w349 := .cut w349 5 r350 r355.cover
theorem r347 : Covered w347 := .cut w347 6 r348.cover r349
def w356 := halfBox w346 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r356 : Block w356 :=
  ⟨6,0x15ed7bdd7375cbd7af5a4,by decide +kernel⟩
theorem r346 : Covered w346 := .cut w346 3 r347 r356.cover
def w357 := halfBox w345 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r357 : Block w357 :=
  ⟨16,0x15fd6f5bd6f5bf6dbb7b16f5bd6f5bd6f5bf6fdb7aede0088c8db76ddb72edebb6bb22eda0004,by decide +kernel⟩
theorem r345 : Covered w345 := .cut w345 1 r346 r357.cover
def w358 := halfBox w344 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r358 : Block w358 :=
  ⟨1,0x76b,by decide +kernel⟩
theorem r344 : Covered w344 := .cut w344 8 r345 r358.cover
theorem r342 : Covered w342 := .cut w342 8 r343.cover r344
def w359 := halfBox w341 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r359 : Block w359 :=
  ⟨29,0x17af6b5fd6f5bd6fbb56fdb56fdb73b2edbb6aed88a00045eef55ed7b5ef75ccbd612916b5ad6b5ad6b5ad6b5ad6bbd775bd76dbb7b75bd782bab6bbb7aededaf6ddb43aeddb6edeabb76da54295ea55283a92f5dd775bd7ba9ebdaef5eabd7b6bdd775dd775e4a569375dd793750ebd6f54a56a954a543a9023232323316b5ad6b5ad6b5ad6b5aeedbd775dd6edbd4392f5eadb6ebdaf6ddaf6de0ea0bb6edbb6edbd69540a55282baedbb6ed0ae4add6f5e7aef5abaf6bdd6eba5692954eabd6f5a552954aebd695aea40c8c8c8c8bd775dd76ddb43750e4bd56bdd76dbb6edbb42b92edebd775dd7af5e40cbd6f5bd6f55ad6fdb4336dcbb7aed8bd6f540abd7aaf584a8aeabaeedebb7b6ddaf6bcdaf036ddb416bdb76ddb76d0e0cbb56bdb775db76d0a579032eddb6ededd6f5ea55036ddb7b75a55032a2eda54295aa55136ddd76da57929540ca80ebb6ed05af6dbb6eda542a954ebb7af5bd6954aa552ed8a56a95ea55032edbb76dbb7a950abb62950a57a954a8aea4bd775bd6f5bd52ba9ebbaef5eabd7b6bdaf36bc5af75bd775bd6eb8a569295eaa5692f5a56a95a4dd775e0cdd6f5bd6a95a4bd695a4bd695a0dd6f5bd6a95a4bd695a4bd695a0c8ebd6f5bd62a95aea40c8dd6f55af6ddd42f5db6edebd413b36dbb6edaedd6f5bd6b82375dd76dbb6ed0edd413b2b9ebdaf6ddb76d00ebb7ab6bdb76ddb40396bdb76dbb7bb6ddb76de0bb695aedb695ea57ab6ddb695e0a57a95a40cdb6edbb6baeddb76d0bb7aaededb6950a57aaeda56a95a408db76dbb7bb6ddb42eda56a95ae0db6edbb6bb6ddb42eda56b8233a9375bd775bd7ab9ebdaf75daf75dd53937547aef5bd52f54a8daf75bd63b3750ebd6f5aeadaf75daf75dd53a95a4dd5375dd775bd695a4ea569375dd79236bdd775eecdd43b75bd6954a56a9504a57a95aa552950ea407aef57aeedfaef5ebd781eb87af29eb87af12b6ddd42f5dd6f5edb76d0dd42edbb6af50e4aedaf6ddb76ddb7803aedbb436ddb436da57a9500bb6edaa543b6da57a95ea5412b9375dd6f5eedaf75dd775bd695ae4a569375a579375bd6f5aa5692f5a56923750dd7754dd5375dd77544dd53b750cebd6f5bd62a95ae40a87adebfd6f5efb7ebfd782edbd4392ab75daf6ddd775c0e4dd76ddb7b750dd4136ddb7b6ddb76da57838375dd695eea57813a9ebdd76bdb76bdd775ce0e4dd76ddb7b750dd412edbb436ddb7b6ddb4295e0abd6f5bd62a95a04ea8ccbb6f5bd6f5dd76bbb7b7504bd7aaf584bd7a96bbb6edbaf6bbb6f5baeebbaeb903aaedbb6baebdaeeda543aaeda56b902a2eddb6edeabb76bbaf6ddd6ebbafb6bbae295ea40aebb6edbd69540bb62bb6bbaf6da542baeda56b92832edbb6ebbafaede0a8bb6edbb42b92af5bd6f5bd6929ebbd696bbaef5ebd6ebdae95eaa5792af5bae95aa57a92f5bd6f5a5692954a08baef5edaf75bae95a4ebd6954eabaef5edae95ea57a92f5bd76ba57a95e4a552832ebbafaebbafaf5bd695aaea8bd695aea40bd6ed7aef5a04bd6f5dd6edbd43af584bd7aaebbb7b6ddaf6dbaf75daf6da54392954a0daf2eb8e0bb6edbb6f5a5502954abb603aaedbb6ed0ae4dd6f5ebd7aebdaf75bae95a4a5536bcbae3aaf5bd6954a552baf5a56b902b2f5bd6aedbd42edbaeedebb782ebbaef5aebd7829ebbb6ebbb7aede0baeebbd6baf5e0ac487adeb8daf6ddd6eddb76dbb6edae0bb62903aedbb6ed0aedd6f5edaef5dd6954a552baf5a56b90375daf6ddb42f5dd6954a552b7500e4bd6f5abb6edbb42af5a56813b2f5bb6ebbb7aede0baeebbd6baf5e048ac840e5fd6f5beedbb68012f5bd696b5ad6b5ad6b5ad6b5ad6bbb6edbd6954abb7aaf5bd6954a08c8c8c8cc5ad6b5aef5bd6f5a5692a322edbb6f5a552aedeabd6f5a5528322edbb6f5a5502edeabd6f5a55282edbd42edbd6954abd69540a57aa2edbd42f5bd52eda5429504a57a9ebbd6f5abb695aa541295ea8ccbd6f5abd6eda54292edbb6af5bd6832295e40ea,by decide +kernel⟩
theorem r341 : Covered w341 := .cut w341 6 r342 r359.cover
theorem r339 : Covered w339 := .cut w339 3 r340.cover r341
theorem r337 : Covered w337 := .cut w337 1 r338.cover r339
theorem r335 : Covered w335 := .cut w335 7 r336.cover r337
theorem r307 : Covered w307 := .cut w307 5 r308 r335
def w360 := halfBox w306 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r360 : Block w360 :=
  ⟨1,0x76b,by decide +kernel⟩
theorem r306 : Covered w306 := .cut w306 8 r307 r360.cover
theorem r304 : Covered w304 := .cut w304 7 r305.cover r306
def w361 := halfBox w303 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r361 : Block w361 :=
  ⟨27,0x17aeeb7afebfbfed0efafb2ebfafbebec7afedfd43ebecfafebefaf91bc46d311ebfafedefafb3ebfafbebe41f1070c7aff5cfd517cc05d0170407afebcbafeffb43bebec7afebcfafeffd43bebe46d11bcc47afebcfafedefaf907041f33ebfd7bf5457117cc05d017040afafebfb7f5fb7f5fd50103b3effb41eb7afebcc7ae9effb5ff7bfefc85fa1744fb4383edfb6070e07adebfaf3ebcca8efafeffb4333bebfafaebbafebeebaeaefbbfefbffef45f133efefbfb82fbbeffbfed07ccfefbfbee4baeebfaef7fddf5ce7d411547d4117441c117cce8fafeb45f33ebefafb902ebbafebefafbaa33edfafede0efafb3edfafebfb7f50ce0fbfedcfd7f5c086fa1b4efafebefb7f50efaf91bc46d313ebfaff5ff43f54cefb7edc81fbbebfafbf5fd53bebe41f1070cfaff5efaff5efd7b3ebfafbf5efaf917cc05d0170407afebcbafebfafbbebec7afebcfafedfd43bebe46d11bcc47afebcfafedefaf907041f33ebfd7bf5457117cc05d017040a8ec,by decide +kernel⟩
theorem r303 : Covered w303 := .cut w303 6 r304 r361.cover
theorem r73 : Covered w73 := .cut w73 5 r74 r303
def w362 := halfBox w72 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r362 : Block w362 :=
  ⟨30,0x17eefb3ecfb3ecfb3ecfb7eefbfefb2a12a13b37b5ed7b5edfb5ed7b5ef7b7eefbabeebb212b213a7b9ee7bbef7bfef2ba11fbfef2fb7eeb7becdeefbe7ef1fbcafeffdefed07ccfeefbe7ef087a21c280fb3ee1fbadeefbe7ef28fb3ee1fbafeefbe7ef087021ea821fb7eebfbcfeefbfefbfbfefab37becdef7bebefbfbc7ef2bfbfee07eefed07ccfeefbe7ef087a21c281fbbeffbec7edfbc7ef1fb8adeffbbeeafbeefef3fb7ef329fbfed07ccfeefbe7ef2bfbbf79fdc21c087aa084ecaeedbb6edbb6edbb6eddbeedbb6edbb6ef2927be9ee3a3293293abbaeebbeeebbaeebbb6f7bdef17bc5ee23a933a93bb6edbba6eebb7bdef7b88caeebbaaeebbbeeefb3bbeee7beedef37b5ef323bbeee07eedef7dedefb3bbeefbbbe41f1070ceefbb9efbb7bcded7bcc11e0470803ecfba6edfbaeef2bbbeeb7bedefb21bb6eebbbcded7bcc83ecfba6edfbaeef37bdee107cc8eefbb9efbb7b5ef3047811c202bbbeefbbfef41bb6efbbceef31fb7effb7fff50efef3fbcc86fdbfaef67d97e25fee0ed655e084eeedfb6ffbd9f781bfef67d97e25fee0ed655e048eaedef7bdf77bef77dce0eeef7bce8cdef7b8aeebbeefbbbeebef7bbfd7d41f10700dee3235bded5b8c84cbef7bdef7b5ee3322bbddeffbcdf603bbbeceefbbeeffbd09efbb7bdf77bdf783b7fdf43b37bdef17bcc8eefbbeef607eedef7bdef7de8edf7b37bdee37bdf63bbbe41f1070ceefbbeef67beedef7dedf7b37bdef17bcc11e0470807effbcbeffbefefb1fbfef2fbfefbfbecaeefbb6edbba6fdbf6febbd00ed655e04efedfb7fffd0fef27be8eaeeefbbeeefbfbacdef7bded7b8ccdff7d0edefb23bbeffbd09efbbbbeefbbbeeeeb37bdef17bcc87effbcdef7bedef907041f31fbfef3fb41f32bbbef607eeeefbdeeefb37bdf7b7be41c107cc8eefbdeef67beedef7bc5ef3047811c20293b33bcef3bcef3bcef5be6ffba8ec4ec47edfb7eefb88a5ed7bc5ef1fb8a6edbbc6ef1fba7eea1fbbeefdebefa9fb7ee087a21c29fb7ee9fba11e0470807ed7b5ef1fb7ee229bb6ef1fba7eea1fb7edfb7ee2087021ea9fb7ee847880c7edfb87eefbbf6fbbf6fd0e0ebf6ffebf43a2afbbef97b5edfb87ee237b7ef7f7ec87a0a7ee1fb88beefbbefab92b7bbeefbbeefbeaaecbeefbae7effbbefa2fbe8a7edfba6edbb7ee9fbaaeedfbefdfb11e021fba7eea9bf6ff1bf6ff1ff7fe7f887fe9ffaa06edbb6ef1fbaeefbd7ee7b8aa9f7a4509efa7be11e21bb6ef1fba11e01bb7efbd91427be9ef847011e22b11fb7ec47887ee9fbaa0e487efbb6fdbb6edfbaa06fdbf7fdff9fe21ffa7fea81bb6edfbeee7be9ef847011e2291fb7ec47887ee9fbaa04e8c7edfba9ee39fbbeefbebefaa9fba87edfb8bedfbbeefde8ebf7aafbbee2fbbf63afde21e8870a7edfbabeefdebf7a9fba11e0470807ef7bbeefbbeefbeaaebeefbaedef7dbef7bbf7a83afbbeebb29fb7ee9fbcfeeffbf43afbea87efbb6edbbc6ffbd06efbb6edfba9ee391fb7ec47887ee9fbaaeefbdf1427b8ec04e9efa1fbeefbdef7c511e003a7be8c7eeafb7ee8fbaa87eefbbefafbe21c087aa7edfba7ef2fbbf7afbe21c087aa87edfbc7eeafb7ee8fbaa11c047880c4ebeffbadeefb8eef2bbbdef1fbabeea2fbfeebfb21eabfbdef2fba11e047080bef7beef2bbbdef2fba8beffb21eaafbbee847880ebeefb8feebfbdeffbcfedfbc8aeef2bbbeef37bcfeeafba8beefb8feebfb21eabfbdef2fba11e047080bef7bfef2afbfeebfb7ef2a3bbfed7bc5ee33fbafecfbaa8beffb21eaafbfeebfb21eaa3fbfed7bccfecfbaa11c047880e47effbcbeffbefefb1fb7edfb88a7ef7bfee2bbeaeef1fb6eeb2bbb7ee7b8eeef37b5ef31fba7ecfbaa8feffdefed07cc7edfb7ee2087021eabfbff7bfb5ef31fba7ecfbaa11e0470807effbcbeffbfef7b8cefefb1fb7effbcfedfbcc8adeffbfeefbea8feefbeaeebbfb7ef1bbacaeeffb9efa7b8eeef3fb5ee17bcc7effbcfed7bcca7edfba3eeaa1fbfef3fb41f33fbbf79fdc21c087aafeffb9efbbfb5ef31fb7ee8fbaa11e0470804eca8,by decide +kernel⟩
theorem r72 : Covered w72 := .cut w72 3 r73 r362.cover
def w363 := halfBox w71 1 true
def w364 := halfBox w363 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r364 : Block w364 :=
  ⟨30,0x17beef3bcef3bcef3bcef7beeffbfb2a02a03b36f5bd6f5bdef5bd6f5bf6f7beefabbebb202b203a6f9be6fbbf6ffbf2ba01effbf2ef7beb6fecdbeefe7bf1efca7bfefcfbd1fccfbeefe7bf09fa27d290ef3be1efadbeefe7bf28ef3be1efafbeefe7bf09f427ea921ef7bebefcfbeeffbfbeffbfab36fecdbf6febbfbefc7bf29ef7bebefcfbd1fccfbeefe7bf09fa27d291efbbfefec7bdefc7bf1ef8adbfefbbeaefeefbf3ef7bf329effbd1fcc7bdefc7bf1ef8afbfefbbfbbef7bf309f427ea9203b2baf6bdaf6bdaf6bdafebdef6bdaf6bdafca09bfa6f88eca0ca0eabeafabfafabeafabeefdbf6fc5bf16f88ea0cea0ebdaf6be9afaedbf5fd7d232afabeaafaebfbafecebfaf9bfbb6fcdbd6fcc8ebfaf87fbb6fd7e336fd7e11fc47d335fd7e5feed7d5fcc17e05f4843bcefa6bdefaebf2afbbeb6fedbfb21af6bebafcdbd6fcc83bcefa6bfafcd7d1fcc7bfefcdbd1fcc77fdfcd7d1fcc37d22a1af6beb5fcd7d5fcc17e05f484aebfafeebfafc6bdafebf3afcc7bdeffbdfffbe17e4efbf3efcc86fdbfa6fdbfaeffbf97fbbbfcd7f311af6bdafaebf1df77fdf97fb325f894525f897fbbaf97fa5fe86bdafaebf217e46bfaf77e51497e25f885d257eeca0ebfaf95fbbafcebf31203baf7bdbf6bdafebf311bf6ffbfefe5feeeff3bfcc46bdafebdef97e25f885d257eec0ebfaf95fbbafcebf31023abb6fd7f5fd7f6fd7e3b6fd7e3912336fdbe2afabfafeebfbaefdbeffbbf6fe47f11744dbe3236fdbd6f8c80cbbf6fdbf6f5be3322baffbf6f8eeebfb3afebfbafebf26feedbf5fdfe35f4edff5f4ecdff5f45bf323afebfbafebf21feedbf5fdbf5f8ed7fa336fdbfb5fd7fa3afe47f11f4cebfafeebf5fc97fbb5fcd7d5fcc17e05f4847bfefcbbfefefbfb1effbf2effbfbefecaebfaf6bdafa6fddf46bdef6bfafc95fa03afebe57eeebf3afcc7bddff45257e8a40e77ddf7bddf75c2112bbafebfbafefbeb36fdbf6f5be3335fd7d3b6fec8ebfafebea6feeebfafeebfbafacdff5f45bf321effbf36fdbfb6fe47d11fcc7bfefcfbd1fccaebfaf87fbbefd7e335fd7fb5fe47d11fcc7bfefcfbf6fc47f31dff7f35f47f322a3afebfafa97fbb5fcd7d5fcc17e05f484a0eccbf2fcbf2fcbf2fdbfaffbea3b03b01ef7bddfb7d2296f5bf16fc7be29af6bf1afc7be9efa87bdef27ea9df877c5f8847bd6f5bf1ef7be229af6bf1efa7bea1ef7bddf827ea9df17e2131ef7be1ef77edf77edfbbedf8eb7fa9122aefbbf96f5bdef87be236f7bf7f7bc97a4a7be1ef88bbeefbbfab82b6fbbeefbbeefeaaecbbeefae77edff7eadfe4bbfa29df77d1af6bdefa7beabaf7bfbff5d21efa7bea9bf6ff1df97e5fe9fe211d795613821efebdbf77ddf846fddf97e5fe9fe211d7956103a31df77d26f8e7beefbbfaefeaa7bea1ef7be9ef7be09faa77edfbbedf8eb7fa9ef77e2a1df77e9dfa17d05f8847bf6fbbeefbbeefeaaebbeefaedbeefdbeefbbebabaefbbebb29df77ddfc4fbddfb7d3aefea87bfaf6bdafc6fdbf6ff1df4475e55840e9bfa1efebfafefddf47bea6f8ee9bfa31efabfddf43beaa1efbbeefebbf89f427ea9dfb7edfeb7f89f427eaa1df77e85f884c0ebbfefadbeef8ebf2bafdbf1efabbea2ef7bc9faab7e2df17e212efdbfafcaebf6fcbbea2effbc9faab7c5f884ebbeef8fbebefdbfefcfbdefc8aebf2bafebf36fcfbeaefa8bbdefafbc9faab7fdfaf7c9faa8f7f5fcb7e85f417e212efdbfefcabbfefafbdefca8ebfef5bf16f8cfbebef3beaa2effbc9faab7fdf27eaa2dfb7e85f884e07bfefcbbfefefbfb1ef77ddf48a7bf6ffbe2afeaebf1ef6beb2baf7be6f8eebf36f5bf31efa7bcefaa87bdef47f31efa7bc9faa77fdf47f31dfa77c9faa877ddf57f31df37ea85f417e211effbf2effbfefdbe33befec7bddf77ddff7f3df77f31122b6ffbfefbbfaa3efbbfaafaefbdefc6beb2baffbe6fe9be3bafcfbd6f85bf31effbf3ef5bf329ff77d0efaa87bfef47f31efafbeefe7bf09f427ea9dff7f3df47f31dff7f1dfcaf7edfe77f09f427eaa1dff7f3df57f31dfa77cdfaa17d05f8840eca8,by decide +kernel⟩
def w365 := halfBox w363 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r365 : Block w365 :=
  ⟨18,0x4ff5fe7f1fc7f1fc7f1fc7f1fcff5fdffca84084841fc7f1fc7f1fcfd5f5ffca048081fc7f1fc7f1fcff7feb7fbff9ffca408403fdffadfeffe7ff2a103b29bfafcbf2fcbf2fcbf2fcdf2fdbfdfd7fcca840a4a42fcbf2fcbf2fdbdaf7bfec04a0a2fcbf2fcbf2fcff6ff5fcaff5fed7fb21bfdff37f5ff32102900ff6ffbfcaff7fedffb21bfeff37f5ff322903b33f4fd3f4fd3f4fd3f57d9f7fea10313113f4fd3f4fd3fcf53f5fdff9fe2338130313f4fd3f4fd3f5fddf86fdffa7fea1031017f7fdffa86fdffa7fea3103a3f8fe3f8fe3f8fe5fa7effa840e4e48fe3f8fe3f8fe3f9febfbfea381383a3f8fe3f8fe3f9fedf8e7f7fcbfea1039027fbfeffa8eff7fcbfea3900ff7feb7faff9bfca6fd7fc7fe8ffa87fefffffb1ffa7ff7faff9bfcaa6ffbfcdfd7fcc7fe9ff3feaa11ffbffffec7fe9ffdfebfe6ff2a9bfeff37f5ff31ffa7fcffaa83fdff7ff2ffdffb7fec87fe97fffeffe8eff1ff6feb29bfeff37f5ff31ffa7fcffaa840eca8,by decide +kernel⟩
theorem r363 : Covered w363 := .cut w363 3 r364.cover r365.cover
theorem trial5 : Covered w71 := .cut w71 1 r72 r363
def w366 := start 2 5
def w367 := halfBox w366 1 false
def w368 := halfBox w367 3 false
def w369 := halfBox w368 4 false
def w370 := halfBox w369 6 false
def w371 := halfBox w370 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r371 : Block w371 :=
  ⟨18,0x67f9ee7b9ee7b64e09de770fdff7bddf50cc6d6bb7ddf77eddbf7c21e82bb77d6b3f7ca04aefbbaeefbbc6ef2ab7edebb76df1b7caeddb54d733b72d6a811bdbeefdbcef3b64edb3bbf6d3bc6af6f3b4edb3dbee6ceed3bc4edb3bbeefbb66aeecbba2edabbbfeffb46cdd350ceeebbb2eea91bebfdff70fafebfed91b4cfafeffdc3fb646d3293fbfafebfed91b4cfaf93b3f7fdc11bc46d33abeafab6eefafedc3b70eed91b44ceafbbebfb70eed91b44ceceed1b4caedfb7edf3b7c026d09baaeefbb46f33bbaeec9baa6eef3bcaee83b60ed1927b9ee7b9ed93abbeeebbb21ea9bbbeed3bcceecbbaa09c02766feffb41f33bbaeec87aabdef76edebb721eaa7704edd35c2d69bb74d70b5a09d8270649de7749ddbb74d70b5a6edf37cade8376605c017440befbbadeffbcfef2af7edeb77fdf3f7cafddf5bddf50cc6d6bb7ddf77eddbf7c21e82bf7c7d72813bbaeeb76d535c04eeeb3bbeefbbaaeef3bbca6f6fdbeaef3b64edb3bbeed3b6caeecbba2edabfbcdd350ceeebbb2eea91bebfafbf77d411bc46d33abeaf3abeedfb7046d32bbbeef3bbc26d09baaeefb7edc11b446f33bbaeec9baa6eefbb4ef33bb2eea83b40ed992fbeeebbb21eaabbeeebbb21ea9bbb6d53bcceecbbaa09c02766eddb541f33b7edf087aaedd35c2d6827009d993b76d517cc6d497aaadeb7a0dd9817005d103bb5ed5bf6ddb704ed43bbceeed6bbbdeb76bd535604ed7bb5aceefbbceced775dd7b566fd73b56aed6bbeb2ebbbb72e9cbccaeefdbf77d50e6ed6bbb8efa3b6eeefdbf57bbba8ef9b3bb4ed93bcc6d5bbc2ee8bb6afdff78dfb9b5acdd37cc6dcb7aaed635e4d70b5a046edfedebfadea4ed43b586fa1b4eedfedeb6a1fe4ed433b5eef91b446f33b5ed6bbeeeedbbcc26e89b4aeffbf87fbbbf47f31b56df09f427ea9b5edd17cc6d497aa066d7bb4ef31b56ef0bbaa0ed83b464feffdefed07cceeebde6f72bbbad79b5c21c087aaeefbdeeed07cceeebbe6ef087021ea9bbbed7bbb4ef31b52eea827009d9bb7ed79b541f33b5ad79b5c21c087aaedfb5e4d70b5a66d535c2d6827609c191b5edd17cc6d497aa6d535c2d68376605c017440e,by decide +kernel⟩
def w372 := halfBox w370 7 true
def w373 := halfBox w372 8 false
def w374 := halfBox w373 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r374 : Block w374 :=
  ⟨24,0x5f76ffb56ddb76dc0391b7caddf7ddd775ad599375cead6b7ebdebab75dd7b75cfd6b5abd6b83b56fdb746df1bbed52b5a0eeefb54ad7ab5aefba99bb6ed3dbf6dfb47ed13dbc77ddf6fea9ff7fe3f667fd1ff44f77dd7fd1ff44cf77dd07fdff8fd99ff47fd13dd6febfd48fdb83ddf77dd7fd1033ddf741bbe942766e96abe5f9783fbfd427664ed6358eda3b6689dbbd5ed6be56f94303a3be66edbbced5bbaef7a502ee9a3be6aad6bbe2ee8bb6afd7b5aed69b76deab50aeea3b68efb919f7edd775dd97706ddbb5ced43abeffbff7007bfef7dff1487d3a9ff7fe1f447fd9ff66fb7ed7fd9ff66cfd7edfd41f7687d21fe40efbff7e7d39700effbf27d11beffbff7fc79fae7d13abbfedc1bef67eb91e27d13effbfbf667d2b1bfefc9f446ed79727d103f5fc53f1efc61f44ec5a1f4eee7fb7e5d397ae7d3b5ec7b95aed72b1e65e9b76a4529d4eee5e95e027d2a93b5fd7f54e5795aa407ddb7ad6b5eaad42b50aad421be86d3bb5fbfedfd7edfdc21fe40efbfbfe7d1b9fafb7bd6e76bb50ef5b914eaed7b54047ddb76df29b70ed421be86d3b377ddf3750ddeb5a56bb75cad5ab50ad5ab50ead6bbee26e89b4a6ddb7cef61fe4ed7b5e0ad6b1e26d09baa66dfb50ed6bbea0ed03b6647efbbed7bd0eaf7a9bbcdeeb5ead7887a21c29bb6ee9bbcaeeb5eaef887021ea99bb6ed1bb6ef2ab52eea827009d9b75edcb5a6edfb7a09d9bb721e82760dd6b56dd5b75dd7b3750ead695a8d5a07081fb9375ed5b756ad695a8d5a17ee05c017440,by decide +kernel⟩
def w375 := halfBox w373 7 true
def w376 := halfBox w375 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r376 : Block w376 :=
  ⟨10,0x15ed7b5ed7b64c6eebbad6bd0eaf7aabbad7abbe21e8870a66edbba6ed2bbad7ab5eaad4bbaa09c02766dd6b52d69ab5ede82766ddeb7621e82760ad6f5aad5ab509d9bab5a56a35681fa070e4ddef5edd7ab58d78b5a6ad635e6de8376605c01744,by decide +kernel⟩
def w377 := halfBox w375 1 true
def w378 := halfBox w377 3 false
def w379 := halfBox w378 4 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r379 : Block w379 :=
  ⟨6,0x1ad6b58efb9bba0ed83b4,by decide +kernel⟩
def w380 := halfBox w378 4 true
def w381 := halfBox w380 4 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r381 : Block w381 :=
  ⟨6,0x16ddbf4ad7b5e0ad6bd4ac7ab50aad6b1e26e89b4a,by decide +kernel⟩
def w382 := halfBox w380 4 true
def w383 := halfBox w382 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r383 : Block w383 :=
  ⟨7,0x15dd7705dd9775dd8375ad7ab5e026e89b4,by decide +kernel⟩
def w384 := halfBox w382 6 true
def w385 := halfBox w384 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r385 : Block w385 :=
  ⟨8,0x5f77dc1775dc1776ad42ab5086fa1b4,by decide +kernel⟩
def w386 := halfBox w384 8 true
def w387 := halfBox w386 3 false
def w388 := halfBox w387 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r388 : Block w388 :=
  ⟨7,0x6b5dd6b5e4fd6f5e7dda95a05d01704,by decide +kernel⟩
def w389 := halfBox w387 1 true
def w390 := halfBox w389 6 false
def w391 := halfBox w390 8 false
def w392 := halfBox w391 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r392 : Block w392 :=
  ⟨13,0x577bddf7bd6baf5e7df1776bd4295a4a5697765dda9765c291e65c395c6dda95465ea17e25e89f44,by decide +kernel⟩
def w393 := halfBox w391 1 true
def w394 := halfBox w393 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r394 : Block w394 :=
  ⟨25,0x5f75dd777dd77ddf775ddf7c7df197a5dc3baf1e4ac5dd97704a5dd97705dc3effbff7007bdef7bdf7fc7f1e4607bdef7dff1460cfbff1e453b29f7fdff1efc791a4fc5bf1e40edbf6fddc36fcdfdb9f4e7bdf7fbdeffc5baf1e407bf3efffdb9f47beefbbfaaf77dd9f7007fdf706a453af1a452914ea7bfeffbfff6e7d3af1a452914eaca7e97067d291ea7ddf707df97e4792f1e65e9297a47a83ef7df9740fc7914ee7f970a47ab17fdff71edc7917f6fff9fafc691aec5ddf765eb177006a453bf77dd9747df3997a5dd9770e5e91e40abc61f4e45ddffdfd7f5dc2914ea5fd9775dd97700ac791befffff1e6e7f91eae7d391e67ea1fe27d13effdfeffc7f14efc593914e7ddf70bc61f4487d39f7fdff7fdff77dd9f70fdff1ee4693abbf17ddbf14bc7a17ee47dc3effbff70fc7b914ee7d9fa65c19f465c2a91e46dfbfeff9f4ec7bab1e46ddb765d10199f4ac5fdff67e89f446fd9bf665dd77a5d291e45dd97705dd770e5f9765c1974ea47997a4c5dd9775dd8295a5dda9da54109f4a,by decide +kernel⟩
def w395 := halfBox w393 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r395 : Block w395 :=
  ⟨26,0x15dd770bbeefbbeefbfd983aefbbeefbfd9816fbbeff66bbeefbbfa977bdeefbbfaefa47a92ffbdc19183a96f5fd7fbc52f14bc7919ef7bdef7deefbc6914ebc7901f7bbef1a453af1e4caa5bd7765dc2efbbeefbdd82af1ea45291e45bd7765dc2efbbeefbdd82af1ea45291e4ca5dd77bc52f14460e5bd7fa7d196f5dd97705dda97a5d29f440a7e970a7d296f5bd7765dc017f5dc1a914eafbdef7beef7fd983aefbbeefbfd982efbbeff66bbeefbbfa977bdeefbbfaefa47a92ffbdc19183a9ef7bdf77def144605bd6f7bd6f5deefa47a91e40bbeefbbfbaf1a453b29817fbc6f14465bd7705dd9770bbeefbbef760abc7a914a4791777beef5def14eabc7917765dc2efbbeefbdd82af1ea45291e4c5def1bc51182bb6fdfda9f4bbeefbbeefaea5deefa5e917765dc017f5dc1a9fa5c29f44ea7e97067d296f5dd6f5bd7705fd9a91ea7e901775bd7765dc291ea5e917765dc017f5dc1a914eac5deefbbeefbdeefbbef7604aeebbe97a5d2af7bbe97aa5c1297a5d2baaf7bc7af1bc512f7a5eaf1e5dc1776a452af1eea5e91eafbdefbbdf7bbeef7dd813abaefa5e974abdeefa5ea9704a5e974aea7bdf7bc69144abde97a5dc1776bc7a914abc7ba97a47ab1777def7abc7a97a45dc1776645dd77bddf7bc539f7c7dd9f70a5e91ea45dda97a45dd802f187d3a9da542917f5fd97f65dc1aefbbeefbbef187d3983aefbbeefebbeefbde9740ea6bbdf7a5d1a9765d0297a0fbfeffbeefbdd9740eafbf1befe5c397a0cbbeefa46baefbdc2f76bc799efbbe91eabbef70bddaf1e6cbbeefbbea91eea5d9740a5eaf760a45382efbfdaff67deefbde9f4abfd92f70bfd9f700bc6f14ebfd9a9fa7e97065c0391ca7d291e67e99f487f929fa7e9fea47ba97a5d19700a7ea9f427d2a91e67ea1fe27e89f445dd7765dc1770fbdef7bdef7fd983befbbeefbfd9aefbbeefea7def7fbeefebbe91ea4bfef706460e7bdef7bdefbbeefebc6914ea60a7fef1bc5119f7bbef1ea45291e47deef7def14ebc791f767dc2efbbef760a45291ea47929f7bc6f144607bdffbc6f14467bdef7dd9f70bbeefbdd8291ea45291e4a7def1bc511833a9effbfeffbfefffd9839ef7fdffbc511ff667bdef7dd9f70fbeefbc5ba91ea45291e4a7def1bc51181ef7bdff667bdef7dfefe47a91e40a7def1bc511833ab36fdde9f40dbeefbbeefaae5def7a5ea974405fd7706a7e97067d129fa7fabb6fdbf6fdddb7700dfdb9fe5c19f467e929fa7fabb16f5bd7f665dd6fbbeefbbfba97a05deefbc7a9fa45dc17f66405bd7705fda914ea7d770a7d291ea5bd7f5beefa7e9feac5fd917f665dd776bbeefbbfaf16ea7e91ea40bc5776bc52914ea7e970a7d291eac5dd775dd9770a5e970a479297aa47a97a407beefbbeefbbfaa9f4ea5feefbbfa9fa7fa917f665dd7765dc1776bbeefbbfaf16ea7e91ea40bc5776bc52914ea7e97067d291ea7bfefbbeef7fda914eebc6914eadbf770dfda9f4bbeefbbfaaf75dd977005fd7706a453af1a452914eaa7e97067d291eac5def77dd9f70a5d970a479297aa47997a40c5fd7f5ff7fdc7b71e4c5fdb17706a453a977fbdef7ddefbc5929efcbc7bbeffbef7bbe97aa5c13a9765d2b9f7a5e9f707ddaf1ebc7a914ea7bfefe5e9f77dd974abc7a914eaca5e91ea45dd777dff765eaaf1e65e9119777ddf77df197a465e9177600bc61f4ea76950a45dd7f5fdffdfe91ea5dc0117f6a7eab1e45fd97706fbfeffbfeffc79befcfbd97065e9f760e45383effbdf700fc7f14e7fd9b914e7f9fa47bb9765d019f4a7e89f4aa4799fa87f89fa27d1317f5fc9f445fd97f66,by decide +kernel⟩
theorem r393 : Covered w393 := .cut w393 7 r394.cover r395.cover
theorem r391 : Covered w391 := .cut w391 1 r392.cover r393
def w396 := halfBox w390 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r396 : Block w396 :=
  ⟨22,0x76fdbf6f5df6fdfd89f427e918377dbf6fdddb7700dfd7706a7e93effbfff67fdb9f46fbeeffbeefa7df974e5d3efca5d974a60efbf3ef7dc39f4bbef70bfd9f70e7f97067e93bef7dc39f4cfdfff67d119829fa5e974027d299fa27d09fa4edbf77dbf6fddc029fa4dfdbeffbfefffd9839fa67e89f427e93b397f5fc9f445fd97f66ddd776e5d97465e897a27d13775dda97400dbf6fdbf6fddfef67e89fa460dbf6fddfef67e89fa460cee5ff7f27d117f65fd9b775ddb9725e89f44dde97400c,by decide +kernel⟩
theorem r390 : Covered w390 := .cut w390 8 r391 r396.cover
def w397 := halfBox w389 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r397 : Block w397 :=
  ⟨28,0x5effbfeffbfeffbdf7fbfeffbdf7fbfefe5c2befc40ffff706ee7d2befc460eafbf3a9ff7bfef7ffefffd9f4afbf13a91ff67fd9bf7fbfeffbfeffbfef7dfef7dc103befc6efbfeffbfefe5c3914eafbf3effbdf7fbf91e46e7df97465c9f44afbdf7e5d39f4ac6efbf97a7dd9974e5e82beffbf970acea7dfeffbff7fbfef87fbbefcfdc39fa4ea47fd9ff664fdff77dc3f7fddf7fdd1bf70ee5ea9001ef7bdef7ddef7fda1f487f9181f77bdef7dd9f7007fdf706bc791ef7bdef7beef7fef1487d3a91ea0a7bf1ff7fef144bc7999ef7beef7bdef7deef85f902a1f4e67beef7beef7bdf7685d39efc7deefa47a17e4607bdef7ddef65e91832174eafbfeffdd9765d1029ef7dfefe47902efbdc1f76a452b9f7bc6f1447dda174efbfeffbdf76e452b9f77def1447dda174ec60bc617487d3a9ef7bfef7bdefc7bdf77dd81f76685d3af185d2174e0ac7bdf7fbff185d3befc85f903effbdf7fbff76e7d1029ef7dff187d101f77def144a452b9f7bc521f4efbfef7dff14e452b9f7bc521f4ec7dfef7dd9f707ddaf1ea45217e40abc61f4efbff187d3bef7dff7fc7b914407dff1487d3aaf187d3b1f7bc6f14466087d21fe4a7bdf77bdef7dc02f1e47fd9ef7bdff667bdef7bdeffbfef7dda174efbf291ea60afbff187d3befcbc61f4e7dff14bc799821f487f92b29ff7fe1f447fd9ff667ddf767bdef7dd99ef7bdef7dfef7df97a085fa17e467bdf7fbe17e85f91b281f7fbdf7685fa17e47dc1f7667bdefc7bf1f7fbdef7dc39147dda174efbf217e467de17485d3beffbef765d1974ae7ddef65d974a85f91f765d1974a85d39ef7dd97465d1974ac7de9765d217e46bc617485d39f765d19740a7bdf7fbe17e85f91bef7df97467bdf765d29f7685d3af185d2174e7dd97465d02b1f77dff785d11f7685fa17e47dd99ef7dd9765e919ef7dd9746c7dd97465d01f765d97c465d29f7665d97aa0a7bdefc7bf1ef7dc1f766fbdeffbf970a7dda174ebc617485d3bef7bf91aec7dfefe5ea17e85f91f7667bdf767dd997465d97065f29f7665e82b29f7687d21fe47ddf767ddf77dd9f747df1f7c7dc1f707dd97465d197c65e9970aa7dd9f7685d217e400efbfef7fd9bf7fbfef7fd9ff66fdff700407bdef7bdef7dfeffc7a1f487f9181ef7bdf7fbf91e87f91832a9ff7fe1f447fd9ff667ddf76fb7effbfef7dd9b970afbff1685fa17e85fa17eefbfedfc5bb29f7687d21fe47ddf7fd795aa7dd9f7685d217e400ec,by decide +kernel⟩
theorem r389 : Covered w389 := .cut w389 6 r390 r397.cover
theorem r387 : Covered w387 := .cut w387 1 r388.cover r389
def w398 := halfBox w386 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r398 : Block w398 :=
  ⟨5,0x5775dc17765dd7760dd6b5e0,by decide +kernel⟩
theorem r386 : Covered w386 := .cut w386 3 r387 r398.cover
theorem r384 : Covered w384 := .cut w384 8 r385.cover r386
theorem r382 : Covered w382 := .cut w382 6 r383.cover r384
theorem r380 : Covered w380 := .cut w380 4 r381.cover r382
theorem r378 : Covered w378 := .cut w378 4 r379.cover r380
def w399 := halfBox w377 3 true
def w400 := halfBox w399 4 false
def w401 := halfBox w400 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r401 : Block w401 :=
  ⟨6,0x16ddf76ad6b7ea6deab5bd5a35ead68b5a0,by decide +kernel⟩
def w402 := halfBox w400 3 true
def w403 := halfBox w402 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r403 : Block w403 :=
  ⟨3,0x5bb6ed0bb6,by decide +kernel⟩
def w404 := halfBox w402 6 true
def w405 := halfBox w404 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r405 : Block w405 :=
  ⟨6,0x16edbba6ed2b5a8efa3b6,by decide +kernel⟩
def w406 := halfBox w404 8 true
def w407 := halfBox w406 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r407 : Block w407 :=
  ⟨8,0x6bbad7abbaf6b50eafebde6fd2a502ed8bba66,by decide +kernel⟩
def w408 := halfBox w406 6 true
def w409 := halfBox w408 4 false
def w410 := halfBox w409 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r410 : Block w410 :=
  ⟨17,0x1f7fdf7fd13df6ffdfefe9a9fffffdff7fbfaa667fd1ff440f6fbbe942766e96abfbfec27667ed1fb44077dbf77dbfa6a7fdff8fd99ff47fd11dff77dd7ffdd89f9939bf8f5a276e0f75dff741ff48fdbb1bff7fdf8ffa3fe8ffbbdd6ffdd8ff99bf44e9fa589fba83ddf77a5a0c6fdbfc6fd3a50a8fda3fe6a7fffd8ffa3f667fd1ff4406efdbf77a50af77ddf943a5a0e67edbba4f77e508979e7009d9ba5f95827606efa509d99bbe95aabddf6fddefd51e7606efa509d9ba5aaf97a5a09d833f5fd5bba09d991bb6ee9bb46eea358eda3b668d52276e0e,by decide +kernel⟩
def w411 := halfBox w409 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r411 : Block w411 :=
  ⟨27,0x177dbff7fbfa6a7fddff7fbfaa67fd1ff44f7fdff7fdffffdff7fdff7dbff7fdfe9e83dfc6af7f3ffefe93be760a64e0f7f3bbff7fdff7fdff7fdf6ffdf6fe9a83bdfc4ef7fdff7fdfe9ea276e0f7f3dff7dbff7e27e64e6ffa7669c27660f7dbfe9dbe760c4ef7fa706fd1a76e9c283dff7fa7a0ceefdbfae9c29abfffffdff7fff79d83bdfeffdff7e3feef7f3bfaf9c1bbbfaa667fd1ff440f6fdbfefdbfed027609c193bbf6fdbeed3bbaa6fed3dbf6fdbf77a5f9d82760f6f13dff741bfe9dba76f7f3a769d813a709d82bdbf7fa50aceaf6fddf943bdbcf6ffb4eeebfb46eebe7e9e9e7009c1bdbf7dbfe9daba509d83b2bfbfede7664479c02766eefe5609d83bdbf6ffbf6ffbf9591e7009d827064eceeefa769d9a7009c027666efa56aafedfb6ee82766fed3fb44077dbf77ddf6fd11dfc6fdbf4a8fda3fe6a7fdff8fd99ff47fd11df7fddf7fd23f68ff991bf77ddf6fd1bfaa7fdbfa48f799df77ddff75df77dbff763fe6af7702276e477fdd77fdd77dbf489db9bff7625e89f992bddf77b2276e0f7fdfefda769d9a81df6ffdf89f9abddef69bf489d839bf8f63f666fd2276ef7fdff77dd00e6fdbf8fd99bf489dbb12a3d89da276e077fdff77ddf75bf44a89dba3d89da276e0ca77ddf77fdd7fe3f689dbbddc8978281df6ffdf8fe3f6ef7f23fe6af7fdf7fe3f89d9901df7fe3f646fdbf8fd9a2760e6fe3f689dbbdff7fdd0e6fe3f689dbb1bff7dbf46fe9bf48ffa27689f9a823f8fdbbdf8f63f6ef7dbfefe3fe89d9a9bf8fda276e08fe3f6eca7fe3d8fd991227689f981df77f1bf77ddf6fe9bf4a8f799ff477fddf7627e89fbabddf7fdfef6276e0f773fdef692a3f8fdb9227689f9831bf6fe9df77ddf6ffdf6ffa70a8ffa3fe6477dbff7e3fe8ff993281bff7dbf48ffa3fe66fe9bf4477ddfc77f1bff7ddf6fea2766fd2276ef7f227e646fe27689dbbdff7fbd69d9a760e6fddf69da76089f99bf69d9a76089dbbdd6ffdd89f9bbd69d82276ec6ffa569da27e648f627689db9bf69d9a76a077dbff7e27e89f993df6ffa76477fa506fd2276e6fda7669daa3d89da276e0c6fdbf8fe27666fd23fe8ff99bf4477dbf69da706477dbf69d931bf69d9a76a6fda769f19a7606fd1a769c0281df77f1dfc77dbf46fe9bf44f77dde9683bd89da27689fa27e89fbbddf7627eec6ffdfe9c23fe8ff99bf4477dbf46fd1a766fda7669d81bf469c2831bf6fd1bf66ff1bfa6ff1bfa6fda7669d9a7c69e9a7006fd2a3f68ff9a9ff6fe9ff6fea3f667fd1ff4406edbbaf77ddf77fd44ef77ddff511dbf77ddf77829fbf77bdf77ddef7625e06a7effd6eea919381db77ddf6ffdd8f63d6e8f79a81db6ed1bbaf77ddf77bd4a08f7a256897983dd6fe3d68f5b9db6ed1bbaf77dd8978225e60ca7ee3d8f5a3d664e76fdb6eebe5676dbb46eeba5f959bbdbef7a50f95bb29fbf97e5e96be56e64f97a5af9581db76dbb46eea9fb4895b83ddf6fdde076ddb6efddf7423de6af75bb8f5a3d6eca7effd8f7a3d68f7993bdbf75fb4f95bbe5076ddb6ee9bb4a7ed2256e0c6efddf77ddef7ddf77bd4a60ef773bdde97a560ef7dde943a5a6f773a5e958383bd8f7a3d8f599bb6ef1bba6ed1bba6ed22560ef63d8f59bbd8f7a2560c8f7bba589783ddf77dde0f77bd895823deee97a5e0c6edbba6ef1bb446edbbef5a708f799bb466ee9bb4a941bb4a6a8f63b6eb96a5a066edbbaf77ddf9403ddf77ddf74381db76dbb4a7ed2256f9403bdbf77ddf9403b1bbf77dd8f7bbbdef63deeaef7bd8f7b93a506a8f63b6ef9625e06c7edfb47ef1bba46edbba6ee9bb4a7edbba4f77ddf77dd8f6276ef77293bddcf77dff77bddf77bde95ab83ddc4f75bfe9593a569daba50af77dd8943bddcf77bdaef523de4f77ddf74225eef773a569daba50ef52a256ef77dde9c2bddf77a5ae942bb2bddff53ff46ffddef7e760f773fd46f773bdaff51bfaa8f63f6eff513e7f97a7a69eaa27689f9e7079da27e6f77ddf75bfe95abddcafffe589f99133e5f9625e897bbe5ce97a5669eba5caf943e5609d81fb7ed13a569e9a7669eaa25e894227e09c027660e,by decide +kernel⟩
theorem r409 : Covered w409 := .cut w409 7 r410.cover r411.cover
def w412 := halfBox w408 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r412 : Block w412 :=
  ⟨3,0x5bb6ee9bb4,by decide +kernel⟩
theorem r408 : Covered w408 := .cut w408 4 r409 r412.cover
theorem r406 : Covered w406 := .cut w406 6 r407.cover r408
theorem r404 : Covered w404 := .cut w404 8 r405.cover r406
theorem r402 : Covered w402 := .cut w402 6 r403.cover r404
theorem r400 : Covered w400 := .cut w400 3 r401.cover r402
def w413 := halfBox w399 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r413 : Block w413 :=
  ⟨8,0x15fd7b5ed7b5ed9301775dc375ad6b5bd6abaf5fd7ab5abd6b811bbaf6bdaffbab50aaefbbaad7abbea6deb5ad6b7eeaadfb7aadfab7eaad6b5ed7bab5aad4b5aa046,by decide +kernel⟩
theorem r399 : Covered w399 := .cut w399 4 r400 r413.cover
theorem r377 : Covered w377 := .cut w377 3 r378 r399
theorem r375 : Covered w375 := .cut w375 1 r376.cover r377
theorem r373 : Covered w373 := .cut w373 7 r374.cover r375
def w414 := halfBox w372 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r414 : Block w414 :=
  ⟨18,0x1defbbedfb7046defdbeefbb6a2ee9b7b46defebdbf77e5d0289ba4eedb7b64def7b09d9b774ddc17440def7b4eefb7edf77edfbbedd2bb7a60046eefbbad6f5bded37b44f6ffbf7ffb09d81bfb4fed12bbeecbba6aef6fdff6fdb7ed103bbbeedab1bbb2edab77edff76ede83bba46ddf770daf6bdedb7b66faffbfbff704fedbfb66dbf6fcddf9725e89f440dd69540aefafeffdff740edaf6bdedb7b66dbf6fcddf9727d139700dd79740eac4ddf77026d2b7beefbbaeee99b7b64defbb6def7b409d9b77edfbbedd2bb7a6def77464ddfb76ddd817005d103bbbdef7b4eefbb46aeefdbeee8bba6fefbbaeee91bebeefafe5c12babcddf77026d2bbbeee9b7b64defbb6eec2766ddfb7ede9bb709d99377eddb77605c017440eef7bddf7704eefb7edc11abdbeefbb6aeecbb6afefbbaeee91bebeefefebdb9fae5c12b77ddc09b4aeefbba6eec3b664defbb6eefbba09d9b77edfb7a6edfb7a09d99377eddb77605c017440ec,by decide +kernel⟩
theorem r372 : Covered w372 := .cut w372 8 r373 r414.cover
theorem r370 : Covered w370 := .cut w370 7 r371.cover r372
def w415 := halfBox w369 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r415 : Block w415 :=
  ⟨28,0x7cb7edf77dff56047efdb77ddb76dfb440e8ef99fb467efeb7bdf77dd03a1be47ed9fb647edfb09d99f747dc17440fd5f77fdf746fd5fbfd5183bdbfd7ddf773d5f57bd5c06e7edfb48edb9f7fd7f5e046fbfedefb73f507ddf7086d39f7ff61fe4fd419fb647edfb67edfb409d9bf7fd7bf5e4fd7f5e05c017440c7edfb67edf7fd7f57dff50ad6ab8191f77fdf746fd5fbfd5f7fd4191839fb7ed1db76dfb47ed13db7efdf7ec276067ed1fb4477ddfc77ddfc7fdff8fd99ff47fd101db76ddbc7ed1dff75fff95913e508979e7089f8276676ddbc7ed0276076dfbf7625e79c227e09c027664ca7edfb09d99fb47ed103abdbf7fdbf6dfb440a76ddb7ed1fb4477ddfc77ddfc7fdff8fd99ff47fd101db76dfbf6e25e8ef82766476dfbf9627e64ca7edfb09d99fb47ed102bb19fb7ed23b6e7ddfbfd50119f77dc1eb7adfb67ed9beffbff700fd41ef7bf1f77bdf707dda1f487f902f5fd617e40eafbdef7bdf7007bdefc7dfed7dda1f487f902bbf5fd50311f77dc21b4e7edf77fd1f70667ed91fb7ed9fb7ed02766fd7f70fd7f5eefd791f77dd9f7605c017440fd5f77fdf746fd5fb7ed3f5460ef6ff5f77dd7fd1ff44f773dd7ed1fb4f95be50f5701b9fb7ed1fb48efa3b6e7dff5fd7811bf5fbfedfb5ff67fd9bedcefd411f77dc21b4e7dffd87f93f5067fdf70647edfb7ed19fb7ed1fb409c02766fdff5efd793f5fd7817005d1032bafbbeef7beef74064befdbb7edbb6efb440c4ef1afb46befebbbef7bdd0311bc4bedafb64beefb09d9af74bdc17440f2efbbedafbbdefbbdef704ceff7cdd9381932fbbedafbbdef7bddaf7beef74cdf935c604d701933dbbef3bef6fdbaf6fb3b4edb1b2fbbed13b6cbdefbbdef704046faef7bdc2ebbaefb6bed9bebfbff70fdc3fb646d33932f7bdc11b4cbeef7bfd2f7066bed92fbbedafbbed02766bdff7bdef7cdf9b135c6beef7464bdef76bdd817005d103bcbbeefb6beef7beef7bdc13b7eddb5c0a064cbeefb6beef7bdef76bdefbbdd1b5a4d718135c064cf6efbbed2dbb6efb4bed13dbcef3b64edb29b2fbbed13b6cbdefbbdef704046faef7bdc2ebbaefb6bed9bebfbff70fdc3fb646d32932f7bdc11b4cbeef7bfd2f7066bed92fbbedafbbed02766bdff7beef746d6b135c6beef7464bdef76bdd817005d103cbf2fcbf2fcbaf2fbcbaccf2fbcbaf2fbcbf2fab2fbbeefb46bdef70bdef7bdeb7adfa9af7beef74cdf99b5a4d70135c064bef3b6bed2f74d4113bc4ad9af7bdc2f7bdd35006bdef70646f11b44beefbbed1af74d592fbcedafb44d502766bdef76bdd8174441f10700ceafd7f5fd7356c6fd5f77fdffff43ffc8ff99f77ddf70fdf237e646fd7f5e0efdf35cdf9b350cebdf37bfef74cdd37c6c6fd7bf5fdfbafbcef3b4d731af5cd535c64fd7bf5e0cf6fddf543b3bcefdfc9413bc66cd7ddcf732506ecfd735c8efa3b6ecd73be4ef13b6cfd7f7cdf237eecdd37ccfd635e4d7011bf5fb7effbff70ffd91f4cfb7edfd43fd647d33b3f5fd5013f586fa1b4efd7f1e46f11b4c3dcf743dc1f77deb37ccdd17cc7df37ccdd17cc3dd01bfdcf5a1fe47f1335cd617eecd517cc063dcf743dc3f58d7935c00ed83b4643ecfb3ecfb64afeffd81fbb3bcd73d0ecf7b33bcd7b3be41c107cc6fd73bcd7b3f58efbb354ef3027009d9bf7fd7bf5ecd5f54d7031f54d59356fd7907c41c313f5bd79f5ccd635e4d71bf58d7935c0dd9817005d103f5fd5f77fdffff423fe67ddf77dc3f7c8df991bf5fd783bf7fd433af5bd6b3bceeff4d413b6cccd6f7cdd9350c46fd7356efd7cbeecf57d5afd63b68efbbdbf57bd5afd63be8edbb335cef93bc4edb3f5fd63beecd73be4ef311bedfd43f586fa1b4efdfeffb7a1fe4fd433f5fd6bf1e46f11b4c7dff7ccd737e45f31f77dc3f7ccdd17cc6ff61fe47f13f5fd617eecd517cc06fd7f58efbb35cef93bcc0ed83b4647effbcfd7f5a41c107ccfeffd81fbbfbff7bfbeccef35ecef907041f31bfbfd7bf58efbb354ef3027009d9bf7fd7bf5e7d53564d5b35e41c107cc4fd7f5ecd517cc05c017440aec,by decide +kernel⟩
theorem r369 : Covered w369 := .cut w369 6 r370 r415.cover
def w416 := halfBox w368 4 true
def w417 := halfBox w416 6 false
def w418 := halfBox w417 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r418 : Block w418 :=
  ⟨18,0x7ebfafebfaebebecabaeebebafbebacdaf6bedafbebcfaf2bebfafebfaebebecafafeba46f11b4cfafebcfaf09ba26d293ebfafebfaebebecafafeba41f1070cfafebcfaf087a21c2bebfad95cafafeba45f3397e5f397c25ea817405c103ebbaeebefafebaacdaf6befaf3ebcafafebfafebaa46d11bccfafebc26ea93ebfaffb6552907041f33ebfaf087aafafeb656917cce5f97c25ea817405c103a7b9edbebfaf3ebfafebfdff77d4032bebeedfb7eddb5c006cafddf50bdef76bddf545f12f767d507c00cbddf5baeebfaeaaf77d41b03bf7fafeba6d582b3ebfaf377dddb6bdafebcfaf3377ddff7c21e8182bebddf6bdafebccddf77fdf087a060aefaff7fadf560ccfaf293ebfaf3ebfafebfaeb397e5c39f4e5f97657002bebfafebfafab66caecafafebafaf976542a91bc46d3397e5c39765433ebc26e89b4a49ee7b6fafebfadf5cac7d507ccfadf5cfaf087a21c2afbeedb5ceef2bfbfef3fbc21e8870aeddb5c6d507ccfdff7cfdf087aa9dc1193ebfaf1f545f3397657195cae5f97ce5f097aa05d017040beffbfef2b7bfef3fbcabefbbeef2b7bfef3fbca6faef77d6fb7d7eba45f1302f77d6fb7d5f5a45f1303b3ebfaf3ebefdff7aeddbeb7d69b560cafaf77def9725e902bebddf7be5c97a40aefaf3f77d43293ebfafebafaebebfaeb91b446f33ebfaf3ebefbfefee5f970afafebe657195a654011bc46d32b97e5c3ebce5f970c26d09baa4beffbfef2bfbfef087aabefbbeef2bfbfef087aa6fadf541f33ebfaf3ebc21c087aabefbb6d72bfbfef087aaeddb541f33f7fdf087aa464faf97a7d595a45f3397e5f097aa05d017040e6faffbfb79504afadfb7bff5fd7813bede541ff7bfedbbf812f50bbeed0a542ebeaeaefafefe542b3ebbeeefbaeebbafebaa604fafebcecfafebfaf33ebeafaf6bcecfaf7bdbf6bdaf6bfaf31812b6ddb4375e5695a40efb7f5e5502ebebaebbebcfadebccafb7f50fb7f5086fbbebfbf950acfaf95fafa91b446f3395e56ebeefadebcc26e89b4a4fafedefb607eefaffb6552907041f33f5e553edbafbbebcfadebcc21e8870afd7f585fbbf545f3395a57995c25ea817405c103fb7efff7feffaebd42bbfbcbd7fbfef3fbeafef7bcecdd6f5befbbfbcfedfbccaeedfbefdffafebab50aeeef2f5eefbbeaeefbbcecdd6f5befbbfbcfedfbcca6fd7f57ddef7dc3f7cbdfbf5bd7af7ebdfaa9f77deb7aed43b7cac7a9bf5bd683f1ceefd6f7bd43f5ebd5bf5fd6ab3f5fafb6bcecfd777dd6954edd42b756fd73f5fd5aebabafbbf5faf9ebcca4fafeffb7b950afbfedfb7b566e542b95086d21beefafede47b950acfafebefafb95fafa91b446f3395e56ebeee57ebe7af309ba26d293fbfee07eefd507041f33fbbd79f5c21e8870aeefbb81fbbb541c107ccfeef5e7d7087a21c29bebfd7bf5e7d507ccfd6f5e7d7087a21c2bb7ed7bb5e6d507ccfd6f5e7d7087a21c299395e5617eee5517cce5695e657097aa05d0170406e,by decide +kernel⟩
def w419 := halfBox w417 7 true
def w420 := halfBox w419 8 false
def w421 := halfBox w420 4 false
def w422 := halfBox w421 7 false
def w423 := halfBox w422 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r423 : Block w423 :=
  ⟨11,0x5fb7ef7bdd77bdf783afdeaadef75ebd7887a21c29fb7ef7bdd77bdf783abdeaadef75ebd7887a21c29b75ddf7740dd7af581fbb75ddc375edd79936bdd7b77dd51bf5e56a95aebd695aa56a17ee05d01704,by decide +kernel⟩
def w424 := halfBox w422 1 true
def w425 := halfBox w424 3 false
def w426 := halfBox w425 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r426 : Block w426 :=
  ⟨18,0x1daf6bcdaf75dbe970a5409ba4eddf75066daf6bcdd79526e9377dd419b36f5bf6ddb7295e0edbf6ddb76d0db71bb36ddb73756a5783775dd7705dd9770dd775cdd5b295aedd41775dc375c66e5795ae56b295aa5e97ea57a950a55395c25e92950ea5695ea55295aa54297aa57a954a542ebee26e89b4,by decide +kernel⟩
def w427 := halfBox w425 6 true
def w428 := halfBox w427 6 false
def w429 := halfBox w428 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r429 : Block w429 :=
  ⟨13,0x1faff5e551b6bdd5b756e552b95ce553f5fd5b954e543f5fd53f56fd795a4fd7f5e5511b95ce543b75e5695e4dd5a954ae55395cebd6f5abd5a954a56a95085fa174e,by decide +kernel⟩
def w430 := halfBox w428 1 true
def w431 := halfBox w430 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r431 : Block w431 :=
  ⟨28,0x17bdefc7ddef7bdef7bf2ed0aa85f91f77def185d1217e4667bdef7dff585f919ef7dff146c6cbb6edbb42af5bb6eda542af56fb7217e4bd59816f5bd6f5bd6f5ddefbb695aaa5691831b6ddb71efbb6edaabb6bb016f5deed5beeda5682a95a45dd6f5dc17705dda95a4605bf6d5bdefbb6edbb7aaaeda0ec5dd7765dc16f7bf6d5bd6f5dc1b6ddb77566cebb577a552954aeadb695a553a95ea0db76dcdb41efbb56f5bf6d0bb7b16f5de95a579036d5bf6dc5ddb750a453977bc52954ec6abb6f5a552954a0a5bd77a551a954a542edea56a950aec46db76d0db7177dd775edd73756a569375c6bb6f5a552a95ae0c6db56fdb416fdb436dcdb5ef7bef5bb6f5bc51a9544aabb6bb75db5efdb6f1ee452aedae4c6db5efbb6edaabb6b81bbedfb4336ddb775fb695aa56939bedc0fb732edbd5aeda56af56a552950ae57295a05dd775dc16f5dc17765df6ddd5b750db71efbd577dd7291ea542af1a469291eaa56b93755ddf75df714bc7aa95a4e6c5ddf75dd776dd6f5a56bb2a95a57a90311775dd775dd97704c65df757def5abd6bb17760dd7757df75dd77144dd4375cdd59f7bd6a914eadd6f5ea552b93757dfb5ad7aab5ae6fd7f5e5693b56cdd43f5ccbd41775dd9770ad43b5c665bd6f7beedbb6edeaabb6b1aedbd6f5a552954a579181efbb6edbb6edea6abb6bedcbb6f5bd6954a55295e46fb7032f5bd7ab56bc52b566a54291ee5bd6f5bd6f7bf6dbb695aa56a954eaa5681b6ddb736d0c7be91aa56a91ea453b1aeda56a95a05bd6f5dd6f7beedaa56a91ec46bb56f5de9540a5529777beedaa5691b295a05dd6f5bd6f5dc19ef5dd770a452b31775dc1a91ea5691775def5a56931776a56819ef7bf16fdb56f7bf6ddb72edeaa5682914ec5bd775ddb6ddb7291ea479036d5bf6d0db73750e4539775dd9770a452914ec6bb5f76dd5776a55295eaa56a9540a7bd775dc177dc771e4dd4375e553291ea45291e4a7dd775dd770a451299f75de954a06a56954a57a950a56a954afb76ddb771edd771e6e453bede56b3755df714edd737566e54395e4792b95a57a95aa552b32edbd5af50bd5a95aa5681775dc1775dc17765dc375dd771e4dd5b32b56ad41af1a46a95aa47ab16a4539bede54395ae54395ae4691eee5732950a45217e4a87d21fe,by decide +kernel⟩
def w432 := halfBox w430 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r432 : Block w432 :=
  ⟨28,0x76fdbf6ffbf6fdbf397e5e82b819efdbd6f5bf6d5dd6fdb71775dc1916f5bd6f5bf6d0c66db6edea56a9540a56939b6ddb76ddb439b29565d09f440ea7bf6fdb76ddb436dc6eacfb76ddb775e55199740afb76ddb76dcedd775dd775cedd59395bb695aea56a954a5691abedfb7b6ddd6954edd5a954a0fb795aa56a1f44efb76de5436ddb43756e5519727d13ab03ef7ddef7bfed7bdf77bfedfb79f76046efb70293b77dbf6fdb777e5f97ae5e918391775dc17765dc16f5bd6fdb56fdb56f5ddefa56997aa5511a95ae0ec605bd7705dd96f5bd6f5ddef65d974a65e91b6d5bd777bd97a65e91b6ddb76d0ecec06db775fb597a65e9196f5dd7767bd97a65e9196fdb436dc5df9565e9183b6ddb775e5597a467bf95ae5683b016f5bd6f5ddef65d974a65ea91e465ddef7bd97aa65e91ef65e997aa4793019ef5bdef65d974ac5dd77665d01974a5ddf75dd974ac5dd97707bd97065e91a95a551974a0ea5695465d197aa579974a465df6d7bd6fdb436dcbb7aa95ae5dd7706a5693755df75a579295ae05ddbedfd5b95ae55395afb6edefd6f5e7dd9a95aa54295aa553a95a40db56fdb56f5ddef7bfedbb782977a552950a47bdef65c2a95aa451295a5529bb6ddb76dcdb43b03b6ddb577db76ddb76dcdb76dc06a56b91bb6dcdd5efe56b95ae56901775bd6f5dc19efdb76d05bd775dd97465e9016f5dd97706eac5de954a54197aa5dd770645dd770dd7177605bd6f5bdef65d97a65d2b181ef65d97065d197a65d2b1ef7bdef7dd9f7065d1974aa65d97a65c197465e9974a7bfed7dff14e4539974a65d97065d197a65d2b19ef65d97a65c1974e571974ae5695ea0a56939b6ddd79565e91b6ddb436dcdd5b750dd5b95e55295a4a56b8313a9777bdf76dbf7765dd7705dd7765dc1ef7bf19765e997c65c1974a65d97465ea91775dd97707bdefc65d97465c391ca47aa914a46a91e4e5ddf765d197a65e90375dd717767bf95a65e93ede55974acdd795405ddf77dd97aa65e91777dd7765d2b177605df75c0fb791ae47b95aa4793b17765d395c65ea95ea5529775ddef7bf197a65e91777dd97a65e919f75dd974a65e81775dd9770a47a914e7dd9765d2997ac65e91777dd9765f2997a4a568193a9f7ddd775dd777dd97ae57197aa47917765dd7760a56913a9b777dd775df75ce5695e4a5692b9776046fbdef7bfed7bf91aefb703914a87d3b6fdbf970e7d3bede56b91e65eb91465ea91ea5429d4e27d29effbfeffbf97ae5d039ef7bdefc7bf1efc7dff147ddbf1e6e452bede568391e46a17eee45399f4ae5f974e5c197ae7d39565eb95465c391ee56a91e65ea914a75389f4a64fb777dbf6fe5f97a0e4dd775cdd5b6ddb436ddb7375db5efdd775cdd5b9565e997a4aa56bb755dd993ede55974aa56936ddb76d0dd59efe56997a4ec6db76dcdd7ede56997a460edb76ddb76ddb736d0edb7375e5501bb1375fd7954e56b95a40eadd7f5dd775cdd5b97fd5f76e56b95e4793950ee569291beffb7ed0ee5795465e99f427d293377fb775e552b7564dd5bede5c9f4afbfefe5eb914ee5439727d29b9504dd7f5fb7edfb795aee54293f56dd7756a552b7564fb7edee54395aa56a1f44efb777e5d19727d12b75fb795a4dd5b9565ea1f44edd795e56939540c06efbfefe5f9f4a6fb76ddd7b566e57395e56b9544e54395e7509f44aec,by decide +kernel⟩
theorem r430 : Covered w430 := .cut w430 8 r431.cover r432.cover
theorem r428 : Covered w428 := .cut w428 1 r429.cover r430
def w433 := halfBox w427 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r433 : Block w433 :=
  ⟨9,0x7eb7bfed0fd7f5e0e7adebc7bdefc7dd9ebbd6af560686fa1b4efb7f507bdef7dd9bedcfd7f5fd5a174e086fa1b4ec,by decide +kernel⟩
theorem r427 : Covered w427 := .cut w427 6 r428 r433.cover
theorem r425 : Covered w425 := .cut w425 6 r426.cover r427
def w434 := halfBox w424 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r434 : Block w434 :=
  ⟨19,0x1fd77bdd7b75fd775dd56f5ddb6dcdd4392977dd4375c6dd4392b7bdd7b75dd7755bd776db73750ea569177dd4375c6dd4392b75dd775dd7393375dd775dd593b75c65fd7f5fdff7fefd0abf6ffea40c7ddef5fd6f5bf6dbb6f50ec5df75bd7b1aede0bc7929f75fd775dd7705ddb2f1e4a65ddf7bd6f5bd592f5ebc7a91777def5bdfa91af5bd6f54a007bd7f5bf6d0fb7136d05fdefbb6aeda4bb7aed0ebfef14edf775dd5bf5c4bf6f5bd7af564bd7baffbc539a9f7dd6f5ebd6f7eea0fd7f5fb7f56bb6ed0bd5baf50ea7bdf70bd6f56bdfaf7eaeccabb6ed0bd42f56bd7af7abdfa91f75fdffaf6bfeac5dd77bd401775dd770067df75fd73b56bd6f5ead5bab50ad6b7eadfbab12afdbd52f5ebdeaf7ea67eff5fd592f5bd6f54ad5aaaf5a0e,by decide +kernel⟩
theorem r424 : Covered w424 := .cut w424 3 r425 r434.cover
theorem r422 : Covered w422 := .cut w422 1 r423.cover r424
def w435 := halfBox w421 7 true
def w436 := halfBox w435 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r436 : Block w436 :=
  ⟨9,0x57b5edb75ddd7740bd775bd7aaf5aedd7b75ddc375bd7bb75e64daf75dd53b75dd51af5a56a95aebd695aa56a17ee05d01704,by decide +kernel⟩
def w437 := halfBox w435 1 true
def w438 := halfBox w437 3 false
def w439 := halfBox w438 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r439 : Block w439 :=
  ⟨18,0x76b5bf6fddda9740dd6954a5503b6bddf6fa5c1375a5503b77ddc375066dbf6bdaf756a553836bdd76fa5c295026e93b77ddc375066c5bd6f5bd6f5bd776a55295a0c6c5dd7705dda97a5fa95ea55097a465bd7765dd776a55016f5ddb750dd73756a5e95ea5413177dd71a95aa57a954a5682950ea5695ea55295aa54297aa57a954a542ebee26e89b4,by decide +kernel⟩
def w440 := halfBox w438 6 true
def w441 := halfBox w440 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r441 : Block w441 :=
  ⟨20,0x5eb7beed0bd6f540a5beedbb6ed0a5bd776bd695aa550295aa57a954a05bd6f5bd6f5dd6f7beeda56954aa56ab217e460c6bb6edbb42aedbd5977a551776a552950aa56a95ea552832f5bd6a954a56a9500a7bdefbb6ed0a07ddf7c7dc1af5bd6f5a85f901775bd6f5bd775de174460c85f9177bb6eda542af56a56a17e405dd7705bdefbb6edaa5bd7705dda954a07bdef7beed0bb42a96f5bd776bd4295aa56816f5dc17706a452b217e4bd6edbb6950abd5a17e4bd6954a0c5dd6f5dd97705def1a46a17445dd775de1744c5dd83217e4bd6b5a06ad69540a686fa1b4,by decide +kernel⟩
def w442 := halfBox w440 8 true
def w443 := halfBox w442 4 false
def w444 := halfBox w443 6 false
def w445 := halfBox w444 8 false
def w446 := halfBox w445 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r446 : Block w446 :=
  ⟨10,0x6f5dd775cad7aaf5bd6f54bd5a95abd59295aa5412954,by decide +kernel⟩
def w447 := halfBox w445 1 true
def w448 := halfBox w447 7 false
def w449 := halfBox w448 3 false
def w450 := halfBox w449 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r450 : Block w450 :=
  ⟨20,0x17bdefce5f97a7bfef7beed0e7bf1f77dc199746fb7397a5f9970a579974e572a95ae65d29ef7bf2eda54295aa569974aea56b97a47a17e25e89f44dbdefe55974aa5ea914e7bfedbb7997a65e9974aa56a1f4ecfbdf7fbf97a46fbf1ef7ddef7bf1f7647dd99765d129f77ddef65e919765d291bed7bdf767dd9974ace7bdf77bdefc7dd91f7665d9744bb6edaea7ddf785d2174467bdef7dd9974a7ddf785d217446ce5dd77665d97c65e9177665d2a95ae5e91e85f897a27d13efe5d9f4aa5c9f4afb79565d2a97aa4539ef7bdf767dd9974afb7edfb4217eec7dd97a65d1f7665d2a95a87d3b19ef7ddf7665d97a65f119ef7dd9746ce5deffb5effb6edea542bedce6fb71f77dd97447dd9bb95cbb6eda7dda954e57295ee65d2b97a57a95ea65d295a0fb7950e5f95eafd5f766e55395cbb6950a56af56a553a95aa56a9540,by decide +kernel⟩
def w451 := halfBox w449 1 true
def w452 := halfBox w451 4 false
def w453 := halfBox w452 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r453 : Block w453 :=
  ⟨23,0x5ef7bdef7bfed7df9185f921f4e0a607bf3effbf97007bf6f7bf6f5bd6f7bdef7ddef65e9199740c65bd9765e81775dc1997465d03a9effbdef7dd97465d29833914eafbdef7bdf7fbf91e4607bf3b6fddf9740fbf1efdbd777bd7765d1974a5dd9740465d97065d19744ea5dfef7df914e65d97065d1974a465dd7767dd97465e997440fbfeffbff707ddb9765d13abf7e5d97440cee7f91e4a6fbdeffbfeffbfef7ddbf70e453abb9f4a6c7bf977dd97465d974ae65d1974a7dd7765d299765d197a65d11befe5d97465d2b3f5e55395ae550039ef7bd6f5bd6f5bdf77bd97a465d318196f65d97a05dd770665d19740a7bdef7bd9707dd997465d28329ef7bdf7607bf1ef5ddef5dd97465d29ef7ddb291e45ddf765e91f7c5dd8297765ddf7c5dd81ef7dc1f76e4791eae453914a47a91e4a67bdef7bdef65e997065d281ef7dc1f767dc1f76e4791ee4791ab1ef7ddef65e901effb431f77dd9f7067dd97465d974a7dd97465eb1f76a55974065d97c65c1282f1bc5291a85fa174ea45399f4adbf6f5bf6f5bd6f5dd997465e99740a5eb9b6fc5dd9765c197a45dd99765d13775ddb97465d329765d29b6fddf974e5d1b399765f197465eb97c65ea9740ee5f9565e9974e0a5eb9f27e916f5bd7765d197465e819775dc19765f197065ea91e45dd999765d197c65c197a65d97a4c65d97065d197c65e8295aa45291ea56a950a75389f4a,by decide +kernel⟩
def w454 := halfBox w452 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r454 : Block w454 :=
  ⟨25,0x1fbdef7bdef7ddef7bdef7dd9740a67bf1f77bd97a47bf1f767dd99765d10119ef7dfef7bdef65e83914e46ca0edbf6fdbf77e5f974e5c11b6fddf97e5d11b3816f5bd6f7bf6f5bd7765d97465e997465e902914eac67bf6f5bdefdbd6f5bd77665d039974ac5bd7705dd96f5bdef65eb199765e9974045ddef7dd99765e9970a47bd9765d0197a4c6a453ab016f7bf6f5bd775bd6f5bd7765d97465e9031903ab1777bdeffbeefbbfb9f77bdef7dd9f76047ddef7bdf7604ceaadbf6fddf6f5de97404ddf6f5de97404cee5dd7705bd6f5dd770665bd775dc1997a5dd813abef7bdf77bdef7dd811efcaedbf77dbf7765d0297a4dbf39775dd97705bd6f7bd9765d2997a0c5deefa5c291e65ea91e65e919775dc197465e977604eac465ddeffbfefbbeef7dd9740eae7bdef7ddf765d119f765d029ef7bdefc7dd833a96f5dd9770a5d16f5dd7765d1197765d97a40eafbdef7bdef7dd82b96f5dc17765dc19765c197a4ac5dd7705dd97706405bdefdbe91eac7bdeffbeefbbfbaefa5c291ea45291ee67d2aa9fa5c19f4a47abef7bdef7bd97a07bf3914a47a914aee7d9faa47ab19ef7bd97065e9974a7bdf77bd97a407bf1ef7dd997a65c197465d299ef65d97065d1974aca5e91ea0a4513ef7bdef7bf1f760edbf6fdbf377605bd775bd6f5dd9765e901ef7dd97465d299765d2b1901efdbd6f5dc17765bd6f65c197a665c19744eac5dd6f5dd97705dd97707bdefc65d97465d2997a7dd97a65d197a04fdfefe5c11f77dd9f70e4791e4e5dd77065d1974ac465ddef65e9f707dd997a5dd99765c197a440eafbdef7bf970e47b91eae453b9fe5c291eae4513196f7bdef7ddef65e919efca5bd7705dd99765e9281efdbd777bd97a65c197a465d97465e93ab1777bdef7dd97465d29f765e99740a65d97c65c197465ea919775dd97707bd97065d970a65e91777dd9765e9197a4607bd97a65c197aa4513ef7df97407bdf77bdef65c2919efc7ddef65c197a40edbf776e5d1775bd97047ddef65e917765d1974ac5dd7765d97a445dc19775dc199765e9397765d19740a7bd97a65c197ae45131775ddf77dd97465f2997a47dd97a045dd99765d197065f197a65d97c465c197aa451183a9ef7bdef7def185d217485f919ef7ddefa4691b2816f5bd6f7bd6f5dd9765d197a65e9974a47902b19ef5bdef5bd6f5dd9974065d2b16f5dc17767bd97a65c197aa45291e45ddef7dd99765e9970a47bd97065d197aa47931ab016f7bd6f5dd6f5bd7706a45291e40ac5dd775dd9770bc691a4bc7919777bdef7dd9f70bc69144a5bd7765dc2914a7bdf77be91a4a5dd9765e997065ea91e4a452b2f1e5dd7705dd9770bc79901ef7bdefc7dd816f5dc17765dd97705bd6f5def14607bf16f65d974c65c291aa47a914a5def1a469177067bd97a7dc1f7665e97760a47a914a4792b196f7bdef7ddef65e919efca5dd77a5512954a07bd777bd97a65c197a465d97a65d295e4ac5ddef7bdf765d1974a7dd97a65d0291ea65d97c65c197a65d295ea465dd7765dc17767bd97a7bf1970a56997a407bdf77bdef65c2919efc7ddef65c197a405dd6f65c11f77bd97a45dd97465d2b1775dd9765e91177065dd770665d97a45dd97465d02b1775ddf77df2f1465e91f765e82f1e45dd982f1bc5291a85fa174ea452bb6f5be975be9705dda974ea5d297a05bd7705dd97765dc297a5e970e65ea97446e5bd6f5dc17765dd996fa541776a55295a5dd8295aa45291eea5e97a57a974ea578295aa769504afbf91e67ea1fe27e89f44,by decide +kernel⟩
theorem r452 : Covered w452 := .cut w452 7 r453.cover r454.cover
def w455 := halfBox w451 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r455 : Block w455 :=
  ⟨22,0x56f7bf6f5bdefdbd6f5be9500a453ab16f5bd6f5bdef7bd97aaa56819efa5e95eac07bfeffbef7a5d2b9ef7bdf7667bf1f765d039974a5dd7765dc1974a569974afbdef7bdf765d01974ae5dd97465d197065e9974ac665d97465e903ef7bdef7bf1efc0edbd6f5bdef65d974a7bf197a65d01b99765e997065e99740a7bd97065eb9144c6e5bdef5bd6fa540291eac5bdefbb5ef7bdf7667bf1efc7dd97406bb7a954abb7a95a551974a07bdef7bf1efc05bd6f7bd9765d29efc65e997406a5597465d029efbb4291a85fa174ec6a453ab6f5be970ea57a950a56a954a7bd9fa27e89f4407bdeffbfef5bdefc7bf16f7bd9765d1974a6fbf39500e453b96f7bf16f7bd9765d1974a665d97a65d001ef7bdef65d974a665c03291ea453a99f4adbf6f5bf6fcdbf29565d03a97aa7d396f5bd6f65c197c65e997a0a451a91ea56a950a75389f4ac,by decide +kernel⟩
theorem r451 : Covered w451 := .cut w451 4 r452 r455.cover
theorem r449 : Covered w449 := .cut w449 1 r450.cover r451
def w456 := halfBox w448 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r456 : Block w456 :=
  ⟨24,0x5775dc16f7bf6f5bdefdbd6f5dd6f5dd6f5bd777bd97a65e919efe56b011903ab1775dd6f5dd6f5dd77607bf6f5bdef65eb17765dd9765e903ab10116f5dc1770646e5bdef5bd775bd77bb56fa54291aede40ac5dd775bd775bdf7a5681ef7bef50bd5a95aa57ab10116f5dc1770646eadbd6fdbd6f5dd6f5dda954a5ea97a40ec5dd775be97a578116f5dc17706a5e91b96f5bd775be9504a56831775bd775be9504c5de9540a5691ba81ef7bfeffbd6f7bf1efc5bd777bf6f5dd6f5bfedc05bd7705dd993effb433a91b75fb76ddd59776e552903edc0ee5bdefc5bd777bf6ddb7edc0bb6f5bb695a46efb72edea4bb781775dd7707bd6f5bdef65d974ac0a7bdf707dd97a65d2811f77bdef7bf395a5782932edbb6ed0ae5dd777bd775dc1f7c65d9704bd6954ea47def5a0464607bdeffb6ede07bf1f77ddef7bf95a57a811ef7dc1f706460ceaadbf6f5bf6fcdbf16f5df6f5dd6f5dd977665d297a65e9377e5d97065e997a4cea5e91b75db77565dda954a5ea97a40db577dd79565e9297a46c0ee5bd6f5dd6f5dd6f5bd6f5bd77660a56b1196f5bf6d5bd777bd97a65e91b831775bd6f5dc177665d01ef7bf197a65d97465e83295a465bd6f5bd777bd97a46a56831775bdef65eb17765d0295aa45295aa4791bb295a4065bd775bd77a551a950a55295aa579016f5dd6fdb577a551974ea56811b75e5695e65d295a405dd6f5ddaf5a568295a45beed0a56a95aa5413b1775dd775dc17765dc317765dc16f5dd997ca54295aa552950a57a95a4465dd776a552954a0eac45dd770dd5efdbd6f5dfeffb7aededbe95ea57a901775dd6ffbdefbb6baedea56813ef7beedaeddef5ee5e95e4a56ab1775ddef7dc1f70a5691191af5fb6edefb7f56a56b95ca57a93755dda954a0eadbdeffb76fdbf7766dbf36d5ddb7505ddbede54295ae57295a4eadd7edfd5a95a40aecdd7edfb7f50e7ddb95e5ea95ea404fd7edfbfedfb795aaee542932f5bd5efbb6aedbd4012edbb42f5bd6954aa552af5a5502939775dc375a5783775de954a54395cea55295aa54295aa57929775ddf75ddf75df75ca57a9770ca5dc295a45ddb77dd775ce7ddf77de954aaa56bb1177dd6f5ea56901901775dd6f5dd77607bdeffbf6f5dd6f5bd7700fbf1777df177064efbf39775bd6f7bf177005ddf7c5dc191ef7ddf760ceaadbf6f5dd6f5bf6fc5dc0177ddf17706a5e936fddd7760cee5bd775bd7765dc1295a05dd6f5bd6f5dc196f7bd9765d2b1775dd974465bdef65d974ac5dd7765d11b997ac5dd776a45291ee0a5691775dd9765c197c65ea91e4a569295a0c5dd775dd6f7bd97a65eb197aa4791776c5dc295a45dc1bab1775dc191775dd775dc17765dc131776045dd775dc1776406,by decide +kernel⟩
theorem r448 : Covered w448 := .cut w448 3 r449 r456.cover
def w457 := halfBox w447 7 true
def w458 := halfBox w457 3 false
def w459 := halfBox w458 1 false
def w460 := halfBox w459 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r460 : Block w460 :=
  ⟨23,0x6efbbeaedbbeefebb7abaedebdeefa5ea97a5e970e04bd5f76bbdf7bbe97046bbdf7bb6f76a5e91baedbb4295a7dda9540a5eeda5e9f76a5d3a970a4bd5f767bdf77bdf76a5e97ea467bdf77bd97a46cfbeedea569f76a550297bb697a7dd9974ea5c2933af5bb5f7bb6f56a5411a95a4e6fbfedfd7efe54397e57a91befcebb6f5bb5f77bdf7665c11a95a46ecbbeefbbe970afbf1f76a5d02ef7deefbbe970a46bb6eda7dda9540ebb5f7bb695aa5411bbeffb795a0bb5f7bb695aa5411bb2efbbfaedebdda954a542af56a5e970a5792eda56af56a553bede5f95ea7ddb954e572eda569f76a553b0297a5e970ea5c2efbb7aedbd5a97405def545dd9a95aebb6950bd5a95aa57bb97e5ebefbb7b97a5781f7bd51f766e57295aebb6950bd5a95aa57bb2954a542977bd695a45dd9a97a579970e57295e65d295a4bb6950a56af56a553a95aa56a954,by decide +kernel⟩
def w461 := halfBox w459 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r461 : Block w461 :=
  ⟨26,0x15beefbbeefbbebaaedbb6edbb42aba97a5fa95eabbeedea56a97a47beefbbeefaebb6edbb42baa97a5fa95ea7be95a65e9302efbbeefbbeef7deefbde974046ae0ebbeefbbe970a0bbeefbbd7765dda97405deefa5c11776a5d283a96f5dd6f7beeda5beefbbd6fa5c2bb177bbeefa56ba97a46bb695aebbeefbb7ba97bbd776a5ea974eabb695aeca0467beed0bb5f7bbeedebd6eda54295a40bb791aaedbb6eda0bb7977bbef76bb79776a552edea5411977bd695445dda954aa0e5bd77a5d6fa54391a97a5fa95e0abbeefbbeefa5c283aefa5ea970a7bdef7beed0a67bf1efbb42eda56a950aa55016fa542950aea5693ef7bdefbbeef7deef7de974046ea0ebbf6fbbeefa5c2b82efbbeef7dd9f76a5d0177bbe97045dda974a0ea7bdefbb5f7bbeede7ddef65c295a40bb791a82ef7bd6fbb42baede5dd770bbeefa5c29efbbeede0bbeefbdda97aa5d02baedbb6edaa542b91aedbb6eda0bb79f7bbef76bb79f76a552edea5411977bd695445dda954a0aedbeefbdda974a5eba97a5bd77a5e97ea57a95a405dd7706a5e970a579295aea5e97ea5782bef7bdefbbd970a0ebbe97aa5c29ef7bdef65e997065d281efa56a950a542ba95a4c6bb6ed0bb6edbb6aedbb681aedeabb6950a56a950a57a95aa552ba95abbd97aa47997065ea17e25e89f447bfefbbeefaebb6edbb6ed0a65d03a96fdbf6fcbb6edaa56ba95a0a5e97ea5782954afbfefbbfefbbdf7bbe97046e7deefa5c11f76a5d2bef7ddb974fbf319740ea7bdef7bdf77bdf765d02ede465d299efc07bf1efbbeefebbeed7deef7dda97a65d1183aedbd5efbb6a95046e65d29ef7bdf77bd970465d299efcc7beedbb682ede7ddef7dd9efc7dd9974bb7a950467def5a5511f76a5529ef7bdf767dd997407def5a5511f7665d2b19740aedbeefbdda974a5ea97ae5bd6f5bd777be95a65e9295406c5dd775bd7765dc311776a5e95e46bbeefebb7af7bdfaf5e7dd99974a5e97ea579974acbbef5a5d3aedebd5a95aa550295aea5e97ea5782954a67beed0bb6edbb6aedbb681aedeabb6950a56a950a57a95aa552ba95a7bd97065e997a85f897a27d132efbdeefa5ea97040bbdf7bdd01f76bbeefbbeefbde9740a5d1abaefbbdf7bde97446ea5ea97bbe970bdd9f76a5d3a97a0a5d013977bdeefbbfa97aa5e97e0445dda97a5e970ea5d29704a7ddf77beef7beed7dd83aedea47dd91f767beefbbeefbbe970abb6efa5c2b99740ebb6edbb682914ea7bdef7bdf77ddf765d111974a60bbef7a5d01ef7deef7ddef65c1391aef7de9746bbeefe7def7a5d11baaf7a5e95e40e7bdf77ddef65c111aed7ddefa56a95046bb79f7bd695a7dda95446abd69540e65d97065e997465c1299ef7bdefbbeefbbfa950ebb7a99740a7bdefcbbdef7bdefc7ddf765d119ef7ddf765d11b2b9f765d97a407bdef7bf1f77dd974467bdf77dd97446ca7de9540e65d97465c129b11ef7bdf767dd9ef7bf1ef7ddef65e919efc7dd97407bdf77bd97a467bf1f765d0399765c119ef7bdf765d019746c4ac7def57dd91ef7bdf77bd97047dd9974a6bb79f77dd97465e919ef7bf1f77dd97465e91b1ef7dd9765e91b2eda54295abd59f76a55295e0a5e970a579f7665d2950a57aa954405dd775beefbbfaedea5681776bbeefa5ebaeda56954ae7beefbb7997065eab1777de97a57a917766cbd697bde954ea5797764a568111776a5eefbde9746a5c3a974bb6f5bd695446a56a954ea54295aa5511775de9544a5502b9775dd775ddf77df297a57a91177645dc17765dc1776bbeefbbf9f76a5d39ef7ddf765d119ef7dd9746c7bdf765d19efc7bf19765f01f7665d2b9ef7dd9746c65d97065f197a65f0297a5e9765c39f76a479974e65f1970aa5e95e0a56911977a5e97a5c295eea54295a5dd92954a5def5bb6edbd5a95aabd41217e45dd9776bb6eda5682f5bc51aeda542f56a56a954a542a91e5dda17485fa17e85d1177a552954aea56a9765c1974a47997a85f897a27d11f77bdf7fbdef7dd97407bf39f76a5d9765c197a65f1970ea4fbdf77bd9765c293b29f767ddf7e5e97ea57a91f76047ddbef7bdef7bdf765d01974a67bf39f77bd97a65c197a467bdf77bd97065e91b1ef7bf19765f019765c29f7665d039765d97a65f3997c65c197a65d1970a47def57beed7dda95aabd41217e4bd59f767bdf7bc519efcbb695a7dd81ef65c1f7665f197aa551970aa479f7685d217e85fa1744e5de97a5e970a57ba950a56a95e45dda954aa5699765e997465ea17e25e89f44c6,by decide +kernel⟩
theorem r459 : Covered w459 := .cut w459 1 r460.cover r461.cover
def w462 := halfBox w458 1 true
def w463 := halfBox w462 4 false
def w464 := halfBox w463 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r464 : Block w464 :=
  ⟨24,0x15bdefbbdef7bdf77bdef7bdefbbeefe7def14a453981ef7bf32a9183a9efcdbd6fdbd77dbeefbbeefeaa7eb9183b6fc5bd775bd6f5bd7760c45dd96f5bd6f5bd6f5bd6f5bd77a5e91e40c665e8318316f5deefbbeefeea5e9196f5de97405dd77a5d11816f5dd77005dd7706a453a97a47a96f5dd770bbeefbbfba97a46bdef7ea5e9776a5e97a5c3997aa5d1016f5bd7705dd977005dd7705dc1a914ea5e91eac6a451016f5dd775bd6f5dd81119775bd6f5dd81efdbeefbbeef5de9740eae5bd6f5dd99775bd7765d0117760ea5dd770a5d16f5bd77665dd9765e903ab1775dc19016f5bd6f5bd6f5ddefa5ea91e65e9181efdbeefa5d974aa453977bc697a4a452f1ea453aa9767d291eac6065bd6fbbe9765d29ef7bf1efca5d974a47aa914ea5e97ea607bf6fbbe9765d039ef65e9970a45291ea453aa97a47ab1ef5be970a5d29775dd97765dc2efbbeefeea5e91af7bdf9f76a5ea97a5d970e65ea974407bd6f5dc2914a47a9777bd97a65e917765dc01775dd97765dc2f1e5dc1a914ea5e91ea7bfefbbdf765d19740e7bdf707dda914ea7dd97465d19765d2977a5e91e4665d19765d19740aa5e91eac60a45133a99ef7bdeffbeefe7ddef7bdf77ddef65e91181efc7bdf707dd9f70647bdef65d97465f29974665d97c65d019744ea0fbdef7bdef7bdf765d97440a60ecadbf6f5deefa5ea970a5e929740dbf6fddf7706a5d03396f5dd6f5bd775dc18119775bd6f5dc1776a5e95e4a5682efbbd77a5d19740ea5e96f5ddef65e997a465dd77a55129540ec5dd775dd9744a56977645dc17766a569016f5be975bd6f65c197c65e9b997465e81a97a55974e0a5ea91445bd6f5bd775bd6f7bd9765d2997a0c460c5dd6f5ddefa5e919777be97a65e9016f5ddef5bd6f65c32919777bd9765d2997a40ea5d6f5dd9974a5ea950ea7bdefcdbeefbbeb97765d016f5dd9765d197a465dd9740eaa5d7765d197465ea950eac465ddef7ddef65e919efc7bf1f765d197465e8297a5e95e65c1974eaa5691775ddf765d197065e9295a4607bdef7bd97a0665d974a65d97a0a5ea9144cea5ddf7ddd775dd7705ddb1770ea45dd97707bdef7ddef7bdf765d029183effbf9700bbeefbbeefaeabdeefa5c297a47dda9765d1039efbbeefbbeefbbdf7665d02ba914e7bdef7bdf765d97440a67bf1ef7bdf707dd9f7665d29ef7dd97465d2b02914ea7bdf77bd9765d29974a47902ef7ddaf70a5d97065d11f7bbdefbbeb92f70bdda914e7def1a4512914ea67bdef7bdf77bd97a4665d01f77bdef7dc19efc47dc1f76a5d970a479974a4791ab1f77bdf767dd974047ddf767dc19765c129f7665d97a65c291e65e997440ea7bfeffbfef7ddb9740e7bdef7bdf767dc19765d1974a47919ef7bdf765d01b29f77bd97065e91f7665d97a65d103ab297a5fa974a5ea974bbeefea5ea970a5d297a5bd7765d197a05bd7765dc17706a453aefbbfa97aa5c2974a5e9ef7ddf765d11a97a479974a65e99765e997a0a453b177a5e91e467bdefc65d97ca65d97c07dd997aa5e91e4ca5ea914ea5e97a55974e65e9974e0a4605bdef7bdef7def187d11829efc5bd775bd6f5bd7760bc7b1177605bd775def1a4692f1e465dd6f5bd77607bd775dc2f1a45129775dc2914acbc79775dc19032f185d3a914a67bdef7bdf77beed07bdf707dc1f7664bb7a914a07bdef7bdf77dc2914a60ca5bd775bd6f5dd7706a568119775bd6f5dd6f65c11b2ede5dd77a5511977a5529540a56a95a405de91485d396f5bd6f5ddef5dd97465d291eaa5691831775bd777bd77a451974abc7919777bd9765d2a91e65e90177a552954a7bdefc5bd7765dc19765e997065d291e4a5de95465d2b2f1a56a914e465dd7767bdf77bd97a467bf2ede7bf1f765d197407def565d11a95aa56902f1a46a174eca4529777dd775dd7705ddb1770a85f917765dc2f1a46a17485d217e460e5bf775dc29745bd77a5d016f5dd77a5d11977a5d0339a97a5e95ea5d38297aa7e9fe45bd6f5dd97706a45291ea56a950a753a9ef7bfef7bdef7bd97ae451befc087d399efc0fbf91a47ba9fa27d2a91e67ea1fe27e89f44,by decide +kernel⟩
def w465 := halfBox w463 7 true
def w466 := halfBox w465 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r466 : Block w466 :=
  ⟨17,0x17beefabbeefa7eaaefbbeefbbeefbbfba97aa451821f4ea5e974a7d297027d298291e67ea1fe27e89f4,by decide +kernel⟩
def w467 := halfBox w465 3 true
def w468 := halfBox w467 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r468 : Block w468 :=
  ⟨8,0x15bd6f5bd77606a5e97a57a974e0a5ea9fa7f916f5de9146a47a95aa5429d4e,by decide +kernel⟩
def w469 := halfBox w467 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r469 : Block w469 :=
  ⟨26,0x15bd6f5bd775bd6f5bd6f5bd775bd6f5bd6f5bd6f7beefbbef1ea45291eeaa5e91ea6060c640c6c7beef5bdef5bd775ddaefa47a91e40a67beefbbeefae5def1a451177bc51a914eaceadbeefa5ea974a5eb96f5dd77a5d291e465dd6fa5c11775de974465dd776a453b297a5faa914eac046065bd6f5dd6f5dd97704bbeefbbeefaea7bdef7bdef7bdef7bdf77dd974465d299efc0a67bf029efc5bd6fbbeefea5e8177bbe970a5ea97a465bd6f5bd77a5501a95a05deef5bd775de91446a453a97aa5e95a5d3997aa5d0291ea5691ba97a479016fbbeefbbe97aae6bbeefbbeefbdda974aeea5d974a05bd6f5bd6f5ddef7bd97aa65ea91e460c65bdef5de95465d2a95a05dd7705dd9ef7bf1efc65d97a0a55974aa47997a460ebbe97aa5c291e4caea5d6fa541974a54297aea465dd6f7beef7bd6f5bd7766bbeefbbfb96f5bdefcc5dd777bdf76a56911bb2baa975bd6f5dd99775dda97a5793295aa5eba816f5dc17765dc191efbbeefbbeb96f7be975be950a543997465d282ef7beefa5eabaefbbeefbbef7665d2bba9765d2816f7bd6f5dd7765d1177665d0299ef7bdf765d01f77dd99974a7bdf77bd97a46c5de9545dda95465d2839ef65ea970a4791ef7bdf77bd97a467bf19740bbeefa5eb96f7bd97a07ddef65c11efc5dd77665d2999765d1399765c197a65d01974ac6eaa5e97a56974e65ea974ea4c05dd7765dc2efbbeef7deefbbeaefbbfaefbde9740ae460ebbeef5dda9740bbeefbbeefaea5deefa5c297a45dda97a5d103a9ef5bd6f5bd6f5bd77bbeefea5ea974a4791b1775dd6f5bd6f5dd83117764bbeefea5ea91e4c060a7beefbbdf7bbdf7bc51a91440e7ddf7bc512914e7bdf7bbdef7def146a453a91e40ca5bd7765dc16fbbef1a453a97a47aaefa5eaf1a46a914ec6bbe97abbd776a45291eea5e82914a4791775bd6f5dc1917705ddaefbbe97a0bbef16a45291eea5e970a47aa914a4793299efbbeefbbeefae07ddef7ddefbbeefea47dd81f77dc191efbbeefea7bdf77ddaef65c291e47ddef65c131a9765c1974a0a45139f77bdf77beef7dd9740abc791f760bc79f7bc5192914e7bdef7dd9f767bdefc65d97065d29974a479032977bbeefbbeb977a5d0297a5bd77bbeefea5ea91e4a5e8177a5e91e40a47b9775dd7705dc117765dc19297a5e91ee65ea974a5c291e45deefbbeefae5de9740a5e9ef5bd776a4529775ddaefbbf997aa47901ef5bd7765d01776a452b297a47a977a5e91e40a47b977bdef7ebc7977665e977045dd977064a5e97a47b997aa5c2974a479329777bdf77beefabc7919efc7ddef7bdf7667bf2efbbe91ee65c2a91e40bbeef7dda914ebde97407def1bc511f76a453a9ef7ddef7bdf707dd9a91e40bbdf77def1447dda914e7deefa47a91e46bbdef7dda914e7deefa47a91e46c7ddf7665d02b2f7a5ea97465ea970a5d2af185d39183a97a5fa974a5ea974a5c16f5bd77a5e95e4605de97a47917705dd9a97a56974e0a5ea914eafbdefbbdf77bdefc7bf2efbbdf765d03a9183aefbbd776a5d02efbbeefbbebaaf7bbe970a5e91776a5e97440ea7bdef7bdef7ddef65e9974a4791829f77bdefc7bdef7dd9f7665d29f765d0291ea467bdf77bdef7ddef65e919efc7dd9740a47a91b016fbbeefbbeefbbd776a5d2bab9ef5bd6f5de97a479974a4790329777bdf7a4529efc5de914a452af1e46ebbeefea5ea914a47901efbbeefbbeefbbd776a5d02ba914e5bdef5bd77bbe91ea47902996f5ddef65e901ef5dd6f65c1177665d2b1775de914a45291e460a453ab1775deefbbeefa5eabaf1e45dd776045ddaefbbe97a0bbef16a45291eea5e970a47aa914a4791ef7dd9f70bbeefa47b9ef7bdf70665d97065d282914a4792ef5ddaf70a5d97065d1177bbeefbbeb92f70bdda914e5def1a4512914eac65ddefbbeefe7bdf707dda914a47ba9f765d0297a5e91ea47ba91775ddf77dd974a65e9177645dc19ef65c197a65e9970a5d291e45dd7707bdefc7dd974065d97a65c291777dd7765d2977645dc19ef65e997065e9974a47931777dd97a65d197aa5c2974a479182ba97a5fa974a5ea970a5d16fa5e9745bd7765dda954e0bbeefa5eba970a5d297a5bd77a5e91e45dd997a05bd7705dc1a914ec5de97a4791a97a56974e0a5ea914eac4605bd6f5bd77bc617487d21fe46065bd6f5dd6f5dd977085f91efbc5af1bc5291aa452af1ea56a17485fa17485f919775bdef7beedaa5de954a55295aa05bd7705dd9770685f91ef7bef1bc51a914a46aa91ea56a17485fa17485f9301775dd9770bc691a85d217e85d217e460e,by decide +kernel⟩
theorem r467 : Covered w467 := .cut w467 6 r468.cover r469.cover
theorem r465 : Covered w465 := .cut w465 3 r466.cover r467
theorem r463 : Covered w463 := .cut w463 7 r464.cover r465
def w470 := halfBox w462 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r470 : Block w470 :=
  ⟨22,0x56f5bd6f5bd6f5bdefdbd6f5bd777be97a57a9974a56997a46c5ddefa5d6fa543aa95a45dd9ef65e997a65e91ef5dd9765e91974aa5e95eacca553aedbb695aabb7a95aa553aa95a7bd97a25e89f4406060c,by decide +kernel⟩
theorem r462 : Covered w462 := .cut w462 4 r463 r470.cover
theorem r458 : Covered w458 := .cut w458 1 r459 r462
def w471 := halfBox w457 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r471 : Block w471 :=
  ⟨23,0x15dd6f5bd6f5dd6f5bd7706460c45dd775dc16f5dd6f5dd6f5bd775bd7704c5dd99efbbeaededbe97a5fba95eac405dd7706bb6eda56ab90177bd6efbb7aedebbeefabddaedbbe950abddbaedbd5baaf5bd695aa0bb6f50e4bd5977a5e95e45dda950a56a95ea57a901effbeefbbebaedbb6f560eadbf6f5deefbddaefbdda970aa5e9036fdbf6fcddd83396f5dd6f5bd7706465deedbb42f56bb6f56a56a950a57aa95a405bd775bd6f5bd6f7beedaa56831b177bbeefbb6baedea56917766405deedbb42f56bb6f56a56a950a57aa95a40cea7beedabb6ed05bd770a552950aae7def5fbeedefbeedbbe950abddbedcebb6f56eabd6f5a56a82edbd43912f565dd770dd697a5793776a54295aa57a95e4a0c5bd7705dc2954a54295aa57a91775dd7705dc11901775bd7765dc177046,by decide +kernel⟩
theorem r457 : Covered w457 := .cut w457 3 r458 r471.cover
theorem r447 : Covered w447 := .cut w447 7 r448 r457
theorem r445 : Covered w445 := .cut w445 1 r446.cover r447
def w472 := halfBox w444 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r472 : Block w472 :=
  ⟨25,0x777dbf6fddf6f5df6f5df774ddf013776a5e813b7760ddd77064dbf6fcdbf6fcdbf6fdbf6fdde97a5c103977ddfefe5ea97aa5c197a446dbf6fddf9765e903977ddf97e5e9297a46ca5ea97a5d09f446dbf6fdbd77fdf974a5e9297aa5c9f44e66cee5f97adbeefbdfefa5e91befca5e970aefbf397fbdf7fbf97046fbf297a5c2af76a5d3b97ca5eb97c0ddf7706a5d3a97aa5ea9740e04dd775daf75dd775dd5bb75ca5e93776dd43913756daf776e5f97e5e97aa5c2f76a5d397cea5ea950e5f3a97aa543756ea55297aa54295440dbf6fddf6fdbf37764dddb6fe5e97a0dbf6fdbf6fe5e97a0e6dbf3b97a5e81b6fe5f97a0c4e0dd775daf75dd53913756e5695a40c,by decide +kernel⟩
theorem r444 : Covered w444 := .cut w444 8 r445 r472.cover
def w473 := halfBox w443 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r473 : Block w473 :=
  ⟨30,0x1fafebfbfeffbfeffbdf767ddbeffbdf7fbff704fdd01befcfdfefe5f97aafdf97a046fbff70ce5d13a803f5fd7f54fd593f7fdff7fdc3f70fdc3f5c7ddbf54aefd43f5cfdd3f5040ea7ddef7bdf77bdef7bdf7bd501f76bb7a8129f7607ddf70647bdefc7bdefc7bdef7bdef7deef7beefbb7ab9f77bdef7deefa5c1ef65c295ae40a7ddf70646fbdef7bdefbb69f77ddef65e91f76460aec4bbdef7be950aefbfefbbe970ae7bdefcbbeefbb7ba950ae7bd97065e91bef7bdef65c2bb12edbb6edbb682b99ef7bdef7bdf77dfef7ddef65e91efcebb79f764465d0299b29ef7ddef7bf1efcbb79f77dc011f77dc119ef7ddef7dc11f746cfbfef7dfeffdc13f7406fbf1efbbebedbb5f7bb6edabd4129546a0ebb6edbb683beffb7edbb6bbedcecbb79f7fbdf77dfeffdc11f7646fbf3efbbeefa5c2befcebdd9f76a5d2befc7beed07ddf77be95abd411f7646bb6f567dda954afb7edebb5f767dda954e572b3bf7fd5f7fd51bbf7cbd6f5aefd7397a57a95ee57282ed7ddf7a5511af50e46e5d97aa57a95065d295e4a07bdf7065e99744bb6edbb682174ea07bdef7bdf77beef7bdef7bf1efc65d03befbbf9f77bdf765d97a4047dd9ef65e99704e6fbdef7bdef7dd9f7665d01bb1ef7bdefc7bf19740bb79f77bdf765d97a4047dd9ef65e997047bdefcbb5f767dd99740e67bdef7bdf767dd997406cea40a7ddf77bdef7dd81efbbdef7bdf77bd97a467bf039f7bbdef7dd9740e47dd9abef7bdf77bdf77dd811f766ec7bdf765d01ef7bf197065e9970a7ddf74607bdef7bdf77bd97a467bf01f77bdf765d0217e47dd9a9ef7ddef7ddf76085f91f766c7bdf765d01ef7bf197065e9970a7ddf7460ea4467bdef7ddef7bdef7bdf7665d0299efc40a7ddf77bdef7dd83effbdf7607bdef7bf1f7667bdf765d01efc65d97c65c29f760e7bdef7bf1f7667bdf765d01efc65d97c65c29f760ea446c7bdef65d97a0a7bdef7bdef65c2981ef7bd97a65d1970afbdef7bdef65c29a174ec7be91aa46a17e85d217e85d217e85d217e85d399765e8299ef7bd970a7bdef7bf1efc07bdef7bd970a665c29b21f44a7ddf767bdef7bf1f7667bdef7bdf77bdf7047dd9974a067ddf77bd97a7dc111f7667bdefc7bf1f77ddef65e9f70447dd9b1ef7ddf77bd97a447dd99f7665d1f77bdf7665e91f767dd99747dd997407ddef65c197a47dd9f7665d297a57a95e07dd9974a7bdef7dd99efc7bd97a65e997c65c01f7665d19765c197c65e9f7665d1970acaa7ddf707ddf77dd19f7c7dc1f767dd1f77ddf746bd781f77ddf7467dc339765ea95ea541f7665d295eaa047ddf7065d97065f197465e9970a7dd101ef7bdef7deed7dda17485fa17485f9029f77de174467bdef7ddef7dda17485fa17440bb7a9f77de17446cabd6f57bdf707beedabd42a17e47dd9f767dda17485fa17485f9021f4e67bdeffb5effbfede06fbf1ef7bf3ed7dfedfb7bf504fd51aedbb5f7bb6f5046a552bbedc0e7bdf7065e99744bb6edbb682174ea07bdef7bdf77ddef7bd97a7dd83ef7bdef65e9f760ec85f911ef7bf197087d21fe4a6a7ddef7bf1ef7ddef7dc11f766fb5ef65d97c65f0399765c197cabb5f7685d217e85fb9f7665d2a9f7fd5f77ddf7467dc3bf5cbd799765c2a811f765d97aa7dc1f7485f901b2812f5bd5ebbd692f5647ddf70fd6f5e7ddaf54fd73f5bd7bf5fd7f5ebd7aaf5efd71f76bd52af5bd6bbf5fd6f5eecbd42f547def5a5691aaf5bd695aaeabd42f54bd4103beb7bdef7ddef7bf1f7647ddbed7bdef7bdefbb682821f4efb7ef7bdeffb7ede067bf39f7fb7f50e56939540a7bdef7ddf785d119efca7dfed7dd9f7685d217485fa17e4087d39bed7bfedfb5f785d39821f4ec4a0bd7f57aef5aebd593f57def5bd695aaabd43f5cbd42174e40ec,by decide +kernel⟩
theorem r443 : Covered w443 := .cut w443 6 r444 r473.cover
def w474 := halfBox w442 4 true
def w475 := halfBox w474 6 false
def w476 := halfBox w475 8 false
def w477 := halfBox w476 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r477 : Block w477 :=
  ⟨26,0x1bd775bd7aedbd42f50bd6edbb6ed0abd42f56bd792f56bd4375bd7af5edb76d0dd5b6dcdb72edbd5aeda56a950aedd69540dd5af5a55392950aa4bd6f5bd695a4aebd6f5a645df75a578375dd695eedd775cdd6954a5792950a56b756a5792950a56a95e4abb6edbb6edbb6eda0bb7a9aedeabb6f5bb6f5046bd52edbb6edbd6edbd411a954a0bb7af5bb6edbb6af56a55295eabd695a046a552aedbb6b82f5bd6f5abd5af54bd42af5ebd502eddb76d0bb6edbb683b6dcbb7ab6d5df6ddb6edea56811b6ddb76ddb7036dce5df77a552954460db76d5df75a5511832edbb577bd6954460bdeedbd5a9504bdda954aebb6edbd5af56a552bb6ddb7b6ddb777dd695446e0db76ddb7832edbb6f56bd5a954aec6bb6f5bb695a46bb7aedbb6950abd5a954a57836da57b6dca542f56a55295eabd6f5a5692f566a55036ddb7b6da57836dcbb6950a56bb75dd6954a57937566a542954abb6950a56ba950a552aedbd4295aea5692f5bd5375a55295eaa5502f5dd775db76dcdd413756dd42f5bd6f5bd6954abd5a9504ae4bd6f5bd695a4aebd6f5a64dd5775dc2950edd775edd775a5513756a5792950a56a95e4abb7edbb7aedeafb7edfd7ede5691aedbd6edbd411bbedca552aedbb6b82edefd7f5bd6baf5ebd52f5e0db76d0db76ddb7b6dbb695aea56836ddb76de0c6edb76ddb73b36ddb436dcdb72eda54295aedd6f5e6a55295a0bb6950a56ba950a55295eaa569375dd52f5a56ba9540cbd577dd4375cbd6954eabd6f5bd6f5bb6edabd42f504bd5af5ea4bd42f56bd792f56bb6edbb6ed0afb702edebd6edbdeedbd411aedbbe950abb7af76a552aedbb6bbedfb795a57aabedcbb6edaecbd695a046fb7edecbb7af5bd6f546fd72f5e0bb6edabb6f5a55182edbb6aedbd695460cbb7aedbd5a95aa542954a57a977bd517766fb795e56abf56bb695abd5bb95cca552950a57aaf5a56ba9504bd6f5bd69544a56a95ebd5a9504a55295eaa569375bd7a95406bd775fd775db76ddb73b75dd783f5e56b13750dd5a93756bd6f5bd695a4ae4bd5bedfd43edfb7f57ddb954afb71bbf5fd783f5cbb6f5bd695a46bd43b95e5795aee5795aae572edbd69546a54395ca56ba950a55395ca57a9375dd775db6950a57b95c4dd5a950a56937564dd695ea552950a56ba954add7754bd695aea55032954,by decide +kernel⟩
def w478 := halfBox w476 1 true
def w479 := halfBox w478 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r479 : Block w479 :=
  ⟨20,0x15bd6f5bd6f5dd6fdbdef5bd6fdb5775dda954ea550295a0aec460c6dbd6fdb7177dd577647bd6fdb76ddb73816f5dd6f7bf6f5bf6dceac46dd76ddb436dc4bb6edbd5776a552ab81a96fdb76ddb7381775bd77a5501776465be950a541295aadb76d7bfeddb76dcdd76da54102ab6d5ddb750a55295aae6c46edb76ddb76ddb73836dcedd7efdbf6ddb73b6dddf95e5e91836ffb795a0cadbf6d0db73776a5d297aafb76dbb6f5bb695a4a552bb75fb7f56e553edcbb7a95a46dd6eda5693756dd5a9540db775fb695a46fb775a552954a0cadd5776a552954a56ab91836ddbf75db76d0db7139b6fdb7b75dbf6d0db73edfb7ede56aab75a552954a56ab91831efbb42edbb6f5bb6edbb6f5a55029aede4a6bb6edabd6edbb42f5a552954a460a5bd6f5bd6f5bf6d5dd775dd12954ec60c6db76d05beed5dd7745dda954aa56836dbb56fdd41776a552a95aecedb76d0bb7a95aa55295a4c5dd775df75bd695aea56b1177645bd6f5dd6fa5413177665de9545dda954a57836ddb7756dd41b6dcbb6950a56baeda56bb295aa55295a465def5dd775ca57aa95a45dd9776bb6f56bb6ed5de9546aa542b6ddd5b6dccbd5a95aa57a95a4a5502b816f5bd6f5bd6fdbdefa55974a87d3b183196f5bf6d7beedaa56a1f4ec6db5efbb6a95a87d3b1efdbeeda54295aebb695ae65d2a95a7bd97a25e89f44dbfedfb4297aa4539efbb695aaa56a1f4ec6fbfedebb7a95aa56a954004,by decide +kernel⟩
def w480 := halfBox w478 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r480 : Block w480 :=
  ⟨25,0x56f5bd6f5dd775beedbb76dbb6eddb7756bb7aab6dcebb7aaaededb5775dda954db73a95ea56a95ea045dd92edbb696fbb76dbb6eda56ab6dcebb7a954a0dbf6fdb577bbeedbb6950aaa5691b6dc0ebb6eda5bef5bb695a46bb6eda5dda95405bd775dd19775dda9540a552abaedbb6f5a552954aaedb76fcbb76ddb775a551baaeddb76dedd5a954a0db76ddb7833aedbb6f5a552954aaecbb6ed0bbe970a57aa954bb7a95a46abb6edaedbf6fa5436dcea57a954a56a95ea55295aa57a90177bb76ddb72edbb6edbb682baedeadb56f5dd776db6950a5790295aedb76ddb775a553a95a0ecbb56fbb42950aa56a95aea5dd775bd7705dc117764647beedadbf6fdb76dce0bb56fbb56fbb429aedbb6f5a5529546a0a552bab6fdb42edbb76ddb76dc0bb6eda5683a954aaecbb6edbb6abb6fdb6950e5be950a542954a56ba954a56a95ea4c05dd775dd016f5bd6f5dd6f5bd6f5bd775bd6f5bd775beefbb7a97a57aaeda56b8118311a95a0c640c6bb5f7bbeefebbeedbbeefebb7a82ede046bb7aefbbd77bb6efbb7a91baedbbeefbb43aedea5deef5deefbde974046bbeed5def7a5d1183aedbb43977bbef7bde95440bb7af5645dda97a5c2970a5792aef7deefbde974046fbf2efbb5f7bde974460ebb6ed0ebdeefbdef7a55102edebd591776a5e970a5c295e4ac460bb6edbb683a96f5bd6f5dd774dbeeda56baedea569001977bd76fdddb6fcbbeed0bbeefaa542baedbb6950ae4bb7b77bd7a97a5c295e4a56a95ea5dd77464bbeefebb7aefa5c2edea56a974a578297a5c295eaa55295aa579016f5dd6f5df6fbb695aebb695ae405dd775dd91936fbb6eda56aa97aebb695ae405df6fddf6ddd5936dce4dddb6fdbf36fcdbf6fcbb7a95aa5d297a0a5d297a45df75bb6eda542a95a4dd592eda54295aa5693977bb6f56a5692954e0c5dd7705beefdbe97eabb577a552974aea5e97ea05dd774a5e970bbeefea5ea950ea5e91aedbb695aa542a95aedbf77dbe97046dbf2efbdeefa5c11aefbb6eda0ebd6efa5c295e4bd5a974aa5e95eaebb6eda56a950aa56bb2f5a5e97ea5c295e5dd92954a56a95e046abb6edbb42f5a552954aae5dd770a5e970a57a97a5dda95e4a55295aa57a816f7bf6f5beed5bd6fdb6edbb6bb1ab3aaefbb7b6f5dd6fdbeef5de974a5d2b9b6fc4edbf1775dd77645beedbb6aeda54295aa56a95ea55282edbb6ed0adbeedebb6950a5682edea55295aac4ea6bb6edbb6f5a551aedeaaedbd6f5bd775be95046ca5539775dd7764a5e95e465de954a55295aa57a954ea56a83edbb7beffb5f7fbfef7df9746fb7f767ddb9740afb71182ef7deedbbeedea46bb5f7fb6edebb6f56bdda954a460ebb6edbb683ab6fdbf6fdb43b6dc5df6fdbf6fcdbf3776a5d02efbb6eda0bb6f76a5d2950aea5e95ea46edbf6d0db7177dd76dbb6edaea56913756bb6950a56a95a4e5df75dd6954ddd92954a569182ed5deedbb695aa54291aedbd59776a5502f5bb6ed0a56a9504bd5a954aeafbfed0dbf6dddf6fdb777fbe97aa5411b6fdb43295ae46edbf6ddb436dceddf77e5e95e4e55295a460abb6edbb6eda0abb6f5bb6eda56a950a46bb6f56bd5a9540bd6edbb4295aa5412f56a552abb2edbb6ed0bd6954a552abb755de9545ddbb6fa5c295ea5eb756a5792954a56a95ea0c465bd6f5bd6f5bd6f5bd6f5bd6fbbeedebb7a95a0c60c6c67bf6fa57aaefbb7b6fa5fa95e65d29aeda56bb2954a5681aedbb6aedbbeefebbeeda5682ede06bb7aefbb695aebb7a950abb695a65c295a4fb6edefbeeda56baedea542b95a57997a4c6bb7a95aa56a954040,by decide +kernel⟩
theorem r478 : Covered w478 := .cut w478 7 r479.cover r480.cover
theorem r476 : Covered w476 := .cut w476 1 r477.cover r478
def w481 := halfBox w475 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r481 : Block w481 :=
  ⟨32,0x1dad6fdbf6fdbf6fdbf6fdbf6f5dd77bbf6fdbf177dde97446dbd77dde97446cdbf6fccaa5ea97a44bbe97aa5ea974a5e97744e0e06e06dbf036bdaf75dd76bdaf375644dd5b6bdaf6bdaf6ddb76ddd775dd7137540dd500375dd703bb9b6bcfafebbbef5bb6f5040eadaf6fdb4375bb76ddb6edea56836ddaf6de0ca552af5a568103b77dbf6fdd6eddb76dbb7a95a0db76ddb7832938375daf6bcdaf2edbb6af5a5682f50a56b9011abebdaf6fdb4375db76dcdd76dbb7af5a568295a46bd6f7bd51a95a040eacdaf6fdb4375a5503b77dbf6fdd6954ea5e8375a55011b6bdbf6d0dd69540ecadbf6fbb6eda56ab6dce0faef5edaf6bdaf36bca56a9746daf295eadd437540dbe970a542974a5ea9375dd5375406daf6bdb775faf6dddfeda5691b6dcdd775c0aa569375dd710375dd7039b297a5c2950a5ea974a54295aa5529375dd503b75daf75dbf77ddf7704dd5297a0dd411b6bc5df77ddf6fdbf3750dd4137764ddd936fbbeefdbf6fdde97406a5d2b6fcdbf77bbe97aa5e90377dbeefbbe970aea5e931b6fddf6fbbeefa5c2ba97a46ca5d2bbedfbfeffdff7fbff70e5ea939740fbf1befcbb6f7bb6efbb7aaf5a56812f5a5693effb431bab6fdbf6fbbef7a5d1a97a0ea5d297a0dde97a5c11b6fddf97a5e91b2efbb42eda542b6ffb695a0bb6eda542bb2f76a55295aea5d283f5fafebfaef5eafaf3bf76fd52f5bdef546ebd43f5cabd536bbaeebea56a95aedaf3776a55295ea56a950dd5a954a5528297a5c2950a5d297aa4dd77540edd777dbff7a5e81177ddf75445ddbeffdfeffdc11befcfbeefbde9746ee5eefa5eaf76a5d382bf7fd7f5eefdf397e5e95ea5eba950bdda974e5728297a5c293b75fd7f5a56ba95a40a5e97a5c3a950add6954046daf77ddf77dd775c4ddd937764faf6fdbf3ede5f95e56babefce5e95eae5d0395a5682a97a5c2950a5d297aa4dd77540edd777dd53776fbff70fd4395e56a9377dd77764a552b75046cdd6954a552b75046edaf6bdaf375daf6bfafedfd79540faf2b77dd77764a552b750eeddfebfd7974add7776a552b75046faf6bdd5b776e552b375a552954add411bb397e5f97a5ea970a5d397cea5ea950e5f3a97aa542954a5ea950a5d1036fdaf6bdd76bfaf95e56ab77a5d2974add43b95e56b37504e5695a4e60ce,by decide +kernel⟩
theorem r475 : Covered w475 := .cut w475 8 r476 r481.cover
def w482 := halfBox w474 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r482 : Block w482 :=
  ⟨21,0x17afeffafeb7afebfd7ebfdfeffbfed0efd43f5046faf3f504fd53a9bebce07bdef7bdef7bdefbb682edea067bf01eb7aef5bd6f564bb6ed0bd412edbd43aaf5bd6f54bd5aedbd6edbb6edaabd6f5a046bb7af5bd682f50bd7911af5bd5029eb7adebcbd7edbb6f5bd503af5bd502f5bd53af5046acbd6f5bd6aaf5e7dd2f5040efadef7adebbd7f5bd6f54e4fd6f5e4a60eca,by decide +kernel⟩
theorem r474 : Covered w474 := .cut w474 6 r475 r482.cover
theorem r442 : Covered w442 := .cut w442 4 r443 r474
theorem r440 : Covered w440 := .cut w440 8 r441.cover r442
theorem r438 : Covered w438 := .cut w438 6 r439.cover r440
def w483 := halfBox w437 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r483 : Block w483 :=
  ⟨13,0x57b5ed9f7bd4377dd775c05bd7765dd775dd7704c5dd82f5dd775dd59375cbd6f5bd52f564ea0eabd777dd41775ddaf5dd775cad7a83a99f75bd7765dd775dd7704c5dd829775dd9af5fd7f56ebd6f5aad5a83b77dddb75dd7375605bd7765dd775dd7704c5dd81775dd9b75dd77564dd72f5edd775cbd79a95a0e5bd776bd41775dc1af50baeaebeea4,by decide +kernel⟩
theorem r437 : Covered w437 := .cut w437 3 r438 r483.cover
theorem r435 : Covered w435 := .cut w435 1 r436.cover r437
theorem r421 : Covered w421 := .cut w421 7 r422 r435
def w484 := halfBox w420 4 true
def w485 := halfBox w484 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r485 : Block w485 :=
  ⟨23,0x5eb7af36bfaf37ddd77560fb56fdb736ddb76ddb439b6dc0add775dd73b6ddb436dcdb76ddb76d0edb703b6bdd7b75cfd775a57b95cae04dd775dd775dd7b75ce4dd591813fdfd436dfb73f5fd795a404ce5ed7f5fefd005fdaf5bd68116f7beedbbfaaedbb6801ef5bd6f5bf6dbb7aede06cabb56f5deeddb6edeabb691b6dcdb72edebd76dbb6f56edb736dcbb7902edea07beedbbf82efbb42efeae6bd6edbd5af504bd6f54bd5af56bb695aa54295aa541295eaa57811fb5fefdbf6ffee0bd429ef7bf36ddb42edbb6ed0bb79bb6ddb42ede0bbeed0bbfbabf5bb6f50edd7954a57aa95e047edffff6fdbffb82f50a7bfedfb6edeeafb41ef7bf2efbb42efeaefd795e579295e04cceadaf6bcdf77dcdd7756dd7016fdb736ddb76ddb439b6dc0db76dccdd775dd73b756dd7756cdaf6ddb72950edb6950a543b75dd695e46e57295a4a56813aedbbfaed0bd69540bafaebaea7adebcdbfed5bf6dcdb76ddb76d0e6db7036dfb732bb6bfb7edfb7edfd401bbf50db7950e5436da57a950e572950ea552b954efaf95ec07bd6f5bd6f5bf6dbb781b1b6ddb43edccbb6edbb42ede685d3aaedbb6eda56aa95aa57a954a0bb6f50bd4295a086fa1b4eadaf6bc5bf6dcdb695e0db76dcca543aedbbfa950a542ebee26e89b4a47adebcdafebcdd77ddf78375dd775e44fd7fd0e5533af5a552070eadaf6bcdd775cdd69544ebd6954e21e8870adaf6bcdd775cebd695aa56a17ee05d017040,by decide +kernel⟩
def w486 := halfBox w484 7 true
def w487 := halfBox w486 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r487 : Block w487 :=
  ⟨19,0x15ed7b65ed9eb7af1ebcdaf6bcdaf16b5ad6b5af75bd7b75bd695ae4dd69540c6cc5ad6b5aef5bd775a57a91b1b75bd7b75dd52f5a56b92f5a55031b75dd7b75bd695ae4dd69540dd775bd695ae46dd775dd7933375dd775c4bd6f54e6a543a91fbbd6af5a569207e81c397b5ed97b6daf6bcdaf2f5bd52f56a55392f5a553887a21c2bebbd7b6bdd7a95eadae95ea57897aabd695aa56a17ee05d01704,by decide +kernel⟩
def w488 := halfBox w486 1 true
def w489 := halfBox w488 3 false
def w490 := halfBox w489 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r490 : Block w490 :=
  ⟨18,0x76bdaf36bc5bd6f5bd6fdb736dc6dbf295ea55295aa57a954a56802950e5be950a542ebee26e89b4,by decide +kernel⟩
def w491 := halfBox w489 6 true
def w492 := halfBox w491 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r492 : Block w492 :=
  ⟨13,0x17adebc7af16fbb56fbb6eda56a95aa57a95460a0bb6f50bd4295a0a86fa1b4,by decide +kernel⟩
def w493 := halfBox w491 8 true
def w494 := halfBox w493 6 false
def w495 := halfBox w494 8 false
def w496 := halfBox w495 1 false
def w497 := halfBox w496 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r497 : Block w497 :=
  ⟨1,0x695,by decide +kernel⟩
def w498 := halfBox w496 3 true
def w499 := halfBox w498 4 false
def w500 := halfBox w499 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r500 : Block w500 :=
  ⟨15,0x1fafedfb43b6bdaf36bcdb76ddb7b6ddd42f5a56bb75dd7b295400eabb6edbb6f5a568283b6ddb7b6bdaf36bcdb695ea54295aea5502edbb695a0a56a950a56baaedbd436ddb7aedea542a95a4dd775ebd695aea5501ebfb7ebfb7f50ee5502edbb6f5a56829540efd6f5e0adb76bdb6950e0dd436da57a950a56a950ea552b36dfb76ddb76de0db72bb75fd76bdb7750ee572edbd42f50a56ba902edbb6edaabd6f5a55283b6ddb7750edd43756db76da543a9504dd6f5a55295add59295ea552950a56ba9ebfb6edebd42b6dbb695aea54295eaa569375dd52f5bd5295aea5503f5bb6f50bd43bedfd7954e5503950bb6edabd69540a552950eadb7750dd5b6ddb7a9504db76da578295ea54295aedd6954a5782954ac6,by decide +kernel⟩
def w501 := halfBox w499 7 true
def w502 := halfBox w501 4 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r502 : Block w502 :=
  ⟨25,0x6eddd775db76dedd775dd738137564db76ddb7bb6ddb42edbb76dbb7b6da54295e0a552ab836ddb7b6dbb76ddb6eda56b82b8312edbb6edbb682baaf5dd7754bd7aaedbaeebabb7aaedebd436bdb76ddb76ddb43b6dc06bb6f50bb6f5bd695446bd6f5a552954a0add6954a552b75a5790375bd7a95aa55036ddb76dedd775dd77546ea56837540dd433aedbb6edbd4282f50bd6954a56af56a552950a552baedbd4295aea40bb76ddb76ddb436dce0bb6edbb6eda0aeadd6f5bd6baeddaeebebb7aaedebd436bdaf6ddb77500e6dd436bcbb6edbb6f50a0bd4375a552954a542954aebb6f50a56ba903375bd7aedbb6eda0db6edbb76ddb42edbb43aabb75db76dedb76dcbb6edbd6eda5691ab6da543756a552b812edbb6b75dd6f5a56b93756bb6950a5692b836dbb76ddb76de0aedd76ddb76ddb73812edbb6b75dd53756bb6950a5692b832edbb6f5bd5a9540aeabd6f5bb6edabd42f50abd79375bd7b6bbb7aedebd6edbd42f5a552954a57a91aedebd6f5a551af5e0daf6da543b6bcdaf2eda56ba950bd5a954a57aa95aa54295e4a0bb6edbb6836ddb76dcedb76d0db76dedd6eda569036ddb76de0ce0bb6edbd6f56a5502baaf5bd6edbb6af50bd42af5e4dd6f5edaf6ddd76da5411b6dcdd43aedbd4295aea56a950a57928311aedbb6edaabd6f5a55283b75dd76ddb7b75dd775ce04dd591775dc16f5deeda56a95a405dd775dc11af5bd695add5a95e4a568139775dc375a55295e4adb76ddb7b6dcedb76d0db736da57a950a55295aea56a9540bb6ed0a56a950a55295aea569375dd695e4a55036ddb76ddb436dce0dd775edd6f5bd6a95aedb76dcdd5aeda56bb75a57a95e0a56912edbb4295aa542954a569375a57a954a552bb75dd6954ea55031775dd7740db76ddb436d5de9540dd5a954edb76ddb783295aedd775a57929540bd6954a56a95ea542954a56ba95a4dd775ea550375dd775dd793b6ddb76dcedd775edd5a9540dd6954a57a950a55295aea54295a4c6bd6f5a551295aa57a954a54295aeabb6eddaeedebb782ededb6eda56ba950a57aa954abd695a0bb76ddb6eda56b82eda56ba954abd695a0cbb6edbb6836dbb7aedbb42eda56a950aa5502ededb6eda56ba950a55295eaa552af5bd6a95a0bb6edbb6836ddb76d00bb6eda5683aededb76da543a950a57aa954abd6f5aa56831aedbd4295aea5692f5bd695a4dd695ea55295eaa5502edbd7ebbb7aedebd41036bdb76dcdd76ddb7750db7036dcdd4103aedbb6edbb682af5bb6f50a56903ab75bd7aedbb6eda0bd7f5fd6f5aebd79036ddb76ddb43b6dc0bb6edbd6f56a5502bb75bd7b6ddd436bcbb6f50a56ba95aa54295e40a46bb6edbb6aaf5bd6954a0edb7750db73750dd5b6ddb76da543b6dc0a56a9504db76dcdd76ddb437564dd5a954a56bb6ddb76dcecdd775a57b7564a55295a0dd6954a55295a0ebd6f5a551295aa57a954a54295aeabb6edbb682edebd6f5a0db76ddb6950edb702eda56ba950a55295eaa5692f5bd695a4dd6954a57aa9540c,by decide +kernel⟩
def w503 := halfBox w501 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r503 : Block w503 :=
  ⟨25,0x6eddb76bdb782edea7aeebbafaaededad6b5ad6bdb775dd6edbd436dbb695aedd695e0a44bd76ddd4295ea5529031b2edbb6f55aef56bd592eddb695e0db6ededb76d0a57a954064aadd7754bd6f5bb6950aa57a95aa542954a40bb76ddb76ddb4382b75bd6f5bb6950aa56a950a5529031b96b5ad6bbb6edabd6f5bd69544a552831b2edbb6edaabd6f5a55282edbb6edaabd6f5a552831baaedbd436b5ad6b5af6ddd431b2edbb695aabd695a0bb76da542af5a56831baf5a56ba902eddb6edea7aeebbafaaededaf6ddb436bbb6f50dd6eda56b7504a552bb6ddaf75e0cdd6f5daf75ea57a9183aedbb6af5bd6f5a5692954a0bb6edabd6f5bd695a4a552832edbb6edaabd6f5a55282edbb6edaabd6f5a552831baaedbd436bdb76d0dd43af5a56ba9032eddb76dbb76dbb6edaeae0bb6edaeabd6edbb6af5bd681375daf6bbaf6bdd76ddb4295046daf2b75dd76ddb76d00dd41375646daf6bcceebb6edbb6eda0db6edebd6f5a55129540bd76dbb7a95046aabd6f5add775a5512954a0bb76ddb6eda56b82af5bd6b75dd69544a55283375dd6edbb6eda56836da57a950aabd695a0bb76ddb7b75a5502af5a5683375dd71911b92f5bb6edbb6950aabd695a0bb6f50bb6eda542a950acbd6f5bb6f50a5692f56464eabb6edabd436bdaf6dbaeedaa5683750eebb6ed0bb6950a56a954a552af5a5683aedbd4295aea40bb76ddaf6de0bb6edaeabd5ebbb6f50a4dd76bdb76dbb6eda56ab6dce0bd6f5bd6ab6ddb7b750dd4375ca57a8392f5bb6f50bb6eda542a950a4ea7aeedabd436bdb6eda5682f5a5683aedbd4295aea40c6bb6edbb6f5a568283b6ddaf6de05bd6b5ad6bdb6edbb6a95aec6c05bd6fdb6eddb695eaec0bb56bdb76ddd69540ecdd76dbb695aedd6954046bb6950ea5af756dd5a954a56a95eabb695aa5692eddb76ddb782eda543ab75a55295eabb695aa569301bb6ddaf6de05be950a543ab6ddaf6de05be950a543a95a4dad6b5ad6bdb775a5529540c6cdd7755af7564a56b7564db695ea54295aa55295a4dd6954a55036ddb76ddb438375a55031b96b5af75bb6950a5691b375bd6954a5691a95ea542954a56bb6ba57a95eaa55036ddb76d05bf6ddb7b6dc0bb6eda542a95a0edb6950a57936da57a950a55295aa552bb6bdb76d0dd6954a5503b6ddb7b6dcdd7756a550295ea542954a56bb6ba57a95eaa550336ddb76ddb76de0db73816f5bf6ddb7aeda56b802f5bd775bd695aea57a9375a55295eabb6ed0a56a95a4dd775dd792f5bd695a4a56baedbb4295aa5693016f5dd774bb6eddb695ea57aaa95a40bd6f5bb69504a569375a57a954a06edb76ddb6950e05be950a542954a56bab6ddb76da54382eda56a950a55295aea569375daf6ddb69500a543b75db695ea54295a4dd5a954a543a95a4dd6f5ea55295aedd6954a57aa9540db76bdb7836ddb775db695e40db7016fdb6eda56b82edbb695aaa5683b6da57a950a55295a4db695ea542954a56a954aedd76bdb6950a54295ae4dd695ea553b75a55295eaa55031aedbb695a0a56a950a56baaeddb6eda5682edea552af5a5682eddb6edeabd695a0cbb76dbb695a0bb695aea552af5a5682eddb76bdb782eda56ba954abd695a0c6bd695aea5692f5daef5bd695aaedd6f5dd695ea46daf75dd775cedd43b2f5a56ba954bd42af5edd6954a55295ea56a950a55295eaa5502ed7aeedfaef5ebd782836ddaf6ddb775dd775e46dd775dd51837540db76ddd403382edbb6aedbb6edbd6eda5411aaaedbd42f5bd695a4bd5a954a0bb6f50a56903aaedbb6edbd695a0a0edb76bdb76dcdd6954a550295aea55036ddb7b6ddb775dd529546db72954ea56836ddb4336ddb436dca57a950dd5a954a56a954a5683aedbb695a0a56a950a56baaedbd436dbb695aea542af5a56ba95a4bd76bdd7af5a56ba954bd42af5edae95ea57a95aa542954a57aa9540c,by decide +kernel⟩
theorem r501 : Covered w501 := .cut w501 4 r502.cover r503.cover
theorem r499 : Covered w499 := .cut w499 7 r500.cover r501
def w504 := halfBox w498 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r504 : Block w504 :=
  ⟨27,0x56b5ad6b5adebdaf6ddb76ddb7803aedbb43ab6bdb76da5403aeda56a950a56ba9ebdb6950a57aa95a4daf75ebd695aea55031b316b5ad6bbb76dbb7aaebbb7b6bdb76bbd76d5af75cdd702954ae0e5ad6b5ad6b5ad6bbb6edabd6f5bd695a4a552831b1b1aedbb6af5bd6eda542a95ea552833aaedbd436bdb7750ebd695aea40bb6edbb6f50a0edb76ddb6eda5682954a56bbb6bdb76bdb6950ea56a9540edb76da57836dca57a950a55295aedae95ea57aa9540bb695aa54295aeabb76dbb7aaf5a5682edbd43a95a4bd76bdd7af5a56ba954bd42af5edae95ea57a95aa542954a57aa95406c6bb6ebbb7836ddaf6bdb76ddd401b836bcbb6edbb6edbd695a0aa5502edbb6af5bd6eda542a82f5a56936dbb7af5db7750a57a82f5a5693183aaedbb6edbd4283b6ddaf6bdb76ddd401a95aa553836bcdb76d0db736da57a950a55295aa55295a0ebb695aa54295aeabb6f50db6edea542aedbd43a95a4dd6f5bd695aaebd7b75a57a95eaa550319ebdaf6ddb76d00ebb6ed0eadaf6ddb69500edb695ea54295aea7af6dbb7a950aa56936bdd7af5a56ba95407af6bdb76ddb7750dd7003aedbb6f500eadaf6ddb69500ebb695aa54295aea7af6dbb7a950aa56936bdd7af5a56ba954067adebfb7ed0bb7bf5bd78395a5792ab6ddb43750db695ea542950ea5529ebfb7ebfb782edbb6f500efd6f5e0adb76bdb783750db695ea54295aa543a954a6cc,by decide +kernel⟩
theorem r498 : Covered w498 := .cut w498 4 r499 r504.cover
theorem r496 : Covered w496 := .cut w496 3 r497.cover r498
def w505 := halfBox w495 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r505 : Block w505 :=
  ⟨22,0x56f5bd6fdb56fdb76decec5bd6f5bd6f5bd6f5bd6f5bd77bb76dbb7aaededb76da57ba95ea4bb76dbb7aaedea56900031b1b6dbb6edaebb7b6d5bf6d5bf6ddb7836dce6db7396fbb76d5be950ea57ab177bd695a46bb695aa56a95e4a56bab6dbb6edaebb7b6da57a95ea4cbb695aa569774406dbf6dedb72ed5beeddb76dca57aa95a05bf6dbb76da57ab836ddb432ed5be950a542954aedb6950a57a95ea5529b6dbb76da57a950a552a95aeca552b9efa56a95a4c600,by decide +kernel⟩
theorem r495 : Covered w495 := .cut w495 1 r496 r505.cover
def w506 := halfBox w494 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r506 : Block w506 :=
  ⟨3,0x76bdaf36bc,by decide +kernel⟩
theorem r494 : Covered w494 := .cut w494 8 r495 r506.cover
def w507 := halfBox w493 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r507 : Block w507 :=
  ⟨3,0x5eb7af1ebc,by decide +kernel⟩
theorem r493 : Covered w493 := .cut w493 6 r494 r507.cover
theorem r491 : Covered w491 := .cut w491 8 r492.cover r493
theorem r489 : Covered w489 := .cut w489 6 r490.cover r491
def w508 := halfBox w488 3 true
def w509 := halfBox w508 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r509 : Block w509 :=
  ⟨23,0x15ed7b65edb6bdaf36bc5bd6f5bf6d5bf6dbb7b2edaebb6b1775bd775dd1a95a4dbf6dedb72f55dd96fdd4375cbd79776a5512edaebd6954ac6005ad6b5ad6bdd775bd7bb6bdb775a5503b6da57a950a57a954a56ba95a4dd6f5edae95ea57a95a40c6cc5ad6b5af75bd7b75db775a55036da57a950ea5692f5a553a95a4bd775a55295ea56901b1b75bd7b6ddd76ba579036bcdb76d0db7375a550295aebd6f56a552950a57a954a56ba95a4dd6f5edd6954a57a95a40c6dd6f5db7750bd792f5aedaf6ddb695e0edb6950a57a954a56ba95a4dd6f5edae95ea57a95a40dd6f5edaf75db69504edd6954a57a954a56ba95a4dd6f5edd6954a57a95a406dd76bdb6950ea569375bd7b6da54295ea55295aa541295aedd775edd76bdb6950a5439375a57a954a56a950ea5691b3375bd7977dd76ba5791775dc2954a56ba95a4dd775a5790375db7750dd6954ea5693375dd775a55391af5a553a95a4bd775a55295ea5690375bd7b75dd775a57912f5a553a95a4bd775a55295e40cdd6f5edd775dd695e4edd72f5a553a95a46dd6f5edd775dd6954e4dd5af5a553a95a4c6a5683917fbd416fbb429504bafaebae,by decide +kernel⟩
def w510 := halfBox w508 6 true
def w511 := halfBox w510 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r511 : Block w511 :=
  ⟨17,0x15ed7b65ed9eb7af1ebc5bd6fbb6edbd6edbb6f56abb6aede4bb79aedea005ad6b5ad6bbb6f5bb69504bb7aaf5bd695a40c6cc5ad6b5aef5bd6f5a55291b1aedbd6edbb429504bb7aaf5bd6954a0c6bb6edbd69540bb7aaf5bd6954a0bd6f5abb6edbb42950a57aaf5a56811aedbd42f5bd52eda5429504a57aaf5bd6aedbd42edbb42950a54295ea46ccbd6f54bd6f5a55129a95e0a4,by decide +kernel⟩
def w512 := halfBox w510 8 true
def w513 := halfBox w512 3 false
def w514 := halfBox w513 6 false
def w515 := halfBox w514 8 false
def w516 := halfBox w515 1 false
def w517 := halfBox w516 4 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r517 : Block w517 :=
  ⟨24,0x6f5dd577bd43aaf5bd6f5db76bdd7836dcbb7af504bd5af5ea45df75db76bdd78116f5dd6bdd775bd76da57a950a56a93b101775bd770dd6f55df75a579375cae046edd76ddaf75e045bd77dd6954a57a95a405dd6f5dc375a57811ba9375dd775dd6f5a56ba95a4e40dd76ddd4375db77505bf6d0dd6f5dd695eadd5b75c405bd77dd5037506edb56fdb695e0edd695e0add775e04e4cdd7755dd775df75c04dd4391977bb6ed05bd77a5501775bd770a5411aaedbb695aae5de954a54295ea4bd6f5a56a95a405deedbb41775bd775dda954a57811775dc295405dd6f5de9540a5411aaedbb695aae5de954a54295ea4bd6f5a56a95a40c5def50bd5775de9504a542977bd42954a46ea4dd6f5ebd6f54dd775dd793756bd6954ea40dd6f55def50aebd6f5bd775bb6f50e4bd5af5ea4dd775dd76ddd775edd703750edd5911775dc2edbb416f5df6da57a95e40dd695ea5502aedbb695aaedd695ea55295aa57a92f5bd695aa5690375bd7aedbb4375dd7b6dbb695aea5412eda56bab75a57a954a57a92f5dd775a579295e40c5def50bd5775dc375bd695ae5dda950a5792950abd6f56a55291ba9375bd7b75dd52f5bd6954ae40cbd6f54dd6f5edd7755df7504dd43af55def504bd439375dd52f5bd5775dc1776bd412f504eca6dd6f5dd6f5eaedd775db7750edd4375c4dd5af5bd6f54add6f5edb775dd775e40db73750dd5af5bb695aa542950aa56b92f5a5502b75db7750bd775bd695aa5692bb7504cbd775bd6f54ea6e4c,by decide +kernel⟩
def w518 := halfBox w516 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r518 : Block w518 :=
  ⟨23,0x15ad6b5ad6bdd6f5dd6f5bd6f5abd6af504eae7af6bdb76ddb76de00ebb6ed0eadaf6ddb76ddb7803b6ddb42edbb6edbb42aaedbb42bb75dd6f5a56bb7564bd695aedd6954a57aaedbb695a0a56a95ea56903a9375bd6f5ae7af6bdd775dd793af5bd53ab6bdd775dd793b75a57a954a543a9031b316b5ad6bbd7755def50eabd6eddb6edeabd6f5dd6f5e4a0bb6f50e4dd76ddb76ddd6eddb76da543aa95a4db703bb75dd775dd56bdd5bb75dd695eec4a56b9011775dc2ed5bd6f5bd77db695ea5790302f55de954aa57a9540bb695aea5bd776a55295aa54295ea4bd6f54bd6f54a56a95ea56903a9375bd7af5dd6f5e4bd7b75dd775dd5392f5a553a901b1b75bd6f55dd7705ddaf504aebb6ebbb7836ddd76bdaf75daf6bcdd591b9036bcbb6f5bb6edbb6eddb6ededb72edea0a0bd6edbd6edbb6f5bd695a40a40bd591903aaedbb6edbb4283b6ddd76bdaf75daf6bcdd591b9036bcdb76d0db73755ad6bdd76ddb76d0a578295a4c6db76ddd6954ea5683375dd76dbb695aedb6950a57836da57a950a4dd76ddb7b75a55013375dd775dd7139b6ddd775a55103756ca569190396b5ad6f5def5dd775dd53af5eadd695ea57a92eddb695ea57aa95a40dd6f5ebd6eda541295aa57a95a40c6bb76ddb775db775040ebd6edbb6a9504eadb76ddd69540ebd6954eabb76ddb6950ebb695aeadb695ea57a9375dd52f5bd69544ebb6eda568295aa57a95a40c5dd77dd577dd43af5e04bb56fdb7750a57a9540db6ed5be950aedb695e0c5bf6dbb695ae0dd695ea55036dbb56fa542bb75a55295e0c6bb695aea5bf6d0a57a950a57a9375dd7af5ebd6f5a551295aa57a95a40dd775dd792f5bd6f5abd693aeddb76d05bf6d0db72950ebb695aeadb76d0a57a95ea4dd6f5ebd6f5a551295aa57a95a40c6ea4dd6f5bd6baf5baef5edaf75dd53b750daf2f5bd6f5bd695aaa4bd43aaf5bd6b9375daf75dd53b750daf375a57a954a56a950e4dd6f5ebd7a954ea40c6dd6f5db6f5bb6edbb42aeda4edd6f5bd538375bd775bd7939b75dd76dbb6ed0edd413b2b9ebdaf6ddb76d00ebb6ed0eadaf6ddb76d00edb6edbb6ed0abb6bb6ddd76dbb695ae40bb695aedb6950a57ab6ddb695e0a57a95a40db6edbb6edbb682aedbb42bb75db76dedd412f5a56bb75a55295eabb6eda568295aa57a95a406db76dbb6ed0eedb76d0bb695aa56b836ddb6edbb43bb6ddb76de0bb695aa56b81b3a9375bd775bd7ab9ebdaf75dd775dd5393756dd775e4daf75dd73b3750ebd6f5aeadaf75dd775dd5393756dd775e4daf75dd73b3750edd6f5a55295aa5437564a57a95aa552950ea40dd6f5dd6f5bd53ab9ebdaf6ddd76ddb76ddb43b6dc040ebb6edbb403ab6bdb775db76ddd6954edb70103b6ddb42edbb6edbb69500aabb6950aedd6f5bd6baedbb695a0a56a95e4dd695ea552836ddb42edbb6f5a552aaf5a552bb75bd7b75bd6954a569295ea56901b6ddb6eddb6ede0eedd76ddb695e04dd6f5ea5538375dd6f5eedb6edbb695aaedd775a551295e0db695ea54291b3a9375bd6f5aebd5ebdaf75dd775c4ebd7a9375daf75a5539375bd7a954ea4067adebfd6f5efafedfd43aedbd4392ab75daf6ddd775c0e4dd775db7750edd4136ddb7b6ddb42eda56a95ae0dd775a57ba95e04eadd775e7afebfd7edfb43f504ebd6edbb6ed00bd413ab6bdd76ddb437504edb76ddb436dcedd775edb76da578295e40dd69540ea46cc,by decide +kernel⟩
theorem r516 : Covered w516 := .cut w516 4 r517.cover r518.cover
def w519 := halfBox w515 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r519 : Block w519 :=
  ⟨17,0x56f5bd6fdb56fdb76decec5dd6f5dd774645dd7745ddb6dbb56f5bd77db6edbb695aaa56b90036d5bf6d0db73b2bb75bd5775dd7705ddb755df754dd73756ec4ae64c600,by decide +kernel⟩
theorem r515 : Covered w515 := .cut w515 1 r516 r519.cover
def w520 := halfBox w514 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r520 : Block w520 :=
  ⟨3,0x76bdaf36bc,by decide +kernel⟩
theorem r514 : Covered w514 := .cut w514 8 r515 r520.cover
def w521 := halfBox w513 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r521 : Block w521 :=
  ⟨3,0x5eb7af1ebc,by decide +kernel⟩
theorem r513 : Covered w513 := .cut w513 6 r514 r521.cover
def w522 := halfBox w512 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r522 : Block w522 :=
  ⟨3,0x57b5ed97b6,by decide +kernel⟩
theorem r512 : Covered w512 := .cut w512 3 r513 r522.cover
theorem r510 : Covered w510 := .cut w510 8 r511.cover r512
theorem r508 : Covered w508 := .cut w508 6 r509.cover r510
theorem r488 : Covered w488 := .cut w488 3 r489 r508
theorem r486 : Covered w486 := .cut w486 1 r487.cover r488
theorem r484 : Covered w484 := .cut w484 7 r485.cover r486
theorem r420 : Covered w420 := .cut w420 4 r421 r484
def w523 := halfBox w419 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r523 : Block w523 :=
  ⟨14,0x1daf6bdaf6bdaf6beaf7bdaf77ddc3770626e89b44aec6ec6,by decide +kernel⟩
theorem r419 : Covered w419 := .cut w419 8 r420 r523.cover
theorem r417 : Covered w417 := .cut w417 7 r418.cover r419
def w524 := halfBox w416 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r524 : Block w524 :=
  ⟨16,0x7eb7adeb7adeb7adeb7efeb7bff50fd421be86d39329b29baebbaeebfaeebbaeebbefebbaefb646d311bc46d13a9b3a9bebfafeffd43b1eb7ae9ebafaf3aebbaeaebafafbebecfb7f50fb7f5086fa1b4efafebefaf91bc46d313ebfb7bed81fbbebfafbebe41f1070cfd7f585fbbf545f3017405c101eb7aebebcbaeebafafebeefafb1eb7aebebcfafedfd43bebe46d11bcc47adebafaf3ebfb7bebe41c107ccfaff5efd515c45f3017405c1028fb3edbf57ddf76fd43f7fd433bf5bdef76bd6f5abd5833f5efafb13effbfedecfd7ebfd7b03effb73f5086fa1b4efafebefb7f50efaf91bc46d310fb3edbebfd7af5e7d73f7fd7af5e7d7193f5fd617eefd515445f3017405c103f57ddf76fd43ebcebeef7bd412f56fd7bf5fafbb3ebfbff5086fbbedfbfbf50cfafebefafbebfafabedfd43bedfd43ebee46d11bcc47effbcfd507041f31fbfef3f541c107cc6faff5e7d5f54cfdff5e7d7193f5fd7bf5457117cc05d017040a6ec,by decide +kernel⟩
theorem r416 : Covered w416 := .cut w416 6 r417 r524.cover
theorem r368 : Covered w368 := .cut w368 4 r369 r416
def w525 := halfBox w367 3 true
def w526 := halfBox w525 4 false
def w527 := halfBox w526 6 false
def w528 := halfBox w527 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r528 : Block w528 :=
  ⟨18,0x1f6edbb6fadbeceefbbeed1ab5bd6fb5bef6f3dbcaf6fdb4ef33bbaeecbbaa6f6fdb41f33bbeefbb46aeefbbeed9887a21c2bdbf6d3bcceeebbb2eea827609c183bbb6edbeeefbb6acd6f5bef6f3dbcaf6fdbeee93bcceecbbaa6eefdbeefbb6a41c107ccf6fdbc21eabdbf6fbba4ef33bb2eea827609c183a7b9ed3bbb6ebbaaefabb4ceeebbbeef1bbca6f6fdbcf6fdba4ef33bbeef3bbcaeecbbaa69ee7b4eefbb41f33bbaeec87aa6f6fdbcf6fdba4ef33bbeed2bbb2eea827609c183bbaeebbeaed33bbadefbb6f6f3bb76eb2bdbf6fdbaf6ebdbf6eb93b64ef33bbeefbb44edb2bbbeef0bbaa6eefbbeed107cceeebbbeef087aaf6fbbaf6fdbe4971a5a4ef33bbeef0bbaa09d827060e4f6dbbeffa506af6dfb77fddf7781b9bb6edbbceedbfef43a50eef23bee66efbb6ffbd0eef23bee646aef6fbbacf6efbb7edbb6edbf6ea901bdbf6f3b3bbeefbbcceefabbbeef3b3dbdefbbeee9ab5dd743bbdf77bbefbbb621e82bbba96983bbbeffa506b6fadbaef6f3db76f32bdbf6e3beef6f3db4ef33bbeee3beeeef3bb4ef32bbbaef9bbc2ed8bbaa6eefbdeef607eef6fbba41f33bbaf79bdceeea5e6971887a21c2ba5e963beee953bcceeebbe6ef0bbaa09d8270607effbcbeffbfef3bfbec6efbbceedbbccadef7deef7bbefa83abbbeebbfbcfedfbcca7effbcbeffbfef3bfbec6efbbceedbbccadef7deef7bbefa83abbbeebbfbcfedfbcca4eefbb6ffbdef7839bb4eeef3bbafedbaeeabb40aed33beccefb1bbeef3bbeefbbbec6efbbceedbbcc4aeefbbaefaabbe6ef29bdbf7fdd08efbbdbcf6fdbef6f93b64ef33bfef63feeeff3bf4ff33a5e963beeeed3bcc0aeefbbaefbbbb6ef30bb62eea9bfbff7bfb41f33bbaf79bdcaeeebbe6ef087021eabfbff7bfb41f33bbaf79bdcaeeebbe6ef087021ea93bbeee07eeeed07cceeebbe6ef087021ea9ba5e963beee953bcceeea5e6970bbaa09d8270604e,by decide +kernel⟩
def w529 := halfBox w527 7 true
def w530 := halfBox w529 8 false
def w531 := halfBox w530 3 false
def w532 := halfBox w531 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r532 : Block w532 :=
  ⟨20,0x16edbb6edbb6a66edbbcc6edbb46ef137bdf77baf6fbae0eaeefbaedef7ddeeb5beeb83abbbeeb93bbeedabdaeebde0eaef9abdb76ddbc77fdd06eddbf6fddee9429bb6ef1bba46f77dbe96276ee96abe5e9682760604e76ddbc6eddb77dbb6ee3b66f772a5006ed29bb6ef1bba48ef9923be8edbbdbf77dde97e5600e76ddbc6efddf77a5008ef9923be8edbb3bbef7ddef699bfef591bfef41bbd6ed3a56e941bbef59bb4ef7a5066edbbe95993a5ce943ba560e6fdbf4b76bda6febd640af6bd06ed2a56a94023be8edbbbbaf6bd66febd64ef71bf66efbba9799bb4a95aa560eaf6bd0a9423be8edbabbdeefa5e06fdbf66fd3bdaf63f6e0e96a5e08efa3b6ecaaeebbeaed2bb6af6a50eaf6a50aefb8bb62eea99bb6edbb6eda99bb6ef31bb6ed1bbc4deebbaed1abbaed2bdeaf6bd46eaf7887021eabdbe97a5ee76dbb89592a5a8efbbdbe97ba5e97a3beeceefbbae97aa5eaaeea56a9daa5ea978bbaa09d827060,by decide +kernel⟩
def w533 := halfBox w531 7 true
def w534 := halfBox w533 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r534 : Block w534 :=
  ⟨18,0x15ed7b4eeebba76dbba6ef2bbaedabdeae76ebdaaf6a07081fb9bbaeebbaf7babdea4aeebb4af6bd4eaef887a21c299dbf6fdbeed3a56e9439bb6ee9dba96ba5c6a942a5ea95aa50ea76dbb6eea566aeedbb6eea566e6ee913db76ddb76dbba44e96a5eaec76dbb4a96aa50a97a2568efbb5baeea509c192bba95aa56ea97aa5eaaeea56a9daa5ea978bbaa09d82706,by decide +kernel⟩
def w535 := halfBox w533 1 true
def w536 := halfBox w535 4 false
def w537 := halfBox w536 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r537 : Block w537 :=
  ⟨8,0x6bbaefabb4aedabda943abda942bbee2ee8bb6,by decide +kernel⟩
def w538 := halfBox w536 6 true
def w539 := halfBox w538 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r539 : Block w539 :=
  ⟨17,0x176ddfb742ddb76dda076dbb46eea56aa942a5ea95801df76dbbb75dbb7682a508ef9903295f57dbfcaf6b2bdaf582bdaf42a56a94029db6edbb6febdaf42a5006eea3be8ed9a3be6a6eddb6edbb6eea3b666ed2a3be6c6eddb6ed1dbc6ee9bb6ef2a3be64af6bdaf423fe6ad6a560a48efa3b6,by decide +kernel⟩
def w540 := halfBox w538 8 true
def w541 := halfBox w540 3 false
def w542 := halfBox w541 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r542 : Block w542 :=
  ⟨24,0x1aeebbaeebfaeebbaef9abb4eef2bba0e6aed1abfeffbfaffbfefebbfaeff2bfa6fd2bf60eff3babfa0eff35be9fa7e9ea7aa9c2bf4a9dba7cea9eaa50e9f3aa7aa943abb4a95aa50e9702bb6aee9abdaf6bdaf41abd466fdbfc6ff2bfaf79bf4af5abfaf7abfafebfeaf7bbdc0af79bf4af582bdaf43bbdef6abdaf43b2bdaaf59bfaf6a50640af6bda94039bfef5bfef5903bdcaf6bda9403b02bdaaf5abda6aeebdad43abdaf6bd6af52bdaa942bd46a941aa560e,by decide +kernel⟩
def w543 := halfBox w541 6 true
def w544 := halfBox w543 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r544 : Block w544 :=
  ⟨20,0x1f6ddf77dbf77ddfc6fd19bf4f75df77ddf77edda0a08fdbbdd6fddf6fe99bf66ffdde943bda6e95829df6fddf6fe9a9df6fdbf89d991bff75bf46fd227689da3fe8ff9a823f6e4f75dff77ddef63f6e408fdbb1a81bb76dbb76dbb6eddb6edbbca6ed1db6eeb199bb4a94299bb4a676dbba6ee91db76ddb6efdde943dd894227ee6f75e7089f827666eea5609d811dbf77e506efdd89f9ba508edb93291db76ddb76ddb76fa5f76ddea943a9292a56a94291dbcf77bde95bba50f77bda6ed3a589da27e66ee3b689dbba5a9783ba589f82766a942760476ddbcf77a509d83a5af77dd89fbba50e9423b6e4ce97a5eb76a5aa942bd4a95baa50a942a56aa60e,by decide +kernel⟩
def w545 := halfBox w543 7 true
def w546 := halfBox w545 8 false
def w547 := halfBox w546 1 false
def w548 := halfBox w547 4 false
def w549 := halfBox w548 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r549 : Block w549 :=
  ⟨27,0x176ddbf77ddf77dd0e69d82ddb76dd00ee96a5e0aaf77dbf7783ddf77ddf75bff77bde95a9903bddcef77dde9683ddcf77dd6ed1bb4e95abddc6efdde9699bb4e9583829db6eddb76dbb76ddfb742dda942a500a6477ddb6efddb77aa506476f032991dfb76add6ffddb77abdb76a5aa941aadde640b76ddb742adde6efdd6ed2dde6ed2a56b77aa5a646eebda9599bb4a95802bbddf77ddf77a5a0aef77a50e9681df77ddfb76811dfc77eddab76a50a9682a56a76ea5aa968399db6efa576ea5ae64e97a5ea97aaa560476ddb76ddb76f1dbca476f2bddf6fdde076ddbc76eddf76dda943829bbf75dfb743ba5b76a5aa9438193ddf743ddb77bddf742ddf76a5a0e0eca76ddbcf76dda943aa50a6ee97a5a76ddbca96bba5604cb76ddab76ddb742ddb74292dde076ea5aa96aa560e76da7a69e9a7089f82766a9427606edbbf77ddf77ba50076dbb6eddf77ebda0e96a5ea97aa500666ed29db6eddb6fea50a66ed2b39bb6ee91bb6edbba6ef1bb466ee9bb4a666ed3ddf77ddf77ddef7a56ae95903bddcee97a5e96bba56077fddf77ddf77a5a0b76dda96839a76aeb76ddb742a256e077ddf77dbf6fdbf69d999a7604af77bde95a9df6fdbf77da7a664f773dd6ffa564f773ddf779bfef5a7664f77382bde96a5e6ae77dbf6fddf69e9992dd6fddfa942a5a64b779bfaf6a506fd2a56640af6a56ae69da7a69c1a7669e9811dff75df77edd0a895b83ddf75dff743dde9682b9df77ddf77dbf469d812bddf77dd6ffa564f77039dfb76add6febd69d99039bfa95aa2560e4ce95db6efa564e96ba5cee95add6eebda95992a50a95baa50a96aa560ef77a50e96bddf75bfef7a5664ef773a50e97dde96bbd46fd1a76ee943a5caee959df77dbf77da7a66fd1a7604b779bf6fda7669c193ddf77adde6fdbf69d9a7064c77ea5aa942bd46fd1a76a97aba5e96aa5e6fd1a76a96aa5e0a95baa50a66efa56eea56ea96aa506a9581bb6edbb6ee9bbc6ed19bba6ed1bb4f77ddf779bf4e95b9df77f1bf6fda766477dbf69d91dfc69da7ca6fd1a760e69da7a69f1a70ae97a5e95a7ae6fd225e69db9a7a0a9419bbe96a5e6aa94193ddf77bde95abbddef69bb4e9581bb6eddb76dbb476f1bb4a6ed2bda942999bb476fdd77fddb7783ba50af75dff77dd0f77dde6fea56ae89583ba5e97a5e96baa5ae69d813dd77fdd0ee97a5e0cf77a50e96add6ffa5a97992a5aa9439a76a9429b9bbe97a5a97b9ba5606efbde97a5e96b9a7066edbba6ed1bb4f77a5ae943a5af75bfae941bf4895a27689fb9a706e6efa5a979aba5064c6eebdb76ddaf52a500af69a3be66ed1bb4b76dda942abd8f592dda96abd4a942256a968225e6ed227689fa27e89d99bba95aa560ee95a7a69da25e69c227e09d9aa509d811db76fddf77ddf7783ddcee942ddb76dd00a943aa56a94293ddef69bb4f77a5ae9419bbf77dd0ef699bb46ed3ddf77bde9627e64ef773a5e97a5aee972ba506ee95bbe95ba56e06edbb76ddbc6ed2bda68ef99bb46ed3ddf76a5a6fd2bddce94225e6ed227689fa27e89d99bba95aa560ee9625e89f82766a9427604cf77dd0b77ddf77adde0ef772ddeef7dde943a5e97a5aee9729bddcaf5bf4f75bff77a5a64b75bfb76bd4a94193bddcb76ddaa941bf4a95aba5b76a506fd2a56e973aa5a06ef7dde969b3abdb75bfb76bd4a96992a506e4f77ddb77ddb76dd0e4f773bb3ddf77dde9683ddc6fd3a56af773dd6ffddf77a5a064f772ddb741bf4a95abadd6fedda942a5a64ef77ddeb77abd4a95aa5a0af53a5a96aa5e6f77dde943ba5e96a5eeaef53a56cb76a50af52a56ee96dda941bf4a95ba5cecae97a5e96bba5ce96ba5cf76ddeb76bd4a95ba5ca6eebd66ed12a50e973adda96abd4a942a5eee97a5a97bb2a56a9681bbaf6a5066ed13a5a979a7ae972a5e69daa506b76a5aa942bd4a95baa50a942a56a,by decide +kernel⟩
def w550 := halfBox w548 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r550 : Block w550 :=
  ⟨30,0x5db76ddbc76ddb76dbbf77ddf77a50e077ddf77ddf77ddf6fdbf69d99a7604a04076dbbf77a50e96ba5064f77ddee9431db6eddb76ddbc76f11bba959a76a897aa506476dbb76fa5a897aa5064cee9625e6077ddb76dbbe97a5897b9aa56a40cee96a5e06a6eddbf75dff77dde942256e0ee9429dbc6c4a6edbbaf77ddf77ddf77dd0e0e0f77dd6ffddf743ddf77bddef7a56a0ef77dd0c64ef75bb4e959bbf77a5ae9419bb4e97a566e0a76ddbc77fddf75bff75bf8f5922566ae6fdbf8f59a256e076dbb46ee9db76fdd6ee256ee942bddf76250ec4f77a50f75bb4895a25eee942a256897983dd77ddf6fea2560e76dbb46eebddf76250e89798311dff77ddf77dd0ea6fddf6fddff77dde066fd29bf6fe919dff77dde077dbf6fd3dd69ea25e64f773a569e9a760a8959b9bf77dbf77dbf6fda760af7723de66fd2a3de6fe3d646895b81bbf77ddf7439bbe95aba5076dbbf7625ee94225e6e9429bbe9625e6a897b9bb6ee9bb46ee91ba5e9625ee69dba50e96a25e6077fddf779bff77dde8f7bbd8f791a256e06efdde96ba50f75bbe95aba50897b9bb6ed1bba46e97a568979831bb77dbf77fdd08f7991bf77ddf6fd13ddcf77dd897b9a7a08979abddf75bf4895bbbde95a9bf8f63d666fd2256e06edbb4e95ba5a895823d89dbbdd77dbfa895bbddef7a56af75bf4ef6a256e0e97a5608f6276ec64aee97a5ee95ba56e943a5a76ddbc76dbb46ee93a5a96a56eaa942256e0f77ddf77dd0e076fdd77fddf7783bdd76dbb46eea256e0f77ddf77dd00ec4f75dff77dd6fd2276e0ef77dd06efdde94225e6895b83ddf77dde9422560ec6efddf7423d89dbba58978192b9dbe97a566efa56e95bba504e97a5ee95a831929db76f1db76ddb6eddb76f1dbc6ed23de894227689fa27689f9a9bb77ddb6ed2256076f23de894227689fa27689f9b129bb6eea3d89423b68efa27689f992b9db76fdde942760af77a5e95be560f77ddf77dd897bbddce9422564ee942bdd89f827064a76fddf77ddf94012b225e79c227e09d99db76f3a5e96a5ea95aa50ea95a9db76f2a5a895b8276076ddb6efdde97a560f77ddf77dd6ee92256e0e97a5ae9583991db6efdbf77a5e95839931db6ee3d89423b68efa27689f991db6ee3d89423b68efa27689f9933bdd8979e7089f82766e96a5ea9582760ac4,by decide +kernel⟩
theorem r548 : Covered w548 := .cut w548 6 r549.cover r550.cover
def w551 := halfBox w547 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r551 : Block w551 :=
  ⟨22,0x176dbb6eddb6eddb76f1dbc6ed1a9bbaf7ddb77addef77dd0eed2ddb76a5a0af53bddcb76bd4e0af6bda9402addaf6b9abd46efa5a979aa5aa942a5ea9781a9bba95aa5a076dbb6eddbf77ddb77baddea9429dbc6ed3bdaf7abdea942999bb4a942b1bb6ee919a9bb76dbb46ee99bba4,by decide +kernel⟩
theorem r547 : Covered w547 := .cut w547 4 r548 r551.cover
def w552 := halfBox w546 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r552 : Block w552 :=
  ⟨28,0x5bf77ddf6fddf77ddf6febd6a6fd2ddea066fd281bf6fe919df77f1df77f1df77ddf77dbf77ddfc77f2dde6fdbfaa66fdbfa6477dbf77dbfa66fd9329df6ffdff7fddf77bd440f7f39df77f1dfc77dbf77dbf46477f3ddb779bf6fddfa96aa5066fd192839bdff7fdfe9e83dfce77ddfc77f1dff77ddb77b91dfc69daa5a0e6b76ddb76dd0a0e477ddf77fdd77eddb742b81133dff7fdf6ffdfefe9ba76a04f7f1dfb7ebddb75bfb76dd0af69aa564a0eb76ddb7683bdff77ddb76bbddcecb779bff7dbf6ffdfefe99bf464f7f3dff77dde9683ddcef7f3bf46fd3a56077edd06fdbf77ea50af699bf464b76bd46fd2a560ef7fdd6fdbfe95993ddcecefebf6febf64eff3bbfcaf6bd0ee9ea5ea97ba5c0ab75bf6fea5664af6b993a769eaa5ea941a76a979a81df6fe9a7069d9addb76dda089dba81df6fddf77ddfc6fd11bf6fea99bf6fe9a9df77dbf77fdf77ddf77f1dfc69dabbdff779bf77dbf69da706a66fd1df69c1a7a6e4f7ddff77ddf74393b1df77ddfc77f1a76ab779bf77dbf69da706a66fd1df69c1a7a677ddfcb75bf46fd1a76ae477ddf6fdbf69d99bf469da93381a81bf6fddf77dbf4af7ddf77ddf6fddf69c192839dfc6fddf6fdbf69c1a99bf4477dbf69da9df77f1a7a69c1a7a06fdbf64a77ddf77dbf77da7064a077f1bf77dbf6fda706a8ff99bf4477dbf69da9df77f1a7a69c1a7a06fdbf64ae066477fdd77dbf77ddf77ddf77f1bf469da811ab81bf6fddf77dbf4af7fdf6fd2bddf77a506fd2b9df6fddf6fd1dfc8ff99bf4477dbf69da9dfc77da7a69c1a7a06fd2b819931df77da769c281df77ddf77da7a04af7ddf77da7a089db9dfc77ddf69c1a7669e83df77fdd69e82276ec477e250894227e89da27e89da27e89da27e89db9a769c2811df77da7a077ddf77ddf69e81dfc4a77ddff7625e0469e813227666fdbf477ddf77dbf77dbfa66fd1a76a046fdbf77da706fe999bf4477ddfc77f1bf6fddf6fe9a70666fd131df6fdbf77da70666fd11bf469d9bf77dbf469c19bf46fd1a766fd1a76a6fddf69e9a7066fd1bf469dba7a97aa5ea6fd1a76077ddf6fd11dfc77dbf69d91a70a6fd1a76e95df6fda76469c39a7a6fd1a760c06fdbf6fd91bfc6fe9bf46fd9bf6fdbf64af7a9bf6fdbf646feb3a769eaa5ea941bf469daa5e0a669da7069f1a7669e9a7069d9a81df6fddf6fe9bf48fda3fe8fda3fe6a77ddf6fedd6fd227689fa27689f9a81bf6fe2766477ddf6fddf6fd227689fa2766ab7781bf6fe27664caf6ddb742bda6fd1bf489da3fe89da3fe6a08fdb91df77fdd77fdff77813dfc77ddfcf77dd6ffddef69ba56a4b76dd6feddaf6992a56aef77039bf69c1addb76dda089dba81df6fddf6fe99bf6a77fddf77dde6fdbff77dd6fd2bdd6fd227689fb999383df77fdd0ec77fdff7627ee69e83dff7627eec89d99bf77dbf77dbfa66fd11bf6fdbf646ff1bfaae9fa5ee9e9df69da70ae97a569eb83ddc6fd1a76a96b819a769e9a7069d9a9df77ddfc6fdbf89d9901df6fdbf89d9931bf77edd0af69bf46fd22768ffa2768ff9aa276e04ca06,by decide +kernel⟩
theorem r546 : Covered w546 := .cut w546 1 r547 r552.cover
def w553 := halfBox w545 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r553 : Block w553 :=
  ⟨24,0x1f6fdbf7fdff7fdff7dbf46fd3dff7fdf6ffdfefe9ba76a04f7f3bff7fa7e9c03bfe9c2993dfefeb3a766ea006edbbf6dbbf6fbba6eed3a50a6f6f3bb466ed3dbf6fdbf6fbbf6fa5a6aef6f1bbeefdfe9c3a70e9eba70664e97a7609d9ba509d83bdbc4e9fa70f6fdbeefdfe9c3a706e4f6f3a7f7dbff7fa7a64f7f3a5e9e83bf4e9dba5cee942bdbceedbb44e95bba50e943a56a60ea,by decide +kernel⟩
theorem r545 : Covered w545 := .cut w545 8 r546 r553.cover
theorem r543 : Covered w543 := .cut w543 7 r544.cover r545
theorem r541 : Covered w541 := .cut w541 6 r542.cover r543
def w554 := halfBox w540 3 true
def w555 := halfBox w554 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r555 : Block w555 :=
  ⟨33,0x75b57f5fd7f5faff5f6ffdff7edfaef7f2bfa64afeabfa6afdb8135fc0d6f5baeebbd6f5bcaed19abb4d6f5bd6edbb6ebbb6ebba6aedaabb6aaeebb935bcf6fdbb7edb6eebbb6eddb6edda9428399903aabbd6ebbd7f5bd6f35bc064b7edd0b6eddb6edda942aa560eaeeddb742bda942aa50640ed6ebbaed92bdaf6bbaed92a500ea6af6ebbd6f5fd7435bd76dbb76a50aa95aa5a0eaefdbb77abda942abbaa9419039ab3dbf6edfb76a500ead7ebded6f5bd6f35bca942bb64d6f2a5e0aeeabb6a6f6fdbb6dbbaeea5664eaaef5baeea564a97aa506af6ebbd6ea5e6acf6ea5aa96aa56a94182bbaedabb6a4d6f5bf6ebbd775bd6f5bcaefddaeeaa5064ef6fbbac0a941bbbaee9aabbaedabb6ae4c6aeebbd6f5bcaed19abb4f6ea5aa96aa50a95ba5ca96aa50a95982bbaedababbd6ebbf6ebbeeebba6aedaa50a64d6f1bbaeebbf6ebbaaee9abb46aed1bdbf77dbf6fddeefdde94193dde943bb4e9583aba560ef6f3dff6fdbeefdbf6ea5ea6e95ba50a4f6f3a560f7fdfeffdff7fbfae9c29ba760f7f03bbe97a5a6e95813dbcb7eddafeddf76dde0af6a50a6af6a506f7fdd0c40b76ddab76a5a0f772bb4a95aa50a9583aba5a9682bfd7ebfafebde0eeff2bf4afdabdafebd64eafe82bf6d6f5daf7aa50a943bbbcaed2a56a97abbaa942bb4a95aa560a9429babbaedaabbeefdbeffa70a66eebb66ed3dfeffdfefe993dfcf7fddeffa564ef7f3a7f77a50efd3a76ee97283a50efebfaffbba7e9ea5ea9ebaa50afd2a76e9702a50a6eaeebfafea70ea941aba5e96a5aea9682bbaeda9935bf6dbbeedbbde942bfa942bbb6e941aabbaedababbeefdbeffa70a6e943bbeefbba6aaeebb6a64caeea56a9582bba64ed6f5bd6f2bbd6f5beefdbeee9abbaedabbabbf6fbbaaeebb6a64f6fbbeedab3a5a9682bba64eceefa7e9ea7aa9c2a76e9f3aa7aa943bbceaeeaa50a95abbaa942bb660d7f5bd6ebbf6fbbaaee9bbbaee9b903395faf6bdaf6bd06af52bda60af515f77dbfacb7ddfaf6baddb769bfaf59bf4b76bdb7eddb7402bfaf42992ddeaf6bd0a66febd66fd3ddb77abdaf429b102ddb743abdaf6bd00af7a9dff7fddeb7783bdaf7abdeac0af69abdaf6bdaf402bdeaf582bda6af6bbaf7addaf6abdaaf6dbb77abdaaf52bde6af52bdaaeebdeb6ebb4b76bd4b6ea5ea9683abba97aabb4af6a56e6a96801abdaf6bda94183abdaf412bda6b76ddaf6ddaf6992bd6b77aaddb76ddb76dd0af772dde04b76ddb76bbb76bda64a95a82ddeaf6ddb76dd0aed2a56a9782bda942992a56ab76ddae0af6bdaf42bd4af5abda0af7abd6ab6edbb76dbb7783aaddeb6dbbb6edbb6fabdbc64b76dbaed1bb4a95839bbaeebda941abb466ed2dda96aa50a941abdbf6dbbb76a5066ed3a5a969bab2ddb76bd4aed2a560e4b6edba97aadda96aa50eaeebba95aa5eaed192a560b76bbb76a5064b77addb76a5a0aed2a56a97aadba97aa5aaed2a56a9782bbaf6a506aed12a56a942adda96aa50ea96aa560b76bdaa943aa5a66eebba97a9bb6eeabbaeea56a97aa5aa941abb4a979aa5aa942a5e6aeea56a97aaa560af5bbb75bb76dbbf77a50b76a50e676f1bb4a606ed2bd6eebdaf5abda9581bb460a66eebdaf6a5006aaf6bdaf6a5060e6edbba46b77ddb77addeaf77ddeefddef6992ddaf6ddaf6993bddca95aaddb76b82ddeaf6bdaf42bd4af5abda0af7abd6af7abdbf77dd0e943bdbcb76a50ef6fbb4e96adda96aa50af53aa56a943a5ca97aaa5aa95aa5e06af6bd6a95a9bb6ee9bbe96a5aa979bb46a96aa50a979abba95aa5eaa95832bdaf6bdaf6bdb76dd0af6bbdcaf69abd4af781abdaaf52bde6af52ddb76ddb742bddc0b77abdb76bfb76bda64b76dda9683ddcb77abf4a9582ddb743bddf742ddb743b2bda942993ddf77b2ddeaf6bdaf592bdeab76dd0b76bda9592bddf77dda96abbddccb77addaf52a50e972a5aa95aa5e06eebd66ed13dde943bd4ca95aa5aa9782bda943aa5a6af6bbaf6a56a941aa5e6ed2a5a6a95aa5e0a969abbaedabda95baa5604af5bb6eddbeefbde943abdea76dbbac66ed19bb46eebdaf6a5006aaf69abd4f77dd0f77ddef7a56af7713bddcb76bdaf6a5064eef6bdeaf52a56ef72bdeae97a5e96bba5ca96aa5e0a9699bb6efa56a96aa5e6ed1abba95aa5eaa95832a560e,by decide +kernel⟩
def w556 := halfBox w554 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r556 : Block w556 :=
  ⟨28,0x176fdff6fdb76fdbf6fdbf6fdbf6fdbf6dbb6edbbf77a50e941ba5066e95aba93dbcea4f6f3a93dbce077ddf77ddf77ddfb7682ddea0477f01db76dbbb75bb76ddb6ee91dbc6076f1bb46b76dd076ddbb76dbb75dba9682a56eb77aa560a476f3dbf6edb6eeddb6edde0a94192baddb741db6eedda942a506a6edbba476ea5aa96983bdb76edd6eddba9699bb4a9582bb2ddb76bda95aa5600eb76ddaf6ea5aa9782a56b77aa5064076ddbb77dbb75db76f1dbc6ed2a560eb76dda9403bdba97aa5e60a4c6b76dd0e6edbb76ddb6ee91dbca942a5e676f1bb46f6fdba97abdbca97aa50a97aa56a942a5e60a6eeddb76ddf77ddb76badde0ab7781db76ddb76f1dbca476f1bb6efdbeed3ddf6fdde0f6f2dda942baddb76a5a0eb77ba5a96aa5ea97819bb46f6fddeb77bdbe96addea942a56e972a5eae96a5aa9782a56a942a5e6a06efddb77bddb77ddf77adde0ab77aaddef76ddf76dde0ef75bbf77bde95a993ddcf76dd6eebda95992baddb76b9bbf75bbaeea566ab77abd466ed3a5e96aa5aa97982addb76dd0ae076dbbf77a506e95add6eea560a95bba5a97829bbf6fddb77aa50ee96a5eaa94193db76fdd6efa5606ed3a56ae943b2ddb76a50a9682a50e6efdbe97aa5aa979bb46a95aa50a97a8191dbf77dbf7782dde6edbbf6fddb76dd0eee942dda943999bb4f6fa5a96baa5e60a6eddbf76ddef6fdde943a50eb76a50a94382bddf77bddf76ddb75bb4a9582bddce0b76ddb7403ba5e96a5aea97829932ddb76ddaaf6a56a958039bbf6ea5ea96aa5e66ed2a56a942a5e064a76ddb76f1bb76ddbf77dde9402dd6edbba959aa560eaa6efddf6fa5a0b77ddb7783ddb77ba50a9683993dbf75dbf77ddee94283b2ddb76dda6eea56a95803ba5e96a5eea978192b1dbb76dd0b77ddb77bddb76a50af772ddea4b77bddb76a50eb77aa5a0b76a5069eaa5064b77aa50a942a56a76fddb76ddf76a5a04eb77aa50a942a56ac60ef6ddf76ddb6eddbf77dde9402ddb76a500ee96a5e0af75db76f1dbcee9431bddb77aa50a942a566a40eca,by decide +kernel⟩
theorem r554 : Covered w554 := .cut w554 6 r555.cover r556.cover
theorem r540 : Covered w540 := .cut w540 3 r541 r554
theorem r538 : Covered w538 := .cut w538 8 r539.cover r540
theorem r536 : Covered w536 := .cut w536 6 r537.cover r538
def w557 := halfBox w535 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r557 : Block w557 :=
  ⟨13,0x15ed7b4eeebba6febda76dbba6ef2bdaeebb6af6bdaf5abd46e0a0e76dbba6ef2bdaffabdaf402b9bbaeebdaeebdad4383abdaffab50ea4aeebb4eedbb6aaf6bbaf783abbea6,by decide +kernel⟩
theorem r535 : Covered w535 := .cut w535 4 r536 r557.cover
theorem r533 : Covered w533 := .cut w533 1 r534.cover r535
theorem r531 : Covered w531 := .cut w531 7 r532.cover r533
def w558 := halfBox w530 3 true
def w559 := halfBox w558 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r559 : Block w559 :=
  ⟨21,0x5db76f35b5edbb66ed15fd775dc0f6fdd76dbbe97a5e97b9a839bb6edbba66ef35bd77a5e97a5aa0ed775d0af7ba5e96aa5ea96aa56a9403bbbef7a50ec6a06efbd76dbba6ef1bb40af5bb6edbba6ef1bb460a646e5edbb66ed15f57ebd0b76bda00b75db6eea56a0af6bda9582aa5e06edbf76dbba6ef2bde06ed2bdaf6a500aefa991b9bbef7bbef7bde958381bb6ef1df76ddbce972a5e0af6bda9402bbea66edbb6ee9bbc6ed1939b2b5bd6f37ddf72bdaf5997b5ed7b45ed2bbaef99b7ddefbdaf6afdae0caeebdaf43b5baf7abdeaf535ba97abb4a9783a5ca969aa5a60eafebd0af6a506b6fadbaea76ddbcd6fddf77ddf77dde96813ba5e9783a560ef6bdeef7bdae942bda942a50ea9581bb6ae77dbfaaf42ddaf6abdaa94023be8edbbbdeefa5e06febd0e96a5e08efa3b6ecad6f5bcaf6a50eaef8bba2eda99db76f35beeebde6ed1bb6ef3bbaf7a9bb4e97a5ae96a5aee973a506e941bbbb6efa56ecaf6a56ead6f5bcdeebb6af7abbaf7aa566eaf6a56e21e8870a76ddbceefa5ea97ab5baefaa5eaef8bbaa09d827060,by decide +kernel⟩
def w560 := halfBox w558 7 true
def w561 := halfBox w560 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r561 : Block w561 :=
  ⟨24,0x57b5ed17b476ddbc76f35bd6f35bc56d5b56d5b6edbb6aeebdea76f5b6eea56a95baa5ead6ea5ea97a99bb6edabbaaf7aa560c4cc56d5b56ebbaf79bbaeeadbaeea56a76ea5aa96b99bbaeeaa560af6a56eaeea56a97a9abbaf7aa5604c46eebbaaeeabde76edb76dbb4a95aa50ea76f2bbd6ea5e6aeea56a95baabbaefaa56a6eea56a96aa5ea95aa50a96b9abbaf7abdea958311bb76dbb6eda9abbaedabdead6ddbd6f5ba97bb5bca97aa50a95aaa5ae76ea5aa96b9b5baeea56eaf7aa5606eebbaaf7b5b76dbba95aa56aa96b9dba96aa5ae66eebdaa95811db6efdbe97aa5e6ad6ebba95babda95ba9bbaeebdead6fa5a96b9dba96aa5aea9419332bbaf79bbaee9db6eebb6aaee9dba96aa5ae66eebbaa9581bbaee9db6eebb6aaee9dba96aa5aea941b2bbaeebba95b992bba95aabda95b9abbaf7aa560aeebde6edbbaaef5ba9799bba95aa5aea941abba95aabda95b9abbaf7aa560caeebbaeebbaed9aa50e6af6bda959b91bbaeeabde6efbbe96a5ae6ed3a5ca979abba95aa5eaa941b12a50ea67eebda76eddaa969a07e81c397b5ed17b4d6f5bcd6f2bbaf7aa56e6af6a56e21e8870a76ddbc76f35bd6f35bca97a9dba96aa5a8efbb5baefaa5eaef8bbaa09d82706,by decide +kernel⟩
def w562 := halfBox w560 1 true
def w563 := halfBox w562 4 false
def w564 := halfBox w563 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r564 : Block w564 :=
  ⟨6,0x75baefabda943abbe2ee8bb6,by decide +kernel⟩
def w565 := halfBox w563 6 true
def w566 := halfBox w565 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r566 : Block w566 :=
  ⟨8,0x5db76f1dbc57ebd0b76bdaaf6aa500a8efa3b6,by decide +kernel⟩
def w567 := halfBox w565 8 true
def w568 := halfBox w567 6 false
def w569 := halfBox w568 8 false
def w570 := halfBox w569 1 false
def w571 := halfBox w570 4 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r571 : Block w571 :=
  ⟨1,0x6a5,by decide +kernel⟩
def w572 := halfBox w570 4 true
def w573 := halfBox w572 3 false
def w574 := halfBox w573 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r574 : Block w574 :=
  ⟨21,0x1f6fddf743b5bd6f35bcd775dd77bdd6efdde94192ddef772bdaf6a506af52a56aa95803aaddb76ddaf6a50aa0ef6fddf743addeaf6a50a6af75bd6f35bcaf6a50ea95abdaaf782a56a76ddbc76f35bd6f35bcf77a5a97aba50e972a5e6ed3a5ca96aa56a942a50ea95aa5ead6ea5ea97aa5aa942a56a97aaa56076fddf6fdde94382ddb76bda94283ba5a9783a5a979ab5baf6bda9403abded6ea5ea9782a56acf6fddf77ddf77803bbbd775bd77a50ee9701abdaf42bdaf42ddaf6abdaa9401baaddb76dd00af6bda9582b9dbf77a50b76a50eaaf6bd0a9429abdaf6a506a95a9db6eddb6ee99bb4e959bba95aa56a943abbb6eea56ea95aa5eaaeea5ea95aa5eaa9581db76ddb76f1dbca476f3bdef7a56e9583a50af6bda95aa560a943aabdaf6a506e96a5aa9782a56ac4,by decide +kernel⟩
def w575 := halfBox w573 7 true
def w576 := halfBox w575 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r576 : Block w576 :=
  ⟨24,0x1b76bdb775bb77adde0b77abda6aaf6bbb6edbeaeebbea6b76bdaeaeebde4aeebdea6b6edbb6fbadbb6eaddb76dbb77adbb6eaa5eaa95803aaddb76ddb74283b5bb6edbb6edbea4b76ddaeebba959902bdaf6bba95aa5600aaeea56a9582bbaef9aabbaf7aa50aedabaddb76ddaf6a82bdaaf6a50a95abb4a95aa5aa9583addaf6aa50ea60b76bdd76ddaf6babde6aaf6bbf6edbeaeebbea6aed2ddaf6bd0aeaeebdea6f6ddbb6ebb5bb6faddb76dbb77adbb6eaa5eaa95803aaddb76ddb74283b5bd6f5bd775dd7402bba95aa560af6a50aee4d6f2ddb76ddaf6a82bdaaf6a50a95abb4a95aa5aa9583addaf6aa50ea60caeebdeb76ddb7682bdaf6ddb742bdaaf682bde6ab6eddb76dbb6eadbb76b803abbb6edbeb6edbaeeddb76a500a94193a9addb742bbaeebda9419abb4b76a5aa94183aaddb76bdaf52a56a0eaeebded6eddeb77abbb76bdaaeea56a95aa5e064b77abdaeea564af7ab5bb6edbaed6f2dda943aa5aaed2a56a9782a5aa942a5e6a0b76ddb7682bdaf75dd742bde0af79abdbb75dbb6eddb743a83b5bb6ebbb6ebbb76dda9402a50646aeb76dd06eebbaf6a5066aed2dda96aa5060eab76ddaf6bd4a95a83abbaf7b5bd76bbaf6a5064d772dda942a5aaed2a560eb76bdaa943aa5aa942a5e6a0c64b76bdab76dd0af6a56a0eaf6bda941aaddaf6addb6edbab77aaddeb6edda943aa5aa9782a5aa9582ddaf6addd6edbeb77aaddef6edda943addea9682a5aa95832ddb76dda0af6bd0ab6eddeb76ddab76a50a9682a56ab77adbb76a50ea96aa5e0a96aa560b76ddb7682bdaf429dbb77dba97aa5e0ab76ddab76a50a9682a56a942a5eaa96aa560c4b76bdaa943aa5a6aeebbb6edbeaeebbea6aed19bb6ee9db6eedda942a506aaf6bba95aa5e6a9429babbaeea5e6ab6edbb6fbadbb6eadba97aa5aa95aa50ea942a56a76ea5aa96aa56a943aa5a66edbbaaeea56a979abba95aaa5606eebbf6edbeaeebbea676ddbc6eebda942a506ae6edbb6eda91abbaeea5e6a76ddbf6edbea97a91dbcd6edbeb6ea5ea96aa56a943aa50a95aa5eaa9699bbaeea56a979abba95aaa560caedbb6edbb6aaeebadbb6edbab6edbaaed2a56e76edbb6f9bb4a95ab2a50eaeebba979aa56aaf6a50a95aa5ea96aa56a943aa5aa94192bdaf6a566a942a5ea95aa5aa943abba97aa56a97aaa560b75dbf6eddb77dbb6edbaab76bda95ab803dbceb76ddb7403a82bdaeebb6af7835dd7435dcaf7b5bd775db76bdaed77035dcaf6a50a95abb4a95aa5aa9583addaf6aa50e06aaeebdeb76ddb7683dbf77dbf77839dbceefdbf6fbbf77a50e941929bdbcf6f2ddb741bb6eebda94199bb4b76a5aa94183ddeefa560ceab76ddaf5bb4a95a8382bdaf75daf782bde6aeebded6ebbd76a5064d6f35bcb76bdaa943aa5aa942a5e60a64b76ddb7402bdaf6a560aeaf6bda941aaddb76dda076ddb76edde96a5e0a476f11dbcf77a50b76a50ea95bddca942a5eaa9582dda943abdaf42a50aa9699db6eddb6efa5a97991dbca94191bbeedbbaedbb46a94399bb4f6fbb4f6ea5ea969bb4a95aa50ea942a56a9419bb6edbba9599bb46a95aa50ea76dbbeedbb6eea566e66ed3a5a979ab2bbaeea5e6a95a9bb76ea5a6ed2a5e6a95aa5aa943abba97aa56a97aaa560c,by decide +kernel⟩
def w577 := halfBox w575 3 true
def w578 := halfBox w577 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r578 : Block w578 :=
  ⟨21,0x6dd76eddf6edbb6eddb74393dbceb7782835dd6f5dd6f5dd775bd77adbb6eddaaaeea56a4d77003abbd76ddb76aa5aeb6eddb743b5baeea564d6f2a5eaa968192dba96aa5ea96aa5660d775bd775daefdbb77aa5aa969902a56e0ce0b76bdab76ddb76bdb76a5a6400b76bdaaf6bda941abd4a9582addaf6aa5060eab76ddb76bda942a83abdd6ebdd76bded772a500eaf6a50ea95abda0af7aadd76edda94282bda942abda943aa5a676fdbb6edbb6edbea4e76edbb76dda9402a50eb76a50a943a9bb76ebba97a9bb46b76dda942aa50a94192a56a943bdb76ddb76f1dbc6eddba96ba5ca97aa5064aa95aa50ecad6f5bb6ebba95aabba95aaa56a943abbb6ea5aa97aa5aa941935bd6f5bcd6f2bb4a95aa50eca943addaf6a56aaeea56a9582bbaf6a56a94192ddaf6a56aaeea56a9581bbaf6a56a941932bb4a97aa5aa95aa50a943aa56a76edda942a50a97aa56aa96aa50ed6ea5ea97aa5aa942a56a97aaa560,by decide +kernel⟩
def w579 := halfBox w577 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r579 : Block w579 :=
  ⟨25,0x6ddd775bd7782ddea76edbb6faadded6d5b56d5bd76bbb76dbb6eddea0aef5db76bdaed6ea5ea97aa5a06a6b76dbb6eddea0d76bdea942a56a60c4cb76bdaf5aabb56ebb4aed1addb6edba97aadbb6fadba97a902bdb76a5a0a97aa5aa942a56a60b76bdaf5aabbaeeddb6ebbaefa81abbaaed1addb6edbeb6ea5ea0af6dda96aa5a0a942a56a60c4e56d5b56eddaf6addaf6bda959aa56a0c4cb76bdab76dd0af6a56a0b76bdab76dd0af6a56a0c4ea76edbb6faadded6d5b56d5bd76dda942a5aa9583132ddaf6adda942a5aa9582ddaf6adda942a5aa958313abda943a982ddd76ddea76edbb6faadded6f5dd7435bb76dbb7682bbb76bdaa941aaddb6edda0a969bb5bd775db76bba95aa56a00ecaeebbb6ebbaefa9abbaaed1addb6edbab6ea5ae0d775d0a942a5ea6d6f5db6ebbaf5aa56aaeea56a0ec40eb76bdab76bdaf6a506a95a82ddaf6addaf6bda941aa56a0cb76bdab76dd0af6a56a0b76bdab76dd0af6a56a0c4ea76edbb6faadded6eddaf6adda942a5aa9583abda943a9832ddd775db76bdae0b76bdaeab6edbb76dbb76dd0e0eab76dd0eaef5bd6edbd6ebbaed92bbad6f2abbaeedbb6eabba6aed1935bd6f33baddaf6bd0ab76ddb742adbb6fadbb6edbeaa97aabbb6eddea969902bbaeea566a95a82ddaf6bd0ab76ddb742adbb77adbb6ea5eaa97a82bbaeea566a95a832bbaeeddaf6addb76a50ab6ea5ea9682a5a0b76bdab76dda942adba97aa5a0a96832bb4664e6af6ddaf6addb76a5a0a9682ddaf6addb76a5a0a96832bdaf6ddaf6aa506af5191baadbb6eddb6eddb74383aaddb743b5bb6edbb6edbb6fa92bb6aaeebaddb742bdab76a5aa942a56a96aa560eb76bdaa943a982ddd775bd7782ddaf6ba9dbb76dbb6eddb743badde0aaef5bd76ddd76bdea0b76ddb76bbaeea56640ab6eddb743abbaeea566aed2a56a0aeebba959abb4a95a839abdb76bdab76dda9682a5a06ea76eddb6edbb76dd0eeb7782b5bb76dd0af6adda96aa50a95aa5aa9583addaf6aa50ea60c4b76ddb76bda942a83abdd6ebbaed935bcaf6bdaeea564a9403abda943aa56af682bdeab76bda76edda942addea96aa560b76bda76edda942addea96aa560cb76bdab6edda942adda943aa5aa9582ddaf69dbb76a50aa96aa560c4af6a50ea9699dbb6edbe56d5b56eddb6edbb76a50aea95adde0b6edba97aaa5ea9583132dd56edbb6ebba95abb2bbb6edbeaeea56a64b76a5aea95815baed2bb4a95aa50a97aa560b76dbb6eadbaeea56aeb76a5aea9582bbaeea56ea95aa50a97aa560c4ead6d5b56d5baeedbb6ea5eaa969adba96aa5a6aeea56a9583132bb56ebb4aed1adbb6faa5aa969abba95aa560aeebbb6ebbaefa9abbaaed1adbb6faa5aa969abba95aa560c4e56d5b56ebbaefadda96aa506c4caeebda95aa5064a97aa5aa95aa50ea76edbb6faa5eaa9699dbb6edbea97ab5ba97aa5eaa9581dbb6edbe76edbb76dda9402a56eb77adba97aa5ea95829dbb6eddb76a500a95baddeb6ea5ea97aa560acb76dbb6eadbaeea56aeb76a5aea9582bbaeea56ea95aa5ea9581dbb6eddb76a500a943adda942a50eac4ead6f5bb6ebba95aabba95abb5bb6ebba95aabba95abb2bbb6ebba97aabbaaed192dbb6faa5aa9682dbb6faa5aa96aa506eb76bda95aabba95aa560b76bda95aabba95aa560caeebda95aa5064a97aa5aa95aa50ea76edbb6faa5eaa9699dbb6edbea97ab5ba97aa5eaa95832dbb6edbb6edbeaea76ddbb6edda9439bbb6edda943addea94191db76f32aabdaf6bbaeea56ea9781addb76aa506aeea56a97aa5606eebdaeebba95baa5e06b76ddaa9419bba95aa560c6eebda941abdb76a5a6a942a5064aeaef5bb6edba96aaa5aeaeedba97aa5aa941abb4a95aa5aea941abbaf7aa56a943aadbb6edba96ba9dba96aa5aea969adbb6ebba95ba9dba96aa5aa95aa50eaeea56a97aaa56076edbb6edbb6fab9bbaf6bbaeea56ea97819bb4b76dda942aa5066eea56a9583aabbd6ebbb6ea5ea96aa506aed2a56a96aa50e6aeebdea95aa50ea76edbb6ea5aea97aaa5a676edbaeea56ea97aabba95aa5eaa958312ddb76a50aa942a5aa943abba95aa56a97aa5aa942a56a97aaa560,by decide +kernel⟩
theorem r577 : Covered w577 := .cut w577 7 r578.cover r579.cover
theorem r575 : Covered w575 := .cut w575 3 r576.cover r577
theorem r573 : Covered w573 := .cut w573 7 r574.cover r575
def w580 := halfBox w572 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r580 : Block w580 :=
  ⟨32,0x55b56d5b56ddbd6f5dd775dd77803addb743ab5baf6bd0eaf7a9dbaf6a50aaf699dbd6edd76ea5a0a96aa56a942a56a943aa5ead6ea5ea97aaa560c4cc56d5b56eddd76ddeab6edded6f5dd6f5db755b56ebb44d775bb76a5ae0ca95aa56a0e0e56d5b56d5b56d5bb76bdab76bdaf6a506a95a83131312ddaf6addaf6dda9682a5ea95a833aadbb77b5bd775ba9783abda943a982ddb76ddaf6a83abdd6ebdaf6a500aeebabda943aa56af682bdeab76bdab6eddea96aa560b76bdaeaf69adb76ddbb6edbeb77adbb6faa5ea9582abb5bd6edbb6eabba95aa56a96aa50a95aaa56a943b95b56d5b56d5b56eddb76a50aaeea56a95831313115b56d5b56d5b56eddb76a50ab6ea5ea96aa560c4c4c4b76dda942adba97aa5aa95832ddb76a50ab6ea5ea96aa5604ca97aa5aa95aa50eab6ddba96baa5a6b6ddba96bb5ba97aa5eaa9582dda942a5aa943b5ba97aa5ea96aa50a95aa5eaa9581312ddb6edde0d775bd6f5dd6f5dd743b5bc04e0d6f2ddb76ddb76bda942aaa560b76bdab76bdb76a5a0a0af6a506d76ddeb775dd76a5e0a97a82bda941b103aaddb76ddaf6a83abdd6f5bd775da94013b5bcaf6a50ea95abda0af7aaddb6edde0af6a50ab76bdaeaf699dbb6ddb76ddb76edbb77aa50a76f129dbc4a95aa50ea76f35bd6f5bd6f5bb6ea5aed6f12a56a943b5bc4a943b5bcb76ddb76a50a4b6ea5ea96aa560a97aa5aa95aa50a943aa56a76ddba96aaa5aed6ea5ea97aa5aa942a56a97aaa560c476f5bd775dd7403addb743ab5baf6bd0eaf7a9dbaf6a50aaf699dbd6ddb76ea5aa76f2a5aa95aa50ea97ab5ba97aa5eaa9581dbd6f5dd775db76a5aed77003addb76bda0ead6ebdaf6a500eaf7a9dbaf6a50aaf699dbd6fdbf77ba50a97ba5ca96aa56a942a56a943aa5ead6ea5ea97aaa560476ddbf77dd0b77ba5a9781bb6aad775d0af7b5ba97aa5e0a95a9dbf77dbf7782ddb76bda0ee96a5e0e96a5e6ad775bd7782bded6ea5ea9782a56a4cc,by decide +kernel⟩
theorem r572 : Covered w572 := .cut w572 3 r573 r580.cover
theorem r570 : Covered w570 := .cut w570 4 r571.cover r572
def w581 := halfBox w569 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r581 : Block w581 :=
  ⟨11,0x55fb76dd57eddaf6bd0a0af7abd64aaf6abd60,by decide +kernel⟩
theorem r569 : Covered w569 := .cut w569 1 r570 r581.cover
def w582 := halfBox w568 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r582 : Block w582 :=
  ⟨3,0x75bd6f35bc,by decide +kernel⟩
theorem r568 : Covered w568 := .cut w568 8 r569 r582.cover
def w583 := halfBox w567 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r583 : Block w583 :=
  ⟨3,0x5db76f1dbc,by decide +kernel⟩
theorem r567 : Covered w567 := .cut w567 6 r568 r583.cover
theorem r565 : Covered w565 := .cut w565 8 r566.cover r567
theorem r563 : Covered w563 := .cut w563 6 r564.cover r565
def w584 := halfBox w562 4 true
def w585 := halfBox w584 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r585 : Block w585 :=
  ⟨18,0x15ed7b45ed35bd6f35bcaf6bd656d5b56d5baf6bdaf59abbaf7abba95aa5ea9698313315b56d5baf6bdaf6a56064c4af6bdaf59abbaefabba95aa5ea9698312bdaf6bd06aeebded6ea5ea97aa5a60aeebbeaf6bd6aeea56a9782a5a64aef5baf6a50e6af6bda941babbaefabdaf5abba95aa5e0a9699332bbaedabbaf5b92a5a0e65febd0af6a506b6fadbae,by decide +kernel⟩
def w586 := halfBox w584 6 true
def w587 := halfBox w586 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r587 : Block w587 :=
  ⟨17,0x57b5ed17b476ddbc76f15f57eddaf68015b56d5b56eddaf6abd76ea5aa96aa5e60c4cc56d5b56ebdaf6bda95819312ddaf6abd76eddaa96aa5aa9798312ddaf69dbaf6a56aaf6a56aa9782bdaf42ddaf69dba96aa5aa978192dd76dbba95a82bdaf6a560aaf6bd0b76bda76ea5aa96aa5e064ccaf6bd6af6bda959812a5e0a6,by decide +kernel⟩
def w588 := halfBox w586 8 true
def w589 := halfBox w588 4 false
def w590 := halfBox w589 6 false
def w591 := halfBox w590 8 false
def w592 := halfBox w591 1 false
def w593 := halfBox w592 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r593 : Block w593 :=
  ⟨23,0x6bdaf6bdaf6dbaeeaddeaf69abd4af782bda66aed7baf5b9bbaee9db6eebb56dbb56ebbaf5bba968391b2bbaf5bb6eebb6a0e4e6aaeebbaeebda943abb46ea66eebba76dbbaeebba95aa5ea9439aabbaeea56ea606eebba76dbbaedbb76ebbaf6a50ea76dbb6edab19bb4e6aaeebbaeebda943abb46ea76dbbaedbba95b9aabbaeea56ea06caeebb6edbb6edaabbae646eebda76edd6eea560aaf6a50a66eebda76ea5aa96981bbaf69db6eebda941aabda94299bbaf69bba95aa5a60c6eebda6edbb6edaabdaf6a566a64eaeebbaef9abda95ba982bdaf6bdaf5dbaeeaddeaf69abd4af782bda66aedbbaf6b9bb6ee9db6eebb6eddb6ee9b9bbc6aaeebbaeebda942a50e6ea6eebbaefa919bb6ee9db6eebda942a506a6ed2bda942a50a6eaeebbaef9abda95ba9832bdaf5abbaf7abbaedbbaee9abbaeaf5bbaf69abdae66edbb6edbb6a6af6bbaf79ab012bdaf6bdeefddaf6babde0af699abb6eebdae6edbb76dbb6eea9bb466aeebbaef9abda95ba981bb6ee9bb76dbb6eda99bbaf6bbaefaa5e06a6c6edbb6af6bdaeebde60a6edbb6edbb6a6c4c,by decide +kernel⟩
def w594 := halfBox w592 3 true
def w595 := halfBox w594 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r595 : Block w595 :=
  ⟨33,0x5db6eebd6aaf69dbd6f5dd775d00eb76dd0ead6f5dd775d00eaf6bdaf403a99bb76dbb6eda9abbaedabdaf6bd66ea76f5b56ddb6ef5b56d5b6eebdb76bda0aeedda942a5aa941aa5ea96aa50064ce6a476f5baf75dd775de066edbb6ee995b56d5b56d5b56d5b6edbba76f5ba97aaa5ea9699bb6eeaa5604c4c4c456d5b6eddbd6f5da943aa5ea66ef5ba979aa5ea76f5ba97aaa5ea9699bbd6ea5e6a96aa5ea958131bb76dbbaeebda9439aa5ea6ed2bda94299dbd6ea5eaa97aa5a66ef5ba979aa5ea95813181bbd775dd775d0e06edbb6eda95bd76bbaf7aa560aeea5ea95811dbd6ea5eaca97aa5a6aeea5ea9581bb6ef5db77aa50a941aa5ea96aa50646edbba76ddbcd6f5bca97aaa5ea96aa506c064eac56ddbd6f5db76a5a0a95aa50ea476f5bd76dda9682a50eac656ddb6ef5ba979a91dbd6dbb6edbba66ed2a56eacf6ea5ea96981bb76dbb76ddbc6ed1a9bbaeebd6eebba979aa5e6ed2a5aa94039a9bb6edbb6a46eddbd6ebd6eebda942a5060ea6ed1b19db76edbb75dba9683a9dbcad6f5bd6f5bd775d0a943b5bc4ed6f3b5db76dd0a9682a56a943a9db76fdbb6fadd6eea56a95aa50a9583aab5bd6f5dd76bda95802bba95aa560d76a50a941bbb5daf6a560a95aa50ea476ddbcd6f5bcd76ddb76a5a0a96aa560a943ab19bb76dbbf6edbea979a9bbaedaa5ea6eebba97a91bbd6ddba96b9bb46c676fdba97abdbce95ba50a97aa5a60476f5b6edbb6d775dd7781db6ef5dd6fa5e0a979ab5baeea56ea97ab5de942a5ea9699bbe95aa5aa97aa5606eddb6edbb6aaf6a50a676f5be97aaa5ea9699bbe96bbaa979aa560476fdbb76a50a943ab5b6eea56ee943a56a97ab1bb6ee9dbd6fa5eaa97aa5aa94193dbe97ba5a97ab01b5dd775de0a9419bb6edaa56a9581bb6eebd6edbba9599bb4066d775dd772a5e0a9419bba95aa5604eace56ddb6eeddb742a506a476eddb741bb6edbba66ed2a560acb76a50eb76dda942aa50a9799db76f2a5aa97aa5606eebd76dbba95a9dbc6ed2a5aa9781addb76a50aa942a5e66eea56a95811dbb76dd06edbb6a9581bbaf6a5064b76a50eb76a50a942a5e6a942b3ab5b56ebbd6d5baf52a50e64d6ebbd76bda9582a506ecaeea56ad6f5bca97aa5a6aeebbea95aa5aa9582bbaeebda943abb46aeeb5dd6ea5e0a96aa50a95aa5ea969abba95aa5604d6ebbd775dd7782a5066eebda94192bba95aabb6ed2a56a9682a56eceaf6bda959abda942a560af6bda95812bdaf6a566af6a50a9582bd6eea5604ca97aa5aa95aa50ea60af5dbd6f5daf75dd775dd743b5dc060eb76ddb7403aabdd6f5daf6bdd76bde0af6983abdaf439a99bbaeebdea76f5b6edbb6ee99db76fdbb6edbeeb75bba95aa560eaad6f5baef5daeea560a941b5da942a506eeaf6bda941aa56a943a9db6efdbb76dda9402a50eb76a50a9439a9bb6edbba6d6f5da942a50ea979a93db76ddbb76dd06eea56a9582abb5bd6dbbd76bba9582a506aed35da942a506eed75bba95aa560a943ab1bb6eebdbeefdbb76a50a9439aaddaf6a560a943abbd6ea5eaed1aa5ea942993db76fdde9429dbced6f5b6ed3a56ed6f35d6eea56a9582a50ea6efdb76fa5aeeefa56a97a9931db6eea56a6ed2a5aa95aa5006e6edbb6ee9addb76a50aa942a5ea941bab5baeebbaeebbea97abb46a95aa5aa941babdaf6bd46a95ba9811db6eddbf6fddf6dbbf77bd4e941ba56e94383addb76ddb7683ddcb779bba95aa560a9403a9ab5bd76bbd6ebbaed35daf52a50a941aa56e60eaf6bdaf6bd006af5bbaf69abdaf6a500af6a56a9419bbd76a5ea941b2bd6eea5604a97aa5aa95aa5060ea6edbb6edbba6a76dbbf6fddf743dde97a5eae943a5ce9403addb76dd00f76dda942aa50e972a5ea94039ab5baef5dd7435bd6f35bca9781babdaf6bd066edbb6af6aa560ea64c,by decide +kernel⟩
def w596 := halfBox w594 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r596 : Block w596 :=
  ⟨29,0x156d5b56d5baf6bd076f5bd775dd775de00eb76dd0ead6f5daf75dd775de0af6983abdaf6bd06ea66edbb6aeebdea76f5b6ed5b56dbb56d5b6edbb6eea931932bbaf5bb6eebb6a0e4656d5b56d5b56d5b76f5bb6faddead6f5dd775bd77803b5daf6bd6a9583a9dbd6edbeb77ab5bd76a50ea97a99db76edb76ea5aeaad6ebbd6ea5e6a95baa5ea76ddba96aaa5a604c4c4c76f5bb6edbaeb77ab5bd775daeebdeb6ea5ea96aa56a969803addaf6a560ea76f5bb6edbaeb77ab5bd76a50ea97a99dbd6edbb6eb9db76f1dbc6eea56aa97aa56a943ab5baeebba979aa56ea97a9dbd6ea5eaa97aa5a60466ed5b56dbb56d5b6eebba97a931932bb6eea5ae4676f5ba97aaa5ea96aa56a941839bbaf5db6eea56aa979bb4a96aa5e06b76dda942aa50a9799bba95aa560ead6ebbaeebda943abb46aeeb5bd76a50ea97aa5aa942a56a969abba95aa560eaf6bda9582a56a943a98313315b56d5baf6bdb76bdab6eddeaf75baeebb6eaf79a82ddaf6babdaf4299abb5eebd6e6eebbab6ddb6eddb56dbb56dbb56ebbaf6a50e46c646eddbb6edda943a9b29ababbd6ebbaedb9abb56d5b56ebbaf6a50e4c4af6bdaeebba979abb4a97aa5a06aeebba959aa5ea96831ba99bbaeeadb76dbb76ea5a6aeaef5baeebb6e6aeea56ea606eebdaf429dbb75bba9582abdaf5aa50a97a99bbaf69dba96aa5a60eaeebbaeea56e6af6a56ea604c4af6ddb6edde0aeebded775bd6ebbd775bd6ebb4ed6f0193835bcb76ddb76ddb775db77b5dcb77a8282bdb76ddaf6ddaf6bda941a9a82bd4640e6ab76ddb76dd0a0eaf75dd6f5baef5bd6f2bb464aeeb835bcaf6bdaf6bdaf6a50006af683abdaf439a99bb6edbba6aeebdea76edb76dbb76dbb76dbb76edbb76a50ea76f192a506a76f193a9dbcaef5bd6ebbd6ebbaed935bc64e6d6f15b56dbb6ee9bbaeebbeaf79abdab755bb6edbeb6edda943ab2dbb6fabbb6ea5e6ab6edbeb6ea5ea6b6edbeb6edda943ab12dda96b815bd775db76a5ae0aeea56a95832bdb76a50a969abba97aa560af75da941abba97aa560c4a97a99bbaeebbe6eddba9699bb4a96aa50e6aeea5eab6edbeb6ea5eaa97aa5a606eebbaef9aa5ea96aa56a9401b11bb6edbb6ab76bbb6edbb6eddb743ba9addb76b82bdaef5baf6bba95839abb4af6a50e6ab76dbb6edda943aaddb76b835bd6f2dda96aa50ea97a9abbb6edbaeea56ea676ddbcaeea5ea95ababbaeea566a97aadbb6ea5eaa97aa5a60aeebbaef9abdeb76dbb6fadbb76a50eab76a5ae0d775ba97835bcb76a5aa943aa5ea6aeebbaef99bb6eddb6eeaa5aa9419aa5aeb6edbeb6ea5eaa97aa5a60476eddd6dbbb6eddb7439badde0aaf75bd76bbaeea5660eaed2bda9439a9dbb775bb76a50eb7782b5dd6ea5e0a97a99db6ef5baeea56ea979aabbd6ea5e6a97a9dbd6ea5ea97aaa5a606eebbaef9abde76eddd6edda943aa5e0ad6f5da943aa5ea66edbb6eeabba97a99dbd6ea5ea97aaa5a604c66edbb6edaabbb6edbea96aa506a97aa5aa95aa5060caeebd56eddb76abbb6edbeaeebadbb76a50eb6edbaa97a9832bbb76ddab6edda943abba95a82ddb76adbb76a50eaeea56a0c64b76dda9683abbaf6a56a941aa5ea6aedbbaeeabbae56ebbaeea56eb6ea5ea969b2bbb6ea5ea96992bba97aa560a97aa5a60af6ddb76abbb6edbeaeebadbb76a50eb6edbaa97a9adbb6edbeeaeedbb6eaa5e6acaeedbb76a50eaeea56a640b76dda9683abdaf6a56a942a5e6a66eebbab6edba96babba95aaa5ea969832bbaf6bdaeebba979abb4a97aa5a06aeebba959aa5ea9682bdaf6bbaeea5e6a97aa5a066eebba95aa5e6a9683192bba97aa56a9402bdb76ddab6edbb77babbb6ea5aa979a82ddb76a5a0eaf6bda95aa50a979a99bbaeeadb76ea5aeaeea56aa97aa5a606edbbaf6eddb6edde0eaeeddb6ea5aa9781aaddb76a5a0eaf75da942a5ea979abdb76ea5aeaeea56aa97aa5a06c6eebdaf6bdaeea5ea97aa5a6066eebba95aa5e6a968192bba97aa56a9403193a9db76dbbb75bb6edaa56a9782a5064a76f15b56dbb6edabdb76a5a6a942a5e66edbbaa958312bd6edbb6ee9abde0b76dda942aa50a9799bba95aa560c6edbbaaf6bda959aa50a97aa5064aeaeebbed6f5baeebba95992a50aeebb5bcaeebbaefaa5e6aed2a56a96aa50e6af6bdaf51aa56ea60c4,by decide +kernel⟩
theorem r594 : Covered w594 := .cut w594 7 r595.cover r596.cover
theorem r592 : Covered w592 := .cut w592 3 r593.cover r594
def w597 := halfBox w591 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r597 : Block w597 :=
  ⟨8,0x157ebd57d5fd76ddaf6bb2bd4060,by decide +kernel⟩
theorem r591 : Covered w591 := .cut w591 1 r592 r597.cover
def w598 := halfBox w590 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r598 : Block w598 :=
  ⟨3,0x75bd6f35bc,by decide +kernel⟩
theorem r590 : Covered w590 := .cut w590 8 r591 r598.cover
def w599 := halfBox w589 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r599 : Block w599 :=
  ⟨3,0x5db76f1dbc,by decide +kernel⟩
theorem r589 : Covered w589 := .cut w589 6 r590 r599.cover
def w600 := halfBox w588 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r600 : Block w600 :=
  ⟨3,0x57b5ed17b4,by decide +kernel⟩
theorem r588 : Covered w588 := .cut w588 4 r589 r600.cover
theorem r586 : Covered w586 := .cut w586 8 r587.cover r588
theorem r584 : Covered w584 := .cut w584 6 r585.cover r586
theorem r562 : Covered w562 := .cut w562 4 r563 r584
theorem r560 : Covered w560 := .cut w560 1 r561.cover r562
theorem r558 : Covered w558 := .cut w558 7 r559.cover r560
theorem r530 : Covered w530 := .cut w530 3 r531 r558
def w601 := halfBox w529 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r601 : Block w601 :=
  ⟨10,0x1d6f5bd6f5bd6f5bcef9beecbb6a6ec4ec4,by decide +kernel⟩
theorem r529 : Covered w529 := .cut w529 8 r530 r601.cover
theorem r527 : Covered w527 := .cut w527 7 r528.cover r529
def w602 := halfBox w526 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r602 : Block w602 :=
  ⟨18,0x1f6ddb76ddb76ddb76dbbf6ddb76ddb76f2923be8edb9b293293adbb6edbf6edbb6edbaefdbced3b6c4ef13b66ea4cea4f6fdbf7fdbf7783b1db76e9dbaf6f3adbb6eadbaf6fbdbecf6fdbf7fdbf7783b3dbf6f23be8edbbdbf6fbdbe4ef13b6c6f6fddef7607eef6fdbef6f907c41c33dbf77bdd8efbbdbf6fbdbe4ef3027609c181db76ebdbcb6edbaf6fdbeef6fb1db76ebdbcf6fddc943bdbe4ed93bcc676ddbaf6f3dbf77bdbe41c107cc76ddbaf6f3dbc97bdbe4ef3027609c1828fb3ed3dbf6fbdbf77dbf77dd0eceff5cd73903b3dff741db76fdbcf6f31fb7fff50fef23be64ef6ddff77dde07edfffd43fbc8ef993abdbf6f3b4ccef6f3b4beefbabed33b4ef1b33dcef3de0ecefb1bdbf6fbdbf77ddf76bddf6f25ecd53256c0c9583b3dff743ddf772500c8efa3b6ef6fdbef77250ef6f93bc4edb18fb3ed3dbf6f3dbf77ddcf5333bddf77207eef6f3b4f773d4ecef907041f31bdbf6fbdd8efbbdbc97b25ecf6fdbec97bdbe4ef3027609c181fbfef2fbfefbfbec7effbcbeffbefefb13dbf6dfb77fdd0f6f23be6ef6dfb77fdd0f743dbc8ef9babbdbf6fbdbef6eb2fbcef3b4ef31afbcef3b4ef31ab3dcef3de0ecefb1bdbf7fdd08efbbdbf6fbdbef6eb3dbf6eb3bcf77250ef77250f6fb93b64ef319fbfef3fbfefbfbe41c107cc7effbcfeffbefef907041f313dbf7607eef6fddef6fb33bced33dcf53b3be41c107cc6f6fddef763beef6fdbacef325ec9793bcc09d827060a4ec,by decide +kernel⟩
theorem r526 : Covered w526 := .cut w526 6 r527 r602.cover
def w603 := halfBox w525 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r603 : Block w603 :=
  ⟨16,0x5fbbecfb3ecfb3ecfb3edfbbeffbec64a64aecded7b5ed7b5ed7b5edbbded7fbd42fd0befafbaea64c64ce9ee7b9ee7b9ee7baef3bfef29939939fbfef2fb7eeb7becdeefbe7ef1fbcafeffdefed07ccfeefbe7ef087a21c281fb7eebfbcfeefbfefbfbfefab37becdef7bebefbfbc7ef2bfbfee07eefed07ccfeefbe7ef087a21c2819fb7eebfbcfeefbfefbfbfefab37becdef7bebefbfbc7ef2bfbfee07eefed07ccfeefbe7ef087a21c283fb7edfb7ef2bbfbcfeefbfefbfbfefab7beccdef7fdf43affbf43bfbcfedfbccafeffb81fbbfb41f33fbbf79fdc21e8870a064eca,by decide +kernel⟩
theorem r525 : Covered w525 := .cut w525 4 r526 r603.cover
theorem r367 : Covered w367 := .cut w367 3 r368 r525
def w604 := halfBox w366 1 true
def w605 := halfBox w604 3 false
def w606 := halfBox w605 4 false
def w607 := halfBox w606 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r607 : Block w607 :=
  ⟨38,0x1d3f4fd3f4fd3f4ff3f4fd3f4fd3fb02bb03b017f6fdbfafe9bfa465fddf6fdbf6a8ff8bfa65fd7f4465fdefdbd6f5bd7f66ea87f89fa46fd97f646fd7f5fd7f5fd7f46c4efebfeaff9a9df6fdbf6a6fcbf6a7fdbfa6fe919ef6ffafebdef67e9afc6fda1f4ee87f92b7f5fd7f65fdbabfe27e89f4a6fdbfa66fc3f664c5fd7f5fd770046fdbf46febf6febfafebfeeaffa92abfefeabfeaffa919bf6febdf77ddf7fd139dfc6febf6af7fdf7fd11df77f1ff7fe3f667fd1ff44ef7ddf77dff47fd13b2bd6fcbfa6a066fdbfa8fdb9bf2fda9bf7fdff466fdbf4a6fe9197f5fd97f6fbdef7bdff66e7bf16fdbd7f66dbf16f5bd7f65fd996f5bd6f5fd9f27e91b017f5fc9f445fd97f66ceafbfef7fd99ef7bf1ff7fe1f447fd9ff66efbdef7bdff67fd9bb36fdbf17f5fc9f445fd97f66dbf6f5fd97f66c5bd6f5fd6f5fd89f446c5bd7f5bd6f5fd99017f67beef7fe9f466a7ea91e67ea1fe27e89f445bd7f5fd9efbbdef7bdefc7fd9ba9efcdbd6f5fda9f4a7ebb6fc5bd6f5bd6f5fdefa7eaf1e67e9317f660c5fda914ea45fd7f6bc61f44e5fd7f6a7e9de4a05fd9ef7bdff66a7ea91e67ea1fe27e89f44c05fd7f27d117f65fd996f5fdef67e89fa27d119ef5bdefc7bf1bf667d297f5fd99f427d2b1efdbd7f7bdefc7bf19fa45fd7f7ff7f5fd7f5ff7fcdff371e5fd903a9317f65fd9efa7e91ea7bdef7bf1efc7fd99f4aa7e91ea07bf9fa47ab17fdff71ec5fd9a91440e5fd7f5fd7fbc51317f605fdaf1ea453a97f5fd7f5fe9f4a4789fa4c5fd817f667c9fa4a5fd7f65fd9befe4799fa87f89fa27d11ef7fdef67e919efcfbdef5fd7f667d29ffdfd7f7fd7f5fdbffc67d293a97f67bdff667d19fa40fbfff7bd9fa40ce7fd7f7ff2f1a45129ff6bc7a914e7fdff67e91bf6667d2b7fdfd7fdff39f67e929faedfdba9fa5fd7f5ff714dc797f6c05fda9daac7a914e5fd99f427d2b017f5fc9f445fd97f66cea045fd7f65fda1fe87d397f5fd97f627e89f4a6febf6febfaeaffaabfaffabfe27e89f4a66fdbfa6fe83f60fd1917f7fdbf6fdb700a6ff37f5ff7f6febfabfebb17f5fd7f65dd77604ddebf6fdb70afeb70aadd92ffa5d2bb03abfadc2bfaaffaffaea46fdbf6ff13bf6febf4eaffa99bff7fdf77dbfa7fd23f6ee6fdbf6a8ff99bf2fda9bf7fd9bfa6fe919fffbdef7bdef7fd9ff660e87f936febd9bf5fd777ff7f5fd7f5fd977005fdba9017f6efdff6fdb76fdb7ef7b1e46dc3bdc06fd902bb1bf607bdbf66fd99f47bdeffbdfffc53914e07fdbf6667d2beffc791487d3b1bf6fc9f446067dbfeffbfec7b914e46bb1eac7b839fa47939fe4791eec6fd99f46fd819fa27d2939bf5fd777feb1a405fd9ff6feb14ac6fd821fe87d3abaf7fdeffbff187d3813af6fdbfef403b1e4521f44eae7fdbf6fdbfc6ff02a1fe87d3b37f5ff7f5fd7f65dd7705fd7f6ad429d427e903b7f5febd0e60dffbf6fdbf67e91bfced7bd67e901bf6eff02bfafe9faad4009f4aecafebfe6eafebfadc02bfeac529faaffb89fa27d29bfafebfeaff89f427ea99bf6fe83f664c0e9febfafdbfaafe91a7fe7d3fc2fe9a7f9fd11a7febd1fc27e92bf69fd92bfcffcfcab7fbfaafcbf6aeff3fcafe91aefebeb9f27eaabfafe9abf0fd993a7f9fe7f9dc012bfafd2bfefebbf6ff1bfca46f7f3f4fdb3bfaafcbf6afff3fcefeabfa46fbeff47d33afebdabbf27d09faaaffbfaefc9faa6eff3fcafe83f60fd1927fbffbfadffffcfff292bfefebbf6ff29bdfafd3f6cefeabf2fdabbfcff2bfa46ebfbf47f11f4ce7f9fc27eaabfefc9faa6afebfa0fd99381bfeff2bfeffbbfec6ffbfc6ff297f6ff7fdfeffeebffa93ffcffdffccefebfe6ff1a9dff7f3df4ff31bf6fdbf66a6fcbfa2fda9fffff33f4ff31bfa6fcbfaa467bfefcfbd1fcc6bdaf6ebf3af47f32bbfaff9bfc27e89f4a6ffbf47f31bfa6fc9faa6fdbf47f31bfa6fc9faa666fdbf4ff31bf2fea83f60fd191ff6fdbbfcefeffafdbbfeff3bbfecc6fdbfeff3bfeffbbfec4adff7feff7fa7d2ffa7d3ab93bfaffaffaefff3ff7ff33bfefebfeaaff9bfc6af7dbf8fdbbdfcefd3f64ff31bfefe3fe4ff1a9bf2fe8bf6a6fdff6fff33f4ff31bf6fd29bf2fea91bef7fe1f4efbf3ff47d11fccebfbf87fa1f4eebf3af47f32bbfefebfeeefdbfcc27e89f4a6ffbfcefd1fcc6ffbfc6ff2bbfaff9bfc27d09faa6ffbfcefd1fcc6fe9bf27ea999bfeff3bf4ff31bfa6fcbfaa0fd83f4640ec,by decide +kernel⟩
def w608 := halfBox w606 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r608 : Block w608 :=
  ⟨17,0x7cf73dcf73dcf73dcff3dcf73dcf73f283b283283acfb3ecff3ecfb3ecfb3ecfb3ecfea0ea0cea03fcff3fcff3fcff3fcff3fcff43fd282819190ff77fdfcff323fe4ff18ff3fd118ff7bfeffbfb21fe47f10ff3fd98ff6473dcfaf3f2cfb3ebffcfdbbcfec77fdfccfd3fc4fdb0ff3fd1fffff33f4ff30ff64467bfefc3ffffa47f11f4c3fcff67ffffccfd1fcc3fd198ff3fcff2fcbf6a3fd8ff40a0fd83f464af3fcfef3fffcff3ffd73fcdd1811bb1ff7fcff7fd9ffffff18ffb99193fff3f3fc6cebfeffcfcffbfd33f6c64fff3fcfd1bbcfecf7fdfcffdff7eb3fc6ec7ff3fc8fdbb3f4ff13f6c3fcff4fffff8ffbb3fccfd3fcc3fd911beffbfeffbffffc51f44ecfbfeffbf3abb1fffff21f4efffffefff91fc47d30ff3fdbffffe1feecff33f47f30ff4663fcff3fcf73dd00ff4a00fd83f464f3dff7fdff7fffffc63fee6464ef3fcfef3fbcfacbfeffcfeffcfdb193ffcff3f46efff3f6ecf7dff8fdbbdff7eb33f4ff13f6c7ffffccfd3fcc7fdffafff33f4ff3111bef7fe1f4efbfefacffffffffbbffe47f11f4c7ffffccff3fecff91f447f31ff6febffccfd1fcc667ffffccfd3fcc0fd83f464a0ec,by decide +kernel⟩
theorem r606 : Covered w606 := .cut w606 6 r607.cover r608.cover
def w609 := halfBox w605 4 true
def w610 := halfBox w609 6 false
def w611 := halfBox w610 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r611 : Block w611 :=
  ⟨19,0x19be6f9be6f9be6fabf2ffbf29839b9a6f9be6f9be6f9beefdbfefcae06e0e9be6f9be6f9de6fbbfafafbfefc27e89f4a640e609feeffbfefcadbfefcfbf292effbfefcafbfefc27ea93981effbf2effbfefeadbfb36fbbfbefc7bf29effbf3ef47f33efbbf9efc27e89f4a41fc7f6fbdef7bdef6fd9abbefcfbeeffbfbeffbfab6feccdbfefdbeefeaefbeefebbebbefcfbdefcca4fbfef87fbbefcfbd1fccfbfefbbfbbef7bf309fa27d291bef7bfef7beefaeaefbf3efbbfefefbfefeadbfb336ffbf6fbbfabbefbbfaefaefbf3ef7bf32beffbe1feefbf3ef47f33effbeefeefbdefcc27e89f4a47ffffcbfffffffab7fecdfeffefff1ffca6ffbfcaffffefebbbfecdfeffefff1ffca67bfeffbfbef7beefae6ffefefdaf1ac6b91babefcbbfeffbf3beffbf3efeafbf6fcecdbfeffbfed00dfe9f4bfe9f4eaefbfff7ffefffdbf7fdd83f7c4fdf01aefebbebbefcfbdefcca47bfeffbfbeffbfaf6687d21feeafbf3effbe91fccfbfeffb439faefbfefe5c039f4e47a9fabbfbbefcfbdefcc27e89f4a460e,by decide +kernel⟩
def w612 := halfBox w610 7 true
def w613 := halfBox w612 8 false
def w614 := halfBox w613 1 false
def w615 := halfBox w614 4 false
def w616 := halfBox w615 7 false
def w617 := halfBox w616 3 false
def w618 := halfBox w617 6 false
def w619 := halfBox w618 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r619 : Block w619 :=
  ⟨1,0x49f,by decide +kernel⟩
def w620 := halfBox w618 3 true
def w621 := halfBox w620 6 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r621 : Block w621 :=
  ⟨1,0x49f,by decide +kernel⟩
def w622 := halfBox w620 6 true
def w623 := halfBox w622 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r623 : Block w623 :=
  ⟨32,0x56f5bd6f5fdbfc67bdbf6ca7eb196f5bfefcc5bd6f5bd6f5bd6f5bd7f6bd9fa460c6c65bd6f5bd6f5bf6d7beefabbeb81b0316f5bd6f5bd775bd6f5fd7706bd9fa67e9371ac7b714e67d9faa67d9fa4c6a47a9fa40c605bd6f7bf316f6bd7fdbdbf67d19fae4afbf317f6fdbfcc665bd77db56f5bd775dc36ddb4371e4dd6954bbfab1b9036d7bfedfb403edbbeb6d0bbfabeffb433b1775dd770fdf316f6bdaf6db76d05fd770a453ab177dd775c5dd7706dfb14ec7b291ae406bf6d5bdefc6fdbb50adf99f4a7ebab75ed775e552f5eae06bfaf67eabf50cc45dd776fd7fef59faca47a9b7dd691ea0446fdb7ef7bda7eabfee4ac6605bd7fac5196f5dc1776bc6f14ac5901ef7bdef7dc2f14a7bf01bf6dc2b146cbbeaefee5bf6fc5ff7fc65df77cbd5a9540a7ea9f4bbfa9fabbfa96f5bdaf665bf6d5bf91e47b3914e05bf6d5bf6dcdb43914e06bf9dacec791adc7b914e6bdbfed419fa67d2badcec6b1ee660fbfefeb58391ec67d9fa67f29feae45291e67e93183effbfeffbfaf6bbeaefee453983efe7eaefe67d29fabbfabefccc5bd7f65fd96f5fdaf67e99fa4c5fd6f5bd7f5ddbf5fd9fca67eab1e40e4691e67e93017f5fd7fe47291e67e901ab1ea7e91bf5fd7f5dc01bf6affa9bf67d9faae452b1e46fdbfc6fd9f467e9317fadc29f4a7eaffe67d2b017f6febfac5fd7f5fd7f6fd9fa4c5fd82b1ea7eab1e46fdbfcafd9f4ac066fdbfcafe99bf6ffbfec7903bfa7eabfe67d2bbfcefdb31996f5bf6dbb7816fdb6edbbfbb36ddb436dcbb781bedfb6edebbebb316f5bd77605bd6f5dd6f5bd775dd770a55295e46a568291ea5e93196f5dd7705be950a57a9504c5dd775dc2954a5791a95a0c5bd6f5bd775dd6f5ddb750a479136ddb691eea56a91e4c60db56fdb436dcdb76dc0ebb6ed0bb7aefabb42efea453b1775bd7705dd9775dd8116f5bf6d5bd775dc1a914a5ea914e0c5bd775dd99765e997a65d291e65e9016fdb56fdb736d0ea56977dc52914a5ebb1775bd7765dc3b5ec7b197aa47997a465df75e55291e4a568391a4799fa4c65bd776dd436dc5df75ca57a954e5df755de954ec6e5695e65d295e4a568291e45df6d5bf6ddb431775dd770dd771ec46a56954add775cdd5a95a0e4dd5775df75c5ddb7504e6db7b5e55395a6e5436de47b95cec5b914e46a91eee5697eae451375dd7eded5b95a57ab9395e7d391e4cdd7756e5795ae55395a40bd6f7e6ddaf1bc52b164bd42f5abc7a914ec6dd775cdd5b75cdd775c6a56954a57b95ca56a9544bd6f56a5538295a55297ea5d2bedfb7f5fc51aefbc5bb914efd79540fb7395e5d297eacc5dd775bd775de9144c5fd9775dc17760c5deb146ac7a97a45dd7705dd81775dc1b76dc1b706df2b5ead6b7eac5dd775ddb765dc3b5cac7997a4c5dd9775dd83b5ec7b95a5fa9b76ed73b50c5dd7765dc39146ddb950e57291ea56a914e57291ea5692b1ea5e92b5ad6ab5eadeab7e6ad6b5ead6ab56ad7a95a0ed7b5adfabb5ec7a97a4cc6600a47a914a7eaefe,by decide +kernel⟩
def w624 := halfBox w622 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r624 : Block w624 :=
  ⟨28,0x76f5bd6fdbf6fcdbf16f5fd6f5fd99f4a7e89fa45bd7f65fd96f5fd99fc67d19fa67e89fa4c65bd6f5dd6f5be950a57a95aca7529fa4605bd6f5dd6fdb56f5dd6f5bf750c5dd7705dc1a95a46a56b813196f5dd6f5dd9770a5691b6ddb76d05dd6f5dc36dcdd43756a5691bb016f5bd6f65d97a067e99f4c65bd6fdb729506e57295e067d29fa4c5dd775bd775bf6d5dd9f65c19fa67e93b29da4c5fd9775dc17760c5fd770645dd7705dd816f5bd6f5bd7f660cdbd6f5bd775dc1817f5dc199f4a76b96f5de95405fd770667d29dae67d97067e99f467eb317f5fd7f65dd7765dd819f67e931a97a5fa95ea56a95ea55029d4a7e91a95a5d09f4a0e60dbd6f5bd6f5fd97f667d1a9fa65bd6f5bf6d5bd6f5bf6d5bd6fdb703b1839836fdb76f5bf6fcdbf36ddb436dc06e0c67d9fa45bd7fdbf6f5bf6dcdb76dc0ee5bd6fdb57f67d9fa4df79d67e903b017f5fd7f6fd9fac67e90199f67e99faae405fd7f5ff7d5fd7fef7317f6a76b8101b7f6fd9fa67e936ddb417fdff37d06fd9f467f9d0aeb719fa4edf7bf5ff7d067d2b98317f5fd9bfeffbd00c667d9fa46a7e9fea7f99f4a7e89f4a6db76d0db76ddb56fdb76dc0db76d0cedd76ddb436dca569019f67e99fa46edb76ddb76dcdb41bb9d4cdb76ddb76dcdb41bb6dc0dd76ddd437565df755dd7765d31776edd419f67e919fa4dd79d67e9337505ddbf67eb750ef719fa4dd41a95ae4dd7b5e55395a4cdd4177dd7bd6dc295ae4dd43b5c6e759fae5419f467e91a95a5d09f4a600edbd6ffbfaf6a7e9b6ffbfeffb403efceff9fe7ea999f4e7d9faa6db7ede56bb56e5539f4e769faa600ecce,by decide +kernel⟩
theorem r622 : Covered w622 := .cut w622 8 r623.cover r624.cover
theorem r620 : Covered w620 := .cut w620 6 r621.cover r622
theorem r618 : Covered w618 := .cut w618 3 r619.cover r620
def w625 := halfBox w617 6 true
def w626 := halfBox w625 6 false
def w627 := halfBox w626 8 false
def w628 := halfBox w627 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r628 : Block w628 :=
  ⟨1,0x61f,by decide +kernel⟩
def w629 := halfBox w627 3 true
def w630 := halfBox w629 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r630 : Block w630 :=
  ⟨1,0x61f,by decide +kernel⟩
def w631 := halfBox w629 8 true
def w632 := halfBox w631 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r632 : Block w632 :=
  ⟨28,0x5ef5bd6f6bdaf6665bd6f5bdefcc5bd6fdb76d07bdef5bd6f7bf316fdb76dbb7bb1775bf6ddb7756bb7bb375bd781182a96f5bd775bf6dbb6edee046c5bf6d0db72edbd5baeda0a7bdef5bd6f7bf316fdb436dc5bf6dcbc5a914a47a914e0aa5bd6fdb4316fdb436dc0a47a914a4e605bdefcfb76d7bfedbb7aedaafb7edbb6a83bedce0c5bd6f7bdef5bd776bd42af14abb6ed0abc7af1a4511816f7bf1ef7bdef7bf2ed0bb7aa914abb6ed0bb7a914a0ca47b96f5bf6ddb4391a47b983ede46b91ece4521fe4605bd6f6bd6f5bd6f6bd6f6bdafc6ac60a607bdaf6bd6f7bf1efc6bdaf66bf1829b16f5bdafac6981ef6beb1a6cbc7af14bc7b96f5bdaf5bf91cadc7981efe46b91ae47b391487f916f5bd6f5dd777bdef5bdefcdd416f5dd9775dd82f1eeaa5bd776dd416f5dd9775dd82f1eea447bdef5bf6d0fb716fdc5bf1cdc7b714e452f1a453baab6ddb56fdb736ddb703bb71dc7b714dc7b714dc52f1eea4c605dd6f5dc17765dd776047bdef5bd775bd7765dd77604db56fdb736ddb703b71dc5b714dc5371ee45df714dc52b1ee06bfad6bfadeb583adceec7b14ac7b831af6ddaf6ddbb50ec7ab1e406bdaf6dc031aa96f5bf6d5bd6f6bf75dc7b71dc792b714c6e0c5bd775dd96f5bdaf6c5bdaf66bf196fdb771e453b177dc771e45df714dc5371ec6dc771ea453a901af6bf1af65bdaf6bf6deb59b7ec53914eaac5df75ed7371dc7b9036ddb4371ee45391e45ddb7c6df1b70ec7b14e453b1eec791ab19775bd7765dd77604db56fdb736ddb703b71dc5b714dc5371eedb56fdb736ddd583914edc7716dc5291ea453a936d5df6ddd5b71e4dc77144db577dc53714dc53b375dd73756dc7714dc7903b177dd5776dd9770eed73177db771e45df71dc791b6ddc7714edd771e6c5df75dc79375cdd583aded795ae552b750cdc771edc5391816f5dc371cdc52f1eac6b14ac69a914ac7ba919775df757ddf75bd776dd5777df1776e0aa5bd776dd577bc5382bb1775dc193755dd7705ddb836ddb5ef7bd6fdb7375db76d0db7102a96fdb7375db76d0db71029b6ddb433b6ddb436dc07bdef7bf16f5bd6f5bd6f5df71a4791831816ffb736ddb43edc0bc7b91a4793177dd771ec5df75c0dc771cdc79371e4512f1a4539977db771e4dd436ddd431775dc375c6dc791ce45291e4bc6f14a45382a96f5bd775bf6dcdc7a95a4605bf6dcdb76d0db703177dd771ec5df75c0dc771cbc791977db771e4dd436ddd431775dc375c6a5682f1ea452b91775dc375db775dc53714dc7bb75dd7714e04dd76ddd771edc53931775dc371dc79371edc771e4e7ddb76dc1b7cadd775dd771edc539177ac52b14ea6dd7756dd771e5ddb71dc79381181ef7bdeffb5ef7bdf7fb7f1e406e0aa5bfedcdb416f7bdefcc7bd6fdb6ede0a5dd77db771edc7af1e4dd577bc5397760467bfedbb6edeea7dfedfd7f1e6fd43f1e46c05bf6ddc78371dc7b7146bc7b9144eafb5ef7bf1ef7bf3ed7bdf707ddbf14e0fc7914e4792bb1ef7bdb76dc3adeb43b1ec5392a977db5af5bd776df19ef6ddb29b7dd5b76fd72839b75ddf77dc31b76adc771e4bc7b93755ddb7dd6f5bc53af1ea4e0db7addb76d0db43edcadc7714ee453b6deb76dfb73750ed5b914ae0dc7914bc7b93ed7dff1fc793f57dff14e0fc79144ec6ddb70eb7b1ec53b14eed7adec7903adcec6b1ee46a6fb7ed07bdeffb5ef7ddbf507ddbf1e4513aab757dff5fc52f1e4bd6bb75fd6f5ebd6b9b6ddc7bedce45291e4afb7edfb6edaeacfd775dc5371dc53bedc40eed5b7ed6b5aaeed7b5e56abb5ec53b1eec5391831f7bc6f1aac5aaf1abc6f14ac592f1ebc7af14e5bd6f5bf6de47b91ac607bdef5bf6d0ec5b91ce45391eae47b914ae4791ee46b914e47a9b6d7bfeddb7ad6e47aab91e47b95aa67bf95ae56839147bf91ae46b8391a47b9efe46b91ae47b391487f901af6bdbf6bd6f6bf1bf6a6fdab1e4ac7bb1ec7b914a4799f487f9029af6bdaf6bf1af60ac6fdbfac5119b76fd776dd776dfb14c5dc29b76dc771e4dc791b7ec7b14ec7931bf6ac7a9b76dd77dc771e4ed73b1e46ddab1ea046ddb7ec53b1e4c6ddb7dd5b7c6dd9b70ac7a93b5c0ac6b14eec7b1eec53b1ee4521fe46ddb70ec7b1eec521fe460660a7bdef7bfed7bdeffb7f1fc53839146fbf291e87d3801ef7bdef6bd99ef6bdb3ed7bfed0ed7b1eec51bedcfb7b560e453bf1fc7bf14bc7a1f4efb7f1fc7a1f4ec006bdaf6bf1af6bf19b7ec6b1e46dc3b1e4521fe4ebfb187d3b1b7ec61fe460066ac,by decide +kernel⟩
def w633 := halfBox w631 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r633 : Block w633 :=
  ⟨27,0x15bd6f7bdefc7bf16f5fd6f5feb14687f916f5fd97f65bd6f5bd7fdc51b017f6ff1ab1ea4521fe4c65bd6f5dd6f5bd6f5dd6f5df714cac7a91a4ac7983291487f91816f5bd775bd6f5ddef5bd6f5dd7700c5dd7705dc1ab1ea5bd6f5dd7700c5dd7705dc1ab1ea4604c65bd775dc1ef5bd6fdb5ef5bd775bd6fdb577dc53b1902bb196f5bd775dd81b6dfb56f5df6d5df75cdc5391b6ddd582bb016f5bdef5bd77dc771ea45291e40ac65bdef5bd77dd771edc5291ea45291e40ac5dd77dc771ecdc52f1e460ea5bd6fdb56f5dd6f5bf6d5df714ec640ec65bd6f5dd77606db56f5df6d5df75cdc53a95a46db77560ec05bd6f5dc196f5dc17760bc7a914ea4c5dd775bdef5bd6f7dd775df75cdc7929b177dd5f75df71dc792b9776c0bc6b1ac52ab1eea5bd6f5dd77dd7371e46c5df755df71dc7939776c0a47ab1775dc191775dd775dd97704c5dd811816f5dd9775dc17760bc7af14bc7b96f5bd6f5bdef5bd6f5bd77dc5371ee453181efdc7b16dc5371ee452b71ee453296f5bd77dc518371dc5b714dc7b914e46b291ea452983196f7bd6f5bf6d7bf91aee453196f5bf6ddc771edc53914dc7b914e06db7ede46bb914c0a5bf6dc5bf6d0db70291ea452b1ef5bd6f5bd775ddb71e45291e40c65bd775bd77dc51a91ea45291e405bd775bd7765dc371e405bd7705dc1b71dc7b914dc7b914a47931775dc371dc7371ea45291e460a5bd6f5bd775de95440c5bd7705dc1a95a05bd775dd81775dc01a91ea4529ef5bd6f5bf6ddc7714edc7b181efdb76d0dc7914ee45391eacdb577dc53714e5df75dc5371e4dd41b6ddd775c6cdc771edc5381775dd9770dd7714dc7b371dc7371e4dc7714edd775c5ddb75cdc7714e06e4791e4a5bd6f5bf75dc7b914c605dd7765dc371dc791b6ddb4391e46bb75dc5371e6e45319765d197065f197aa57a954a5dd770dd71776e5791e4dd775c5dd9b95ca568291ea452b181efa46a91aa47a914ea4521fe4c5dd775bd775bdaf5dd6fdc73716dc7b71e4acac79317f65dd7705dd8317f5dc191775dc17760ac6b14e5bd6f5bd6f5fd9831775bd77dc5317765dd7760ac7a91a407bd6f5feb1465bd6f5bd77dc6b1e460c5deb1460a5bd6f5dd770605fd7706ac7a914a7bd6fdc771edc5371edc771e40ec7b1eec533b1ec53b1e6adc771cdc7b714dc771e6ac7a914ac5dd77dc73714dc7b1775dc19775dc17760dc771edc5371cac79032f1bc6ab1aac7ab1aac51ab1ea4521fe460a60,by decide +kernel⟩
theorem r631 : Covered w631 := .cut w631 7 r632.cover r633.cover
theorem r629 : Covered w629 := .cut w629 8 r630.cover r631
theorem r627 : Covered w627 := .cut w627 3 r628.cover r629
def w634 := halfBox w626 8 true
def w635 := halfBox w634 8 false
def w636 := halfBox w635 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r636 : Block w636 :=
  ⟨30,0x1fbfef5bd6f6bdaf6665bd6f5bdafdb56f5bd6f5bfadcc60ea607bdef6bfaf7bdaf6eb43a9831af6bdbf6bd6f6bf1bf6a6fd91af6bd99f67f299f440a6bfad0c6fdaf6bf1bf66bf1199b6ddb436ddb76d5bf6ddb7036ddb433b75db76d0db71036d5bf6ddb7036ddb433914edb76d0db7011bbedeb5b36ddb76ddb736d06efb701b7ed7b55df6d6bd775bf6d5df714e046bfb55fdbfc6dc399f4aca6dd77dd577dc5393b5ca0e6fdbfc6dc193adc6fdbb50ea4eb5ef6bdaf6eb43914aeeb7adeb7b1e6fdb914eeb7ad0eb583adcee779de459faee5419f4ea67d293adc6dfadef7b14eef5badc46ed7aded7954e752bb5eb79da46eb71019803effbfefebdbedeb581833914ea,by decide +kernel⟩
def w637 := halfBox w635 7 true
def w638 := halfBox w637 1 false
def w639 := halfBox w638 4 false
def w640 := halfBox w639 3 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r640 : Block w640 :=
  ⟨21,0x5ef7bf1efc67d9fadbd6f5bd6f7bd9fac60e45291eee7f9fa7bdeffbffffdc19839fae4791aee45391e67eb91e4799face45291ee60e7f91e47bb19f467e89f4a,by decide +kernel⟩
def w641 := halfBox w639 3 true
def w642 := halfBox w641 6 false
def w643 := halfBox w642 8 false
def w644 := halfBox w643 1 false
def w645 := halfBox w644 4 false
def w646 := halfBox w645 3 false
def w647 := halfBox w646 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r647 : Block w647 :=
  ⟨25,0x5efdbd6f5bd7f665bd6f5bf6dc0c5dd6f5dd6f5dd7706405bdafeb56fdb43adceac5df6ddd56fdd43755df714e64edb7b56c40c5fd7706fdbfced431918396f5bd7f665bd6f5bd775bd6fdb736d05df71dc793714edc771edc53b11831775bd775bd775dc1b71e405bdaf5bdafc6bdafc6ac5dd775dc3b5cdc7b71ec7371e4dc790371dc7b714ec5fd7706dfb1ec53b1e4ec7b19183ab6f5bd6f5fd996f5bd6fdb7031775bd775bd775dc1997a405bf6d5bf6dcdb76dc0ec67e977e5597465e9395a0c5fd7f5fd9f467f19fa467eb177dd5776dd7395ac06460e5bd6f5fd996f5bd6f5dd6f5bf6dcdb4177e4597a4e453b71dc7b914e65eb11831775bd775bd775dc1b71e65e9016f5bd7705fd99f45dd9f467d2b17765d97a65d197a40dc771ee45399f67eab17f5fd7f5fd99f4dc7919fac5dd775df914dc7997a4c06460ea7bf6f5bd6f6bd9fac65bd6f5bf6dc0c5bd6f5bdaf5fd9f4a6c65bd6fdb56f7bd6f5dd9770e45299765e9974a6e4538316f5ddef5dd974a65e9017f5dc19ef67e99fa67e91ef5bdafc6fd9bf66dc39fe47b91e467d29776dd99f465c19f467e99f4ac607bfaf5bf6d0ef5b914e753badce4791ee47bab914e779d0e47ab18396f5bd6f5bf71e45303716dc798391e46b91ece45391ee67d299f67e99faa47bd6fdb56fdb76dc5dd77dc775cdc79371e4dc7714dc7b9144e05bdb765dc16f6bdb6ddd7714dc538371dc5391af6dfadec79031b914e0eb5afeb5af6bf1af6eb5b7ec53b14eeb70383914ecebdaf6bf3ad0e6bdb76dfb14ec53b1ec53bb1e406bdb7eb7b1e40ce4539ab6f5bd7f5bdaf66bf19fa67e917f6fd9fa67e919b6deb7bd67e99f4a6cdb775ed7954e7539da67e91b6deb77567d29b0396f5bf6d5bd6f6bdb381af6bfad5bf6d0eb73badc6fdb706df3914e0a65bd7f5bd7f65dc0199f67eb950c5bd7f5bd7f65dc0199fe54391e67eb91ece67d19faaeb791e67eb91e67e9317f5bdaf66bf391e67e99fa46fdaf67e91bf67e99f467d2b17f6fd9fa67e91bf6fd9f4ac665bd775df75dd7371dd7371edc7b997a65e9101775dd6f5dd977dd70371dc7b997a445dc196f5bf6d5bd776e453997a0db79167ebb1b95e55197ae55197a0e45391e47b99fa4db76d0db716fdb736d05df714dc539b7ec7b1e465dd9765e91974adb7b56ec7b14ee5597a65d2b3914edb76dcdd775dc5371e4e453831775ddb765eb177dd70116f6bf37506fdbadced4395aec791aeed73914e76b71e4539177ed7b1ee453b1e67e91b7ef59faec793198399f67e92b17f5fd77005fd9ef5ff7f5fdbf67e99f467e91bfec7b1e46fd9f467d2b3b71dc5371ee06fdbbf6ffb167e93bb1ec67d299f67e99faa45fdbf6ff1bf67e99f4a466fdefef59f4e47a93bf6ffbd67d2bbdce6fdbf6dc19f4a6ffb1ec793399f67e929bf6fd9f67ea91b1b6f5ddef5bf6dcdb57760a5bf6dcdb57760a5dd7705dd991ef5bf6dcdb76d5bf6d0db736ddb70399ef7bdef7dc19efca5bd7765dc391e479299765e9974ae4539775dd97707dd97a65e997465eb91e46db76d07bf7565d1974ae56b914eed5b7ec53b95ae5597ae4791b1bede56b756e55197ae5597a40e452b9565d19f467ea936ddb437567bfede56b954e56b9d4ae759faa4cedd7ede57954e552b9565d2901777bd6f5dd6fdb577dc771e4ec405dd6f5dd770645dc196f5dd77dc510177dc771e46edb56f5bf6dc0e5dd6fdb436dcdd4371dc5391b6ddb436ddb4177dc51bb177db775dd71936dcdd581775dd9770dc5371edc7b71dc793b296f5dd9765e901775dd97445dc196f5dd9770e4691e4e5dd7765dc39565eb91e465eb95e47997a4c65d97465eaa91775ddf75df75ed7371ecdc797765dd7760a5dd974e57391e65e997aa4465dd775dd7765dc375dc771eec445dd81effb43f16fc796f5bdf765e981efe46b371dc7b7166e453950e47391ae4791aee45391eae45391a4799faa4e5dd770fbdf7fc53bb76dfb5ec7997ae451375ed71b760ed795acee7f91e4afd7b5e552839565d197a67d2b71dc7b714dc7b714e45dfbf6dfb14eed597a67d2bb55dd974a0dc771edc53919b6f7bf6deb73ad6add79565e939d4aedd7ede56b95a407bf755dd7706ddbb6ddb775dc51bbadcdd79540dc7714ed5b71ee45393b5eb7b1e453931b7ed7b1e46e452b755dd7705ddbb75cdd5b95e4791eee55197a4e452b75dd5b75cdd5bede46b95a40e6dfb56ddb765e91b766dc3abaded43bd6ec7b14ee7791ea46c0,by decide +kernel⟩
def w648 := halfBox w646 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r648 : Block w648 :=
  ⟨24,0x56f5bd6f5bd6f5bd775bd6f5bd6f5bd6f7bd77dbd7767d19faedc7919f4a67d9fa67ea983183118318317f5bd7f5bd6f5bd7f6667eb1016f7bd7f67d2b17f5fd9ef7bdef67eaa99f67ea91efdfd7f5fd7f5fd9f4cdc799fa05fd9397f667d2b017fdc771e4dc7b71dc79397f67d19fa67d2b17f5fd7f5fdff67eb0371e67e917f6c6465bd7765dc16f5bd6f5bd775bd6f5bd6f5bd777bd97a65e9031831183196f5bd6f5dd6f7bdef65ea997ac460c5dd7707bf6f5bd775bd9765d3119775dd99740e5bd775bd97c65d391e465dd77665d03a96f5dd997065d197aa7bdef65d97465d297765d19740a65d97065e9974ac4605bd6f5bd6f5df71dc5371e460c65bd6f5bd777bf91e47ab914a46a91e460c5dd770dc771edc73714dc7a914a46a91e460e5bd6f5bd6f5dd9f67e9183196f5bd77065d31775dc19974a56816f5dd9770a45291ea46a914a47a95aa453a91775bd6f5bd7706c5dd9775dd8116f7bf6f5bd6f5bf6d5bd6f5dd9765e91b6dc0ec60e453ab1ef7bdef7bdf77bd9765d299f4460aadbf6fdbf6fddf9765e99f4460ee5bd775bd6f5bd7760c465dd6f5bd7765d031775dc1997a40e459fae4799fa67d13a9efdbd6f5bd6f5ddef65e997a65e91831775bd7765d97465e9197765d0177dc53914e7dd9765c2997ae45371e453b19765d29197765d97065f197a65d197a45dd7765d97a4460e453ab1b6fdbf6ddb7039ef7bdef7ddef65e919740aa5bd775bd97065e9197765d97a4065d97a65d12b9777df775dd97465eba917765dc1ef7bdefc65d97065d2a99765e9974a467bfedfd5ef65d974a46adb56f5dd9765e91b6ddd5997465eb37565d03977e5597a4665d9744ac05bdef5bd6f5bd6f5bd7760dc7b914dc7b183914ac7bdef7bdef7dd83914aa5bd77dc771e465dd77dc7391465eb716dc790371a453a914a7bd775dd9770dc771edc59371ee4791e4dc7b914ac67bdef7bdf77bd97a40e452a96f5dd6f65c197a465dd9765e90371a47a914a453a914a7bdef7bf1efce45296f5dd77065d31775dc1997a5dd7705dd8391e479371dc7b914ee452b1775df714fc791acdc7b71e4fc791ae45291e460e5bf6f5bd97065ebb16f5dd977065d19765c197a65d3199765d197a065e99f67e916f65f197c65c1970a46a914a47997aa453a931775dd7707bf6f5bd6f5fd99775dd96f7bd97ae453177e4791e67e9190396f5bd7f665dd7765bf716e453716e47903ab6f5bd6f5fd99775dd99f67e90396f5bd7f665dd77667d9fa40ea7bf6f7bd6fdbd6f5bd7f66ec5fd99f4a5bd7705dd97705ddbefe7eb91e40e7bd6f5bd7f6e4531775dd97440adc797f5dc1b914ea5bd6f5fd99f467eb17765d017f5dc199f467eab11775dc371dc7b714ac7939775dc19f67e9177a452914ea5dd775dd7707df775dd974e47391e65ebab117765dd776047bfeffbf9ffbdff67fdbf70e453ab914efc7f16fc7bf16e453f1ee453bef7bf91aecae7d9fae5c391e46b91ee67d19faa45df71dc79371edc771e4e5dd9765e9197a67d2b1775ddf77df1775dd997c65d2997a45dd777dd97a65e93177605dd770a4539f77ddf767dc3f5cfc799765d1299765e9974ac65d97aa405dd7f5ff7fdff71eedc799fa45fdb71ec5fdb7fdff7fddc3714eedc771edc5399fadc7b11775dd775dc3b5ec7997acac7997a4406460,by decide +kernel⟩
theorem r646 : Covered w646 := .cut w646 7 r647.cover r648.cover
def w649 := halfBox w645 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r649 : Block w649 :=
  ⟨16,0x15dd775bd775bdafdb5775bd775dc017f5dc193ab1317f65dd7705dd8317f5dc191775dc17760,by decide +kernel⟩
theorem r645 : Covered w645 := .cut w645 3 r646 r649.cover
def w650 := halfBox w644 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r650 : Block w650 :=
  ⟨22,0x15bd6f5dd6f5bd6f5bd6fdb56f5ddef5bd97065f197465e9974aa55974a46e0c60c4605bd6f5dd6fdb56f5ddef5bd6fdd431775dc17706a5bd6fdd431775dc17706a46e04c65bd775bd7765dc11b6ddb76d05dd6f5dc36dcdd4375646ec05bd6f5bf6d5bdef5bf6d5bd6f7bf6d5df714e453ab1b836d7bd6f5bdaf6cdb76d0eb703914aeca5bf6d5bd6fdb577dc53914ec6e0db56f5bf6d0cdb76d0db703914eca7bf91ae4691b83196f5bf6dcdb41ef5bd6f5bf6d5dd7765bd6fdb4316f5df71e45371e40db76d0dc7914ec64e0c6db56f5dd6f5bd6fdb4319039775bf6d0db736ddd5816f5dd6fdd436dcdc7901775df714dc5371e46e46db76d05bf6dcdb43755bf6dcdd43750dd5b91e56b91e446ec0a5bd6f5bf6d5dd77665d97465e997a65d197a4e0c6db56f5dd9765d197a4a56839775bd7765dc197465e91b6ddb416fdb736d0dd79565e997465e91bb029ef5bf6de47b16f5bf6d0db71b950e5703914e47b914ae4691e67ea939b6ddb76d0db5ef5bd6fdb56f5dc3714e6db76d5df7146e453b1b6ddb775dd73756dc7914e451398296f5bf6d5bd770e4539b6ddb577dc51b914ec6db76ddd775cdd5b914e60ae4791a4edb76ddb76dcdb41b914ecdb76ddd5efdd7756e552b95a46db76d0ce4795a4e06ec04c,by decide +kernel⟩
theorem r644 : Covered w644 := .cut w644 4 r645 r650.cover
def w651 := halfBox w643 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r651 : Block w651 :=
  ⟨14,0x56f5fd6f5bd7f6645bd7f65fd96f5bd6f6bd6f5fdaf67e99fa4067d29b017f6bdafc67e917f66bdbf67d29bf6c64c6,by decide +kernel⟩
theorem r643 : Covered w643 := .cut w643 1 r644 r651.cover
def w652 := halfBox w642 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r652 : Block w652 :=
  ⟨3,0x76fdbf36fc,by decide +kernel⟩
theorem r642 : Covered w642 := .cut w642 8 r643 r652.cover
def w653 := halfBox w641 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r653 : Block w653 :=
  ⟨3,0x5ef7bf1efc,by decide +kernel⟩
theorem r641 : Covered w641 := .cut w641 6 r642 r653.cover
theorem r639 : Covered w639 := .cut w639 3 r640.cover r641
def w654 := halfBox w638 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r654 : Block w654 :=
  ⟨1,0x56f,by decide +kernel⟩
theorem r638 : Covered w638 := .cut w638 4 r639 r654.cover
def w655 := halfBox w637 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r655 : Block w655 :=
  ⟨1,0x56f,by decide +kernel⟩
theorem r637 : Covered w637 := .cut w637 1 r638 r655.cover
theorem r635 : Covered w635 := .cut w635 7 r636.cover r637
def w656 := halfBox w634 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r656 : Block w656 :=
  ⟨1,0x76f,by decide +kernel⟩
theorem r634 : Covered w634 := .cut w634 8 r635 r656.cover
theorem r626 : Covered w626 := .cut w626 8 r627 r634
def w657 := halfBox w625 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r657 : Block w657 :=
  ⟨1,0x5ef,by decide +kernel⟩
theorem r625 : Covered w625 := .cut w625 6 r626 r657.cover
theorem r617 : Covered w617 := .cut w617 6 r618 r625
def w658 := halfBox w616 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r658 : Block w658 :=
  ⟨25,0x15fdefdbd6f5fd7f5bd7f65dd7705dd8101beffbd6f5bf6ddb4003efc6fd6f7bf1bf65bd7f67bdbfefdb7006cfbf1bf6ff1b75fd73f7ced58011bab396f7bdef5fd6f5bd6f7bf316f5bd775dc1816f7bf3eddb56fdb43f5dd6f5ea6efb738316f5bd775dc1816f7bf1777beedbbfa91f77beedbbfa931f77ddf70bd6af1e460ce6047fdeffb5ef7bdef7bf1f7fd6f5abc791819ef7bdef7dd83efc6ce04cbbfa8317f5fd6f5fd9775dc17760406fdff5bd6f7bf17f6fdb76ddbf6ff1b70a40c65bdefc5fdbf6ddb76deb7aaac79031b9777dd6f5dd97707ddf70c5bd7765dc1f77dc32f1ee4c5ddb7c65ddf77dc317760007bdef6fdb7067bdbf6c7ddf706dd9f76ddb3f57ddb767df380031bf6fdbfc6ddb7c006ac7a931bab6f5bd6fdbd6fdbf36ddb436dc0bbeb8317f5bd6f5dd77000dbd6f5bf6fc5fd775df77dbf770dd5b930196fdbf17f5dd77ddf75bdfba97a4c06add775600dbf6fdbf7560dbf6d0cdd40329faec45fd7f5ff7fcc5fd770ddd7f5df75c05fd7706eff7fdff37fdff1ab375dd70297aec0466e5bd6f5fd6f5bf6dbb7816fdb6edbbfbb36ddd775c6bb781813effffedfb6edebbeb9032efebbeb017f5bd6ffbeefecbbeb16f5bd6f5dd6f5bd6f5dd6f5dd776046c04c05fd775dd6f5fd97f65dd7705dd83101bef7fdf7fdff7bdeaf7ee406fbfffbff9aefabbfabefccbbfaefac5dd7705dd77dd5776dd72f5bd5af7ebdebb11775df75bd6f7eec46dd6f5e0fd7f5bd7af7aeccbdeaf7e0045febfafeaffa5fd7f5fd77006febfa66febfafeab2bfecbfe977ad6b5aadfab5acadfaf7a00466bbfaefaea4,by decide +kernel⟩
theorem r616 : Covered w616 := .cut w616 3 r617 r658.cover
def w659 := halfBox w615 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r659 : Block w659 :=
  ⟨37,0x56f5bd6f5bd775bdefdbd775bd6f5bd7f6607bdef7bdf77bdf75bd7707bf1ff7dc1929182b6fdbf6f5df6fddd6f5dc36fc5fd7706a7e93918396f5bd7f665bd6f5dd6f5dd6f5bd6f5bd7706a5683119031775dd6f5bd6f5dd6f5bd7f66a4799fa40cc5dd6f5dc17765dc30117f5dc19183ab116f5bd6f5bd6f7bdefdbf6f5bd775bd6f5ddef7bd9faa67e901ef7bf16f5fd977067d2b1901efdbd6f5dc17f65bd6f5bd7765d03016f5dd7767d1177005fd999f44eaca453b96f5dd6f5def146bc7a914a47901ef5bd7705fdaf1bc5a91aa45291e67d291e4acbc7a914eaadbf6f5bd77a5d97467d19fa40dbd6f5dc17f6a7e9fe4eca7ebb96f5dc17f6a45291eea76a9d4a7bd9fa27e89f4460c607bdef7bdeffbf6f7bf6f5bd6f5dd6f5dc17f5dc191ef7fdb9fe47ab91467d1181ef7bfef7ddef67e903efc60ceaefbf39ef5bd6f5dd6f5dc17f5dc1af1e4bc7b91e47a91e67d291e4607bdef7bdef7dc1ff667d298329ef7bdef7bdf707fdb914a60ca47b99f4a6067d2b6fdbf6fdbf6f5bd6f5dd6f5dc17f5dc1a9fa467d9fa460dbf6fdbf770dfd9819f4cedbf6fddf9f67e91819f4ca7eb9829fae5bd6f5bd6f5fd999fac65bd6f5bd6f5bd6f7bf1efc65e819fac60c5bd6f5fd996f5bd6f5dd9765e997465ea91e65e91831775dd6f5fd9770c5dd9770a45291e67e91816f7bdefc67eb16f5fd7f67d119ff7ff19fae45317f5ff914c665bd6f5bd7765d97465e918196f5dd97407bd97a65d19765d2b17765d97a4607bd9765d1974a7bdf7665e819765d2b914c5ddf765e9770c5dd9770e4791ae4799fa460dc771edc5b71ca453716a47a914e67d9fc67eab182914a47a9dae67d09f4ac4e5dd6f5bd6f5fd981ef7bdff6bc52f1ea5bd6f5dc017f5dc1ab1ea452b21fe487fa1f4ea5df6f5bd77a549f440dbf6fdfda9f4ea7e96f5de95405fd7706a7529faecea4789fa427e89f4a640c60,by decide +kernel⟩
theorem r615 : Covered w615 := .cut w615 7 r616 r659.cover
def w660 := halfBox w614 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r660 : Block w660 :=
  ⟨12,0x15bd6f5bd6f5bf6d5bdefdb6efebbfaefaace06c0c,by decide +kernel⟩
theorem r614 : Covered w614 := .cut w614 4 r615 r660.cover
def w661 := halfBox w613 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r661 : Block w661 :=
  ⟨13,0x56f5bd6f5bd6f5bdaf5fd6f6bd9fac27e89f44a60c6c6,by decide +kernel⟩
theorem r613 : Covered w613 := .cut w613 1 r614 r661.cover
def w662 := halfBox w612 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r662 : Block w662 :=
  ⟨1,0x76f,by decide +kernel⟩
theorem r612 : Covered w612 := .cut w612 8 r613 r662.cover
theorem r610 : Covered w610 := .cut w610 7 r611.cover r612
def w663 := halfBox w609 6 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r663 : Block w663 :=
  ⟨17,0x5efbbcef3bcef3bcef3bcff3bdeffbd1fcca460a6a63bcef3bcef3bdedbb7efec06a0a3bcef3bcef3dcef7bfefcfbfefefbf91fc47d31902980ff7bfefcbbfefefbfb11effbf3effbfbefe47d11fcc4a60ec,by decide +kernel⟩
theorem r609 : Covered w609 := .cut w609 6 r610 r663.cover
theorem r605 : Covered w605 := .cut w605 4 r606 r609
def w664 := halfBox w604 3 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r664 : Block w664 :=
  ⟨18,0x4ff5fe7f1fc7f1fc7f1fc7f1fc7f1fc7f640640640eca77edf37cdf37cdf37cdf2fcdf77fdf4ff3299029290df37cdf37cdf776ddf7fb012828df37cdf37cdf3fddff7f33f4ff13f6c640a403fddff7f2dfcffb3fec677fdfcf7fdfef7f93f64ff31a903b35f57d5f57d5f57d5f4fd9f6fcbf6a640c4c457d5f57d5f57f5d57ddfafdbf6b7eab38130315f57d5f57d5f5fddf6fdbf6fe9a9bf2fda9903101bf5ffbfaffabfe6a77dbf6fe9bfcaafebfeaff8bf62fea9b103a5f97e5f97e5f97e3fa7dbf2fea990393925f97e5f97e5f97edfd7fdfcae04e0e97e5f97e5f97e7fb7fbfaefcbfaa640e40aff3ff7f2adfefebbf2fea9b901bfeff2df6febbfecd7edfef7f1dfca77ddf4ff31bfa6fcbfaa61fc7f46febfcffb1bfaefebfe6ff299dff7f3df4ff31bfeff1bfca6fcbfaa6477dbf4eff3bfb7fdfeeffbfeaeffb335ff7f5fb7fabaffafdbbdfcf7ddfcca77fdfcf7d3fcc6ffbfcefd3fccaefebfe6ff0bf62fea99ffbffffec6feb3fbff9ffca7fefffffb1bfacfeffe7ff291bfeff2bfcffb3fec6fdbf4aefebfe6ff299dff7f3df4ff31bfeff3bf4ff32bbfaff9bfc2fd8bfaa640eca6,by decide +kernel⟩
theorem r604 : Covered w604 := .cut w604 3 r605 r664.cover
theorem trial6 : Covered w366 := .cut w366 1 r367 r604
def w665 := start 3 6
def w666 := halfBox w665 1 false
def w667 := halfBox w666 2 false
def w668 := halfBox w667 4 false
def w669 := halfBox w668 5 false
def w670 := halfBox w669 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r670 : Block w670 :=
  ⟨19,0x6efdbf7f5b4822bfabeaf02dff7fceffbfdff3ff611e017ddfc4708c8dfd7f8cdbfafebfef6dbf047808dbd4d8c5370822efdbd6d08bbe1adfbbfdff9fe7609d82dfb9ee7609d82dfb7cae7b9e2e7609d83aefcbc27009d98b13fc60dfd6dbff7f8608bbc7f68bbeefbbd9b6f8bbe09af7dbf77ddf77dbdb7f043cb310fc28bbc4f813ca2efbbeef226bbc2f60bc9aff5b77fdfc0a36fdbf36fc13e04f28bbdaef0bd980afbdef7fded7dc0cdfd070c8dff7fcdff047811c22ebbacb6b5b5650c597236fdbf36fc11e047086bbeefdbe22ef809d82706bbf6fdbf36fc11c04788bbdaef09d9aefbbc4788bbdaef09d988aefbbc4f88bbc2f6603c80f020dbeffbbcb6f5b4233afdbfbfeffff611e03afebfef6dbf04780280dbf6fdbd6fc88cdbd6f8c8bbeef5b63efdbf36fc806bbf5fd7f93fc6dbfdff9c2760f7f7f8fbcb7f8c9db3fc9c333ddfbfdf09c18bdfdfe33dcdbcb7f8c95b39aefbbf6deebbe12fc4fdb037fdbd3f6c8dbf6fc1be07f68bbfefcbf12fc6dbe2ef826bbf77ddf90fc2dbf77ddf90fc28dbf6fc13e04f28bbf6f43f04f826bbc2f60bc9b7f5b50f243f336fdbf04f213e22efbbc1aef0bd980affdef7be41f037bdef97d41c3237fdff047011e23ebdbf6b5970336be5b507c41c336bdaf965c8dbf6fc11e047086dbf6fe5b52fcc5b46f8809d82706bbf6fdbf236fdbf04788dbd2dcbbe1b6f4b72ef809c02766bbf6f8dbf6fc11e22ef6bbc276622bbf6f85b44f88bbdaef0bd980f203c083b6ddb57f3bd6f82dbf36d0eedb4ef7f5ed20fb7b6d8cdbf6fcecdb7bdeb7ad628db736d9bfa6f8edbd6fc5be3236ddb4ef9be36d0eedb4efbb436f8cb7b32dcbfbb36d9bf96fc5b76d9bf96fc8086db7ddd775d8c6db63f68ffbb7ddf63fee8db76fe4fd93fcc5b76f5bf306f81fda0efdb62fe4bf196d5bf20ef8db62de4b706d8026dbf77dd7750e2dbe0f283fbb6f43c90fccdbf6d9bfbb6f5bf304f813ca0ef5b569c85b56fc13e236d83f90fc13e098ef3be0ef80bd82f26df77d83fbb7d43f316ddf60fe43f0a36d9b796dc13c84f885b5edc5b616d13e2196d4b70ef80bc82f6602def7dedf6070e5f507c41c337d9f797dc11e04708daf6b2d97b6581fb96d41f1070cdb66de5b7047811c21b6ddb796d4bf316d1be2027609c1b6fdb79edc5b76f81f907c08db66de5b7047011e216d4b706d809c0276625b76f43f316d13e20ef3bd82f6603c80f020e,by decide +kernel⟩
def w671 := halfBox w669 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r671 : Block w671 :=
  ⟨19,0x79fe7faf7bdbaf620e7fe713e02f62e7c0b9ffac47809d839f2e7c83efebfbfebc823ef6fbfdffbcbff7bca1bf386fdfcf13ca3ef6ebc2f26fffcf87bdbaf602fefbf11c23ebfaf1bef09d82706e7faf7bdbaf622e7c83befebfbfebc823ef6fbfdffbcbff7bca1bf386fdfcf13ca3ef6ebc2f26fffcf8fbdbaf602fefbf11c23ebfaf9bef09d82706e7faf7bdbaf622e7c83efebfbfebc823ef6fbfdffbcbff7bca073866fdfcf13ca3ef6ebc2f26fffcf8fbdbaf602fefff11e04708fafeb8fae1bef09d82706e7f9f2ebdef6ebd88beff3e3af603c80f020ec67d9f67d9f20c6bdaf07bd9ef7be0ef862e767d9f7bd9f7a226d67bfddf75ef27fe2276e69b67d689f61bbfd9f67f88fb59ef9b61ef88bfa3f66eeb5ef6fb5ef87be1a6d9b64d887be2d66efb64d88b5b881f77bff7f3dcf213ca1f773dcf213ca1f77dd9cf73c1cf213ca31effa44f813c89ba0fe287bc4f813ca1ef7bdef2267bc2f60bc99ff9b5ff7fc0a1effb404f813ca1ef67bc2f66027efff9f7bfbfeffde7fc847089f7fd11e03823fd9f7847811c21eb7acbeffafeb7bcbede11c2026d9943a3ef9b7847086fb5ef9b61ef8e09d82706e779d281c3b9de77bad7bdbad627bc47809d81ef9b447887bc2766e7be4d88b5a07e81c38b9de779ef93622d6ee7780f203c0839f67f9d0e773b9dc7fdff9fe21ef67bdef87be22fe8fd9b9efebdefeb64de8e87bd9ef7be0ef86eb5ef6fb56f83be1b1ef9b66fe93e21ef67be2f66e2ebff7fdfcf13ca204f827bfef26ebc2f267bff5fdfff07bdbff0f24bf9f263a3e962fb44f813ca3e90bd9bbf5db777dbff713e09b77dfc379edb5b7d0d24b8a3ed13e04f287bfeffb4899ef0bd82f26c7bdef7bd6fcc7bc226d13e21ef67bc2f6683fa0f2e2e779deb5ef6eb588bfdf361ef6eb58b9deb7ed6fb7ad662ff7cd87bdbad62ee77adfb5bedeb598b7df363ed6eb58b3ed9b626d9be23ed9b626d88bfa3f66fb64d88b58a6d93622d683fa0f22e0e779d2faffbfefff211c23ebfafef2fb7847086811e02760e779dcfb7ed81f8047809d83b9de74b9dce77a07e81c3b9de773ad7bdbad62fbc47809d839de779dc2e9b64d88b5a07081fb8b9de7739de9b64d88b5a0fee03c80f020ce,by decide +kernel⟩
theorem r669 : Covered w669 := .cut w669 7 r670.cover r671.cover
def w672 := halfBox w668 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r672 : Block w672 :=
  ⟨23,0x1f4fd3f4fd3f4fd3fcfd3f4fd3f4fb21bb23b21df77deffb59ef62077df77bdef2683f82f62f7409df7efdbf77e50e681f827607bc9df2077def7bc0bd7f77f5fd73e960bd8b9ef7bd9ef683fa0f2e2f77ddf77ed22f74b83dbf77dd0ef76070efbfedefb78bdd03c0831ef77ddff7481ef7bfed00267ddef7bc99ef0bc99ff7bd9ef6027edeffafeb8f97a07e06f7fddef77827609c19ef7bd89ef03c881df7bdef627bff5fd73ed683f89ef0bc98bddf77bddcf77edfb58bed7bda0f22e0f77ebfae3ede09d83dd81c39effb7ede09c18bddf7780f020c8eb7eefbbedfbbc9aef602b7ef7bbeef2643f02f62b7edf002b7efbf6edbb6edf22c641f02760bbcadf20b7edfb7eddee0bbeef0bbfefb7eefbbc0bedfbf2fc6ecb7eef2bbedfbbcb2fe4b71812dcc6fbfefcbf32fec4b7180bd7bbeef6bdef7bfc02f78bbeef0bd89bf7fdfef6ffc10f2ccbfef43f09b8b2efbbd90f2cbbc2f26bbeffbfc0aefbbc1aef602f6edfb7cadf2beefbbfc8afb8b6edbb7cadf22f6edf7741070cb7edf09c02df2b7c8a1bfbbfdfd041c33dbf6f9ddb7c9dd041c31bfbffdfd041c33dbf6f9ddf7c9dd041c31bb832df7742df241f1070cb7edf2b7c827609c1aeffbeefbbf2fe6c4b71befbbf2fec4b7027609c18aefbbd8ef603c80f020ebbedfb7edfb7edf0280bbeefbbeef8bbd812dc026bdeefbbc9aef0bc9affbbdaef602beeefbeeeb2b9daebb9da107c06b7edf2b7c827609c1aefbbd8aef03c882dfbfeefbbeedee6bbe3dfb7edff7edfbbeef88c9db3dfbbf2f6c9db0823dfcbedfbbe32decbf2f6cbf9b2f20cff2706cecb7edfbbe22dfbbe32fcbfb92dc4b492dc4b5812fc4fdb182efbbeef80bbfefcbf2fccbfb12dc062bbff7fdef7bbdaff043cb32efbbc990fc2bbc2f26bbeff2bbdaef602bfffbbeffb7f5070cec41f03ebbbfefb7eef8f7fef8efbcb3bfb7f5e50cbbc9e50f9de5c60cbbeefbb5ed0ee7b4107c41c31bebbef7ffed7d41c303aefbeeefb9c0ae760faeefdbf96d59410700ce6cbfeef67b4107c41c323dfb7edfb7cadf2bbeefb9d9a23dfb7edf2b7cbdff7fbdf2ebbeefb9d83effbfe760efbcb6f88cbf2fccbfb27609c1b3adfb7eef88f7f2fce2c4b52d64b412dc4b492dc4b592504bf3027609c1aeffbf2fcbfb12dc09d827062bbeef603c883a0df37cdf37c823ddf77bddcb76dd2f77bddec03bfefcb73ef7bdef7bc3efc8bf9bb2dcbfb3b2fbbf2f6ccbfb2fec6fb7efcbf22feecbd2fcc67b7edcbb7edefbfb32dcb62deecb52dcc6fb62de4b7180bd7f57d50efbf2f6fdff7fbdbff043cb32ffbc2f6262fb7f5fd7ff0fb590f2c2cb72926ecf77efcb5b20fe83cbbedfbfb2dcbf990fc43cb0ef3bc02f263bcef67b7edc7b703fd83f90fc2cb72d83fbb2d43f31bed8b792dc0bd82f2602f77dbfedfd7f41070cf6ddd7741070cf6fdbe777df27741070c8f77e509d82700e6cf77dd0e0f7607e81c3bdd41f1070cf77dd8bfbbdd4bf3027609c1befcb7dfcbc833edefb607eef77ed241f1070c23bcef6cb62de4b718ef603c80f0203fcdf3bc8ef863be3dff77bdff7723feecb72fe4bf13f6c6fb7edefb72fdfb6ed4b5b1bedefb7b1eddb72edfb7befec8f77dd8ffbbddccb53f64ff3180ef3bd8ef83bdedfb71edc07b7edcfb5edcc67b76dcfb5edcc80fbfed8bfbb2dcbfb32f4bf33ed8b792dc0623bcef0fd7f7fdfff043cb3f5fd7ff0fb590f2cec83f90fc23bcef8fb7ed0bd8a0fe43f098ef3bc0ef83bd82f60bc98ef3be1edfb71edc0ff60fe43f08ef3bcef806cb62de4b702f20bd980bfdfeffb7f5070ccff782fd81c39fd41c33edfaffbfbcbfdefbc9e50f9de5c6cf9783e581fbbed41f1070c6db7ebdef7dfed07c0edef6f2d9db6dedbc96506cdb76d0e0db607e81c3bed41f1070c8f77ddf776d88f77b2d2cf762feecb52fcc09d82706fbfedebb79edccb62de4b7027609c188ef3be0ef6cb62de4b702f6603c00f2208ec,by decide +kernel⟩
theorem r668 : Covered w668 := .cut w668 5 r669 r672.cover
def w673 := halfBox w667 4 true
def w674 := halfBox w673 5 false
def w675 := halfBox w674 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r675 : Block w675 :=
  ⟨19,0x6bfafebfafebfafebfafebfafc2bf0e6e62020afef7edeb7adebf00c843f04f82afebf002afefbeeebbaeebf22c841f04780afebf22afc83b3ecfabfafebfaff7fdff4f882020dcf7fd3f7dd3f4f02028ecafebfbfebfafebf208e2afebfaf7baffbfcaffbfd7d87f7082bfafebfafc34fee25f57d25f54d28537014dc820cecfb3eaff7fed3f4fd3f34fe02caff4f25f54d205cf1738c8edebfddf77d3d0f2cdddb4f13ca20b77d3f77d3e0a3b2bfafc2bf043f10f2cd3f4fc13e04f28afebf0dffbfd3f4fec85f54d843f334fd3f04f88afc800bbbaff7baeebbafcabf22def7bdfc84708680def7bdffbbdef37f211c0223b2ff5f61070cefebfdffb17dc11e04708afebf2dffbfd3f4fec85f54d841f33bfd3f14dc11e22bf022afebfafebdafc3abf06e03c80f020ebcef36afebfaff7faff7f5f70b008373dbf7fdbf7f5b480831abfdbdb7f5f57d85b588322bfafebfabd98abfefebfafebf02c6effbf2eff4fd3f3cf820afebfafebf25f59834fd3c34f534314d825363082bf5f434f534094fc5ce322f7aff77adeb7afc2bf00ddf77dfc10f2cec2ddf77dfef7d3e37f043c8b31abfdfd90f2c8d3f4fcd3f04f813ca2bfafc2ffdfd7d5f5b17dc8d3f4fcd3f04f88afc800afbaff7bded7d11c237be5f5070cc0def7fded7dc0c65f5070c8afebf2afc97dc11e04708afebf2bff7f5f56d6c5f7234f53734fc11e22bf022afebfafeafabc9abf2afc3980f203c0837fdff7fdff7fdffb6f62020bfeffbfd7d5b59fdc020dff7f8dbd97d5f57d85b588233bfeffbfeff4ff3e080837fdff37fed3f4fd3f34fe02caff4f25f54d2053f1738c8dff77ddf77c8ddfb77ddf98affdff7fedfc37fdff9a10fc43cb34fd3f04f813ca37fbfd7ddfda10f243f334fd3f04f88bfeff6dff7fe5f7234fd3f04f88002dff7bdef7bc8defb7bdef9817d41f1070ceff7fdfdb7f2dff7f6ec5f7047811c237f5f507cceff4fd3fb14dc11e04708dff6f65f507ccd3f4fc537047811c208affdfd7dc8d3f4fc13e200f203c0839b7ddf7bdd3720bbd6fdffff7f9e83f89bfef7b9e83f89bf6fc3bdeff3b9e83f89bbd9f60f293fb820bbdef783b7fd374fe8d3433abfdff4f8bfeffdfe3ffe43f0b4fdfd0f2c8c2ef7bbdeffbabdaf4b7dbf6fdfff97d843f0b34d53720bbdeef7833bdef673eedff4dd3f8b7d0cdf773e5cf323b7ed7b50eddf75ed3777d3e349e28cef77fd36320fe83cbb7dd363bdeffb90fc43cb34dd364feed3d4fcc13e04f28ef7bd83fbb7dcdf74d843f334d93794dc13c84f88ef7bdedf73bd43f3000b7deef7bdef7bdefb7f211c22337ddf43837d81fa070eef507c41c33bd9f797dc11e04708eff4ddff4f20cef7bbd81fb97d53614d8ef7907c41c30bbdef60feeef50fcc03c80f020df77ddb597fdff37d03fff983f89ffdff3fd0dff279e9fe79288ff67d80de7097d5f61effb4ff83cb81efdbf26f8db436fc9a7a36d0da709bbafddf6ffbffffe43f0afdbf7ffe5f610fc20c2ff7b7ddf77d5ce33237decf3b3eecef7bdeb58bbdef7bddb59bbd0d370a7389cfbb7fd374fe2df74d20cd374dd3fb97385cf3237dddf75dd74988eddf75e62df77d683ca0feedf77d8dff90f243f334dd364feed3d4fcc13e04f28dff7dedf50fccdff7dedf50fcc6df77d83fbb7d43f3234d93794dc13c84f88ef7bd83fbb7dcdf74f843f3000b7bdedb7dedf6070e5f507c41c33bddf727de5f7047811c23bdefc3bdeef607eed357d11e0337d536107041f30bbdef7b4dcd350fcc03c80f0206e,by decide +kernel⟩
def w676 := halfBox w674 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r676 : Block w676 :=
  ⟨22,0x1ecfb3ecfb3ecfb3dcfb3ecfb3ecfb1a3b1bb19bf6ffbf6ffbd0eef7881bf7dfb76ddb76fc03a20fe13e0bbd026fdfbeefbdef43a207e11e01bf6fc89bf206ffbd6fdbf6fdbf20ce2edfbdedfb50ee7bb5ee7b04f82e6fdbf06fc20fe83cb8bbdef7bdef7bdcef78a4d82ef4b83bbef7bd0eef6070eeffbdeef78bbd03c0831bf6fdbf6bd989bfef4bbd7fdbf6ffbd20fb7ed9b639a1bfef43bd6fe4d09b5a4d8e2936239ffff67d89b5a24d8e207ddbf6fc1bf06dfb76fc03b7c6ddb76fc1bf007ddcf73c84f286fdbf13c89bf06fc033bf7f3dcf213ca1f77dd9cf73c1cf213ca3bf7f3dcf213ca1f77dd9cf73c1cf213ca39989bf6fc1bf083fa0f2e86fdcf26fc04f813ca3bd7ffbdef67d6e893639ffef67d6893620fe83cb809fbeffbde6efbb6fc8bbbcef7bd81f83bfbfeffde7fc847089f7fd11e039823bfef784708ef6070eef5bf6fc83bdef4bbbde2effbdeef780f203c081bfefdbfef7ad66eef71ff6fdbf7fdbfef7bdcc9e7a1ffef67de9e7a00b1ef9f5bfef726d69f67de9b5ba6d029fe692e8686fdbf9f599bfef727d9b59a4d893424d89378a4f893fa38bbffdfb7fdfcf13ca1a04f82fd7bd7fdbfef71ffff71bfd086fdfcf73ca3bf0f24bf9f2638a3bdef7adf3499bcd213e04f28efd7b7dfff7d3c4f2826ef7b7effb920ee78bf5ef77d6d374d213c8a1ba3bfef7bcd213e04f28c7fdbf6fdbf06fc3bdef7b9eecc7fdbf6fc1bf07fdff67fc1bbdef7b9e27bffdfe789bfd0df7327d9f626d69e7a0f2e866fdbfef731ff9f618224d937a4d293624d093e24de93484f8883fa0f2e2ef7bdeef73bdff67d9f626d689360bfd9f67d6893620fe83c8b83bdfeffbeefbdeefc847088ef7bd0e11e03bd81c3bbdefc3bdeef78bbdef780f020c6e,by decide +kernel⟩
theorem r674 : Covered w674 := .cut w674 7 r675.cover r676.cover
def w677 := halfBox w673 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r677 : Block w677 :=
  ⟨13,0x1fcdf37cdf37cdf37cff37cdf37cdf386ce86c86cebcef3bcef3bcef3dcef3bcef3bce1bb21ba1b8ff3fdffff71fdc203fff583f90fc23fc08fffe607e41f00ff23fc83fdff5ffff43ffff433baff3fefd02ff7bf3ecfdff7fd7b3fd83fa0f2e3fcff043cb0ff7f7fdc7f7000bfbff7afd81c39fd41c33ffff7afde7f708ff208ff7fd7fffd0ffffd0ceebfcffbf40bfdefcfb3f7fdff5ecff60fe83cb8ff3fc10f2c3fdfdff71fdc002feffdebf6070e7f5070cffffdebf79fdc23fc83fdff5ffff43ffff433bafffffbffebfefd2ff7bfde0cfdff7fd7b3fd83fa0f2eff7ffe43f10f2c3fcff07f7fdc7f7000bfbff7afd81c39fd41c33ffff7afde7f70bfdbf79fdc03c80f02086ec,by decide +kernel⟩
theorem r673 : Covered w673 := .cut w673 5 r674 r677.cover
theorem r667 : Covered w667 := .cut w667 4 r668 r673
def w678 := halfBox w666 2 true
def w679 := halfBox w678 4 false
def w680 := halfBox w679 5 false
def w681 := halfBox w680 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r681 : Block w681 :=
  ⟨22,0x6fbdef7bbef7b8cdef1a2fbaffbbdef7b8c05ef22fbbed9a2fbb7fdbb6edbbee23013bc6dee2fb86bef7bdeefbdee337bc68beefbbed9847811c22fbdee2fb809d827060deefbbeeffbeefbbeda039b7bdef7bdefb7bc668ceef7bdee337b5ee33fbdef37bc68f6f7bf6f5b8cef35bcef39b2fbbee2fb84ef13b6cdef7bc8dec7b886def7bbeefbdefb9658641c107ccdef7b6def047811c237bbed256bee37b84ef337b1ee2027609c183a9fa7cafbbeefbbbc89b7bdfcb7bbef7bdeda36fdbd6d0c2cdfd7d05b4b1a37bdef3bbeeffb66eefb7bded7bc8ceffbfdff3ff611e017ddfc4708c28ded7b8cdeffbfeda37b5b4b37bc68beefb8bee3dbf6ffb88f6fadbb6efb8bee22dfb9ee7609d82fbbec2766bee2fb88ecf7fe7f9d82760b7edf2b9ee78b9d82760cf7fe7f9d82760b7edf2b9ee78b9d82760c226beefb8bee13bc4edb37bdef7b5f4b337b5f4b237bdef37bc1ee07b6860beefbbeeeb226def7b6deefbdee37bbef7b85b49650c65943165c68def7bcdef37bdef7b6cdef1847811c22fbb9dafb8ded65c597237bdef37bc1ee2027609c182ffdff7fc8cff7fcdfeff868d7eff4fdb37f8bfe1aefdbf6fc8cff7fcdbeef868d7eff4fdb37f8bfe18afbfef7bdef6f22cdefafbbeeffbef7bdefb93dc0bff7b5f713dc086ebbd7dbef7be5b497d5f716d2c5b619fd4b5b00b1b7bdef7be6ded7d5f416d26c8defbfeef7bcfed84780def7b8c8ded7b8cdeffb8def37bc68fefdbf7fe709d809b7bdfefbdefaffdff8b7f802f7fe7c9d837b8c9db3fc9c31b3dbfffdff9c276062defdbdef3b68cef1b5fdef7f2d9f27609d980b3afbbeefb8bee37bdef3bcceebfefbbee2fb8bfeff2bfe0b7bdef3bc6dbf7fcff18b7f8df7b97d5f416d24f713f6c02beefbdefbaff5f40a13bc4edb37b5f57d2c8def7bc1ee2182fbfef7bdef6b22cdefafbbed7d22bef7be5f56d225941658594165c641c107cc6def7bdef9b7b595b237bdef7bc6def7b6c11e04708fef7bdef6bd9d88b676def676ecdee16559716565941658594165c49596584ef337bdef07b8809d827060e2df77bdef65e607ed7b5eda3fff941ff7fffd0fff23fe6f97fd81c383b7f5fd7f5ff37d08ff9bb65997821bb7bdff650edefb2fbdeeffcff3fc4ff1afbcef3bc4ef1afbbee33bcefb3bc4ef18b7b5f50704ef32031bfdd97e5c0edeffbcedef7bdef337bedefa33bbef77bef7bddef3fb611e0203b7b9efa7b8edef7bdee2337b5ef17b8cff765f96037fd9427be9ee3b7bcded7bcc68f6fddf97ddf94183bfdf9423be8edbb5bd6e35dd972560edff6508edbb37bdff650edef93bc4edb37fdfe3feedff37f4ff337bd963beeded3bcc08dfe7fe5ff37b997965c01ee07b686def7dedf607eedef7bd97b7be641c107ccdee7de5f7365997965c611e04708d97658efbb654ef337b997965c1ee2027609c1837f5ff7f5fdff5fe37d08ff9b9b7fcedf4ff3ff3f4ff19bffedf6337fe7f3b33d9fe7f8e5fd7f8cff67d9ffbb7fcdfd7fcc68d777d8fda3feedf77fe4ff13f6c5fd7fcdff37f4ff3217d5ff07f81fda1b6f5ff6f5fdef5be36d08bf9b9b6fcedb4ffbbf6f3fd2f6c86fbfb6d8cdbf9fceccf67f9fe397f5fe33ed9b66feedbf36f5bf31a35ddf63f68ffbb7ddff93fc4fdb17f5ff37fcdfd3fcc85f57fc1fe07f6862df77debf6fd2ff7bfbecdf7fdff7fdeedf73b7dbffffedfe3ffe4f71fd4f582effbf9ed05b63ede4b70b3fdeff7b1b7b9f797dcdf77d9f7bb7d5f731a37def7bd2ff5b7ddedb237d9efa5b8edf57bc56e323dddf75dc941b35d2df63b68efbb7ddf493b64ef337ddf63beedf53bcc8df67de5f707b61ee21837bdef6b26df7656edf607eedef7bdef6b22dee37be6d97b65e41c107ccdef7de9f797dcd9665e5971847811c2365d963beed953bccd9665e59707b8809d8270602e,by decide +kernel⟩
def w682 := halfBox w680 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r682 : Block w682 :=
  ⟨18,0x79be6f9be6f9be6f9fe6f9be6f9bec20ec2ec27edfb7edfb7fdfb7edfbfedfbff73a7de2c2086867edbfeedbb6edfb66e09efa1fb7ed9a1fb77fdb76ddb7ee23823be67edfb887ee19fb7edfb7effbf9665ee86997a19fb7edfb6611e047087edfb7ee21fb809d827060e6f9bc7edfb7effd7effdf94201a1b9ddf7e5df77dd958218339fb7edfb5ef321fb7fdfb7edfb680c7fdff87fdff9f427fe867edfb7edfb8f9731a7d9f5a7d9958265e8997821bbbb7efbd6edbb7ed9fb66ef7bd7ed84780208ef7bdff7bb9f79fb611e200339ff9f427b8e7edfb6ff7fbf97e5ce09f66509efb9fb8668f6dfbf77ddf96276ef74be509d801bddf97ddf9418339fb7ee1fb88efa3b6e7edfb8ff7fbf9765ce09f66508efb9fb6887edfff9665e0c1ee07b686e6f9bc7ef7dcf97e5f97b65c86e7efe569f6656881fa070efedfbff73a7defefe5f973a65e611e04708f97fbf97a3e58f9665899623bee09d827060c67d9f27edfb7edfbfeffd9f7ba1a19fbef7bd9f44780ef727d9ee3ba3fb7ee7d6e687efdd76ddb7ee1fb88f77dd7ee23b6ece67effb9f7a21fb86e77ed9f7ed9f66d68689f7bd9f7a26d68f77fd77fe507fe22766eff67d889f61b89fb7ee7d9f41a27d96e21fb9f61fb88efa3b66fb67d9b5a26d9be23fd9f627d88ffa3f662e07edfbfedfb7edfb86e287edfb7ac89fbfee3fbfefe5ef9c219fb7edfb7eda7d228f97e58f96658e9941a650e867ee7d8f96658681fa070e7edfb67eda7defefe567edfb6995ba65e611e04708fefe5ef97be5997a65e8fee65e99787b8809d827060e779de779d0e0e779dcce779d2e7709ff7fdff7fe7d9ffa1a19ff9f5a7fe97e21ff7fdff887fe23fe8fd99ef7fdef9b66fe8687fe6d69bfa6f887fdff7fe21ff88ffa3f662ff67d9f5a27d97e21ffff727d89f623fe8fd9bfd9f67d689f64788ff7fdc9f627d88efa27660fb67d9b5a26d9be23fdff727d89f623fe8fd9883bfbfeffbf9765cf9c1a1bfdff7b7dcf97e5f97b65c86e7ee7d8f96658681fa070efedfbff4bfd6ff7fd2ce9f7bfbf95be5f973a65e611e04708f97e5f97a3e58f9665899623bee09d827060c2e,by decide +kernel⟩
theorem r680 : Covered w680 := .cut w680 7 r681.cover r682.cover
def w683 := halfBox w679 5 true
def w684 := halfBox w683 7 false
def w685 := halfBox w684 8 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r685 : Block w685 :=
  ⟨21,0x1f6fddf6fdbf77b03bdb77fddf7783bdff7433bdbb7efbb6edbf6fb9833ddef6fb3dbf77dbf6fddec0ef6fdff74323be8edbbdbf77bdbe4ef13b6c6f6fddef7607eef6fddef6f907c41c33dbf77bdd8efbbdbc97bdbe4ef3027609c180fb3ee3dbf6fddf77ddf77658c00ecf77ddf6fdbdee23ddf77ddcdf623830bdff740df77fdd0077cbddf76070e03fdffff43ffc8ff9be5ff63b6e08ef77dff7f3bddd96033bdbf6fbdbe37edfb7fdfee0b7cadbb6fdbef6fbafbcef3bc4ef1bdbf6d3bccf6fbdbee203ff3fcff13fc6beefb8cef3becef13bc603ff3fcff13fc6beefb8cef3becef13bc6088cf77ddf77e5800ef7fdd0ec6f6fdbf77ddf77ddd963256c95b003b3ddf77dbf6f5b88f77ddf772500c95b3830bdff743ddf772500c8efa3b6ef7fddef7fbdbcef3dbec97b25e04ef13b6c63ecfb8f6fdbf6f7b88cf97fdf95b658cef97e5c81fbbdbf6fbdbef77e58ef97907c41c31bdbf6fdbd6e233ddc973bddc9723beef6f3bcf6fb25ec9793bcc09d827060837cdf2f77ddf77bbddcf76dfb779dd0b75dd02cf77bddecf77dd8efbbddcf753bcc60f6fdbfefdbf6fdbce62cf77ddf77dd2f74333bdd81fbbdbf6fbdbef77bdde41f1070cf77dbf6fdd22c97b3dd8efbbdb4973dbec97b25e4ef3027609c180ff3ffddf7ddff7f23feef77dfecef7f3f4ff33ddef7fb19bddf7fddc8ffbbddf7f93fc4fdb18ff3ffddf7ddff7f22feef77dfeceb7fefcbd2fcc8f77bdfec66f77dff7723feef77dfe4ff13f6c623fdfdff73fd7f7300ff7f77dcff5fdcc08f77ddf77ddeeef77dddf623dd2f77b3ddfefdbf74bfbff4a3fde68bff3fcff1bdfe4f71fd4f5833ddb7fdf77739dd0cbf7ddfb632d4b712fcc682f77bddec6f77dd8efbbddf775d88f74bddecf77ddd773dc88cf73ddcf70bddef7793b64ef3183fbff7bfd81fbbfbff7bfbe41f1070cdef7dedf607eefeffdefef907c41c323dbf6fdbfefdbf77dd227941bfbf77e507941bb0b7bf97dbf74b658f97e50d960365ecf9d65c068cf97e5f95b658cef97e5c81fbbdbf6fdbef6fbdd775dd0022fefdbf6fbdbefeffb8fefa3dd775dd0cdedfd7f4323fdefb48be5795b658794107c068f6fdbf748bfbf95a3be5f963be5e41f1070c6f6fddef6fdbf748bdbf74be5d9623256c97b256c943325ecf7725c8efbb25c973250c95b25ec9d925c494325ec9793bcc09d82706082,by decide +kernel⟩
def w686 := halfBox w684 8 true
def w687 := halfBox w686 2 false
def w688 := halfBox w687 5 false
def w689 := halfBox w688 8 false
def w690 := halfBox w689 1 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r690 : Block w690 :=
  ⟨36,0x6fbf6edbf6fdbbeedbb7edbb6fdbee0b6edf2b7cadbb6eebbbca0adbf6fadbf6fbdf2fafeff9c1bef282e0827941bfbf6fddf6fdbf7feb7b73e76028f6fdbf6febfbca0a3809e506ec2ebeefbb6efb8baeeb2bae0ae7062deffbb6edbf6fafbdef6bdaf7bdefb6b2c62e8b6fdbebef7bdaf6bd9d98ba02ebfafefbbeef8fbf82ebfafae7f9f9be7006ebaf6be8bbeebfafef2ebae0088bdbf6f7bdaca3dbdee3bebfacb6b8faf6b8efbfebdae3ebe0222edef7bdefb6bdaf88a1650c6e8cb6edbbeefb8bee2dbf6ddd41c32dbf6fbdbe775070c8eb6edf2b7cbddf75dd0777039ddc775dd0026e2beedbb6fdbb6edbbee21e5041c32dbf6fbdbeb6fdbe7749ddc7741e5041c30bbadbb6edbbaedbb6edbbaedbbaeeb8268e26e2beeebbaedbbee2fb8baeeb2bae0b98a1dd77432fb7959e567971e5041f02dbf6edd7741dd0c2f6fddf6dddc02efeefbb6fdbebeffbe86f6ffb8ecbaeeb2f6ffb8facbfd7f71fd0bb49ed0c6fafedfefeb27b701b8a3dbfee3ddfb7ed7b7020b9dd77433fb7959e56794107c0eebaeeb2bbeebbbedfbbe1ed07b703aebbae22ef26bbcbedfb5ed07b7039edc7b5e500e226beefbbef7bbeffbedee1e5c7941070ceebeefbbeeeb22beeeb28deefbfefb6b7b71ed02dee37bdb4bb37b87f5fd0ce59565c41f03aebbbf6de5b41edc7b5e500e2268841f1070c6f6edbb6fdbf6fbdbeb6efbb9ee766b6efb8bee2e70b9f2766e8b7ee709d82dbb7cadf2b9c2760ebbeefb9dae706b9c2e7b9d9a0b20bdbb6edbd6f5b888b6edfb6edbf6fbb27609d82dbb7cadf2b6edf2b9e2e70b9db27609d820adbb6f5bb6edbb6f5bb6f5bd6fa33a0b20bdbd6f5bb6fdbef6fb5bd6e35be82c8ef6f27cc9f3270c9d9ae7b9d82760b6edfbaee76b9d822dfbbedfb9c1a0bdff6edbb7cbdbf7cbb2dff7f8835bd6e2dff7fb5f8fbfe70f9db6b8d9d8335fdbfdfd7e36706c28eb7fdfebbf6fdbf6706e82b9ee760f7f27cc9f327609c18b7bd6f7bbef7bed9db67062d6f5beedee337b8dbf6fd9db67062d9c367c9d9a20b3dbf6fdbf77dbf7cbddec9c327609d808bdbf6fdbd6e23dbd6e3bddf6fdf2dbf670d9da3ddef7f6f820f77be7f9d80b25c9c027062d6f7bd95b6d2d943670d9f2766288ceecb6edbb6edbf6fbdbeeb6efb8bee37bdef3bccedb3a3a2dbb6edbf6fbdbeeeb6edbbee2fb88b6edbb6edbb6edbbef5bcef1a0ba3a2dbb6edbb6edbb7fdb7771ddc028e2eb6edbb6edbb7eebb9d80ba0adbb6fdbeeb6f5bbef7bcedb3bc6fef5bcef1bb3afbdef7bee88b6edff6fdd7771dd0c0f77baebb7eefb9c2e7606b76ebd6edbf6fb7b8dbcb2764f71e50c60f775bfafdd7941b03baebbfeebb9d81b7bdaf7dded3dc06ce88b7edff7edf774303ddeebbeefbbe2eddbf6fc9db2fcc0e6822b6edbf77bafbbf5fd4f583a13dc4f5aefbb792d64f589dd7f5ed28495813dccb6edbdee22dfd7f3fc9c320b276c9c3ddd763250c9c3b3bcff3fe2c9c33276cef1adbb6eef22f6febf9de5c62e7941e5cdef6b25971e5c8b9fe7d9e3925c6794125cb9d83a0adbf6fdbfee33b6cef1250cedb23dbb75dd049433ddf6fdbdee23ddef77dd22c9d83db7973e58f943e5679432760f77fd8775fd7b4a033b64f733b6494320bdbf6fdbcef323ddf74bdbf97e768c9d925c02ef6fdbef77ddf9600b256eeb6efbd6f3bccef1bafbbeeff2b9c2e764972e706deefbbeeef22dee37bdefb9650cbed3d65f497dc5f413dc794337bdfcb3bcff3fe2cd9c3276d9c33bc6e2bef7bbef3b6cebeefbb9d9b7bdef97d5f41650cedb38a2fbbee37bded7d2ce594237bdef7d5f40b3b4f4b1650cdf7650edee365d9c33bc6e8e8b7edbb7cadf2f77dd7741ddc0eeb6edf2b7cadbb7edff7f9ddc774327677703adfbaee76b9d82efb7edff7fbaef2bbeef884b71b2fc9c32fecbdb2fcc9db3fc6bbfefeb9fe7d9e399edc79412dcb9d83a2dfb7edf77403aefbbe2dfcbf2fcecbf2e70682b7edf2bbeefcbf9a12dc2f77ddfb7e568775e580c9d83edcbd8bddecb72f649433baefbbee76b9c1aefbbf6fcbf3ae7c9f992dc6dbd6dc8bbc96d5b72e760db76dcbf196d5b732760ee8822497125649413bcc09d82706,by decide +kernel⟩
def w691 := halfBox w689 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r691 : Block w691 :=
  ⟨25,0x1b7efbf6edbbeedbf6fb7b8e8b7edbb7cbddeebbeffb6efb8bbcbefb6efb8b7eefdf76f2e82f77b7bdefa2efdbe36de2ce6082cb6efbbeedfb6fdbb6edbbee232dbf6fbdbeb6edbb77dbe2eb6efb8b6efb8fefafdfedfdc0ff78ba30b93dc0bfefbdeefbbeffbbf73b67f4338afbbeefbbf7fbe2e28ce4f7021ba2dfb7edbb7caddb77add2e77703aefbfedbb6efb8b7eefbbeefbbeef8bb7983a0adbbee2dfbbeefbb5ed00e82cb76fdfefddf74bfd8cb76fd8775fd807f73022ddbb60bddb76fdff7a2dd2ceeebeefbbbeede2beeef28bf6fd8bb4afdbb4bb7bbf6ed2bf7b23ba2efbbeef8bb6ed8ee24b71820b1bdbb6fdbf6edbf6fb5bd6e35be8cedb23adfb7fdbb6efbb6edbb7c89adbbee2fb8b6edbd6f7b8e8b6edf2b6edf2bfe35fdff3f6cdfe3a09ba3276cf7edfbbedfb7effd7f670cff1a3adfb7edfd7f7f8e8e268c9db0823dff7edbb6fdbeb7fdfd7f5ff6fdf2d7630238adbf6fadff7f5fd7f5fcff3327608e26d6f5fdff7bdefb7f26d6f5f2cef3f2ccfd9b0b5bd74bb7bd6f5fdfe0b5be6888b7edff7f5d8eb7fdfe2d7f5f2d7fb5fd7fa36fd7f5fed7e18a20bddf77dd2d775d288ec9d8338b2dbb6edfb7cadf2b6fdbcef3bccb6fdbef6fb3b6cef3bcc2ebef3b4ef1adbbee2fb8ced3bc62def7bcef33b6ccedb3bcef33a03a2dfb6edbb76ddeeeb6efbb6edbb7c893dc4ef1adbbee2fb8b6efb8cefb3b6cef33bc4ef1ba2dbb6eddb6edbb6eddb6edbb74b80ba03a2dfb76dfb6edf2b7caddb77add2e80e2b7d3d04f433b64f7333bcef13bc6b6efbd6f3bccef1bafbdeefbcedb3a2ffb7edbbee2dfbfe082fbbfca1addb74afbbfcafdedff3f6cff35decff182fddfeffbf7b3f6c08e2beeff2def7fdff3f6c2e8cef3bc6bfd3d04f413dc4edb23ddb6fdbf6fdd2cef33b6c8b76dd22f7783ddedf77dcf733b6c8cedb3dcef33ba02dfb7edfbbedfbfe2ef2cfd93dc4ff1a22dfb7edfb77badfb778aefb7eff8dbf3f6cff3aef2bbf6fe86bbcb3fcff1a12d4b593f6c8b77ddcb736d8cb5b3f6cf73fcc8ee0224ef13b6c60,by decide +kernel⟩
theorem r689 : Covered w689 := .cut w689 1 r690.cover r691.cover
def w692 := halfBox w688 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r692 : Block w692 :=
  ⟨11,0x6dbb6edbb6eebb7edbbaee76809d8270062e82,by decide +kernel⟩
theorem r688 : Covered w688 := .cut w688 8 r689 r692.cover
def w693 := halfBox w687 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r693 : Block w693 :=
  ⟨11,0x6dbb6edbb6edbb7edbf6edd7741070ce028e2e,by decide +kernel⟩
theorem r687 : Covered w687 := .cut w687 5 r688 r693.cover
def w694 := halfBox w686 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r694 : Block w694 :=
  ⟨13,0x6dbb6edbb6edbb6f5bbeedbd6f3bce4ef13b66c82e8e8,by decide +kernel⟩
theorem r686 : Covered w686 := .cut w686 2 r687 r694.cover
theorem r684 : Covered w684 := .cut w684 8 r685.cover r686
def w695 := halfBox w683 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r695 : Block w695 :=
  ⟨16,0x1f6ddb76ddb76ddb76dfb76fdb77fdd0f9423be8edbb1a0b2321db76ddb76ddb77fd9f76070e028c2c76ddb76ddb7addff6fddef77827609c018b20bdd77fddf743dd20e7efdbf979dbf973e5881fa070e6f6fddf97e568e76fddf77b3dd2f9423bee09d827060c82e,by decide +kernel⟩
theorem r683 : Covered w683 := .cut w683 7 r684 r695.cover
theorem r679 : Covered w679 := .cut w679 5 r680 r683
def w696 := halfBox w678 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r696 : Block w696 :=
  ⟨18,0x17eefb3ecfb3ecfb3ecfb3fcfb3ecfb3ee188218a18bb3bb6edbb6edbb6edbb5edbbeed7b9ee27b8ec862c6c66edbb6edbb6edbfee7bd81c3809b0b1bb6edbb6edbf6edfbeefbde9f7847811c2180b18bbd6ffbdef43bd20e7efbbef7bdeef739bb9f4a7d681fa070e8eedbbef4bbdce6efbdef40bbdc9f7a7bee11e047080c62eaeebbaeebbaeebb9ef3bded7b8c862e6e6aeebbaeebbaeebfaefbbaf5bd041c33809b8babbaeebbaeebfaeefbdef7bcdef047811c2180b98abfdeefb5f633bbdef7bcdefb2bb5f597d25ef17b8c80deefbded7d5f40a107c41c33bbdef7b6defb2bbdef7b86def97dc5ef3047811c20398bbbdef7fdf43b3bb6ffbdef783b7bceeeebfbef7bdef2033bdeeefb3bbeee7beedef37b5ef3237bdf7b7d81fbbbbef7bbbe41f1070ceefbb9efbb7bcded7bcc11e0470803ecfb6def7b5fd7f69f43bb7bcdef7bcdefb7bec8eefbd2effbd09efbb7bdff7d0edefb37b5ef320fb3edb7bdee07eeded07cc8defbddf73bbddef27beeded7bcc11e04708062fcbf2ef7bdef7bb7dcef6fd7f497d8cef7bbdecef7bd9efbb7d5ef3203bbdedbbddef7d8cedf607eedef7b8ef7bbde41f1070cef77bdf7b3bd9efbb7d51417bcc11e0470803fcff5ff7fcdf77fec88effbf9ffbb7fcdfd7fcc83fcff5ff7fcdf77fec88effbf9ffbb7fcdfd7fcc82df77debf6fd2ff7bfbecdf67de5f723bdef67beedf737d5ef32037bdee07eedf507041f337bdee07eedf507041f31b7bdf7b7d81fbb7d41c107cc8eefbdedef7decef77dc9efbb7d51417bcc11e04708062ec8,by decide +kernel⟩
theorem r678 : Covered w678 := .cut w678 4 r679 r696.cover
theorem r666 : Covered w666 := .cut w666 2 r667 r678
def w697 := halfBox w665 1 true
def w698 := halfBox w697 2 false
def w699 := halfBox w698 4 false
def w700 := halfBox w699 5 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r700 : Block w700 :=
  ⟨23,0x1e5f97e5f97e5f97e7f97e5f97e5fb00bb03b01f77bdef7ddef68267ddbfeddb76ddf766e29dfa1ef687dddf7bdef628df99ff7bca1f7867ddf713e21ef67bc2f6627ddef7bdef7bdef7dd77c5bdb20a099ef7bdf77dd77cc7bdef7bd6fc286280eddf77dd9f766fdbf6fdff6626fc1b76ddf767dd9bb77de77893e39f77dc4f887dd9f76602efdff9fe27f8eedfb7c9ddf769de24f8e2efe7f9fe27f8eedfb7c9ddf769de24f8e2cc8e7de7787dda77e9de39effbdef7bfe9c2e9a789a3d77bdef277ddf7bc89df07bdef0bc98bdf77def27fe23f6efa7ef8bf98b1b9ef7bca376e7bdff7fe19ef7bc8a1ff7bca19f77ddf75df321f77dd9f7613c84f887bfeffbfe9eda73a69e8fbdeffa73a69e13e04f2867bdef83be02f20bd98b19f67c1ef7bdbf6bd9cf26bdcf2093fa21ef67bdef67be0ef8627ddf77ddf77de1821f77dd9f7613c84f887bdef7bdef07bca269e87be19ef0bd989ff7ffbf6ffbf9fe7f8ece9ffa21ef67bfdf77fdf77dff88fdbb3a3fe67bdff687fe19ff7ffbf6ffbf9fe7f8ece9ffa21ef67bfdf77fdf77dff88fdbb3a3fe67bdff687fe181ef7bdef5bf321ef0ebdeffbdf77bc3f7fbc31ef6ecefe7f93e39ef693e3cf93f8a39ef7bd6f9be3326f89bfa4f8eebdef6fdef73e19cf28ebdeffbf26f93e24f88ece7be6f893e3821ef7bc19ef7bdef667be0ef8627dff77ddf7fddf77bdef00f24bbf77bfe92f24b9a0377fa5f77bc369cfa7e92da70b6968fe74982ece7ddf77bc01f77bc3e9da73269e9a5a69e9a4a20fe83cba3f77ddf77dd9f767bdef73c8803f77ddf767ddbf7fdf3f76c7bdef73ca36ffbdcf28c7bdbed00fa7e9eda73c9213e0bb1f77ddef00fdfe9ec6e9a66989a4a69e9a5a69e9a624929dfb84f213e21effbfe9fa7b69ce9a7a3effa7e9ce9a784f813ca19ef7be1ef80bc82f662c0ebbf77dbf6f268bdebfedf77d3e30977c8bbda2f7b7eefbbd8937c6dde2f786bdef713e22ef6bbc2f662dbef7bbc377dbf6f268cedf77dde33775de33efdbf36fc68f5f77d7f5fecbc9b2efbbc9376cddf77c8ddc77886bdf778ddf77c13e22efdbf6fc8dbc4f886bbf6f83be02f20bd98ba9fa7c2efbbfafebc34fc53f222ef6bbeef6dbe0ef862bdf77ddda377ddf377c13c84f88bbeefdbe22ef86bbc2f662bff3fdff22ef6d7eef4fdb37f8bfe1affcff7fc8bbdb5fbbd3f6cdfe2ff860bbf6f8ebfaf0d3f36f53e322efbbc1aefdbd2fc6dbe0ef862bdf77ddf2377ddf04f88bbf6fdbf236fdbf04f886bbf6f8bbe02f20bd98b8377fbf6f863dd7785bf697bfe929a6389bb77ddfb77ec3dcefdbeefbbfefe43f0b36ffbf389bf7eddf77ddf3377eddfa30ef3dcf73de18ef3bcef3bcef8283bc0989775ddb77cddf77eddfb0ef5bf6fc5bf236fdbe69eedbf36f5a7309a03b7ddfbf9fe7f89fe3bb79de77893e3bb7edf2775dda77893e38377d3c4f213e230a3b779dfa778eddf77dde233775df1778cfbe6fedbf16fcdbfe989a7b6fc5a709a3d7fbfef2f7fdffbcbff88fdbbe9fbc2f2626efbfef28dfa376ed5f578dbf5fd7f7f8dbca3f6e6dbf2962edbf6f28ddbb36fdbf6fedbf8937c4ddb0ef3bc96fdbf16fc8dfe3fe4ff1b6fdbe2feedbd2fcc283bcef2dbe6fe5bf087781dda18f73dcf73de181775ddb77cddd0fcc8ddf779dfbb775df304f213e23effbe0feedbf36fdbfb6fe43c90fccdbe69e5a7236f9a7969c13e04f2863bcef8dbe69e5a720ef80bc82f6623fcff5ff7fc5ff2217feffbf9fe7f8ee9ffa37fdfe317f5fe320ef3bd6fdbf16fc88fbe6fe5bf16fc863bcef8d7f5ff7f5fcdbca3f6ee8ff93fc63bd6f5bf16fc8dfe3fe4ff1a0ef1fda18ff3fd7fdff17fc885ffbfef77fefe7fe8ce9ffa37fdfe317f5fe320ef3bd6fdbf16fc88fbe6fe5bf16fc863bcef8d7f5ff7f5fcdbca3f6ee8ff93fc63bd6f5bf16fc8dfe3fe4ff1a0ef1fda180f73bd8ef0dbf6f5be692eedbf36fdbfb6fec83bd6fdbf36fdbfb6fec80dbfafeffef6dff3ef693e3cf93f8bb4fc8dbe6fe93e3b4f53f336febfbffbdbcd2dbf3ef69363b4fc8dbe6fe93e3b4f53f3020ef5bf6fcdbd6fcc8fbe6fedbf16fc83bcef5bf6fc5bf223ef9bf96fc5bf2018ef3bc36fdbc2f268bf92fc63bcef3bc220ef862fdff783fbb77cddf77eddf90f243f3377da60f283fbb77cddd0fcc8ddf77ddf6d00dddbb699dfbb77cddd77cc13c84f88dbf69eda60feedbf6fedbf90f243f336f9a7969c8dbe69e5a704f813ca18ef3be0ef03bcb6f9a7969c8dbe6fe5bf06f880bc82f6620ec,by decide +kernel⟩
def w701 := halfBox w699 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r701 : Block w701 :=
  ⟨19,0x1f5dd775dd775dd775df775fd77bdef27bca37e8ddbb1a032321d775dd775dd7f55df7bdef67bda0fe83c8b823031d775dd775dcf79def0bc9883201ef77def7bc9ef0267ddef7bd9ef8675def7bda1ef7bc802f60bc98b203ad7b5ed7b5ed7b5f57bdeefbbcaef24df13766c80e8e8b5ed7b5ed7b5edfb5fd7bbeef6cbd90fc43cb3882383ad7b5ed7b5ecfb9eef0bc9883a02efb7eefbbcaef026bdeefbbdaef86b5eefbbda2efbbc802f60bc98ba03d7f5fd7f5fdffdfd7f5fd7f5fef808062ececf5ddf7ddd775fd7cc62ef5fd7ccef5edfbded7b5fd7ee62cf5fd7eef5fb3d7f5fd7f5fdfcbf2922ececf5fd7f5f3237e8ddbbd7f5fd7eef5f937c4ddb1bd7f5fd7f5ff7fa72966ececf5fd7f5f320fe83cbbd7f5fd7eef5f90fc43cb3d7f5f29ecf5f29c8bfbb2fcbfb2fe4bf302f60bc988f73de3d7f5fd7f5feffbfe922ececf5def7bfe98bf98ef0fa60fe22efbfd7fa70b3bd7bbed7b5fd7ef5fb8efbbfefe43f080b3d7fbfe92eef5fb0efdbfefdbf6fda78b3bef7bfe92eda73aeffbef7cbdbefe43f30beffa7bbefec286f5fd7f7fd7f5fd7ec28ef5fd7d5e23dff7fbdfcbf2f2cfdbb3d7f5fd7f5f3e988ecbf2fecbf29e2ca5b32962ecf5fd7cf5f3dfcbf3d7f5f329c2c8dfa376ecbf2fecbfb2fca7b2fe24df1376c63dcf78f5fd7fa7e96cefa60feef5fe9ef5f90fc43cb36ffbf69ceda60feefbfe9efbf90fc43cb21bd7fa7be98bfbb2fca7b29eccbf2fecbf92fcc0bd82f262837cdf0f5fd7f5fefcbfefcbdb9b3b3d77bdd775fd7cf5f30ef7bfefc8bf9a1bbd7fbf2f6ccef5eefbbf2f43f08ef8cbd2fc66cfbf2fcbf9bbd7ec3bfef7bfef77def2fbf22fee6ecbfedfbf2fc6efbf2fceccbeefcbdb32fecbfb183d7f5e2feecbf2fcbcbb2feccbd2fccfbfef8bfbb2fcbcb32f4bf3018bd7f5fd7f5403bd7fdfd7f5fd7ce60fdff7efdff7fa5bf92ecf5fd7f5fd7ecbc033e9fa73e9ca71b292eca49bb3f7fa5be9ca5b20fe83cbbd7f5fbd7efdfe9ef5fd7eca79bbf7ca5b90fc43cb3d7cbf3e9ca73be9ca722feecbf2fecbf92fcc0bd82f2623bcef3bcef2623bcef883bcef03be03dff7fdfcbf3f6cecf7fdfcbf322fe8fdbb2fcbd92fc4fdb3dff7fdfcbf3f6cecf7fdfcbf322fe8fdbb2fcbd92fc4fdb03effbfefc8bfbb2fcbc332f4bf33effbfefc8bfbb2fcbcb32f4bf30beffbfefc8bfbb2fcbcb32f4bf3009bf7fdff7fdfe9fe4bb3b3f7fa720fe83cbbf7fdff7eefdf90fc43cb377fdf77da7792ecefdf69c83fa0f2efdff7fdfbbf7e43f10f2c8fbfeffa73be983fbbeffbc3e9efbf90fc43cb3effbfe9cefa60feefbfef0fa7befe43f10f2c6dbfefda73b6983fbbeffbc3e9efbf90fc43cb21bd7fa7b2fca7b3e9ca722feecbf2fecbf92fcc0bd82f26280ec,by decide +kernel⟩
theorem r699 : Covered w699 := .cut w699 5 r700.cover r701.cover
def w702 := halfBox w698 4 true
def w703 := halfBox w702 5 false
def w704 := halfBox w703 7 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r704 : Block w704 :=
  ⟨22,0x1adeb7adeb7adeb79df37ddd778c860e6e6adeb7adeb7adebfadfb7ddf778d3e10fc43cb3881b83ab7adeb7adeafadef7abecf213ca1883982bfddef7ddf778ddda33b7d3f34fd3fb4f053f14f8c82ddef7ddf77eddda10fc43cb3b7ddf4fd3c832b7ddf77cedddb4f85df304f813ca0b983b7ddf77edf77ce8ceddbf7ddb76dfb7cc82eddf3bb7afef7ddf77c82cfdf778eedfb3b7ede77eeddf3775df323b7ddf77edf77ce8cedf77c83fa0f2eddf77dde210fc43cb3b7ede77eeddf3775df304f813ca08f73ddb77dddf75df27785de7786eeddf377ddf377eddfb23b7edfbfedfb7edfb09bbb7edf3b7c9de277eeddf77ddf776dde3bb77ecddd77cc83dcf76ddf7783fbb77cddd0fcc8ddfb7edf7766d273bb7927bb7cddf277eeddd77cc13e04f28262fcbf0edf77ddf77ddf77d343a3a3377ddfb7edfbf00ddf77ddfb7d00c8e6edfb7cedf0f77ddf7fdf321f766ddb7edf3b7cc6ffb7ee7a0fe2edfb79dfbbb7cedf31a0fffdff9e83f89bf6fc3b9edf3b9e83f8a0ffffff9e83f89bf6fc3b9eff3b9e83f8a003b77ddf77d3c2233b77dde0f7bdf7788bddb77ddd778c83feffdfe3ffe43f0b4fdfd0f2c80cddff7fdfb377d3c23bf7dde3b3b7edfb7efc03bb7edf3b7c93e24feeddf7fd3cbb77edff4f20d3e3377d3c14fcc82edf77ddf77ddf77d3c3492d24ba3a3377ddfb7edfb500ddf77ddf7788d24bb239bb7ee7bb7cddf498c83fa0f2eddf77eddfb77ddf778eddfa10fc43cb3b7edfb7ed403bb7ee7bb7c9dfbb77d27b49ecddf77eddf977cc13e04f2823fcff5ff7fcdfd7fcc88effbf9ffbb7fcdfd7fcc83fcff5ff7fcdfd7fcc88effbf9ffbb7fcdfd7fcc803fff7fdff983fbbb77cddef7fdf90fccddff7cefdfb08fffddf7fbfe983fb83b77cddef7fdf90fccddff7cefdfb09b77ddf77dfc03b776ddf7fedf776eff7f60dff081fffe679e2ddf279e9fe7928edddf7dde77ec9de397fddf6f0da669e83fb881bb77dddb377ddf77ccddfb77ec8edfb7edfbfedf77ddd9a4f82eff77d3e24f82ce6eff4fedf776d3434fd3e34f08d3f3bcf93fa083bb7edfb7cedf377dde778866effb7edf3b7ceffbf0eff0377dde778edff7f9fe3837fcdbd9b4fd3cb4f093e24fe820edfb7ddd9bbfd3c8324f893fbb4fd3f4f2ed3fb4fd3c834f8cd3f4f053f320bf7fde0feeddf377ddfb77e43c90fccfdff783fbb77cddf77eddf90f243f31b77ddf77dd403b776ddf77dd779e00de7b77de79a0f283fbb77dddb377ddd90fcc8edf77cedfb7d3c03b7dddb4fd3c03492d273492d263b49ced2749ed263492d273492d27a498d27277eeddf77eddf977cc13e04f28260e,by decide +kernel⟩
def w705 := halfBox w703 7 true
def w706 := halfBox w705 8 false
def w707 := halfBox w706 1 false
def w708 := halfBox w707 4 false
def w709 := halfBox w708 7 false
def w710 := halfBox w709 2 false
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r710 : Block w710 :=
  ⟨36,0x5f7eddb76dfb76dfb7ced7b50ed703b92e0c7ddf7eddb76fdb76ddf76626ddbf06fc1b76dfb56fc301b77dd9b77dd9ff0fd5fffe4bbfd0c062c0f24bbf77ddef7ddf77fff573e3f9e20c7ddf77dff57fc3031883c92e680ddff76ddb7edf1f75dd77ddf775ddb750e80c66dfb7c7dd775df77dd779eed24a0318bb5fd5ffef7bdcff58bb5fd5bb9fe5bbf922e6ed7756cef7b5fd7fd06ed708001f77dd77dd431f75df1bf5fd4375cfd775c6fb7f5dd73f5620006ddf77dddb75dd580334928ec6e6ddb77ddf767dd9b7edfb9ee7b9b7edf3b7cee4bb99e7b9b1bfee60fe26ddbf06fc3b983f89bbdef7b9eee4bbb92ee7b9eec08c07ddb76dd775df331b76fdb76ddf7669e7a0fe26ddbf06fc1b76fc3b9cee4bb9e9e7a0fe2c06ddb75ddb76ddb75ddb75dd776c86c08c07dd775ddb77dd9f765dd77c5ddb02319f79e627989e4a79eeee7b9e83f89b76ffb5ee7bb9e2c6ffbd6ffb92ec07fdf76ddbf07ddff0686fdff6025dd7766fdff65ff3fdfe4bf9edd7379e285ff7d7fd7fcde4ba0319bf7fdbbddf77dde4b9b03b9ee789ff9e627989e7a0f2e0ddd77ddfb7dddb79ede4b81775dd9b77c8ddf37ddf779ede4b83792de679eecc087ddf77ddef7ddff07bda7929e7a0fe2007ddf77dd77cc7dd77c67bdf77fc16fde4b79ec7bd9efdb7009ef6fe7f9e209a669283cb8177ddf69e5bc3692de4b799e7b833219a0fe83cba3b76ddb7edfb7cedf1b77ddcf13ca1b77dd9f7673c4f28c66ddbf06fc1ef7bdcf273e099cf873dcf220e60eddb76ddf76ddb7edf33c9213ca1b77dd9f766ddf7673c1cf873c9cf213ca0199b76ddb7ed5b76ddb7ed5b76dfb5c0ec60e60edfb5eddb7edf3b7ced7b50ed701b831cf73ca3b7f27bc9e73e3c9213e09b77ddaf73c9cf2807ddef7ddcf8206fdfb76ddf76edff76ce7dff7c68ed7b507dff7cfd41ef73e3cf2eb41cf28efd7ef7dff5073e0b9831f7fdf1ef7bfef73e0b019cf73ca3f7f27bc9ef2484f8266ed7b50ef5b76fdbfef71cf273e09bb5ed733bd0eef43edfb7cd273e099cf8f35cf22600eeddb7edf77edff76ddf3cf8f2484f2866edfb7edfb500edfb50cddfb7fddb6ff3e3cf20ddf377dbc1a377cf3dcf286d2749813e09bb5ef76d6d34bcf8f37cf22600ecce6ddb76ddb7edf3b7cc6ddf767ddb77dde7789dfa31b19b76ddb7edf3b7ccc6ddb77dd9f7666ddb76ddb76ddb77dfb79dfa77e860c6c66ddb76ddb76ddbfed7b9e206c0c6ddb76ddb76fdf773e1cf820c606ddb7edf31b75dfb7dde77e9de3a377cc7dd77fdd779de3a377cc666dfb56ffbdee4bb9e2effb7ee78b3b1af7ddef73e1cf2826bd77ed5b75df16f6db426fe73e3c92e825df77dbf7793e0ba331ef7bd6ffb5eff24ba36fcc2666fdaf7fdaf73ca09ef66ef7bdef73addf77d9f7a4f8826ec006ddb75df31bf5fe7f9e4a30279e9e49ef5bf26929e49a779fe6f60924a279ee6ddb77bd9bb7ebfcf93f89b24f893fbbdeb5a4de93f81cff3dcf0c93f8a4f893fa1b76dfbd007dff5fe7c98e06f24bc98ddf750d263c98cee7f9de71a498ef24a49e73e0b181b7edd779de2778e6edfb7efc3b92ee7a4f8ee4bb77edfb7efc0377cddf7766d24a34f93fb4f0d3e34f293e3cf28ddf7f09de7f9bd8237929e7b4929de3983b7ddfb79dfa1bb7edfb9eeddf776d3f4f2d3ca77e860cedfb7cddf77d3c21b492cc6ddf77dff7c9dfa778924a77e8c7ddaf73c9cf287bdf77dd77cc7bd9ef7bc0269e27dfc98fa73e92fa7bc929e789effbf1cff3dcf0c29bfa4f89bf9cf28c07ddf77de7788c7bdef07dfe9fa7b269e73e0819f77dd9ef7bfe9c209a79b77ddf6fd3c827793c234928dbf6926ddf369da4a778ec6c66fdb76fc1bf0ef7bdee7bb92ecc6ddbf06fc1b76ffb5ee7a49e2c6fdbf7fd9cf873ca49e73e0bbd6fdbf7bd9bbd0ef7bdcc93e39bf9e4a7d69f7a7d89e7a4f8eef7fd6ee7f9df71b9cf8f249cf89278b19bfef5bf924bb1bf6fdcf22ef7bdc9f67f893e2492ec606fdbf0ef7bd9f5bb24d80ef7bddf67d86ee6796e93e3b7dd3e33bd0d374f89278b31ef7bdcf273e09ef7bfedfa7b1cff270a69e2fb66de07bda6d9bf9cf28db76d9bfa36dda7a4f82cc6600927a498924a77ee13e04f28,by decide +kernel⟩
def w711 := halfBox w709 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r711 : Block w711 :=
  ⟨25,0x5bf7dfb76ddf76ddf76ddf319bf6dfb7cef431ef7fdb76fc1ef6dbdb77dd9bf7bf6f5bc3181ef6ddd6f6cef77fcdb583b0a1839b77ddf76ddf765dd77c5ddb277e8c66fdbf7ddb7eddb76ddbf00e6dfb7cedf1b76dd775df1b1b76fc1b76fc3bfc5ff7f9ffa37fc6c0e6c9e7a1ff6ffbd6fdbfefd7fde4a7f8ec66fdbf6fd7f5ff1b183b279e802c7bdff6ddb77dd9bf7bd6f5bdef7bc16fc82c606ddf766fdef5bd6f5be6f889a78b1839775ff7fddd776dfc39775fc2779fc227fee805dd6f06ddd775fd7fc05ddbb331bf6fdef5bf19bf7bd817f5fc16f65fd6f6cdf57f5bd97fce0cc07bdef7bc16f5bc331a69e2860e8eddb76dfb76fdb77ddb76dfb7cc86ddf767dd9b76ddaf7bd819b7edf1b7edf1f766bdef73e09ef606c80693e0bbfedf77edfb7fdfaf9bfbcf2860edfb7edfaffbd818321a4f82ce6c6fdbf6ddbf06bdaf66bc19cf826effbf6ddb7edf1bf6fdafebdbfeff3ad6e26c06dfb7c6fdbf6bfaf73c89b021af6bdef7bdef0fbf21afebf1cff3f09cf882c6bfadc07bdafebdef6c6bc2199bb7edfbfeb583b7efc33afebdbaf0ebfaf0cdbfafebc3afc8666cef7bdef73adeb719824f8e2c0e6ddb76fdbf06fc1b7ede7793e39b7edf3b7c9de4f8e0c6ddf767ddb77dde7789dfa3277e9de778862c66fdb76dfb76ddb76fc024f893e39b7edf3b7c6dfb7c9dda77e9de24f893e39b31b76ddb76bdb76ddb76bdb76bdaf0620c62c66fdaf6bdb76fc1bf06bdaf66bc1b0982779de39bf93ca4f293fa4f893fa1b7edd779de2778e6edf77ede77e86cefdbf6dfb7c6ffbfc02edfbf0ce6bdaf0edfbf0ebdb7f9ffa7f85bda6f8e2ebf6feffaf69bfa0b183b7efc377dbf6f9bfa01b2779de39bf93ca4f293e24fe8cc6bdaf67bdaf7bdf77bc26f89bfa31af6bc01ef627bdb6fdbe6f89bfa326fe9be4f88c6626fdbf6ffbd6ffbfcef424fe93e24f8ecc6fdbf6fdaf666fdaf60ef5bfeff36f9bfa6f86ef43bfdbdb3bbd09fe7f8ec9364fe93fa31af7bd6fc9b626fe9be4f88c6620093fa4f8e82,by decide +kernel⟩
theorem r709 : Covered w709 := .cut w709 2 r710.cover r711.cover
def w712 := halfBox w708 7 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r712 : Block w712 :=
  ⟨10,0x16ddb76ddb76bdb77ddaf73c84f28620c60,by decide +kernel⟩
theorem r708 : Covered w708 := .cut w708 7 r709 r712.cover
def w713 := halfBox w707 4 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r713 : Block w713 :=
  ⟨12,0x16ddb76ddb76dfb56fdb7ed7b9ec83fa0f22e06c0c,by decide +kernel⟩
theorem r707 : Covered w707 := .cut w707 4 r708 r713.cover
def w714 := halfBox w706 1 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r714 : Block w714 :=
  ⟨12,0x16ddb76ddb76ddb75ddb7edd779de2778ec860c6c6,by decide +kernel⟩
theorem r706 : Covered w706 := .cut w706 1 r707 r714.cover
def w715 := halfBox w705 8 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r715 : Block w715 :=
  ⟨1,0x7b7,by decide +kernel⟩
theorem r705 : Covered w705 := .cut w705 8 r706 r715.cover
theorem r703 : Covered w703 := .cut w703 7 r704.cover r705
def w716 := halfBox w702 5 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r716 : Block w716 :=
  ⟨13,0x5f7bdcf73dcf73dcf73dcef3dcf73dcf78602860860ec,by decide +kernel⟩
theorem r702 : Covered w702 := .cut w702 5 r703 r716.cover
theorem r698 : Covered w698 := .cut w698 4 r699 r702
def w717 := halfBox w697 2 true
set_option maxRecDepth 7000 in
set_option maxHeartbeats 40000000 in
def r717 : Block w717 :=
  ⟨15,0x4ff6febf2fcbf2fcbf2fcbf3fcbf2fcbf2fc81a081881bb21dfb7cdf37cdf37cdf37cef37cdf37cdf2086208208ece7d9f67d9f67d9f67f9f67d9f67d9f20ce20c20cea7e9fa7e9fa7e9fe7e9fa7e9fa7c83b0838838ff3fd7fdff17fc863ff3f9ff97fc83fda0ffd7e3fe4ff18ff83fe1b7f5fcff5fe1bb7fcdfeffdfe3ffdfe3b39fecefd7f9fe3b7fc5fd7f8cffe7fedff17fc68f7dff8fdbb5fd7c337f4ff13f6c3fd7fdff17fc883fe18b7f5fcff5fe1bb7fcdfeffdfe3ffdfe3b39fecefd7f9fe3b7fc5fd7f8cffe7fedff17fc68f7dff8fdbb5fd7cb37f4ff13f6c3fd7fdff17fc883fe1b7f5fdff5fe1bb7fcdfeffdfe3ffdfe3b9feccefd7f9fe3b7fc5fd7f8cffe7fedff17fc68f7fff8ffa3f6ed7f5fed7fb37f4ff13f6c3fcff85ff7fc5ff2237f9ff97fc1fe07f68620ec86,by decide +kernel⟩
theorem r697 : Covered w697 := .cut w697 2 r698 r717.cover
theorem trial7 : Covered w665 := .cut w665 1 r666 r697

/-- Every ten-point spherical code has a pair with dot product at least
215769 / 535769. This is the only size requiring the angular search. -/
theorem close : bound := by
  exact sufficient trial1 trial2 trial3 trial4 trial5 trial6 trial7

end Ten

namespace FirstTwelve
open OMA.S_oeis_a084829 OMA.R_oeis_a084829_R1 SmallCodes

set_option maxHeartbeats 3500000 in
theorem chords : H1 := by
  intro m hm htop u x hx
  unfold u
  clear u
  by_cases lo : m ≤ 6 ∨ m = 11 ∨ m = 12
  · apply to_distance x hx _ _ (certificates m hm lo x hx)
    interval_cases m <;> first | omega | norm_num
  have hm' : m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases hm' with rfl | rfl | rfl | rfl
  · exact to_distance x hx _ _ (code7 x hx) (by norm_num)
  · exact to_distance x hx _ _ (code8 x hx) (by norm_num)
  · exact to_distance x hx _ _ (code9 x hx) (by norm_num)
  · exact to_distance x hx _ _ (Ten.close x hx) (by norm_num [Ten.cap])

set_option maxHeartbeats 4000000 in
lemma packings (m : ℕ) (hm : m ∈ ({2, 3, 4, 6, 8, 9, 11, 12} : Finset ℕ)) :
    let L := fun i : ℕ => ([0, 0, 124999, 116024, 112371, 0, 103552, 0, 94505, 91505, 0,
     86143, 86143, 0, 0, 0, 0, 0, 75323, 0, 0, 71707,
     0, 0, 0, 67796, 0, 0, 0, 0, 63831, 63278, 62695,
     62189, 61762, 61207, 60782, 0, 60128, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 55318, 0, 54636, 0, 54071, 0,
     0, 53265, 0, 0, 52438, 52355, 52276] : List ℕ)[i]?.getD 0
    (L m : ℝ) / 250000 ≤ rad m := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower 2 124999 [
      (-125000, 0, 0), (125000, 0, 0)] (by decide +kernel)
  · exact lower 3 116024 [
      (-66987, 116025, 0), (-66987, -116025, 0), (133975, 0, 0)] (by decide +kernel)
  · exact lower 4 112371 [
      (0, 0, 137628), (-64878, 112372, -45876), (-64878, -112372, -45876),
      (129756, 0, -45876)] (by decide +kernel)
  · exact lower 6 103552 [
      (0, -146447, 0), (0, 0, 146447), (0, 0, -146447),
      (0, 146447, 0), (-146447, 0, 0), (146447, 0, 0)] (by decide +kernel)
  · exact lower 8 94505 [
      (94291, 94754, 79431), (133774, -23, -79264), (-133529, -286, -79675),
      (254, -133806, -79210), (94477, -94258, 79799), (-9, 133497, -79730),
      (-94536, -94445, 79508), (-94722, 94567, 79141)] (by decide +kernel)
  · exact lower 9 91505 [
      (-113861, 46678, -99886), (58110, 109279, -99003), (155173, -24705, -20768),
      (31733, -154299, 17466), (-134017, -78161, 32412), (-100421, 96453, 75715),
      (82127, 107621, 82420), (-3359, -37532, 153949), (24515, -65334, -142305)] (by decide +kernel)
  · exact lower 11 86143 [
      (55302, 77332, -133455), (-112371, 45136, -110382), (144663, -49646, -58793),
      (-126638, -101740, -21461), (-32218, 160319, -10423), (32218, -160319, 10423),
      (126638, 101740, 21461), (-144663, 49646, 58793), (-55302, -77332, 133455),
      (3052, 84629, 140276), (-3053, -84629, -140276)] (by decide +kernel)
  · exact lower 12 86143 [
      (-78238, -48556, -135535), (82200, -100380, -100079), (-98425, 109979, -71174),
      (161169, 26127, -13805), (-49537, -156136, -4059), (49537, 156136, 4059),
      (-161169, -26127, 13805), (98425, -109979, 71174), (-82200, 100380, 100079),
      (78238, 48556, 135535), (-51985, -64088, 141559), (51985, 64088, -141559)] (by decide +kernel)

/-- For a pair at distance greater than the radius of its enclosing ball,
radial projection to the boundary cannot decrease the distance. -/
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

lemma small {m : ℕ} (hm : 2 ≤ m) (u : ℕ)
    (hu : 250000 < 3 * u)
    (hchord : ∀ x : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) →
      ∃ i j, i ≠ j ∧ (250000 - (u : ℝ)) * dist (x i) (x j) ≤ 2 * (u : ℝ)) :
    rad m ≤ (u : ℝ) / 250000 := by
  refine Real.sSup_le ?_ (by positivity)
  rintro t ⟨_, c, hc, hs⟩
  by_contra! ht
  have hu' : (250000 : ℝ) < 3 * u := by exact_mod_cast hu
  have hb (i) : ‖c i‖ ≤ 1 - t := by linarith [hc i]
  have hf (i j) (hij : i ≠ j) : 1 - t < dist (c i) (c j) := by linarith [hs i j hij]
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hn (i) : c i ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    intro hi
    have hh := hf j i hj
    rw [hi, dist_zero_right] at hh
    exact (hb j).not_gt hh
  let x := fun i => NormedSpace.normalize (c i)
  obtain ⟨i, j, hij, hdist⟩ := hchord x fun i => NormedSpace.norm_normalize (hn i)
  have hproj : dist (c i) (c j) ≤ (1 - t) * dist (x i) (x j) := by
    rcases le_total ‖c i‖ ‖c j‖ with hle | hle
    · exact radial hle (hb j) (hn j) (hf i j hij)
    · rw [dist_comm, dist_comm (x i)]
      exact radial hle (hb i) (hn i) (hf j i hij.symm)
  linarith [hs i j hij, mul_le_mul_of_nonneg_right ht.le (dist_nonneg (x := x i) (y := x j))]


lemma beats {k m lo hi : ℕ}
    (hl : (lo : ℝ) / 250000 ≤ rad m)
    (hu : rad k ≤ ((hi : ℝ) + 1) / 250000)
    (hs : k * (hi + 1) ^ 3 < m * lo ^ 3) : density k < density m := by
  have hk : 0 ≤ rad k := Real.sSup_nonneg fun _ hx => hx.1.le
  unfold density
  calc
    _ ≤ (k : ℝ) * (((hi : ℝ) + 1) / 250000) ^ 3 := by gcongr
    _ < (m : ℝ) * ((lo : ℝ) / 250000) ^ 3 := by
      rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc]
      apply div_lt_div_of_pos_right _ (by norm_num)
      exact_mod_cast hs
    _ ≤ _ := by gcongr

set_option maxHeartbeats 3200000 in
lemma radiusCap (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    let U := fun i : ℕ => ([0, 0, 132813, 123679, 118536, 104314, 104015, 98364, 95168, 92101, 88346,
     88677, 86222, 83874, 81827, 79967, 78265, 76699, 75486, 73976, 72722, 71851,
     70602, 69564, 68584, 67829, 66914, 66077, 65281, 64522, 63972, 63361, 62829,
     62378, 61800, 61354, 61220, 60228, 60209, 59608, 59107, 58623, 58154, 57699,
     57259, 56831, 56417, 56014, 55622, 55368, 54945, 54767, 54282, 54250, 53734,
     53406, 53357, 52950, 52644, 52648, 52563] : List ℕ)[i]?.getD 0
    rad m ≤ ((U m : ℝ) + 1) / 250000 := by
  intro U
  have hu : ∀ j : Fin 13, 2 ≤ j.val → 250000 < 3 * (U j.val + 1) := by
    unfold U
    decide +kernel
  suffices h : rad m ≤ ((U m + 1 : ℕ):ℝ)/250000 by simpa only [Nat.cast_add,Nat.cast_one] using h
  apply small hm _ (hu ⟨m, by omega⟩ hm)
  exact chords m hm hm'

theorem ten_loses : density 10 < density 9 := by
  apply beats (lo := 91505) (hi := 88346)
  · exact packings 9 (by decide)
  · exact radiusCap 10 (by decide) (by decide)
  · decide

lemma truncate (m : ℕ) (hm : m ≤ 12) :
    m ∈ ({2, 3, 4, 6, 8, 9, 11, 12, 18, 21, 25, 30, 31, 32, 33, 34, 35, 36, 38, 49,
      51, 53, 56, 59, 60, 61} : Finset ℕ) ↔ m ∈ ({2, 3, 4, 6, 8, 9, 11, 12} : Finset ℕ) := by
  interval_cases m <;> decide

theorem records (m : ℕ) (hm : m ≤ 12) :
    IsRecord m ↔ m ∈ ({2, 3, 4, 6, 8, 9, 11, 12} : Finset ℕ) := by
  refine Iff.trans ?_ (truncate m hm)
  obtain ⟨hyes, hno⟩ := margins ⟨m, by omega⟩
  constructor
  · intro hr
    by_contra h
    obtain ⟨_, k, hk, hkm, hsep⟩ := hno hr.1 h
    have km := (truncate k.val (k.isLt.le.trans hm)).mp hkm
    exact (hr.2 k.val hk k.isLt).asymm (beats (packings _ km) (radiusCap m hr.1 hm) hsep)
  · intro h
    obtain ⟨hm', hsep⟩ := hyes h
    refine ⟨hm', fun k hk hkm => ?_⟩
    exact beats (packings m ((truncate m hm).mp h)) (radiusCap k hk (by omega)) (hsep ⟨k, hkm⟩ hk)

end FirstTwelve

theorem OMA.solution : OMA.R_oeis_a084829_R1.H1 := by
  exact FirstTwelve.chords
