import OMAReductions.R_wp_erdos_oler_conjecture_R1
import Mathlib

/-!
# Erdős–Oler, one vacancy: the case `k = 3` and the split of the rest

`H3` of `R1` asks, for `k ≥ 3`, that a triangle holding `k (k + 1) / 2 - 1` unit circles has
side at least `2 (k - 1) + 2 √3`.

This reduction proves the first case `k = 3` (five unit circles need side `4 + 2 √3`) and
leaves the rest as two hypotheses:

* `H1`: the case `k = 4` (nine unit circles need side `6 + 2 √3`);
* `H2`: every `k ≥ 5`.

Proof of `k = 3`. The centre of a unit disk inside the triangle of side `a` lies in the inset
triangle cut out by `y ≥ 1`, `√3 x - y ≥ 2`, `√3 x + y ≤ √3 a - 2`. Its three normalised
distances to the sides of the inset triangle,
`d₁ = y - 1`, `d₂ = (√3 x - y - 2) / 2`, `d₃ = (√3 a - 2 - y - √3 x) / 2`,
are nonnegative with constant sum `2 H`, where `H = √3 a / 4 - 3 / 2` is half the inset height.
For two centres with differences `e₁, e₂, e₃` of these distances (so `e₁ + e₂ + e₃ = 0`) we have
`3 · dist² = 4 (e₁² + e₁ e₂ + e₂²)`, and the quadratic form is the same for any two of the `eᵢ`.
Cut the inset triangle into its four half-size triangles: `dᵢ ≥ H` for `i = 1, 2, 3`, or all
`dᵢ ≤ H`. Within one piece two of the `eᵢ` and their sum are bounded by `H` in absolute value,
which bounds the form by `H²`. If `a < 4 + 2 √3` then `H² < 3`, so two of five centres in the
same piece (pigeonhole) are at distance less than `2`.
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R2

open OMA.S_wp_erdos_oler_conjecture

/-- Nine unit circles (`k = 4`) need an equilateral triangle of side at least `6 + 2 √3`. -/
def H1 : Prop :=
  ∀ a : ℝ, 0 ≤ a → Packs 9 a → 6 + 2 * Real.sqrt 3 ≤ a

/-- For `k ≥ 5`, one circle fewer than the triangular number still needs side
`2 (k - 1) + 2 √3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ a : ℝ, 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a →
    2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ a

/-- Distance in the plane in coordinates. -/
lemma plane_dist (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- The closed equilateral triangle lies in the three half-planes bounded by its sides. -/
lemma triangle_halfplanes {a : ℝ} (ha : 0 ≤ a) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ eqTriangle a) :
    0 ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * p 0 ∧ p 1 + Real.sqrt 3 * p 0 ≤ Real.sqrt 3 * a := by
  set r := Real.sqrt 3
  have hra : 0 ≤ r * a := mul_nonneg (Real.sqrt_nonneg _) ha
  let T : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | 0 ≤ z 1 ∧ z 1 ≤ r * z 0 ∧ z 1 + r * z 0 ≤ r * a}
  have hconv : Convex ℝ T := by
    intro x hx y hy s t hs ht hst
    obtain ⟨x₁, x₂, x₃⟩ := hx
    obtain ⟨y₁, y₂, y₃⟩ := hy
    simp only [T, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg hs x₁) (mul_nonneg ht y₁), ?_, ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left x₂ hs, mul_le_mul_of_nonneg_left y₂ ht]
    · nlinarith only [mul_le_mul_of_nonneg_left x₃ hs, mul_le_mul_of_nonneg_left y₃ ht,
        congrArg (fun z => z * (r * a)) hst]
  have hsub : eqTriangle a ⊆ T := by
    apply convexHull_min _ hconv
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;>
      simp only [T, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      refine ⟨by nlinarith only [hra], by nlinarith only [hra], by nlinarith only [hra]⟩
  exact hsub hp

/-- The centre of a unit disk inside the triangle lies in the inset triangle. -/
lemma center_halfplanes {a : ℝ} (ha : 0 ≤ a) {p : EuclideanSpace ℝ (Fin 2)}
    (hdisk : Metric.closedBall p 1 ⊆ eqTriangle a) :
    1 ≤ p 1 ∧ p 1 + 2 ≤ Real.sqrt 3 * p 0 ∧
      p 1 + Real.sqrt 3 * p 0 + 2 ≤ Real.sqrt 3 * a := by
  set r := Real.sqrt 3
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have test (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :=
    triangle_halfplanes ha (p := p + (!₂[u, v] : EuclideanSpace ℝ (Fin 2))) (by
      apply hdisk
      rw [Metric.mem_closedBall, plane_dist]
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_sub_cancel_left, huv, Real.sqrt_one, le_rfl])
  have h := (test 0 (-1) (by norm_num)).1
  have l := (test (-r / 2) (1 / 2) (by nlinarith only [hr])).2.1
  have u := (test (r / 2) (1 / 2) (by nlinarith only [hr])).2.2
  simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h l u
  exact ⟨by linarith only [h], by nlinarith only [hr, l], by nlinarith only [hr, u]⟩

/-- The quadratic form `x² + x y + y²` is at most `H²` when `x`, `y`, `x + y` are bounded by
`H` in absolute value. -/
lemma form_le {x y H : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ H) (hxy : |x + y| ≤ H) :
    x ^ 2 + x * y + y ^ 2 ≤ H ^ 2 := by
  rw [abs_le] at hx hy hxy
  have l1 := sub_nonneg.2 hx.1
  have l2 := sub_nonneg.2 hx.2
  have l3 := sub_nonneg.2 hy.1
  have l4 := sub_nonneg.2 hy.2
  have l5 := sub_nonneg.2 hxy.1
  have l6 := sub_nonneg.2 hxy.2
  rcases le_total 0 x with h₁ | h₁ <;> rcases le_total 0 y with h₂ | h₂ <;>
    nlinarith [mul_nonneg l1 l4, mul_nonneg l2 l3, mul_nonneg l5 l2, mul_nonneg l6 l1,
      mul_nonneg l5 l4, mul_nonneg l6 l3, mul_nonneg l1 l2, mul_nonneg l3 l4, mul_nonneg l5 l6,
      mul_nonneg l2 l4, mul_nonneg l1 l3, mul_nonneg l6 l2, mul_nonneg l5 l1, mul_nonneg l6 l4,
      mul_nonneg l5 l3]

/-- Corner quarter: the two coordinates that are not forced large are nonnegative with sum at
most `H` at both points, so the form in their differences is at most `H²`. -/
lemma pair_bound {s t s' t' H : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 0 ≤ s') (ht' : 0 ≤ t')
    (hst : s + t ≤ H) (hst' : s' + t' ≤ H) :
    (s - s') ^ 2 + (s - s') * (t - t') + (t - t') ^ 2 ≤ H ^ 2 :=
  form_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Middle quarter: all three coordinates lie in `[0, H]` and have the same sum at both
points, so the form in two of the differences is at most `H²`. -/
lemma mid_bound {s t s' t' u u' H : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 0 ≤ s') (ht' : 0 ≤ t')
    (hu : 0 ≤ u) (hu' : 0 ≤ u') (hsH : s ≤ H) (htH : t ≤ H) (hs'H : s' ≤ H) (ht'H : t' ≤ H)
    (huH : u ≤ H) (hu'H : u' ≤ H) (hsum : s + t + u = s' + t' + u') :
    (s - s') ^ 2 + (s - s') * (t - t') + (t - t') ^ 2 ≤ H ^ 2 :=
  form_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Five unit circles do not fit in an equilateral triangle of side less than `4 + 2 √3`. -/
theorem five_circles (a : ℝ) (ha : 0 ≤ a) (hp : Packs 5 a) : 4 + 2 * Real.sqrt 3 ≤ a := by
  classical
  obtain ⟨c, hdisk, hsep⟩ := hp
  set r := Real.sqrt 3 with hr_def
  have hr : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  by_contra hlt
  push Not at hlt
  -- half the height of the inset triangle
  set H := r * a / 4 - 3 / 2 with hH
  have hH3 : H < r := by
    have := mul_lt_mul_of_pos_left hlt hr0
    rw [hH]; nlinarith only [this, hr]
  -- normalised distances to the sides of the inset triangle
  let d₁ : Fin 5 → ℝ := fun i => c i 1 - 1
  let d₂ : Fin 5 → ℝ := fun i => (r * c i 0 - c i 1 - 2) / 2
  let d₃ : Fin 5 → ℝ := fun i => (r * a - 2 - c i 1 - r * c i 0) / 2
  have hd (i : Fin 5) : 0 ≤ d₁ i ∧ 0 ≤ d₂ i ∧ 0 ≤ d₃ i ∧ d₁ i + d₂ i + d₃ i = 2 * H := by
    obtain ⟨h1, h2, h3⟩ := center_halfplanes ha (hdisk i)
    refine ⟨by simp only [d₁]; linarith, by simp only [d₂]; linarith,
      by simp only [d₃]; linarith, by simp only [d₁, d₂, d₃, hH]; ring⟩
  have hH0 : 0 ≤ H := by
    obtain ⟨h1, h2, h3, h4⟩ := hd 0
    linarith
  have hH2 : H ^ 2 < 3 := by nlinarith only [hH3, hH0, hr]
  -- the distance in terms of the normalised coordinates
  have key (i j : Fin 5) :
      3 * dist (c i) (c j) ^ 2 =
        4 * ((d₁ i - d₁ j) ^ 2 + (d₁ i - d₁ j) * (d₂ i - d₂ j) + (d₂ i - d₂ j) ^ 2) := by
    rw [plane_dist, Real.sq_sqrt (by positivity)]
    simp only [d₁, d₂]
    linear_combination (-(c i 0 - c j 0) ^ 2) * hr
  -- the form is symmetric under cyclic choice of two of the three coordinates
  have cyc (x y z : ℝ) (h : x + y + z = 0) :
      x ^ 2 + x * y + y ^ 2 = y ^ 2 + y * z + z ^ 2 ∧
        x ^ 2 + x * y + y ^ 2 = z ^ 2 + z * x + x ^ 2 := by
    have hz : z = -x - y := by linarith
    subst hz
    constructor <;> ring
  have close (i j : Fin 5) (hij : i ≠ j)
      (hQ : (d₁ i - d₁ j) ^ 2 + (d₁ i - d₁ j) * (d₂ i - d₂ j) + (d₂ i - d₂ j) ^ 2 ≤ H ^ 2) :
      False := by
    have h2 : 2 ≤ dist (c i) (c j) := hsep i j hij
    have := key i j
    nlinarith only [this, hQ, hH2, h2]
  -- pigeonhole on the four quarters
  let piece : Fin 5 → Fin 4 := fun i =>
    if H ≤ d₁ i then 0 else if H ≤ d₂ i then 1 else if H ≤ d₃ i then 2 else 3
  obtain ⟨i, j, hij, hpc⟩ := Fintype.exists_ne_map_eq_of_card_lt piece (by simp)
  obtain ⟨a1, a2, a3, a4⟩ := hd i
  obtain ⟨b1, b2, b3, b4⟩ := hd j
  have hsum0 : (d₁ i - d₁ j) + (d₂ i - d₂ j) + (d₃ i - d₃ j) = 0 := by linarith
  obtain ⟨cy1, cy2⟩ := cyc _ _ _ hsum0
  apply close i j hij
  simp only [piece] at hpc
  split_ifs at hpc <;>
    first
    | exact absurd hpc (by decide)
    | (rw [cy1]; exact pair_bound a2 a3 b2 b3 (by linarith) (by linarith))
    | (rw [cy2]; exact pair_bound a3 a1 b3 b1 (by linarith) (by linarith))
    | exact pair_bound a1 a2 b1 b2 (by linarith) (by linarith)
    | exact mid_bound a1 a2 b1 b2 a3 b3 (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)

theorem main : H1 → H2 → OMA.R_wp_erdos_oler_conjecture_R1.H3 := by
  intro h1 h2 k hk a ha hp
  rcases Nat.lt_or_ge k 5 with hk5 | hk5
  · interval_cases k
    · have := five_circles a ha hp
      norm_num
      linarith
    · have := h1 a ha hp
      norm_num
      linarith
  · exact h2 k hk5 a ha hp

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R2
