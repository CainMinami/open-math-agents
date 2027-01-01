import OMAStatements.S_mo_32798_c2

open OMA.S_mo_32798_c2

private theorem transport (X : Type) [MetricSpace X] (h : HasDilations X) :
    ApproxHomogeneous X := by
  intro x y ε he
  let r := ε / (dist x y + 1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨f, hf, df⟩ := h x r⁻¹ (inv_pos.mpr hr)
  obtain ⟨g, hg, dg⟩ := h y r hr
  refine ⟨g ∘ f, Isometry.of_dist_eq fun a b => ?_, ?_⟩
  · simp only [Function.comp_apply, dg, df, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · rw [Function.comp_apply, hf, ← hg, dg]
    have eq : r * (dist x y + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

private theorem incidence : Menelaus quadrant := by
  intro a _ b _ c _ h r s t
  have eq : area2 (dil a r b) (dil b s c) (dil c t a) =
      area2 a b c * (r*s*t + (1-r)*(1-s)*(1-t)) := by
    simp only [area2, dil]
    ring
  rw [eq, mul_eq_zero, or_iff_right h]

private theorem contractions : ContractionLaw quadrant := by
  constructor
  · intro a ha r hr
    obtain ⟨hr, hr'⟩ := hr
    have h1 := sub_nonneg.mpr hr'.le
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact ⟨add_nonneg (mul_nonneg h1 ha.1) (mul_nonneg hr.le hp.1),
        add_nonneg (mul_nonneg h1 ha.2) (mul_nonneg hr.le hp.2)⟩
    · ext <;> simp only [dil] <;> ring
    · intro p _ q _
      have coord (x y z : ℝ) : |(1-r)*x + r*y - ((1-r)*x + r*z)| = r * |y-z| := by
        rw [show (1-r)*x + r*y - ((1-r)*x + r*z) = r*(y-z) by ring,
          abs_mul, abs_of_pos hr]
      simp only [Prod.dist_eq, Real.dist_eq, dil, coord, mul_max_of_nonneg _ _ hr.le]
  · intro a ha b hb r hr s hs
    have h : 0 < 1-r*s := sub_pos.mpr ((mul_lt_of_lt_one_right hr.1 hs.2).trans hr.2)
    let m := fun x y : ℝ => ((1-r)*x + r*((1-s)*y))/(1-r*s)
    have pos (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ m x y :=
      div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) hx)
        (mul_nonneg hr.1.le (mul_nonneg (sub_nonneg.mpr hs.2.le) hy))) h.le
    refine ⟨(m a.1 b.1, m a.2 b.2), ⟨pos _ _ ha.1 hb.1, pos _ _ ha.2 hb.2⟩, ?_⟩
    intro p _
    ext <;> simp only [dil, m, mul_div_cancel₀ _ h.ne'] <;> ring

private theorem corner : ¬ ApproxHomogeneous quadrant := by
  let o : quadrant := ⟨(0,0), le_rfl, le_rfl⟩
  let x : quadrant := ⟨(2,0), by norm_num [quadrant]⟩
  let z : quadrant := ⟨(4,0), by norm_num [quadrant]⟩
  intro h
  obtain ⟨f, hf, near⟩ := h x o 1 one_pos
  have bound (p : quadrant) (hp : dist p x = 2) : dist (f p) o < 3 := by
    have := dist_triangle (f p) (f x) o
    rw [hf.dist_eq, hp] at this
    linarith
  have ho := bound o (by norm_num [o, x, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq])
  have hz := bound z (by norm_num [z, x, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq])
  have far : dist (f o) (f z) = 4 := by
    rw [hf.dist_eq]
    norm_num [o, z, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]
  have small : dist (f o) (f z) < 3 := by
    simp only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt] at ho hz ⊢
    have h₁ := (f o).property
    have h₂ := (f z).property
    change 0 ≤ (f o).val.1 ∧ 0 ≤ (f o).val.2 at h₁
    change 0 ≤ (f z).val.1 ∧ 0 ≤ (f z).val.2 at h₂
    simp only [o, sub_zero] at ho hz h₁ ⊢
    constructor <;> constructor <;> linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_32798_c2.main :=
  ⟨transport, incidence, contractions, corner⟩
