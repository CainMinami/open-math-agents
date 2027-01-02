import OMAStatements.S_mo_302090_c2

open OMA.S_mo_302090_c2 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_302090_c2.main := by
  intro n m p hp c hc
  have hn := pow_ne_zero n hc.ne'
  have changeVar (g : E n → ℝ) :
      (∫ x : E n, c ^ n * g (c • x)) = ∫ x, g x := by
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g c (hR := hc.le)]
    simp [E, smul_eq_mul, hn]
  have hd (θ : E m) (x : E n) :
      HasFDerivAt (rescale c p θ) ((c ^ n * c) • fderiv ℝ (p θ) (c • x)) x := by
    have h := (((hp.dx θ (c • x)).hasFDerivAt).comp x
      ((hasFDerivAt_id x).const_smul c)).const_mul (c ^ n)
    convert h using 1 <;> try rfl
    ext y
    simp [mul_assoc]
  have hs (θ : E m) :
      spatial (rescale c p) θ = fun x => c ^ 2 * (c ^ n * spatial p θ (c • x)) := by
    funext x
    unfold spatial
    rw [(hd θ x).fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    unfold rescale
    have hx := (hp.pos θ (c • x)).ne'
    field_simp
    <;> ring
  have ht (θ u v : E m) :
      param (rescale c p) θ u v = fun x => c ^ n * param p θ u v (c • x) := by
    funext x
    unfold param rescale
    rw [((hp.dt (c • x) θ).hasFDerivAt.const_mul (c ^ n)).fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hx := (hp.pos θ (c • x)).ne'
    field_simp
    <;> ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun θ x => mul_pos (pow_pos hc n) (hp.pos θ _)
  · exact fun θ => ((hp.integrable θ).comp_smul hc.ne').const_mul _
  · intro θ
    exact (changeVar (p θ)).trans (hp.mass θ)
  · exact fun θ x => (hd θ x).differentiableAt
  · exact fun x => (hp.dt (c • x)).const_mul _
  · intro θ
    rw [hs]
    exact (((hp.info θ).comp_smul hc.ne').const_mul _).const_mul _
  · intro θ u v
    rw [ht]
    exact ((hp.metric θ u v).comp_smul hc.ne').const_mul _
  · intro θ u v
    rw [ht]
    exact changeVar _
  · intro θ
    rw [hs, integral_const_mul, changeVar]
