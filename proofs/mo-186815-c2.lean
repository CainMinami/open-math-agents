import OMAStatements.S_mo_186815_c2

open OMA.S_mo_186815_c2 FormalMultilinearSeries
open scoped NNReal

namespace EntireImage
variable {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
  [CompleteSpace A] {f g : ℂ → ℂ}

lemma scalarSum (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n => OMA.S_mo_186815_c2.coeff f n * z ^ n) (f z) := by
  convert! Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
  funext n
  simp only [OMA.S_mo_186815_c2.coeff, smul_eq_mul, sub_zero]
  ring

omit [NormOneClass A] [CompleteSpace A] in
lemma scalar (hf : Differentiable ℂ f) (z : ℂ) :
    entireCalc f (z • (1 : A)) = f z • (1 : A) := by
  simpa only [entireCalc, smul_pow, one_pow, smul_smul] using
    ((scalarSum hf z).smul_const (1 : A)).tsum_eq

lemma series (hf : Differentiable ℂ f) (x : A) :
    DifferentiableAt ℂ (entireCalc f) x ∧ Summable (fun n => OMA.S_mo_186815_c2.coeff f n • x ^ n) := by
  let p := ofScalars A (OMA.S_mo_186815_c2.coeff f)
  have hr : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    simpa [p, ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg r.coe_nonneg] using (scalarSum hf (r : ℝ)).summable.norm
  have hx : x ∈ Metric.eball (0 : A) p.radius := by
    rw [hr, Metric.mem_eball]
    exact edist_lt_top ..
  constructor
  · have ha := (p.hasFPowerSeriesOnBall (by simp [hr])).analyticAt_of_mem hx
    rw [show entireCalc (A := A) f = p.sum from (ofScalarsSum_eq_tsum (OMA.S_mo_186815_c2.coeff f)).symm]
    exact ha.differentiableAt
  · simpa only [p, ofScalars_apply_eq] using p.summable hx

/- Control the value at x by scalar data on a circle of radius at least twice its norm. -/
lemma estimate (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (x : A) {R ε : ℝ} (hr : 0 < R) (hx : ‖x‖ ≤ R / 2) (he : 0 < ε)
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z - g z‖ ≤ ε) :
    ‖entireCalc f x - entireCalc g x‖ ≤ ε * (1 - (1/2 : ℝ))⁻¹ := by
  refine ((series hf x).2.hasSum.sub (series hg x).2.hasSum).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left ε) ?_
  intro n
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (f := f - g) n hr (hf.sub hg).diffContOnCl hb
  rw [iteratedDeriv_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt] at h
  rw [← sub_smul, OMA.S_mo_186815_c2.coeff, OMA.S_mo_186815_c2.coeff, ← mul_sub, norm_smul, norm_mul, norm_inv,
    Complex.norm_natCast]
  have hn : 0 < (n.factorial : ℝ) := by positivity
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * ε / R ^ n) * (R / 2) ^ n := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
        ((norm_pow_le x n).trans (pow_le_pow_left₀ (norm_nonneg x) hx n))
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_pow, div_pow, one_pow]; field_simp

lemma closedImage (F : A → A) (hF : Differentiable ℂ F) :
    Approximable F ↔ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ F = entireCalc f := by
  constructor
  · intro h
    obtain ⟨L, hL, h1⟩ := exists_dual_vector ℂ (1 : A) (by simp)
    have hunit : L 1 = 1 := by simpa using h1
    let i : ℂ → A := fun z => z • (1 : A)
    have hi : Differentiable ℂ i := by unfold i; fun_prop
    let f : ℂ → ℂ := fun z => L (F (i z))
    have hf : Differentiable ℂ f := L.differentiable.comp (hF.comp hi)
    refine ⟨f, hf, ?_⟩
    funext x
    by_contra hne
    let ε := ‖F x - entireCalc f x‖ / 4
    have he : 0 < ε := div_pos (norm_sub_pos_iff.mpr hne) (by norm_num)
    let R := 2 * ‖x‖ + 1
    have hr : 0 < R := by unfold R; positivity
    obtain ⟨g, hg, happ⟩ := h _ (((isCompact_sphere (0 : ℂ) R).image hi.continuous).insert x) ε he
    have ha := happ x (Set.mem_insert _ _)
    have hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z - g z‖ ≤ ε := by
      intro z hz
      have hz' := happ (i z) (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)
      have hl := L.le_opNorm (F (i z) - entireCalc g (i z))
      rw [hL, one_mul] at hl
      have ht := hl.trans hz'.le
      rwa [map_sub, show entireCalc g (i z) = _ from scalar hg z, map_smul, hunit,
        smul_eq_mul, mul_one] at ht
    have hd := estimate hf hg x hr (by unfold R; linarith) he hb
    rw [norm_sub_rev] at hd
    have ht := dist_triangle (F x) (entireCalc g x) (entireCalc f x)
    simp only [dist_eq_norm] at ht
    norm_num at hd
    unfold ε at *
    linarith
  · rintro ⟨f, hf, rfl⟩ K _ ε he
    exact ⟨f, hf, fun x _ => by simpa using he⟩

end EntireImage

open EntireImage

theorem OMA.solution : type_of% @OMA.S_mo_186815_c2.main := by
  intro A _ _ _ _ _
  refine ⟨fun _ hf x => (series hf x).1, closedImage, ?_⟩
  constructor
  · intro hd a
    obtain ⟨f, hf, he⟩ := (closedImage (fun _ : A => a) (differentiable_const a)).mp
      (hd _ (differentiable_const a))
    refine ⟨f 0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, ← scalar hf]
    exact (congrFun he _).symm
  · intro hs F hF
    obtain ⟨L, _, h1⟩ := exists_dual_vector ℂ (1 : A) (by simp)
    have hunit : L 1 = 1 := by simpa using h1
    let f : ℂ → ℂ := fun z => L (F (z • (1 : A)))
    have hf : Differentiable ℂ f := by
      unfold f
      fun_prop
    apply (closedImage F hF).mpr
    refine ⟨f, hf, ?_⟩
    funext x
    obtain ⟨z, rfl⟩ := hs x
    rw [Algebra.algebraMap_eq_smul_one, scalar hf]
    unfold f
    obtain ⟨w, hw⟩ := hs (F (z • (1 : A)))
    rw [← hw, Algebra.algebraMap_eq_smul_one, map_smul, hunit, smul_eq_mul, mul_one]
