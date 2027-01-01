import OMAStatements.S_mo_446414_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-446414-c2.lean (declaration OMA.S_mo_446414_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. The difference quotients (u h - u 0)/h converge to v in L² as h → 0 (h ≠ 0), hence in
-- measure, hence along some sequence h_k → 0 (h_k ≠ 0) almost everywhere. Almost everywhere the
-- k-th quotient equals ((exp(iλh_kξ_j) - 1)/h_k) φ(ξ), which tends to iλξ_j φ(ξ) since the
-- derivative of s ↦ exp(iλsξ_j) at 0 is iλξ_j. Limits are unique.

namespace W60mo446414

open MeasureTheory Filter Topology

noncomputable def E (lam x : ℝ) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (lam : ℂ) * (s : ℂ) * (x : ℂ))

theorem hasDerivAt_E (lam x : ℝ) : HasDerivAt (E lam x) (Complex.I * (lam : ℂ) * (x : ℂ)) 0 := by
  have h := ((((hasDerivAt_id (0:ℝ)).ofReal_comp).const_mul
    (Complex.I * (lam : ℂ))).mul_const (x : ℂ)).cexp
  convert h using 1
  · funext s; simp [E]
  · simp

end W60mo446414

open MeasureTheory Filter Topology W60mo446414 in
theorem OMA.solution : type_of% @OMA.S_mo_446414_c2.main := by
  intro n j lam μ φ u v hu hd
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hm := tendstoInMeasure_of_tendsto_Lp (p := 2) hs
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae'
  have hform : ∀ k : ℕ, ∀ᵐ ξ ∂μ,
      (slope u 0 (ns k) : (Fin n → ℝ) → ℂ) ξ = slope (E lam (ξ j)) 0 (ns k) * φ ξ := by
    intro k
    filter_upwards [Lp.coeFn_smul ((ns k - 0)⁻¹) (u (ns k) - u 0),
      Lp.coeFn_sub (u (ns k)) (u 0), hu (ns k), hu 0] with ξ h1 h2 h3 h4
    rw [slope_def_module, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, slope_def_module,
      smul_mul_assoc, sub_mul]
    rfl
  filter_upwards [hae, ae_all_iff.mpr hform] with ξ h1 h2
  have hlim : Tendsto (fun k => slope (E lam (ξ j)) 0 (ns k) * φ ξ) atTop
      (𝓝 (Complex.I * (lam : ℂ) * (ξ j : ℂ) * φ ξ)) :=
    (((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_E lam (ξ j))).comp hns).mul_const (φ ξ))
  refine tendsto_nhds_unique h1 ?_
  simp_rw [h2]
  exact hlim
