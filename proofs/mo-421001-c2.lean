import OMAStatements.S_mo_421001_c2
import Mathlib

namespace Riccati421001

open Filter Topology Set OMA.S_mo_421001_c2

lemma hasDerivAt_A (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) : HasDerivAt (A a) (a t) t :=
  (ha.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma continuous_A (a : ℝ → ℝ) (ha : Continuous a) : Continuous (A a) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_A a ha t).continuousAt

lemma hasDerivAt_E (C : ℝ) (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (fun x => Real.exp (C * A a x))
      (Real.exp (C * A a t) * (C * a t)) t :=
  ((hasDerivAt_A a ha t).const_mul C).exp

lemma continuous_E (C : ℝ) (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (fun x => Real.exp (C * A a x)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_A a ha))

end Riccati421001

open Filter Topology Set OMA.S_mo_421001_c2 Riccati421001 in
theorem OMA.solution : type_of% @OMA.S_mo_421001_c2.main := by
  intro C T t₀ a X _hC ha hX hlim t ht
  set E : ℝ → ℝ := fun x => Real.exp (C * A a x) with hE
  have hEc : Continuous E := continuous_E C a ha
  -- `g = E / X` satisfies `g' = -C E`
  set g : ℝ → ℝ := fun x => E x / X x with hg
  have hgd : ∀ x ∈ Ico t₀ T, HasDerivAt g (-C * E x) x := by
    intro x hx
    obtain ⟨hne, hd⟩ := hX x hx
    have h1 : HasDerivAt g
        ((E x * (C * a x) * X x - E x * (C * X x * (a x + X x))) / X x ^ 2) x :=
      (hasDerivAt_E C a ha x).div hd hne
    exact h1.congr_deriv (by field_simp; ring)
  -- `h = g + C ∫_T^x E` has zero derivative
  set P : ℝ → ℝ := fun x => ∫ s in T..x, E s with hP
  have hPd : ∀ x, HasDerivAt P (E x) x := fun x =>
    (hEc.integral_hasStrictDerivAt T x).hasDerivAt
  set h : ℝ → ℝ := fun x => g x + C * P x with hh
  have hhd : ∀ x ∈ Ico t₀ T, HasDerivAt h 0 x := by
    intro x hx
    have h2 : HasDerivAt h (-C * E x + C * E x) x := (hgd x hx).add ((hPd x).const_mul C)
    exact h2.congr_deriv (by ring)
  -- `h` is constant on `[t, T)`
  have hconst : ∀ s ∈ Ioo t T, h s = h t := by
    intro s hs
    have hsub : Icc t s ⊆ Ico t₀ T := fun y hy => ⟨ht.1.trans hy.1, lt_of_le_of_lt hy.2 hs.2⟩
    have key := constant_of_has_deriv_right_zero
      (f := h) (a := t) (b := s)
      (fun y hy => (hhd y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hhd y (hsub (Ico_subset_Icc_self hy))).hasDerivWithinAt)
    exact key s ⟨hs.1.le, le_rfl⟩
  -- `h → 0` as `s → T⁻`
  have hlimg : Tendsto g (𝓝[<] T) (𝓝 0) := by
    have h1 : Tendsto E (𝓝[<] T) (𝓝 (E T)) :=
      (hEc.tendsto T).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x => (X x)⁻¹) (𝓝[<] T) (𝓝 0) := hlim.inv_tendsto_atTop
    have := h1.mul h2
    rw [mul_zero] at this
    simpa [hg, div_eq_mul_inv] using this
  have hlimP : Tendsto P (𝓝[<] T) (𝓝 0) := by
    have := ((hPd T).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Iio T))
    simpa [hP] using this
  have hlimh : Tendsto h (𝓝[<] T) (𝓝 0) := by
    have := hlimg.add (hlimP.const_mul C)
    simpa [hh] using this
  have hev : h =ᶠ[𝓝[<] T] fun _ => h t := by
    have hmem : Ioo t T ∈ 𝓝[<] T := Ioo_mem_nhdsLT ht.2
    filter_upwards [hmem] with s hs
    exact hconst s hs
  have hlimc : Tendsto h (𝓝[<] T) (𝓝 (h t)) :=
    (tendsto_congr' hev).mpr tendsto_const_nhds
  have h0 : h t = 0 := tendsto_nhds_unique hlimc hlimh
  -- solve for `X t`
  have hsymm : P t = -∫ s in t..T, E s := by
    simp only [hP]; exact intervalIntegral.integral_symm t T
  have hgt : g t = C * ∫ s in t..T, E s := by
    have : g t + C * P t = 0 := h0
    rw [hsymm] at this
    linarith
  obtain ⟨hne, -⟩ := hX t ht
  have hEne : E t ≠ 0 := (Real.exp_pos _).ne'
  change X t = E t / (C * ∫ s in t..T, E s)
  rw [← hgt]
  simp only [hg]
  field_simp
