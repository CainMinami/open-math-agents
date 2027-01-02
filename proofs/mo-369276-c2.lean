import OMAStatements.S_mo_369276_c2

namespace OMA.P_mo_369276_c2

open OMA.S_mo_369276_c2 Filter Topology
open scoped BigOperators ENNReal NNReal

section Helpers

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma isClosed_selfAdjoint : IsClosed (selfAdjoint A : Set A) :=
  isClosed_eq continuous_star continuous_id

omit [PartialOrder A] [StarOrderedRing A] in
private lemma completeSpace_selfAdjoint : CompleteSpace (selfAdjoint A) :=
  isClosed_selfAdjoint.completeSpace_coe

omit [PartialOrder A] [StarOrderedRing A] in
/-- Every real spectral value of `a` has absolute value at most `‖a‖`. -/
private lemma abs_le_norm_of_mem_spectrum_real {a : A} {r : ℝ} (hr : r ∈ spectrum ℝ a) :
    |r| ≤ ‖a‖ := by
  by_contra hlt
  push Not at hlt
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlt
    exact not_lt_of_ge (norm_nonneg a) hlt
  have hnorm : ‖r⁻¹ • a‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have hpos : 0 < |r| := abs_pos.mpr hr0
    rwa [inv_mul_lt_iff₀ hpos, mul_one]
  have hu : IsUnit (1 - r⁻¹ • a) := (Units.oneSub (r⁻¹ • a) hnorm).isUnit
  have hu' : IsUnit (algebraMap ℝ A r - a) := by
    have heq : algebraMap ℝ A r - a = algebraMap ℝ A r * (1 - r⁻¹ • a) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
        mul_inv_cancel₀ hr0, one_smul]
    rw [heq]
    exact ((isUnit_iff_ne_zero.mpr hr0).map (algebraMap ℝ A)).mul hu
  exact hr hu'

/-- A self-adjoint element is nonnegative iff its real spectrum is nonnegative. -/
private lemma nonneg_iff_spectrum_nonneg (x : selfAdjoint A) :
    0 ≤ (x : A) ↔ ∀ r ∈ spectrum ℝ (x : A), 0 ≤ r := by
  have hx : IsSelfAdjoint (x : A) := x.property
  have h := cfc_nonneg_iff (R := ℝ) (f := id) (a := (x : A)) continuousOn_id hx
  have hid : cfc (id : ℝ → ℝ) (x : A) = (x : A) := cfc_id ℝ (x : A) hx
  rw [hid] at h
  exact h

/-- `x ≤ ‖x‖ • 1` for self-adjoint `x`. -/
private lemma selfAdjoint_le_norm_smul_one (x : selfAdjoint A) :
    (x : A) ≤ ‖(x : A)‖ • (1 : A) := by
  have hx : IsSelfAdjoint (x : A) := x.property
  have h := cfc_le_iff (R := ℝ) (f := id) (g := fun _ => ‖(x : A)‖) (a := (x : A))
    continuousOn_id continuousOn_const hx
  have hid : cfc (id : ℝ → ℝ) (x : A) = (x : A) := cfc_id ℝ (x : A) hx
  have hconst : cfc (fun _ : ℝ => ‖(x : A)‖) (x : A) = ‖(x : A)‖ • (1 : A) := by
    rw [cfc_const (R := ℝ) ‖(x : A)‖ (x : A) hx, Algebra.algebraMap_eq_smul_one]
  rw [hid, hconst] at h
  exact h.mpr fun r hr => le_trans (le_abs_self r) (abs_le_norm_of_mem_spectrum_real hr)

/-- `-(‖x‖ • 1) ≤ x` for self-adjoint `x`. -/
private lemma neg_norm_smul_one_le_selfAdjoint (x : selfAdjoint A) :
    -(‖(x : A)‖ • (1 : A)) ≤ (x : A) := by
  have hx : IsSelfAdjoint (x : A) := x.property
  have h := cfc_le_iff (R := ℝ) (f := fun _ => -‖(x : A)‖) (g := id) (a := (x : A))
    continuousOn_const continuousOn_id hx
  have hid : cfc (id : ℝ → ℝ) (x : A) = (x : A) := cfc_id ℝ (x : A) hx
  have hconst : cfc (fun _ : ℝ => -‖(x : A)‖) (x : A) = -(‖(x : A)‖ • (1 : A)) := by
    rw [cfc_const (R := ℝ) (-‖(x : A)‖) (x : A) hx, Algebra.algebraMap_eq_smul_one, neg_smul]
  rw [hid, hconst] at h
  exact h.mpr fun r hr => neg_le_of_abs_le (abs_le_norm_of_mem_spectrum_real hr)

/-- For self-adjoint `y ≥ 0`, `‖‖y‖ • 1 - y‖ ≤ ‖y‖`. -/
private lemma norm_norm_smul_one_sub_le (y : selfAdjoint A) (hy : 0 ≤ (y : A)) :
    ‖‖(y : A)‖ • (1 : A) - (y : A)‖ ≤ ‖(y : A)‖ := by
  set z : A := ‖(y : A)‖ • (1 : A) - (y : A)
  have hz_sa : IsSelfAdjoint z := by
    show star (‖(y : A)‖ • (1 : A) - (y : A)) = ‖(y : A)‖ • (1 : A) - (y : A)
    rw [star_sub, star_smul, star_trivial, star_one, y.property.star_eq]
  have hsr : spectralRadius ℂ z = (‖z‖₊ : ℝ≥0∞) := hz_sa.spectralRadius_eq_nnnorm
  suffices hle : (‖z‖₊ : ℝ≥0∞) ≤ (‖(y : A)‖₊ : ℝ≥0∞) by
    exact_mod_cast hle
  rw [← hsr, spectralRadius]
  refine iSup₂_le fun w hw => ?_
  have hw_eq : w = (w.re : ℂ) := hz_sa.mem_spectrum_eq_re hw
  have hre : w.re ∈ spectrum ℝ z := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    simpa [← hw_eq] using hw
  have hmem_y : ‖(y : A)‖ - w.re ∈ spectrum ℝ (y : A) := by
    intro hu
    apply hre
    change IsUnit (algebraMap ℝ A w.re - z)
    have heq : algebraMap ℝ A w.re - z = -(algebraMap ℝ A (‖(y : A)‖ - w.re) - (y : A)) := by
      simp only [z, Algebra.algebraMap_eq_smul_one, sub_smul]
      abel
    rw [heq]
    exact hu.neg
  have h0 : 0 ≤ ‖(y : A)‖ - w.re := (nonneg_iff_spectrum_nonneg y).mp hy _ hmem_y
  have h1 : ‖(y : A)‖ - w.re ≤ ‖(y : A)‖ :=
    le_trans (le_abs_self _) (abs_le_norm_of_mem_spectrum_real hmem_y)
  have hw_abs : |w.re| ≤ ‖(y : A)‖ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hwnorm : ‖w‖ ≤ ‖(y : A)‖ := by
    rw [hw_eq, Complex.norm_real, Real.norm_eq_abs]
    exact hw_abs
  exact_mod_cast hwnorm

/-- Every state is bounded by `‖x‖` on `selfAdjoint A`. -/
private lemma state_abs_le_norm (f : States A) (x : selfAdjoint A) :
    |f.val x| ≤ ‖(x : A)‖ := by
  have hlin := f.property.1
  have h1 := f.property.2.1
  have hpos := f.property.2.2
  have hsub1 : 0 ≤ ((‖(x : A)‖ • (1 : selfAdjoint A) - x : selfAdjoint A) : A) :=
    sub_nonneg.mpr (selfAdjoint_le_norm_smul_one x)
  have hsub2 : 0 ≤ ((‖(x : A)‖ • (1 : selfAdjoint A) + x : selfAdjoint A) : A) := by
    have hle := neg_norm_smul_one_le_selfAdjoint x
    have : 0 ≤ (x : A) + ‖(x : A)‖ • (1 : A) := by
      rw [← sub_neg_eq_add]
      exact sub_nonneg.mpr hle
    simpa [add_comm] using this
  have hle1 : 0 ≤ f.val (‖(x : A)‖ • (1 : selfAdjoint A) - x) := hpos _ hsub1
  have hle2 : 0 ≤ f.val (‖(x : A)‖ • (1 : selfAdjoint A) + x) := hpos _ hsub2
  have hf_sub : f.val (‖(x : A)‖ • (1 : selfAdjoint A) - x) = ‖(x : A)‖ - f.val x := by
    have := hlin.map_sub (‖(x : A)‖ • (1 : selfAdjoint A)) x
    rw [this, hlin.map_smul, h1, smul_eq_mul, mul_one]
  have hf_add : f.val (‖(x : A)‖ • (1 : selfAdjoint A) + x) = ‖(x : A)‖ + f.val x := by
    rw [hlin.map_add, hlin.map_smul, h1, smul_eq_mul, mul_one]
  rw [hf_sub] at hle1
  rw [hf_add] at hle2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For any self-adjoint `x` and `r ∈ spectrum ℝ (x : A)`, there exists a state `f` with `f x = r`. -/
private lemma exists_state_eq_of_mem_spectrum (x : selfAdjoint A) {r : ℝ}
    (hr : r ∈ spectrum ℝ (x : A)) :
    ∃ f : States A, f.val x = r := by
  have hnt : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hr (isUnit_of_subsingleton _)
  have hspec_lin : ∀ a b : ℝ, a + b * r ∈ spectrum ℝ (a • (1 : A) + b • (x : A)) := by
    intro a b hu
    change IsUnit (algebraMap ℝ A (a + b * r) - (a • (1 : A) + b • (x : A))) at hu
    have heq : algebraMap ℝ A (a + b * r) - (a • (1 : A) + b • (x : A)) =
        algebraMap ℝ A b * (algebraMap ℝ A r - (x : A)) := by
      simp only [Algebra.algebraMap_eq_smul_one, add_smul, mul_smul, smul_mul_assoc, one_mul,
        smul_sub]
      abel
    rw [heq] at hu
    by_cases hb : b = 0
    · rw [hb, map_zero, zero_mul] at hu
      exact not_isUnit_zero hu
    · have hu' : IsUnit (algebraMap ℝ A r - (x : A)) := by
        have hmul := ((isUnit_iff_ne_zero.mpr (inv_ne_zero hb)).map (algebraMap ℝ A)).mul hu
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul] at hmul
      exact hr hu'
  let S : Subspace ℝ A :=
    Submodule.span ℝ ({(1 : A), (x : A)} : Set A)
  have hmem_span : ∀ y : S, ∃ p : ℝ × ℝ, (y : A) = p.1 • (1 : A) + p.2 • (x : A) := by
    intro y
    have hy := y.property
    rw [Submodule.mem_span_pair] at hy
    obtain ⟨a, b, hab⟩ := hy
    exact ⟨(a, b), hab.symm⟩
  have huniq : ∀ {a₁ b₁ a₂ b₂ : ℝ},
      a₁ • (1 : A) + b₁ • (x : A) = a₂ • (1 : A) + b₂ • (x : A) →
      a₁ + b₁ * r = a₂ + b₂ * r := by
    intro a₁ b₁ a₂ b₂ heq
    have h0 : (a₁ - a₂) • (1 : A) + (b₁ - b₂) • (x : A) = 0 := by
      rw [sub_smul, sub_smul]
      have : (a₁ • (1 : A) + b₁ • (x : A)) - (a₂ • (1 : A) + b₂ • (x : A)) = 0 :=
        sub_eq_zero.mpr heq
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    have hb := abs_le_norm_of_mem_spectrum_real (hspec_lin (a₁ - a₂) (b₁ - b₂))
    rw [h0, norm_zero] at hb
    have hz : (a₁ - a₂) + (b₁ - b₂) * r = 0 := abs_nonpos_iff.mp hb
    linarith
  let φ_fun : S → ℝ := fun y =>
    let p := Classical.choose (hmem_span y)
    p.1 + p.2 * r
  have hφ_eq : ∀ (y : S) (a b : ℝ), (y : A) = a • (1 : A) + b • (x : A) →
      φ_fun y = a + b * r := by
    intro y a b hab
    exact huniq ((Classical.choose_spec (hmem_span y)).symm.trans hab)
  let φ_lin : S →ₗ[ℝ] ℝ :=
    { toFun := φ_fun
      map_add' := fun y₁ y₂ => by
        obtain ⟨⟨a₁, b₁⟩, h₁⟩ := hmem_span y₁
        obtain ⟨⟨a₂, b₂⟩, h₂⟩ := hmem_span y₂
        have h12 : ((y₁ + y₂ : S) : A) = (a₁ + a₂) • (1 : A) + (b₁ + b₂) • (x : A) := by
          change (y₁ : A) + (y₂ : A) = _
          rw [h₁, h₂, add_smul, add_smul]
          abel
        rw [hφ_eq (y₁ + y₂) _ _ h12, hφ_eq y₁ _ _ h₁, hφ_eq y₂ _ _ h₂]
        ring
      map_smul' := fun c y => by
        obtain ⟨⟨a, b⟩, h⟩ := hmem_span y
        have hc : ((c • y : S) : A) = (c * a) • (1 : A) + (c * b) • (x : A) := by
          change c • (y : A) = _
          rw [h, smul_add, smul_smul, smul_smul]
        rw [hφ_eq (c • y) _ _ hc, hφ_eq y _ _ h]
        simp only [RingHom.id_apply, smul_eq_mul]
        ring }
  let φ₀ : StrongDual ℝ S := φ_lin.mkContinuous 1 fun y => by
    obtain ⟨⟨a, b⟩, h⟩ := hmem_span y
    rw [one_mul, Real.norm_eq_abs]
    change |φ_fun y| ≤ ‖(y : A)‖
    rw [hφ_eq y a b h, h]
    exact abs_le_norm_of_mem_spectrum_real (hspec_lin a b)
  have hφ₀_norm : ‖φ₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le φ_lin zero_le_one _
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq S φ₀
  have hg_le1 : ‖g‖ ≤ 1 := hg_norm.le.trans hφ₀_norm
  have hg1 : g 1 = 1 := by
    have h1S : (1 : A) ∈ S := Submodule.subset_span (by simp)
    have := hg_ext ⟨1, h1S⟩
    rw [this]
    change φ_fun ⟨1, h1S⟩ = 1
    rw [hφ_eq ⟨1, h1S⟩ 1 0 (by simp)]
    ring
  have hgx : g (x : A) = r := by
    have hxS : (x : A) ∈ S := Submodule.subset_span (by simp)
    have := hg_ext ⟨(x : A), hxS⟩
    rw [this]
    change φ_fun ⟨(x : A), hxS⟩ = r
    rw [hφ_eq ⟨(x : A), hxS⟩ 0 1 (by simp)]
    ring
  have hg_pos : ∀ y : selfAdjoint A, 0 ≤ (y : A) → 0 ≤ g (y : A) := by
    intro y hy
    have hle : g (‖(y : A)‖ • (1 : A) - (y : A)) ≤ ‖g‖ * ‖‖(y : A)‖ • (1 : A) - (y : A)‖ := by
      have hop := g.le_opNorm (‖(y : A)‖ • (1 : A) - (y : A))
      rw [Real.norm_eq_abs] at hop
      exact le_trans (le_abs_self _) hop
    have h1 : g (‖(y : A)‖ • (1 : A) - (y : A)) = ‖(y : A)‖ - g (y : A) := by
      rw [map_sub, map_smul, hg1, smul_eq_mul, mul_one]
    have h2 : ‖g‖ * ‖‖(y : A)‖ • (1 : A) - (y : A)‖ ≤ 1 * ‖(y : A)‖ := by
      apply mul_le_mul hg_le1 (norm_norm_smul_one_sub_le y hy)
        (norm_nonneg _) zero_le_one
    linarith
  refine ⟨⟨fun y : selfAdjoint A => g (y : A),
    ⟨⟨fun y₁ y₂ => by show g ((y₁ : A) + (y₂ : A)) = _; exact map_add g _ _,
      fun c y => by show g (c • (y : A)) = _; exact map_smul g c (y : A)⟩,
     hg1, hg_pos⟩⟩, hgx⟩

/-- A self-adjoint element is nonnegative iff every state evaluates nonnegatively on it. -/
private lemma nonneg_iff_forall_state_nonneg (x : selfAdjoint A) :
    0 ≤ (x : A) ↔ ∀ f : States A, 0 ≤ f.val x := by
  constructor
  · intro hx f
    exact f.property.2.2 x hx
  · intro hf
    rw [nonneg_iff_spectrum_nonneg]
    intro r hr
    obtain ⟨f, hfx⟩ := exists_state_eq_of_mem_spectrum x hr
    rw [← hfx]
    exact hf f

/-- States separate points of `selfAdjoint A`. -/
private lemma eq_of_forall_state_eq {x y : selfAdjoint A}
    (h : ∀ f : States A, f.val x = f.val y) : x = y := by
  have h1 : 0 ≤ ((x - y : selfAdjoint A) : A) := by
    rw [nonneg_iff_forall_state_nonneg]
    intro f
    have := f.property.1.map_sub x y
    rw [this, h f, sub_self]
  have h2 : 0 ≤ ((y - x : selfAdjoint A) : A) := by
    rw [nonneg_iff_forall_state_nonneg]
    intro f
    have := f.property.1.map_sub y x
    rw [this, h f, sub_self]
  exact Subtype.ext (le_antisymm (sub_nonneg.mp h2) (sub_nonneg.mp h1))

/-- In a nontrivial C*-algebra, every self-adjoint element attains its norm at some real spectral
value, and hence at some state. -/
private lemma exists_state_abs_eq_norm [Nontrivial A] (x : selfAdjoint A) :
    ∃ f : States A, |f.val x| = ‖(x : A)‖ := by
  have hne : (spectrum ℂ (x : A)).Nonempty := spectrum.nonempty (x : A)
  have hcp : IsCompact (spectrum ℂ (x : A)) := spectrum.isCompact (x : A)
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hcp.exists_isMaxOn hne continuous_norm.continuousOn
  have hnorm_eq : ‖z₀‖ = ‖(x : A)‖ := by
    have hsr : spectralRadius ℂ (x : A) = (‖(x : A)‖₊ : ℝ≥0∞) :=
      x.property.spectralRadius_eq_nnnorm
    have hle1 : (‖z₀‖₊ : ℝ≥0∞) ≤ (‖(x : A)‖₊ : ℝ≥0∞) := by
      rw [← hsr, spectralRadius]
      exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (x : A)) => (‖z‖₊ : ℝ≥0∞)) z₀ hz₀_mem
    have hle2 : (‖(x : A)‖₊ : ℝ≥0∞) ≤ (‖z₀‖₊ : ℝ≥0∞) := by
      rw [← hsr, spectralRadius]
      refine iSup₂_le fun z hz => ?_
      have : ‖z‖ ≤ ‖z₀‖ := hz₀_max hz
      exact_mod_cast this
    have heq_nn : ‖z₀‖₊ = ‖(x : A)‖₊ := ENNReal.coe_inj.mp (le_antisymm hle1 hle2)
    exact congrArg NNReal.toReal heq_nn
  have hz₀_real : z₀ = (z₀.re : ℂ) := x.property.mem_spectrum_eq_re hz₀_mem
  have hr_mem : z₀.re ∈ spectrum ℝ (x : A) := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    simpa [← hz₀_real] using hz₀_mem
  obtain ⟨f, hfx⟩ := exists_state_eq_of_mem_spectrum x hr_mem
  refine ⟨f, ?_⟩
  rw [hfx, ← hnorm_eq]
  conv_rhs => rw [hz₀_real]
  rw [Complex.norm_real, Real.norm_eq_abs]

private lemma norm_le_of_forall_state_abs_le {x : selfAdjoint A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : States A, |f.val x| ≤ C) : ‖x‖ ≤ C := by
  by_cases hnt : Nontrivial A
  · obtain ⟨f, hf⟩ := exists_state_abs_eq_norm x
    change ‖(x : A)‖ ≤ C
    rw [← hf]
    exact h f
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hx0 : (x : A) = 0 := Subsingleton.elim _ _
    change ‖(x : A)‖ ≤ C
    rw [hx0, norm_zero]
    exact hC

/-- Any continuous linear functional on the product space `X → ℝ` is a finite linear combination
of coordinate evaluations. -/
private lemma continuousLinearMap_pi_real_eq_sum {X : Type} (L : (X → ℝ) →L[ℝ] ℝ) :
    ∃ (s : Finset X) (c : X → ℝ), ∀ f : X → ℝ, L f = ∑ x ∈ s, f x * c x := by
  classical
  have h0 : L ⁻¹' Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : X → ℝ) := by
    have hcont : ContinuousAt L 0 := L.continuous.continuousAt
    exact hcont.preimage_mem_nhds (by rw [map_zero]; exact Ioo_mem_nhds (by norm_num) (by norm_num))
  rw [nhds_pi, Filter.mem_pi'] at h0
  obtain ⟨s, t, ht, hst⟩ := h0
  have hkill : ∀ g : X → ℝ, (∀ x ∈ s, g x = 0) → L g = 0 := by
    intro g hg
    by_contra hne
    let r : ℝ := 2 / L g
    have hmem : r • g ∈ Set.pi (↑s) t := by
      intro x hx
      simp only [Pi.smul_apply, hg x hx, smul_zero]
      exact mem_of_mem_nhds (ht x)
    have hL := hst hmem
    simp only [Set.mem_preimage, Set.mem_Ioo, map_smul, smul_eq_mul] at hL
    have hval : r * L g = 2 := by
      dsimp [r]
      exact div_mul_cancel₀ 2 hne
    linarith [hL.2]
  refine ⟨s, fun x => L (Pi.single x 1), fun f => ?_⟩
  let g : X → ℝ := f - ∑ x ∈ s, f x • Pi.single x (1 : ℝ)
  have hg : ∀ y ∈ s, g y = 0 := by
    intro y hy
    simp only [g, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      simp [Pi.single_eq_of_ne (Ne.symm hxy)]
    · intro hny
      exact absurd hy hny
  have hLg : L g = 0 := hkill g hg
  have hf_eq : L f - L (∑ x ∈ s, f x • Pi.single x (1 : ℝ)) = 0 := by
    simpa [g, map_sub] using hLg
  have hLf : L f = L (∑ x ∈ s, f x • Pi.single x (1 : ℝ)) := sub_eq_zero.mp hf_eq
  rw [hLf, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_eq_mul]

/-- The set of states inside `selfAdjoint A → ℝ` is compact and convex. -/
private def stateSet (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Set (selfAdjoint A → ℝ) :=
  { f | IsLinearMap ℝ f ∧ f 1 = 1 ∧ ∀ x : selfAdjoint A, 0 ≤ (x : A) → 0 ≤ f x }

private lemma isClosed_stateSet : IsClosed (stateSet A) := by
  have heq : stateSet A =
      (⋂ x : selfAdjoint A, ⋂ y : selfAdjoint A, {f : selfAdjoint A → ℝ | f (x + y) = f x + f y}) ∩
      (⋂ c : ℝ, ⋂ x : selfAdjoint A, {f : selfAdjoint A → ℝ | f (c • x) = c * f x}) ∩
      {f : selfAdjoint A → ℝ | f 1 = 1} ∩
      (⋂ x : selfAdjoint A, ⋂ (_ : 0 ≤ (x : A)), {f : selfAdjoint A → ℝ | 0 ≤ f x}) := by
    ext f
    simp only [stateSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hlin, h1, hpos⟩
      exact ⟨⟨⟨hlin.map_add, fun c x => by simpa [smul_eq_mul] using hlin.map_smul c x⟩, h1⟩, hpos⟩
    · rintro ⟨⟨⟨hadd, hsmul⟩, h1⟩, hpos⟩
      exact ⟨⟨hadd, fun c x => by simpa [smul_eq_mul] using hsmul c x⟩, h1, hpos⟩
  rw [heq]
  refine (((isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))).inter
    (isClosed_iInter fun c => isClosed_iInter fun x =>
      isClosed_eq (continuous_apply (c • x)) (continuous_const.mul (continuous_apply x)))).inter
    (isClosed_eq (continuous_apply 1) continuous_const)).inter
    (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply x))

private lemma isCompact_stateSet : IsCompact (stateSet A) := by
  have hsub : stateSet A ⊆ Set.univ.pi fun x : selfAdjoint A => Set.Icc (-‖(x : A)‖) ‖(x : A)‖ := by
    intro f hf x _
    exact abs_le.mp (state_abs_le_norm ⟨f, hf⟩ x)
  have hbox : IsCompact (Set.univ.pi fun x : selfAdjoint A => Set.Icc (-‖(x : A)‖) ‖(x : A)‖) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hbox.of_isClosed_subset isClosed_stateSet hsub

private lemma convex_stateSet : Convex ℝ (stateSet A) := by
  intro f hf g hg a b ha hb hab
  refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, ?_, fun x hx => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.1.map_add, hg.1.map_add]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.1.map_smul, hg.1.map_smul]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2.1, hg.2.1, mul_one]
    exact hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf.2.2 x hx)) (mul_nonneg hb (hg.2.2 x hx))

/-- Kadison's function representation: every continuous affine real-valued function on `States A`
is evaluation at a unique element of `selfAdjoint A`. -/
private lemma exists_selfAdjoint_of_affine_continuous (φ : States A → ℝ)
    (hcont : Continuous φ)
    (haff : ∀ (f g fg : States A) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∀ x, fg.val x = t * f.val x + (1 - t) * g.val x) →
      φ fg = t * φ f + (1 - t) * φ g) :
    ∃ a : selfAdjoint A, ∀ f : States A, f.val a = φ f := by
  classical
  have : CompleteSpace (selfAdjoint A) := completeSpace_selfAdjoint
  by_cases hne : Nonempty (States A)
  · have happrox : ∀ ε : ℝ, 0 < ε → ∃ b : selfAdjoint A, ∀ f : States A, |f.val b - φ f| < ε := by
      intro ε hε
      let emb : States A → (selfAdjoint A → ℝ) × ℝ := fun f => (f.val, φ f)
      let emb' : States A → (selfAdjoint A → ℝ) × ℝ := fun f => (f.val, φ f + ε)
      let C₁ : Set ((selfAdjoint A → ℝ) × ℝ) := Set.range emb
      let C₂ : Set ((selfAdjoint A → ℝ) × ℝ) := Set.range emb'
      have hcp_univ : IsCompact (Set.univ : Set (States A)) :=
        (isCompact_iff_compactSpace.mp isCompact_stateSet).isCompact_univ
      have hC₁_cp : IsCompact C₁ := by
        dsimp only [C₁]
        rw [← Set.image_univ]
        exact hcp_univ.image (continuous_subtype_val.prodMk hcont)
      have hC₂_cp : IsCompact C₂ := by
        dsimp only [C₂]
        rw [← Set.image_univ]
        exact hcp_univ.image (continuous_subtype_val.prodMk (hcont.add continuous_const))
      have hC₁_cvx : Convex ℝ C₁ := by
        rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ a b ha hb hab
        have hb' : b = 1 - a := by linarith
        have ha1 : a ≤ 1 := by linarith
        have hfg_mem : a • f.val + b • g.val ∈ stateSet A :=
          convex_stateSet f.property g.property ha hb hab
        let fg : States A := ⟨a • f.val + b • g.val, hfg_mem⟩
        refine ⟨fg, Prod.ext rfl ?_⟩
        dsimp [emb]
        have := haff f g fg a ha ha1 (fun x => by
          simp [fg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb'])
        simp only [hb'] at this ⊢
        linarith
      have hC₂_cvx : Convex ℝ C₂ := by
        rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ a b ha hb hab
        have hb' : b = 1 - a := by linarith
        have ha1 : a ≤ 1 := by linarith
        have hfg_mem : a • f.val + b • g.val ∈ stateSet A :=
          convex_stateSet f.property g.property ha hb hab
        let fg : States A := ⟨a • f.val + b • g.val, hfg_mem⟩
        refine ⟨fg, Prod.ext rfl ?_⟩
        dsimp [emb']
        have := haff f g fg a ha ha1 (fun x => by
          simp [fg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb'])
        simp only [hb'] at this ⊢
        linarith
      have hdisj : Disjoint C₁ C₂ := by
        rw [Set.disjoint_left]
        rintro _ ⟨f, rfl⟩ ⟨g, hfg⟩
        have h1 : f.val = g.val := (Prod.ext_iff.mp hfg).1.symm
        have h2 : φ f = φ g + ε := (Prod.ext_iff.mp hfg).2.symm
        have hfg' : f = g := Subtype.ext h1
        rw [hfg'] at h2
        linarith
      obtain ⟨L, u, v, hLu, huv, hvL⟩ :=
        geometric_hahn_banach_compact_closed hC₁_cvx hC₁_cp hC₂_cvx hC₂_cp.isClosed hdisj
      let L₁ : (selfAdjoint A → ℝ) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ _ _)
      let α : ℝ := L (0, 1)
      have hL_split : ∀ p : (selfAdjoint A → ℝ) × ℝ, L p = L₁ p.1 + α * p.2 := by
        intro p
        have hp : p = (p.1, 0) + p.2 • (0, (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hp]
        rw [map_add, map_smul, smul_eq_mul, mul_comm]
        rfl
      obtain ⟨s, c, hs⟩ := continuousLinearMap_pi_real_eq_sum L₁
      let a : selfAdjoint A := ∑ x ∈ s, c x • x
      have hL₁_eval : ∀ f : States A, L₁ f.val = f.val a := by
        intro f
        rw [hs f.val]
        let hlin : selfAdjoint A →ₗ[ℝ] ℝ := ⟨⟨f.val, f.property.1.map_add⟩, f.property.1.map_smul⟩
        change ∑ x ∈ s, f.val x * c x = hlin a
        simp only [a, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      have hsep : ∀ f : States A, f.val a + α * φ f < u ∧ v < f.val a + α * (φ f + ε) := by
        intro f
        constructor
        · have := hLu (emb f) ⟨f, rfl⟩
          rwa [hL_split, hL₁_eval] at this
        · have := hvL (emb' f) ⟨f, rfl⟩
          rwa [hL_split, hL₁_eval] at this
      obtain ⟨f₀⟩ := hne
      have hα_pos : 0 < α := by
        have ⟨h1, h2⟩ := hsep f₀
        have : 0 < α * ε := by linarith
        exact pos_of_mul_pos_left this hε.le
      let b : selfAdjoint A := (u / α) • 1 - α⁻¹ • a
      refine ⟨b, fun f => ?_⟩
      have hfb : f.val b = (u - f.val a) / α := by
        have hlin := f.property.1
        rw [hlin.map_sub, hlin.map_smul, hlin.map_smul, f.property.2.1]
        simp only [smul_eq_mul, mul_one]
        field_simp [hα_pos.ne']
      have ⟨h1, h2⟩ := hsep f
      rw [hfb, abs_lt]
      constructor
      · have : φ f < (u - f.val a) / α := by
          rw [lt_div_iff₀ hα_pos]
          linarith
        linarith
      · have : (u - f.val a) / α < φ f + ε := by
          rw [div_lt_iff₀ hα_pos]
          linarith
        linarith
    choose seq hseq using fun n : ℕ =>
      happrox (1 / ((n : ℝ) + 1)) (by positivity)
    have hcauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hbound : ∀ f : States A, |f.val (seq m - seq n)| ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
        intro f
        rw [f.property.1.map_sub]
        have h1 := hseq m f
        have h2 := hseq n f
        have htri : |f.val (seq m) - f.val (seq n)| ≤
            |f.val (seq m) - φ f| + |f.val (seq n) - φ f| := by
          have : f.val (seq m) - f.val (seq n) = (f.val (seq m) - φ f) - (f.val (seq n) - φ f) := by ring
          rw [this]
          exact abs_sub _ _
        linarith
      have hnorm := norm_le_of_forall_state_abs_le (by positivity) hbound
      have hm1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      have hn1 : 1 / ((n : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      linarith
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨a, fun f => ?_⟩
    have hf_cont : Continuous f.val := by
      let flin : selfAdjoint A →ₗ[ℝ] ℝ := ⟨⟨f.val, f.property.1.map_add⟩, f.property.1.map_smul⟩
      exact (flin.mkContinuous 1 fun x => by
        rw [one_mul, Real.norm_eq_abs]
        exact state_abs_le_norm f x).continuous
    have h1 : Tendsto (fun n => f.val (seq n)) atTop (𝓝 (f.val a)) :=
      (hf_cont.tendsto a).comp ha
    have h2 : Tendsto (fun n => f.val (seq n)) atTop (𝓝 (φ f)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h1' := hseq n f
      have hn' : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      linarith
    exact tendsto_nhds_unique h1 h2
  · refine ⟨0, fun f => (hne ⟨f⟩).elim⟩

/-- Piecewise-linear tent partition of unity on `[-M, M]`. -/
private noncomputable def tentGrid (M : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  -M + (2 * M / (N : ℝ)) * (k.val : ℝ)

private noncomputable def tentFun (M : ℝ) (N : ℕ) (k : Fin (N + 1)) (t : ℝ) : ℝ :=
  max 0 (1 - ((N : ℝ) / (2 * M)) * |t - tentGrid M N k|)

private lemma tentFun_continuous (M : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    Continuous (tentFun M N k) := by
  unfold tentFun
  fun_prop

private lemma tentFun_nonneg (M : ℝ) (N : ℕ) (k : Fin (N + 1)) (t : ℝ) :
    0 ≤ tentFun M N k t :=
  le_max_left _ _

private lemma tentFun_identities {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht1 : -M ≤ t) (ht2 : t ≤ M) :
    (∑ k : Fin (N + 1), tentFun M N k t = 1) ∧
    (∑ k : Fin (N + 1), tentGrid M N k * tentFun M N k t = t) ∧
    (∑ k : Fin (N + 1), tentGrid M N k ^ 2 * tentFun M N k t ≤ t ^ 2 + M ^ 2 / (N : ℝ) ^ 2) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set h : ℝ := 2 * M / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_inv : (N : ℝ) / (2 * M) = h⁻¹ := by
    simp [h]
  set u : ℝ := (t + M) / h
  have hu0 : 0 ≤ u := by
    have : 0 ≤ t + M := by linarith
    exact div_nonneg this hh_pos.le
  have huN : u ≤ (N : ℝ) := by
    have : t + M ≤ 2 * M := by linarith
    rw [div_le_iff₀ hh_pos]
    have : h * (N : ℝ) = 2 * M := by
      dsimp [h]
      field_simp [hNr.ne']
    linarith
  have hex_j : ∃ j : ℕ, j < N ∧ (j : ℝ) ≤ u ∧ u ≤ (j : ℝ) + 1 := by
    by_cases hu_eq : u = (N : ℝ)
    · have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN]
        simp
      refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, by linarith, by linarith⟩
    · have hu_lt : u < (N : ℝ) := lt_of_le_of_ne huN hu_eq
      refine ⟨Nat.floor u, ?_, Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
      exact_mod_cast (Nat.floor_lt hu0).mpr hu_lt
  obtain ⟨j, hjN, hj_le, hle_j1⟩ := hex_j
  let j0 : Fin (N + 1) := ⟨j, by omega⟩
  let j1 : Fin (N + 1) := ⟨j + 1, by omega⟩
  have hj01 : j0 ≠ j1 := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [j0, j1] at this
    omega
  set θ : ℝ := u - (j : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr hj_le
  have hθ1 : θ ≤ 1 := by linarith
  have ht_sub : ∀ k : Fin (N + 1), t - tentGrid M N k = h * (u - (k.val : ℝ)) := by
    intro k
    dsimp [tentGrid, u, h]
    field_simp [hNr.ne', hM.ne']
    ring
  have htent_eq : ∀ k : Fin (N + 1), tentFun M N k t = max 0 (1 - |u - (k.val : ℝ)|) := by
    intro k
    dsimp [tentFun]
    rw [ht_sub k, hh_inv, abs_mul, abs_of_pos hh_pos, ← mul_assoc, inv_mul_cancel₀ hh_pos.ne',
      one_mul]
  have htent_j0 : tentFun M N j0 t = 1 - θ := by
    rw [htent_eq j0]
    have : u - (j0.val : ℝ) = θ := rfl
    rw [this, abs_of_nonneg hθ0, max_eq_right (by linarith)]
  have htent_j1 : tentFun M N j1 t = θ := by
    rw [htent_eq j1]
    have : u - (j1.val : ℝ) = θ - 1 := by
      dsimp [j1, θ]
      push_cast
      ring
    rw [this, abs_of_nonpos (by linarith)]
    have : 1 - -(θ - 1) = θ := by ring
    rw [this, max_eq_right hθ0]
  have htent_other : ∀ k : Fin (N + 1), k ≠ j0 → k ≠ j1 → tentFun M N k t = 0 := by
    intro k hk0 hk1
    rw [htent_eq k]
    have hkv : k.val ≠ j ∧ k.val ≠ j + 1 := ⟨fun h => hk0 (Fin.ext h), fun h => hk1 (Fin.ext h)⟩
    have hge1 : 1 ≤ |u - (k.val : ℝ)| := by
      rcases lt_or_gt_of_ne hkv.1 with hlt | hgt
      · have hk_le : (k.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        have : 1 ≤ u - (k.val : ℝ) := by linarith
        exact le_trans this (le_abs_self _)
      · have hge : j + 2 ≤ k.val := by omega
        have hk_ge : (j : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast hge
        have : 1 ≤ -(u - (k.val : ℝ)) := by linarith
        exact le_trans this (neg_le_abs _)
    exact max_eq_left (by linarith)
  have hsum_pair : ∀ F : Fin (N + 1) → ℝ,
      (∀ k, k ≠ j0 → k ≠ j1 → F k = 0) →
      ∑ k : Fin (N + 1), F k = F j0 + F j1 := by
    intro F hF
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase j0).erase j1, F k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_erase] at hk
      exact hF k hk.2.1 hk.1
    rw [hzero, add_zero]
  have hgrid_j1 : tentGrid M N j1 = tentGrid M N j0 + h := by
    dsimp [tentGrid, j0, j1, h]
    push_cast
    ring
  have ht_eq : t = (1 - θ) * tentGrid M N j0 + θ * tentGrid M N j1 := by
    have h1 : t = tentGrid M N j0 + h * θ := by
      have := ht_sub j0
      dsimp [j0, θ] at this ⊢
      linarith
    rw [h1, hgrid_j1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_pair _ htent_other, htent_j0, htent_j1]
    ring
  · rw [hsum_pair _ (fun k hk0 hk1 => by rw [htent_other k hk0 hk1, mul_zero]),
      htent_j0, htent_j1, ht_eq]
    ring
  · rw [hsum_pair _ (fun k hk0 hk1 => by rw [htent_other k hk0 hk1, mul_zero]),
      htent_j0, htent_j1, ht_eq, hgrid_j1]
    have hdiff : tentGrid M N j0 ^ 2 * (1 - θ) + (tentGrid M N j0 + h) ^ 2 * θ -
        ((1 - θ) * tentGrid M N j0 + θ * (tentGrid M N j0 + h)) ^ 2 =
        θ * (1 - θ) * h ^ 2 := by ring
    have hθ_quad : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
    have hh_sq : (1 / 4 : ℝ) * h ^ 2 = M ^ 2 / (N : ℝ) ^ 2 := by
      dsimp [h]
      field_simp [hNr.ne']
      ring
    nlinarith [sq_nonneg h]

/-- Kadison's Schwarz inequality: every unital positive real-linear map
`Φ : selfAdjoint A →ₗ[ℝ] selfAdjoint B` satisfies `(Φ x)^2 ≤ Φ (x^2)`. -/
private lemma kadison_schwarz {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : selfAdjoint A →ₗ[ℝ] selfAdjoint B)
    (h1 : Φ 1 = 1)
    (hpos : ∀ x : selfAdjoint A, 0 ≤ (x : A) → 0 ≤ (Φ x : B))
    (x : selfAdjoint A) :
    ((Φ x : B) ^ 2) ≤ (Φ ⟨(x : A) ^ 2, x.property.pow 2⟩ : B) := by
  let xsq : selfAdjoint A := ⟨(x : A) ^ 2, x.property.pow 2⟩
  let Φxsq : selfAdjoint B := ⟨(Φ x : B) ^ 2, (Φ x).property.pow 2⟩
  suffices h0 : 0 ≤ ((Φ xsq - Φxsq : selfAdjoint B) : B) by
    exact sub_nonneg.mp h0
  rw [nonneg_iff_forall_state_nonneg]
  intro f
  set M : ℝ := ‖(x : A)‖ + 1
  have hM : 0 < M := by positivity
  suffices hN : ∀ N : ℕ, 0 < N → -(M ^ 2 / (N : ℝ) ^ 2) ≤ f.val (Φ xsq - Φxsq) by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := -(f.val (Φ xsq - Φxsq))
    have hδ : 0 < δ := neg_pos.mpr hlt
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (M / Real.sqrt δ)
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, Nat.cast_zero] at hN_gt
      exact not_lt_of_ge (by positivity) hN_gt
    have hstep := hN N hNpos
    have hsq : M ^ 2 / (N : ℝ) ^ 2 < δ := by
      have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
      have h1' : M < (N : ℝ) * Real.sqrt δ := (div_lt_iff₀ hsqrt_pos).mp hN_gt
      have h2' : M ^ 2 < ((N : ℝ) * Real.sqrt δ) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hδ.le] at h2'
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)).mpr (by linarith)
    linarith
  intro N hNpos
  have hp_nonneg_raw : ∀ k : Fin (N + 1), 0 ≤ cfc (tentFun M N k) (x : A) := fun k =>
    (cfc_nonneg_iff (tentFun M N k) (x : A) (tentFun_continuous M N k).continuousOn x.property).mpr
      fun t _ => tentFun_nonneg M N k t
  let p : Fin (N + 1) → selfAdjoint A := fun k =>
    ⟨cfc (tentFun M N k) (x : A), (hp_nonneg_raw k).isSelfAdjoint⟩
  have hp_nonneg : ∀ k, 0 ≤ (p k : A) := hp_nonneg_raw
  have hspec_sub : ∀ r ∈ spectrum ℝ (x : A), -M ≤ r ∧ r ≤ M := by
    intro r hr
    have := abs_le.mp (abs_le_norm_of_mem_spectrum_real hr)
    exact ⟨by linarith, by linarith⟩
  have hcfc_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ → ℝ),
      (∀ k ∈ s, ContinuousOn (F k) (spectrum ℝ (x : A))) →
      ∑ k ∈ s, cfc (F k) (x : A) = cfc (fun t => ∑ k ∈ s, F k t) (x : A) := by
    intro ι _ s F hF
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (cfc_zero (R := ℝ) (x : A)).symm
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]
      have hcont_s : ContinuousOn (fun t => ∑ j ∈ s, F j t) (spectrum ℝ (x : A)) :=
        continuousOn_finsetSum s fun j hj => hF j (Finset.mem_insert_of_mem hj)
      rw [← cfc_add (x : A) (F k) (fun t => ∑ j ∈ s, F j t)
        (hF k (Finset.mem_insert_self k s)) hcont_s]
      exact cfc_congr fun r _ => (Finset.sum_insert (f := fun j => F j r) hks).symm
  have hp_sum : ∑ k : Fin (N + 1), p k = 1 := by
    apply Subtype.ext
    rw [AddSubgroup.val_finsetSum]
    change ∑ k : Fin (N + 1), cfc (tentFun M N k) (x : A) = 1
    rw [hcfc_sum Finset.univ (fun k t => tentFun M N k t) (fun k _ => (tentFun_continuous M N k).continuousOn)]
    have hcongr : cfc (fun t => ∑ k : Fin (N + 1), tentFun M N k t) (x : A) =
        cfc (fun _ => (1 : ℝ)) (x : A) := by
      apply cfc_congr
      intro r hr
      exact (tentFun_identities hM hNpos (hspec_sub r hr).1 (hspec_sub r hr).2).1
    rw [hcongr]
    exact (cfc_const (R := ℝ) (1 : ℝ) (x : A) (x.property : IsSelfAdjoint (x : A))).trans (map_one _)
  have hp_x : ∑ k : Fin (N + 1), tentGrid M N k • p k = x := by
    apply Subtype.ext
    rw [AddSubgroup.val_finsetSum]
    simp only [selfAdjoint.val_smul]
    change ∑ k : Fin (N + 1), tentGrid M N k • cfc (tentFun M N k) (x : A) = (x : A)
    have hsm : ∀ k : Fin (N + 1),
        tentGrid M N k • cfc (tentFun M N k) (x : A) =
        cfc (fun t => tentGrid M N k * tentFun M N k t) (x : A) := by
      intro k
      simpa [smul_eq_mul] using
        (cfc_smul (R := ℝ) (tentGrid M N k) (tentFun M N k) (x : A)
          (tentFun_continuous M N k).continuousOn).symm
    simp_rw [hsm]
    rw [hcfc_sum Finset.univ (fun k t => tentGrid M N k * tentFun M N k t)
      (fun k _ => (continuous_const.mul (tentFun_continuous M N k)).continuousOn)]
    have hcongr : cfc (fun t => ∑ k : Fin (N + 1), tentGrid M N k * tentFun M N k t) (x : A) =
        cfc (id : ℝ → ℝ) (x : A) := by
      apply cfc_congr
      intro r hr
      exact (tentFun_identities hM hNpos (hspec_sub r hr).1 (hspec_sub r hr).2).2.1
    rw [hcongr]
    exact cfc_id ℝ (x : A) (x.property : IsSelfAdjoint (x : A))
  have hp_xsq : ((∑ k : Fin (N + 1), tentGrid M N k ^ 2 • p k : selfAdjoint A) : A) ≤
      (xsq : A) + (M ^ 2 / (N : ℝ) ^ 2) • (1 : A) := by
    rw [AddSubgroup.val_finsetSum]
    simp only [selfAdjoint.val_smul]
    change ∑ k : Fin (N + 1), tentGrid M N k ^ 2 • cfc (tentFun M N k) (x : A) ≤
      (x : A) ^ 2 + (M ^ 2 / (N : ℝ) ^ 2) • (1 : A)
    have hsm : ∀ k : Fin (N + 1),
        tentGrid M N k ^ 2 • cfc (tentFun M N k) (x : A) =
        cfc (fun t => tentGrid M N k ^ 2 * tentFun M N k t) (x : A) := by
      intro k
      simpa [smul_eq_mul] using
        (cfc_smul (R := ℝ) (tentGrid M N k ^ 2) (tentFun M N k) (x : A)
          (tentFun_continuous M N k).continuousOn).symm
    simp_rw [hsm]
    rw [hcfc_sum Finset.univ (fun k t => tentGrid M N k ^ 2 * tentFun M N k t)
      (fun k _ => (continuous_const.mul (tentFun_continuous M N k)).continuousOn)]
    have hrhs : (x : A) ^ 2 + (M ^ 2 / (N : ℝ) ^ 2) • (1 : A) =
        cfc (fun t : ℝ => t ^ 2 + M ^ 2 / (N : ℝ) ^ 2) (x : A) := by
      have hx_sa : IsSelfAdjoint (x : A) := x.property
      have hsq_cfc : cfc (fun t : ℝ => t ^ 2) (x : A) = (x : A) ^ 2 := by
        have h1' := cfc_pow (R := ℝ) (id : ℝ → ℝ) 2 (x : A) continuousOn_id hx_sa
        have h2' := cfc_id ℝ (x : A) hx_sa
        simpa [h2'] using h1'
      have hc_cfc : cfc (fun _ : ℝ => M ^ 2 / (N : ℝ) ^ 2) (x : A) =
          (M ^ 2 / (N : ℝ) ^ 2) • (1 : A) := by
        rw [cfc_const (R := ℝ) (M ^ 2 / (N : ℝ) ^ 2) (x : A) hx_sa, Algebra.algebraMap_eq_smul_one]
      rw [cfc_add (x : A) (fun t : ℝ => t ^ 2) (fun _ => M ^ 2 / (N : ℝ) ^ 2)
        (continuous_pow 2).continuousOn continuousOn_const, hsq_cfc, hc_cfc]
    rw [hrhs]
    refine (cfc_le_iff _ _ (x : A)
      (continuous_finsetSum _ fun k _ => continuous_const.mul (tentFun_continuous M N k)).continuousOn
      ((continuous_pow 2).add continuous_const).continuousOn (x.property : IsSelfAdjoint (x : A))).mpr ?_
    intro r hr
    exact (tentFun_identities hM hNpos (hspec_sub r hr).1 (hspec_sub r hr).2).2.2
  let q : Fin (N + 1) → selfAdjoint B := fun k => Φ (p k)
  have hq_nonneg : ∀ k, 0 ≤ (q k : B) := fun k => hpos (p k) (hp_nonneg k)
  have hq_sum : ∑ k : Fin (N + 1), (q k : B) = 1 := by
    have : ∑ k : Fin (N + 1), q k = 1 := by
      rw [← map_sum, hp_sum, h1]
    have hval := congrArg Subtype.val this
    rw [AddSubgroup.val_finsetSum] at hval
    exact hval
  set S : B := (Φ x : B)
  have hS_sa : IsSelfAdjoint S := (Φ x).property
  have hq_S : ∑ k : Fin (N + 1), tentGrid M N k • (q k : B) = S := by
    have hsum_q : ∑ k : Fin (N + 1), tentGrid M N k • q k = Φ x := by
      have : Φ (∑ k : Fin (N + 1), tentGrid M N k • p k) =
          ∑ k : Fin (N + 1), tentGrid M N k • q k := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => map_smul Φ _ _
      rw [← this, hp_x]
    have hval := congrArg Subtype.val hsum_q
    rw [AddSubgroup.val_finsetSum] at hval
    simpa only [selfAdjoint.val_smul] using hval
  have hident : (∑ k : Fin (N + 1), tentGrid M N k ^ 2 • (q k : B)) - S ^ 2 =
      ∑ k : Fin (N + 1),
        (tentGrid M N k • (1 : B) - S) * (q k : B) * (tentGrid M N k • (1 : B) - S) := by
    have hexpand : ∀ k : Fin (N + 1),
        (tentGrid M N k • (1 : B) - S) * (q k : B) * (tentGrid M N k • (1 : B) - S) =
        tentGrid M N k ^ 2 • (q k : B) - (tentGrid M N k • (q k : B)) * S -
          S * (tentGrid M N k • (q k : B)) + S * (q k : B) * S := by
      intro k
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_sub, smul_smul, sq, mul_assoc]
      abel
    simp_rw [hexpand]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1' : ∑ k : Fin (N + 1), (tentGrid M N k • (q k : B)) * S = S ^ 2 := by
      rw [← Finset.sum_mul, hq_S, sq]
    have h2' : ∑ k : Fin (N + 1), S * (tentGrid M N k • (q k : B)) = S ^ 2 := by
      rw [← Finset.mul_sum, hq_S, sq]
    have h3' : ∑ k : Fin (N + 1), S * (q k : B) * S = S ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hq_sum, mul_one, sq]
    rw [h1', h2', h3']
    abel
  have hterm_nonneg : ∀ k : Fin (N + 1),
      0 ≤ (tentGrid M N k • (1 : B) - S) * (q k : B) * (tentGrid M N k • (1 : B) - S) := by
    intro k
    let r_k : B := CFC.sqrt (q k : B)
    have hr_mul : r_k * r_k = (q k : B) := CFC.sqrt_mul_sqrt_self (q k : B) (hq_nonneg k)
    have hr_sa : IsSelfAdjoint r_k := (CFC.sqrt_nonneg (q k : B)).isSelfAdjoint
    let w_k : B := r_k * (tentGrid M N k • (1 : B) - S)
    have hw : star w_k * w_k =
        (tentGrid M N k • (1 : B) - S) * (q k : B) * (tentGrid M N k • (1 : B) - S) := by
      have hts_sa : star (tentGrid M N k • (1 : B) - S) = tentGrid M N k • (1 : B) - S := by
        rw [star_sub, star_smul, star_trivial, star_one, hS_sa.star_eq]
      dsimp [w_k]
      rw [star_mul, hts_sa, hr_sa.star_eq]
      calc (tentGrid M N k • (1 : B) - S) * r_k * (r_k * (tentGrid M N k • (1 : B) - S))
          = (tentGrid M N k • (1 : B) - S) * (r_k * r_k) * (tentGrid M N k • (1 : B) - S) := by
              simp only [mul_assoc]
        _ = (tentGrid M N k • (1 : B) - S) * (q k : B) * (tentGrid M N k • (1 : B) - S) := by
              rw [hr_mul]
    rw [← hw]
    exact star_mul_self_nonneg w_k
  have hS_le : S ^ 2 ≤ ∑ k : Fin (N + 1), tentGrid M N k ^ 2 • (q k : B) := by
    rw [← sub_nonneg, hident]
    exact Finset.sum_nonneg fun k _ => hterm_nonneg k
  have hq_le : ∑ k : Fin (N + 1), tentGrid M N k ^ 2 • (q k : B) ≤
      (Φ xsq : B) + (M ^ 2 / (N : ℝ) ^ 2) • (1 : B) := by
    have hdiff_A : 0 ≤ ((xsq + (M ^ 2 / (N : ℝ) ^ 2) • (1 : selfAdjoint A) -
        ∑ k : Fin (N + 1), tentGrid M N k ^ 2 • p k : selfAdjoint A) : A) :=
      sub_nonneg.mpr hp_xsq
    have hdiff_B := hpos _ hdiff_A
    have hΦ_eq : (Φ (xsq + (M ^ 2 / (N : ℝ) ^ 2) • 1 -
        ∑ k : Fin (N + 1), tentGrid M N k ^ 2 • p k) : B) =
        (Φ xsq : B) + (M ^ 2 / (N : ℝ) ^ 2) • (1 : B) -
        ∑ k : Fin (N + 1), tentGrid M N k ^ 2 • (q k : B) := by
      simp only [map_sub, map_add, map_smul, map_sum, h1, AddSubgroup.coe_sub,
        AddSubgroup.coe_add, selfAdjoint.val_smul, AddSubgroup.val_finsetSum, q]
      rfl
    rw [hΦ_eq] at hdiff_B
    exact sub_nonneg.mp hdiff_B
  have hcomb : 0 ≤ ((Φ xsq - Φxsq + (M ^ 2 / (N : ℝ) ^ 2) • (1 : selfAdjoint B) : selfAdjoint B) : B) := by
    have hle : S ^ 2 ≤ (Φ xsq : B) + (M ^ 2 / (N : ℝ) ^ 2) • (1 : B) := le_trans hS_le hq_le
    have hsub := sub_nonneg.mpr hle
    have heq : ((Φ xsq - Φxsq + (M ^ 2 / (N : ℝ) ^ 2) • (1 : selfAdjoint B) : selfAdjoint B) : B) =
        (Φ xsq : B) + (M ^ 2 / (N : ℝ) ^ 2) • (1 : B) - S ^ 2 := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, selfAdjoint.val_smul, Φxsq, S]
      change (Φ xsq : B) - (Φ x : B) ^ 2 + (M ^ 2 / (N : ℝ) ^ 2) • (1 : B) = _
      abel
    rw [heq]
    exact hsub
  have hf_ge := f.property.2.2 _ hcomb
  rw [f.property.1.map_add, f.property.1.map_smul, f.property.2.1, smul_eq_mul, mul_one] at hf_ge
  linarith

omit [PartialOrder A] [StarOrderedRing A] in
/-- A real-linear map preserving squares preserves the Jordan product (by polarization). -/
private lemma jordanMul_of_map_sq {B : Type} [CStarAlgebra B]
    (e : selfAdjoint A →ₗ[ℝ] selfAdjoint B)
    (hsq : ∀ x : selfAdjoint A, (e ⟨(x : A) ^ 2, x.property.pow 2⟩ : B) = (e x : B) ^ 2)
    (x y : selfAdjoint A) :
    e (jordanMul A x y) = jordanMul B (e x) (e y) := by
  apply Subtype.ext
  have hpol_A : jordanMul A x y =
      (2 : ℝ)⁻¹ • (⟨((x + y : selfAdjoint A) : A) ^ 2, (x + y).property.pow 2⟩ -
        ⟨(x : A) ^ 2, x.property.pow 2⟩ - ⟨(y : A) ^ 2, y.property.pow 2⟩) := by
    apply Subtype.ext
    simp only [jordanMul, selfAdjoint.val_smul, AddSubgroup.coe_sub, AddSubgroup.coe_add]
    congr 1
    noncomm_ring
  have hpol_B : jordanMul B (e x) (e y) =
      (2 : ℝ)⁻¹ • (⟨((e x + e y : selfAdjoint B) : B) ^ 2, (e x + e y).property.pow 2⟩ -
        ⟨(e x : B) ^ 2, (e x).property.pow 2⟩ - ⟨(e y : B) ^ 2, (e y).property.pow 2⟩) := by
    apply Subtype.ext
    simp only [jordanMul, selfAdjoint.val_smul, AddSubgroup.coe_sub, AddSubgroup.coe_add]
    congr 1
    noncomm_ring
  rw [hpol_A, hpol_B, map_smul, map_sub, map_sub]
  simp only [selfAdjoint.val_smul, AddSubgroup.coe_sub, hsq, map_add]

omit [PartialOrder A] [StarOrderedRing A] in
/-- A Jordan isomorphism preserves squares. -/
private lemma map_sq_of_isUnitalJordanIso {B : Type} [CStarAlgebra B]
    (e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B) (he : IsUnitalJordanIso e) (x : selfAdjoint A) :
    (e ⟨(x : A) ^ 2, x.property.pow 2⟩ : B) = (e x : B) ^ 2 := by
  have hjA : jordanMul A x x = ⟨(x : A) ^ 2, x.property.pow 2⟩ := by
    apply Subtype.ext
    simp only [jordanMul, selfAdjoint.val_smul]
    rw [← sq, ← two_smul ℝ, smul_smul]
    norm_num
  have hjB : jordanMul B (e x) (e x) = ⟨(e x : B) ^ 2, (e x).property.pow 2⟩ := by
    apply Subtype.ext
    simp only [jordanMul, selfAdjoint.val_smul]
    rw [← sq, ← two_smul ℝ, smul_smul]
    norm_num
  have h := congrArg Subtype.val (he.2 x x)
  rw [hjA, hjB] at h
  exact h

omit [PartialOrder A] [StarOrderedRing A] in
/-- The inverse of a unital Jordan isomorphism is a unital Jordan isomorphism. -/
private lemma isUnitalJordanIso_symm {B : Type} [CStarAlgebra B]
    (e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B) (he : IsUnitalJordanIso e) :
    IsUnitalJordanIso e.symm := by
  refine ⟨?_, fun x y => ?_⟩
  · apply e.injective
    rw [e.apply_symm_apply, he.1]
  · apply e.injective
    rw [e.apply_symm_apply, he.2, e.apply_symm_apply, e.apply_symm_apply]

/-- A unital Jordan isomorphism preserves positivity. -/
private lemma map_nonneg_of_isUnitalJordanIso {B : Type} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B) (he : IsUnitalJordanIso e)
    (x : selfAdjoint A) (hx : 0 ≤ (x : A)) : 0 ≤ (e x : B) := by
  let s : selfAdjoint A := ⟨CFC.sqrt (x : A), (CFC.sqrt_nonneg (x : A)).isSelfAdjoint⟩
  have hsq : x = ⟨(s : A) ^ 2, s.property.pow 2⟩ := by
    apply Subtype.ext
    change (x : A) = CFC.sqrt (x : A) ^ 2
    rw [sq, CFC.sqrt_mul_sqrt_self (x : A) hx]
  rw [hsq, map_sq_of_isUnitalJordanIso e he s, sq]
  have : (e s : B) * (e s : B) = star (e s : B) * (e s : B) := by
    rw [(e s).property.star_eq]
  rw [this]
  exact star_mul_self_nonneg (e s : B)

end Helpers

end OMA.P_mo_369276_c2

theorem OMA.solution : type_of% @OMA.S_mo_369276_c2.main := by
  intro A B _ _ _ _ _ _
  open OMA.S_mo_369276_c2 OMA.P_mo_369276_c2 in
  constructor
  · -- Direction 1: Unital Jordan isomorphism → affine weak-* homeomorphism of state spaces
    intro e he
    have he_symm := isUnitalJordanIso_symm e he
    let toFun : States B → States A := fun f =>
      ⟨fun x => f.val (e x),
        ⟨⟨fun x y => by show f.val (e (x + y)) = f.val (e x) + f.val (e y); rw [map_add, f.property.1.map_add],
          fun c x => by show f.val (e (c • x)) = c • f.val (e x); rw [map_smul, f.property.1.map_smul]⟩,
         by show f.val (e 1) = 1; rw [he.1, f.property.2.1],
         fun x hx => f.property.2.2 (e x) (map_nonneg_of_isUnitalJordanIso e he x hx)⟩⟩
    let invFun : States A → States B := fun g =>
      ⟨fun y => g.val (e.symm y),
        ⟨⟨fun x y => by show g.val (e.symm (x + y)) = g.val (e.symm x) + g.val (e.symm y); rw [map_add, g.property.1.map_add],
          fun c x => by show g.val (e.symm (c • x)) = c • g.val (e.symm x); rw [map_smul, g.property.1.map_smul]⟩,
         by show g.val (e.symm 1) = 1; rw [he_symm.1, g.property.2.1],
         fun y hy => g.property.2.2 (e.symm y) (map_nonneg_of_isUnitalJordanIso e.symm he_symm y hy)⟩⟩
    have hcont_to : Continuous toFun :=
      continuous_induced_rng.mpr
        (continuous_pi fun x => (continuous_apply (e x)).comp continuous_induced_dom)
    have hcont_inv : Continuous invFun :=
      continuous_induced_rng.mpr
        (continuous_pi fun y => (continuous_apply (e.symm y)).comp continuous_induced_dom)
    let h : States B ≃ₜ States A :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun f => Subtype.ext (funext fun y => by simp [toFun, invFun])
        right_inv := fun g => Subtype.ext (funext fun x => by simp [toFun, invFun])
        continuous_toFun := hcont_to
        continuous_invFun := hcont_inv }
    refine ⟨h, ?_, fun f x => rfl⟩
    intro f g fg t ht0 ht1 hfg x
    exact hfg (e x)
  · -- Direction 2: Affine weak-* homeomorphism → unique unital Jordan isomorphism
    intro h haff
    have haff_symm : IsAffineStateMap h.symm := by
      intro f g fg t ht0 ht1 hfg y
      have hconv_mem : (fun z => t * (h.symm f).val z + (1 - t) * (h.symm g).val z) ∈ stateSet B := by
        have hcv := convex_stateSet (h.symm f).property (h.symm g).property ht0 (sub_nonneg.mpr ht1)
          (by ring : t + (1 - t) = 1)
        exact hcv
      let w : States B := ⟨fun z => t * (h.symm f).val z + (1 - t) * (h.symm g).val z, hconv_mem⟩
      have hhw : h w = fg := by
        apply Subtype.ext
        funext x
        have := haff (h.symm f) (h.symm g) w t ht0 ht1 (fun _ => rfl) x
        simp only [Homeomorph.apply_symm_apply] at this
        rw [this, hfg x]
      have hw_eq : h.symm fg = w := by
        rw [← hhw, h.symm_apply_apply]
      rw [hw_eq]
    have hex_e : ∀ x : selfAdjoint A, ∃ y : selfAdjoint B, ∀ f : States B, f.val y = (h f).val x := by
      intro x
      exact exists_selfAdjoint_of_affine_continuous (fun f : States B => (h f).val x)
        ((continuous_apply x).comp (continuous_subtype_val.comp h.continuous))
        (fun f g fg t ht0 ht1 hfg => haff f g fg t ht0 ht1 hfg x)
    have hex_inv : ∀ y : selfAdjoint B, ∃ x : selfAdjoint A, ∀ g : States A, g.val x = (h.symm g).val y := by
      intro y
      exact exists_selfAdjoint_of_affine_continuous (fun g : States A => (h.symm g).val y)
        ((continuous_apply y).comp (continuous_subtype_val.comp h.symm.continuous))
        (fun f g fg t ht0 ht1 hfg => haff_symm f g fg t ht0 ht1 hfg y)
    choose e_fun he_fun using hex_e
    choose e_inv he_inv using hex_inv
    let e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B :=
      { toFun := e_fun
        invFun := e_inv
        map_add' := fun x₁ x₂ => eq_of_forall_state_eq fun f => by
          rw [he_fun, f.property.1.map_add, he_fun, he_fun, (h f).property.1.map_add]
        map_smul' := fun c x => eq_of_forall_state_eq fun f => by
          rw [he_fun, f.property.1.map_smul, he_fun, (h f).property.1.map_smul]
          rfl
        left_inv := fun x => eq_of_forall_state_eq fun g => by
          rw [he_inv, he_fun, h.apply_symm_apply]
        right_inv := fun y => eq_of_forall_state_eq fun f => by
          rw [he_fun, he_inv, h.symm_apply_apply] }
    have he1 : e 1 = 1 := eq_of_forall_state_eq fun f => by
      change f.val (e_fun 1) = f.val 1
      rw [he_fun, (h f).property.2.1, f.property.2.1]
    have he_inv1 : e.symm 1 = 1 := eq_of_forall_state_eq fun g => by
      change g.val (e_inv 1) = g.val 1
      rw [he_inv, (h.symm g).property.2.1, g.property.2.1]
    have he_pos : ∀ x : selfAdjoint A, 0 ≤ (x : A) → 0 ≤ (e x : B) := by
      intro x hx
      rw [nonneg_iff_forall_state_nonneg]
      intro f
      change 0 ≤ f.val (e_fun x)
      rw [he_fun]
      exact (h f).property.2.2 x hx
    have he_inv_pos : ∀ y : selfAdjoint B, 0 ≤ (y : B) → 0 ≤ (e.symm y : A) := by
      intro y hy
      rw [nonneg_iff_forall_state_nonneg]
      intro g
      change 0 ≤ g.val (e_inv y)
      rw [he_inv]
      exact (h.symm g).property.2.2 y hy
    have he_sq : ∀ x : selfAdjoint A, (e ⟨(x : A) ^ 2, x.property.pow 2⟩ : B) = (e x : B) ^ 2 := by
      intro x
      have hle1 : (e x : B) ^ 2 ≤ (e ⟨(x : A) ^ 2, x.property.pow 2⟩ : B) :=
        kadison_schwarz e.toLinearMap he1 he_pos x
      have hle2_A : (x : A) ^ 2 ≤ (e.symm ⟨(e x : B) ^ 2, (e x).property.pow 2⟩ : A) := by
        have := kadison_schwarz e.symm.toLinearMap he_inv1 he_inv_pos (e x)
        simpa using this
      have hle2 : (e ⟨(x : A) ^ 2, x.property.pow 2⟩ : B) ≤ (e x : B) ^ 2 := by
        have hdiff_A : 0 ≤ ((e.symm ⟨(e x : B) ^ 2, (e x).property.pow 2⟩ -
            ⟨(x : A) ^ 2, x.property.pow 2⟩ : selfAdjoint A) : A) :=
          sub_nonneg.mpr hle2_A
        have hdiff_B := he_pos _ hdiff_A
        rw [map_sub, e.apply_symm_apply] at hdiff_B
        exact sub_nonneg.mp hdiff_B
      exact le_antisymm hle2 hle1
    have he_iso : IsUnitalJordanIso e :=
      ⟨he1, fun x y => jordanMul_of_map_sq e.toLinearMap he_sq x y⟩
    refine ⟨e, ⟨he_iso, fun f x => (he_fun x f).symm⟩, ?_⟩
    intro e' ⟨_, he'_pull⟩
    ext x
    have := eq_of_forall_state_eq fun f : States B => (he'_pull f x).symm.trans (he_fun x f).symm
    exact congrArg Subtype.val this
