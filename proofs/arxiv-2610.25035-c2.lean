import OMAStatements.S_arxiv_2610_25035_c2
import Mathlib

/-!
Proof of arxiv-2610.25035-c2. The theorem is due to Jian Ge, Mijia Lai and Yuntian Zhu, arXiv 2610.25035, Section 3.

Argument. Extend the tensor to `H` on the punctured space, homogeneous of degree `-1`; the Codazzi equation makes `H`
the derivative of a support map `F` which is constant along rays. Take a point `p` where the kernel of `H` has minimal
dimension. Near `p` the kernel field is a smooth vector field `K`, and `F (x + t K(x)) = F x`. Differentiating in `x`
gives `H (p + t k) (1 + t C) = H p`, so the rank cannot drop along the line, the line never leaves the region of maximal
rank, and `F` is constant on a whole great circle (this continuation replaces the use of Sard's theorem in the paper).
Since `m ≥ 3` and `H` is saddle, such a circle exists. After subtracting a linear function, the support function and its
gradient vanish on the plane of the circle; its restriction to any parallel plane is a saddle function that tends to zero
at infinity, so it vanishes by the maximum principle (this replaces the use of the theorem of Stokes in the paper).
-/

open Set Filter Topology Metric Module
open scoped RealInnerProductSpace

namespace SaddleCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The data on the punctured space: a map `F` with symmetric derivative `H`, `H x x = 0`, `H` saddle. -/
structure Core (F : E → E) (H : E → E →L[ℝ] E) : Prop where
  der : ∀ x, x ≠ 0 → HasFDerivAt F (H x) x
  smooth : ContDiffOn ℝ 1 H {0}ᶜ
  symm : ∀ x, x ≠ 0 → ∀ u v, ⟪H x u, v⟫ = ⟪u, H x v⟫
  rad : ∀ x, x ≠ 0 → H x x = 0
  saddle : ∀ x, x ≠ 0 → ∀ u v, ⟪H x u, u⟫ * ⟪H x v, v⟫ ≤ ⟪H x u, v⟫ ^ 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma ne_nhds {x : E} (hx : x ≠ 0) : ({0}ᶜ : Set E) ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx

lemma Core.cda {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 H x := h.smooth.contDiffAt (ne_nhds hx)

lemma Core.derH {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {x : E} (hx : x ≠ 0) :
    HasFDerivAt H (fderiv ℝ H x) x := ((h.cda hx).differentiableAt (by norm_num)).hasFDerivAt

lemma Core.T_symm {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {x : E} (hx : x ≠ 0) (u v : E) :
    fderiv ℝ H x u v = fderiv ℝ H x v u := by
  refine second_derivative_symmetric_of_eventually (f := F) (f' := H) ?_ (h.derH hx) u v
  filter_upwards [ne_nhds hx] with y hy using h.der y hy

lemma Core.T_adj {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {x : E} (hx : x ≠ 0) (w u v : E) :
    ⟪fderiv ℝ H x w u, v⟫ = ⟪u, fderiv ℝ H x w v⟫ := by
  have h1 : HasFDerivAt (fun y => ⟪H y u, v⟫) _ x :=
    ((h.derH hx).clm_apply (hasFDerivAt_const u x)).inner ℝ (hasFDerivAt_const v x)
  have h2 : HasFDerivAt (fun y => ⟪u, H y v⟫) _ x :=
    (hasFDerivAt_const u x).inner ℝ ((h.derH hx).clm_apply (hasFDerivAt_const v x))
  have h3 : (fun y => ⟪H y u, v⟫) =ᶠ[𝓝 x] (fun y => ⟪u, H y v⟫) := by
    filter_upwards [ne_nhds hx] with y hy using h.symm y hy u v
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 := congrArg (fun L => L w) h4
  simpa using h5

/-- `F` is constant along open rays. -/
lemma F_smul_raw {F : E → E} {H : E → E →L[ℝ] E} (der : ∀ x, x ≠ 0 → HasFDerivAt F (H x) x)
    (rad : ∀ x, x ≠ 0 → H x x = 0) {x : E} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) : F (t • x) = F x := by
  have hd : ∀ s ∈ Ioi (0:ℝ), HasDerivAt (fun s : ℝ => F (s • x)) 0 s := by
    intro s hs
    have hs' : s ≠ 0 := ne_of_gt hs
    have h1 := (der (s • x) (smul_ne_zero hs' hx)).comp_hasDerivAt s ((hasDerivAt_id s).smul_const x)
    have h2 : H (s • x) x = 0 := by
      have := rad (s • x) (smul_ne_zero hs' hx)
      rw [map_smul] at this
      exact (smul_eq_zero.mp this).resolve_left hs'
    have h3 : H (s • x) ((1:ℝ) • x) = 0 := by rw [one_smul, h2]
    have h4 : HasDerivAt (fun s : ℝ => F (s • x)) (H (s • x) ((1:ℝ) • x)) s := h1
    rwa [h3] at h4
  have := isOpen_Ioi.is_const_of_deriv_eq_zero (isPreconnected_Ioi)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
    (show t ∈ Ioi (0:ℝ) from ht) (show (1:ℝ) ∈ Ioi (0:ℝ) from mem_Ioi.mpr one_pos)
  simpa using this

lemma H_smul_raw {F : E → E} {H : E → E →L[ℝ] E} (der : ∀ x, x ≠ 0 → HasFDerivAt F (H x) x)
    (rad : ∀ x, x ≠ 0 → H x x = 0) {x : E} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) : t • H (t • x) = H x := by
  have h1 : HasFDerivAt (fun y => F (t • y)) ((H (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
    (der (t • x) (smul_ne_zero ht.ne' hx)).comp x ((hasFDerivAt_id x).const_smul t)
  have h2 : (fun y => F (t • y)) =ᶠ[𝓝 x] F := by
    filter_upwards [ne_nhds hx] with y hy using F_smul_raw der rad hy ht
  have h3 := h1.unique ((der x hx).congr_of_eventuallyEq h2)
  rw [← h3]; ext v; simp

lemma Core.F_smul {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {x : E} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) : F (t • x) = F x := F_smul_raw h.der h.rad hx ht

lemma Core.H_smul {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {x : E} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) : t • H (t • x) = H x := H_smul_raw h.der h.rad hx ht

/-- the saddle inequality for orthonormal tangent pairs gives it for all pairs -/
lemma gram {S : E →L[ℝ] E} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) {x : E} (hx : ‖x‖ = 1) (hSx : S x = 0)
    (hsad : ∀ X Y : E, ⟪x, X⟫ = 0 → ⟪x, Y⟫ = 0 → ‖X‖ = 1 → ‖Y‖ = 1 → ⟪X, Y⟫ = 0 →
      ⟪S X, X⟫ * ⟪S Y, Y⟫ - ⟪S X, Y⟫ * ⟪S Y, X⟫ ≤ 0) (u v : E) :
    ⟪S u, u⟫ * ⟪S v, v⟫ ≤ ⟪S u, v⟫ ^ 2 := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have tang : ∀ u v : E, ⟪x, u⟫ = 0 → ⟪x, v⟫ = 0 → ⟪S u, u⟫ * ⟪S v, v⟫ ≤ ⟪S u, v⟫ ^ 2 := by
    intro u v hu hv
    by_cases hu0 : u = 0
    · simp [hu0]
    have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    obtain ⟨a, ha'⟩ : ∃ a, a = ‖u‖ := ⟨_, rfl⟩
    rw [← ha'] at ha
    obtain ⟨X, hX⟩ : ∃ X, X = a⁻¹ • u := ⟨_, rfl⟩
    have huX : u = a • X := by rw [hX, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have hX1 : ‖X‖ = 1 := by
      rw [hX, norm_smul, ← ha', Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ha.ne']
    have hXX : ⟪X, X⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hX1]; norm_num
    have hxX : ⟪x, X⟫ = 0 := by rw [hX, inner_smul_right, hu, mul_zero]
    obtain ⟨β, hβ⟩ : ∃ β, β = ⟪X, v⟫ := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = v - β • X := ⟨_, rfl⟩
    have hvw : v = β • X + w := by rw [hw]; abel
    by_cases hw0 : w = 0
    · rw [hvw, hw0, add_zero, huX]
      simp only [map_smul, inner_smul_left, inner_smul_right]
      apply le_of_eq
      simp
      ring
    have hc : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    obtain ⟨c, hc'⟩ : ∃ c, c = ‖w‖ := ⟨_, rfl⟩
    rw [← hc'] at hc
    obtain ⟨Y, hY⟩ : ∃ Y, Y = c⁻¹ • w := ⟨_, rfl⟩
    have hwY : w = c • Y := by rw [hY, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have hY1 : ‖Y‖ = 1 := by
      rw [hY, norm_smul, ← hc', Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hc.ne']
    have hxY : ⟪x, Y⟫ = 0 := by
      rw [hY, hw, inner_smul_right, inner_sub_right, inner_smul_right, hv, hxX]; simp
    have hXY : ⟪X, Y⟫ = 0 := by
      rw [hY, hw, inner_smul_right, inner_sub_right, inner_smul_right, hXX, hβ]; simp
    have key := hsad X Y hxX hxY hX1 hY1 hXY
    have hs : ⟪S Y, X⟫ = ⟪S X, Y⟫ := by rw [hS, real_inner_comm]
    rw [hs] at key
    rw [hvw, hwY, huX]
    simp only [map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hs, conj_trivial]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg c)) (neg_nonneg.mpr key)]
  have hdec : ∀ u : E, ∃ α : ℝ, ∃ X : E, ⟪x, X⟫ = 0 ∧ u = α • x + X := fun u =>
    ⟨⟪x, u⟫, u - ⟪x, u⟫ • x, by rw [inner_sub_right, inner_smul_right, hxx]; ring, by abel⟩
  obtain ⟨α, X, hX, rfl⟩ := hdec u
  obtain ⟨β, Y, hY, rfl⟩ := hdec v
  have hn : ∀ u, ⟪S u, x⟫ = 0 := fun u => by rw [hS, hSx, inner_zero_right]
  have := tang X Y hX hY
  simpa [map_add, hSx, inner_add_right, inner_smul_right, hn] using this

lemma Core.mk' {F : E → E} {H : E → E →L[ℝ] E}
    (der : ∀ x, x ≠ 0 → HasFDerivAt F (H x) x) (smooth : ContDiffOn ℝ 1 H {0}ᶜ)
    (symm : ∀ x, x ≠ 0 → ∀ u v, ⟪H x u, v⟫ = ⟪u, H x v⟫) (rad : ∀ x, x ≠ 0 → H x x = 0)
    (hsad : ∀ x : E, ‖x‖ = 1 → ∀ X Y : E, ⟪x, X⟫ = 0 → ⟪x, Y⟫ = 0 → ‖X‖ = 1 → ‖Y‖ = 1 → ⟪X, Y⟫ = 0 →
      ⟪H x X, X⟫ * ⟪H x Y, Y⟫ - ⟪H x X, Y⟫ * ⟪H x Y, X⟫ ≤ 0) : Core F H where
  der := der
  smooth := smooth
  symm := symm
  rad := rad
  saddle := by
    intro x hx u v
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
    have h0 : ‖x‖⁻¹ • x ≠ 0 := smul_ne_zero (by positivity) hx
    have h2 := gram (symm _ h0) h1 (rad _ h0) (hsad _ h1) u v
    have h3 := H_smul_raw der rad hx (inv_pos.mpr hn)
    rw [← h3]
    simp only [ContinuousLinearMap.smul_apply, inner_smul_left, conj_trivial]
    have h4 : 0 ≤ (‖x‖⁻¹) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]

/-- linear algebra: `S D = T`, both symmetric, rank of `S` at most that of `T`: same kernel. -/
lemma ker_eq_of_comp {S T D : E →L[ℝ] E} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫)
    (hT : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫) (hD : S.comp D = T)
    (hr : finrank ℝ (LinearMap.range (S : E →ₗ[ℝ] E)) ≤ finrank ℝ (LinearMap.range (T : E →ₗ[ℝ] E))) :
    LinearMap.ker (S : E →ₗ[ℝ] E) = LinearMap.ker (T : E →ₗ[ℝ] E) := by
  have h1 : LinearMap.range (T : E →ₗ[ℝ] E) ≤ LinearMap.range (S : E →ₗ[ℝ] E) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨D v, by rw [← hD]; rfl⟩
  have h2 := Submodule.eq_of_le_of_finrank_le h1 hr
  have s1 : LinearMap.IsSymmetric (S : E →ₗ[ℝ] E) := hS
  have s2 : LinearMap.IsSymmetric (T : E →ₗ[ℝ] E) := hT
  rw [← s1.orthogonal_range, ← s2.orthogonal_range, h2]

lemma isUnit_add_proj {S : E →L[ℝ] E} (hS : ∀ u v, ⟪S u, v⟫ = ⟪u, S v⟫) {V : Submodule ℝ E}
    (hV : LinearMap.ker (S : E →ₗ[ℝ] E) = V) : IsUnit (S + V.starProjection) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (S + V.starProjection) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : S z = - V.starProjection z := by
      have : S z + V.starProjection z = 0 := hz
      exact eq_neg_of_add_eq_zero_left this
    have hk : ∀ w ∈ V, S w = 0 := by
      intro w hw; rw [← hV] at hw; exact hw
    have h1 : ⟪S z, S z⟫ = 0 := by
      have h2 : S (S z) = 0 := by
        rw [hz', map_neg, hk _ (V.starProjection_apply_mem z), neg_zero]
      rw [hS, h2, inner_zero_right]
    have h3 : S z = 0 := inner_self_eq_zero.mp h1
    have h4 : z ∈ V := by rw [← hV]; exact h3
    have h5 : V.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr h4
    rw [h5, h3] at hz'
    simpa using hz'.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := ((S + V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E))).mp hinj⟩

/-- the field of kernel vectors extending `k` -/
noncomputable def KK (H : E → E →L[ℝ] E) (V : Submodule ℝ E) (k : E) (x : E) : E :=
  Ring.inverse (H x + V.starProjection) k

def UU (H : E → E →L[ℝ] E) (V : Submodule ℝ E) : Set E :=
  {x | x ≠ 0 ∧ IsUnit (H x + V.starProjection)}

lemma KK_spec {H : E → E →L[ℝ] E} {V : Submodule ℝ E} {x : E} (hx : x ∈ UU H V) (k : E) :
    H x (KK H V k x) + V.starProjection (KK H V k x) = k := by
  have := Ring.mul_inverse_cancel _ hx.2
  have h2 := congrArg (fun L : E →L[ℝ] E => L k) this
  simpa [KK] using h2

lemma KK_unique {H : E → E →L[ℝ] E} {V : Submodule ℝ E} {x : E} (hx : x ∈ UU H V) {k z : E}
    (hz : H x z + V.starProjection z = k) : KK H V k x = z := by
  have := Ring.inverse_mul_cancel _ hx.2
  have h2 := congrArg (fun L : E →L[ℝ] E => L z) this
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply, hz,
    ContinuousLinearMap.one_apply] at h2
  exact h2

lemma KK_ker {H : E → E →L[ℝ] E} {V : Submodule ℝ E} {x : E} (hx : x ∈ UU H V)
    (hr : finrank ℝ V ≤ finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E))) {k : E} (hk : k ∈ V) :
    H x (KK H V k x) = 0 := by
  set N := LinearMap.ker (H x : E →ₗ[ℝ] E) with hN
  have hinj0 : Function.Injective (H x + V.starProjection) :=
    ((ContinuousLinearMap.isUnit_iff_bijective).mp hx.2).1
  let L : N →ₗ[ℝ] V := (V.orthogonalProjectionOnto : E →ₗ[ℝ] V).comp N.subtype
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz1 : H x z = 0 := z.2
    have hz2 : V.starProjection (z : E) = 0 := by
      have := congrArg (fun q : V => (q : E)) hz
      simpa [L] using this
    have : (H x + V.starProjection) (z : E) = 0 := by simp [hz1, hz2]
    have h0 := hinj0 (this.trans (map_zero _).symm)
    exact Subtype.ext h0
  have hfr : finrank ℝ N = finrank ℝ V := le_antisymm (LinearMap.finrank_le_finrank_of_injective hL) hr
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hL
  obtain ⟨z, hz⟩ := hsurj ⟨k, hk⟩
  have hz1 : H x z = 0 := z.2
  have hz2 : V.starProjection (z : E) = k := by
    have := congrArg (fun q : V => (q : E)) hz
    simpa [L] using this
  rw [KK_unique hx (z := (z : E)) (by rw [hz1, hz2, zero_add]), hz1]

lemma UU_open {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) (V : Submodule ℝ E) :
    IsOpen (UU H V) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : ContinuousAt (fun y => H y + V.starProjection) x :=
    (h.cda hx.1).continuousAt.add continuousAt_const
  filter_upwards [ne_nhds hx.1, h1 (Units.isOpen.mem_nhds hx.2)] with y h2 h3 using ⟨h2, h3⟩

lemma inv_cda {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {V : Submodule ℝ E} {x : E}
    (hx : x ∈ UU H V) : ContDiffAt ℝ 1 (fun y => Ring.inverse (H y + V.starProjection)) x := by
  obtain ⟨u, hu⟩ := hx.2
  have h1 := contDiffAt_ringInverse (n := 1) ℝ u
  rw [hu] at h1
  exact h1.comp x ((h.cda hx.1).add contDiffAt_const)

lemma KK_cda {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {V : Submodule ℝ E} {x : E}
    (hx : x ∈ UU H V) (k : E) : ContDiffAt ℝ 1 (KK H V k) x :=
  (inv_cda h hx).clm_apply contDiffAt_const

lemma KK_der {F : E → E} {H : E → E →L[ℝ] E} (h : Core F H) {V : Submodule ℝ E} {x : E}
    (hx : x ∈ UU H V) (k : E) : HasFDerivAt (KK H V k) (fderiv ℝ (KK H V k) x) x :=
  ((KK_cda h hx k).differentiableAt (by norm_num)).hasFDerivAt

section leaf
variable {F : E → E} {H : E → E →L[ℝ] E} {V : Submodule ℝ E}

lemma KK_rel1 (h : Core F H)
    (hmin : ∀ x, x ≠ 0 → finrank ℝ V ≤ finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E)))
    {x : E} (hx : x ∈ UU H V) {k : E} (hk : k ∈ V) (w : E) :
    fderiv ℝ H x w (KK H V k x) + H x (fderiv ℝ (KK H V k) x w) = 0 := by
  have h1 := (h.derH hx.1).clm_apply (KK_der h hx k)
  have h2 : (fun y => H y (KK H V k y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(UU_open h V).mem_nhds hx] with y hy using KK_ker hy (hmin y hy.1) hk
  have h3 := h1.unique ((hasFDerivAt_const (0:E) x).congr_of_eventuallyEq h2)
  have h4 := congrArg (fun L : E →L[ℝ] E => L w) h3
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply] at h4
  rw [add_comm]; exact h4

lemma KK_rel2 (h : Core F H) {x : E} (hx : x ∈ UU H V) (k : E) (w : E) :
    fderiv ℝ (KK H V k) x w =
      - Ring.inverse (H x + V.starProjection) (fderiv ℝ H x w (KK H V k x)) := by
  have h1 := ((h.derH hx.1).clm_apply (KK_der h hx k)).add
    (V.starProjection.hasFDerivAt.comp x (KK_der h hx k))
  have h2 : (fun y => H y (KK H V k y)) + (V.starProjection ∘ KK H V k) =ᶠ[𝓝 x] fun _ => k := by
    filter_upwards [(UU_open h V).mem_nhds hx] with y hy using KK_spec hy k
  have h3 := h1.unique ((hasFDerivAt_const k x).congr_of_eventuallyEq h2)
  have h4 := congrArg (fun L : E →L[ℝ] E => L w) h3
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply] at h4
  have h5 : (H x + V.starProjection) (fderiv ℝ (KK H V k) x w)
      = - (fderiv ℝ H x w (KK H V k x)) := by
    rw [ContinuousLinearMap.add_apply, eq_neg_iff_add_eq_zero, ← h4]; abel
  have h6 := Ring.inverse_mul_cancel _ hx.2
  have h7 := congrArg (fun L : E →L[ℝ] E => L (fderiv ℝ (KK H V k) x w)) h6
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, h5,
    map_neg] at h7
  exact h7.symm

lemma T_KK (h : Core F H)
    (hmin : ∀ x, x ≠ 0 → finrank ℝ V ≤ finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E)))
    {x : E} (hx : x ∈ UU H V) {k : E} (hk : k ∈ V) :
    fderiv ℝ H x (KK H V k x) (KK H V k x) = 0 := by
  apply ext_inner_left ℝ
  intro w
  rw [inner_zero_right, ← h.T_adj hx.1, h.T_symm hx.1,
    eq_neg_of_add_eq_zero_left (KK_rel1 h hmin hx hk w), inner_neg_left, h.symm x hx.1,
    KK_ker hx (hmin x hx.1) hk, inner_zero_right, neg_zero]

/-- the leaves are straight, and `F` is constant along them -/
lemma straight (h : Core F H)
    (hmin : ∀ x, x ≠ 0 → finrank ℝ V ≤ finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E)))
    {k : E} (hk : k ∈ V) {x₀ κ : E} (hκ : KK H V k x₀ = κ) {t₀ : ℝ} 
    (hU : ∀ s ∈ Icc (0:ℝ) t₀, x₀ + s • κ ∈ UU H V) :
    ∀ s ∈ Icc (0:ℝ) t₀, F (x₀ + s • κ) = F x₀ := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • κ) κ s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const κ).const_add x₀
  have hγc : ∀ s : ℝ, ContinuousAt (fun s : ℝ => x₀ + s • κ) s := fun s => (hγ s).continuousAt
  have hy : ∀ s ∈ Icc (0:ℝ) t₀, HasDerivAt (fun s : ℝ => KK H V k (x₀ + s • κ) - κ)
      (Ring.inverse (H (x₀ + s • κ) + V.starProjection)
        (fderiv ℝ H (x₀ + s • κ) (KK H V k (x₀ + s • κ)) (KK H V k (x₀ + s • κ) - κ))) s := by
    intro s hs
    have h1 := ((KK_der h (hU s hs) k).comp_hasDerivAt s (hγ s)).sub_const κ
    rw [KK_rel2 h (hU s hs)] at h1
    have h2 : fderiv ℝ H (x₀ + s • κ) (KK H V k (x₀ + s • κ)) (KK H V k (x₀ + s • κ) - κ)
        = - fderiv ℝ H (x₀ + s • κ) κ (KK H V k (x₀ + s • κ)) := by
      rw [map_sub, T_KK h hmin (hU s hs) hk, zero_sub, h.T_symm (hU s hs).1]
    rw [h2, map_neg]
    exact h1
  have hcont : ContinuousOn (fun s : ℝ => ‖Ring.inverse (H (x₀ + s • κ) + V.starProjection)‖ *
      (‖fderiv ℝ H (x₀ + s • κ)‖ * ‖KK H V k (x₀ + s • κ)‖)) (Icc 0 t₀) := by
    intro s hs
    have hx := hU s hs
    have c1 : ContinuousAt (fun s : ℝ => Ring.inverse (H (x₀ + s • κ) + V.starProjection)) s :=
      ContinuousAt.comp (f := fun s : ℝ => x₀ + s • κ)
        (g := fun y => Ring.inverse (H y + V.starProjection)) (inv_cda h hx).continuousAt (hγc s)
    have c2 : ContinuousAt (fun s : ℝ => fderiv ℝ H (x₀ + s • κ)) s :=
      ContinuousAt.comp (f := fun s : ℝ => x₀ + s • κ) (g := fderiv ℝ H)
        ((h.cda hx.1).fderiv_right (m := 0) (by norm_num)).continuousAt (hγc s)
    have c3 : ContinuousAt (fun s : ℝ => KK H V k (x₀ + s • κ)) s :=
      ContinuousAt.comp (f := fun s : ℝ => x₀ + s • κ) (g := KK H V k)
        (KK_cda h hx k).continuousAt (hγc s)
    have c2' : ContinuousAt (fun s : ℝ => ‖fderiv ℝ H (x₀ + s • κ)‖) s :=
      (continuous_norm (E := E →L[ℝ] E →L[ℝ] E)).continuousAt.comp c2
    exact (c1.norm.mul (c2'.mul c3.norm)).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hzero : ∀ s ∈ Icc (0:ℝ) t₀, KK H V k (x₀ + s • κ) - κ = 0 := by
    intro s hs
    have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := C) (ε := 0)
      (f := fun s : ℝ => KK H V k (x₀ + s • κ) - κ)
      (fun s hs => (hy s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hy s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [hκ])
      (by
        intro s hs
        have hs' := Ico_subset_Icc_self hs
        rw [add_zero]
        have b := hC s hs'
        rw [Real.norm_of_nonneg (by positivity)] at b
        calc _ ≤ ‖Ring.inverse (H (x₀ + s • κ) + V.starProjection)‖ *
              (‖fderiv ℝ H (x₀ + s • κ)‖ * ‖KK H V k (x₀ + s • κ)‖ * ‖KK H V k (x₀ + s • κ) - κ‖) := by
                refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
                gcongr
                exact ContinuousLinearMap.le_opNorm₂ _ _ _
          _ = (‖Ring.inverse (H (x₀ + s • κ) + V.starProjection)‖ *
              (‖fderiv ℝ H (x₀ + s • κ)‖ * ‖KK H V k (x₀ + s • κ)‖)) * ‖KK H V k (x₀ + s • κ) - κ‖ := by ring
          _ ≤ _ := by gcongr) s hs
    rw [gronwallBound_ε0_δ0] at this
    exact norm_le_zero_iff.mp this
  have hF : ∀ s ∈ Icc (0:ℝ) t₀, HasDerivAt (fun s : ℝ => F (x₀ + s • κ)) 0 s := by
    intro s hs
    have h1 := (h.der _ (hU s hs).1).comp_hasDerivAt s (hγ s)
    have h2 : H (x₀ + s • κ) κ = 0 := by
      have := KK_ker (hU s hs) (hmin _ (hU s hs).1) hk
      rwa [sub_eq_zero.mp (hzero s hs)] at this
    rw [h2] at h1
    exact h1
  intro s hs
  have := constant_of_has_deriv_right_zero (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hF s (Ico_subset_Icc_self hs)).hasDerivWithinAt) s hs
  simpa using this

/-- differentiating the identity along the leaves -/
lemma transport (h : Core F H)
    (hmin : ∀ x, x ≠ 0 → finrank ℝ V ≤ finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E)))
    {k : E} (hk : k ∈ V) {p : E} (hp : p ∈ UU H V) (hpk : KK H V k p = k) {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ s ∈ Icc (0:ℝ) t, p + s • k ∈ UU H V) :
    (H (p + t • k)).comp (ContinuousLinearMap.id ℝ E + t • fderiv ℝ (KK H V k) p) = H p := by
  have h1 : ∀ᶠ x in 𝓝 p, ∀ s ∈ Icc (0:ℝ) t, x + s • KK H V k x ∈ UU H V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro s hs
    have hc : ContinuousAt (fun z : E × ℝ => z.1 + z.2 • KK H V k z.1) (p, s) := by
      have c3 : ContinuousAt (fun z : E × ℝ => KK H V k z.1) (p, s) :=
        ContinuousAt.comp (f := fun z : E × ℝ => z.1) (g := KK H V k)
          (KK_cda h hp k).continuousAt continuousAt_fst
      exact continuousAt_fst.add (continuousAt_snd.smul c3)
    refine hc.preimage_mem_nhds ((UU_open h V).mem_nhds ?_)
    simpa [hpk] using hU s hs
  have h2 : (fun x => F (x + t • KK H V k x)) =ᶠ[𝓝 p] F := by
    filter_upwards [h1] with x hx
    exact straight h hmin hk rfl hx t ⟨ht, le_refl t⟩
  have h3 : HasFDerivAt (fun x => x + t • KK H V k x)
      (ContinuousLinearMap.id ℝ E + t • fderiv ℝ (KK H V k) p) p :=
    (hasFDerivAt_id p).add ((KK_der h hp k).const_smul t)
  have h4 : HasFDerivAt F (H (p + t • k)) (p + t • KK H V k p) := by
    rw [hpk]; exact h.der _ (hU t ⟨ht, le_refl t⟩).1
  have h5 : HasFDerivAt (fun x => F (x + t • KK H V k x)) _ p := HasFDerivAt.comp p h4 h3
  exact h5.unique ((h.der p hp.1).congr_of_eventuallyEq h2)

end leaf

section quarter
variable {F : E → E} {H : E → E →L[ℝ] E}

lemma range_le_of_ker_le {S T : E →L[ℝ] E}
    (hmin : finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] E)) ≤ finrank ℝ (LinearMap.ker (S : E →ₗ[ℝ] E))) :
    finrank ℝ (LinearMap.range (S : E →ₗ[ℝ] E)) ≤ finrank ℝ (LinearMap.range (T : E →ₗ[ℝ] E)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (S : E →ₗ[ℝ] E)
  have h2 := LinearMap.finrank_range_add_finrank_ker (T : E →ₗ[ℝ] E)
  omega

lemma quarter (h : Core F H) {p k : E} (hp : p ≠ 0)
    (hmin : ∀ x, x ≠ 0 → finrank ℝ (LinearMap.ker (H p : E →ₗ[ℝ] E)) ≤
      finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E)))
    (hk : k ∈ LinearMap.ker (H p : E →ₗ[ℝ] E)) (hne : ∀ t : ℝ, p + t • k ≠ 0) (hk0 : k ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → F (p + t • k) = F p) ∧ F k = F p ∧
      LinearMap.ker (H k : E →ₗ[ℝ] E) = LinearMap.ker (H p : E →ₗ[ℝ] E) := by
  obtain ⟨V, hV⟩ : ∃ V, V = LinearMap.ker (H p : E →ₗ[ℝ] E) := ⟨_, rfl⟩
  rw [← hV] at hmin hk
  have hpU : p ∈ UU H V := ⟨hp, isUnit_add_proj (h.symm p hp) hV.symm⟩
  have hHk : H p k = 0 := by rw [hV] at hk; exact hk
  have hpk : KK H V k p = k := KK_unique hpU (by
    rw [hHk, Submodule.starProjection_eq_self_iff.mpr hk, zero_add])
  have hminr : ∀ x, x ≠ 0 → finrank ℝ (LinearMap.range (H x : E →ₗ[ℝ] E)) ≤
      finrank ℝ (LinearMap.range (H p : E →ₗ[ℝ] E)) := fun x hx =>
    range_le_of_ker_le (by rw [← hV]; exact hmin x hx)
  obtain ⟨C, hC⟩ : ∃ C, C = fderiv ℝ (KK H V k) p := ⟨_, rfl⟩
  have lemA : ∀ t : ℝ, (H (p + t • k)).comp (ContinuousLinearMap.id ℝ E + t • C) = H p →
      p + t • k ∈ UU H V := by
    intro t ht
    refine ⟨hne t, isUnit_add_proj (h.symm _ (hne t)) ?_⟩
    rw [ker_eq_of_comp (h.symm _ (hne t)) (h.symm p hp) ht (hminr _ (hne t)), hV]
  have hγc : Continuous (fun t : ℝ => p + t • k) := by fun_prop
  have hall : ∀ t : ℝ, 0 ≤ t → p + t • k ∈ UU H V := by
    intro T hT
    by_contra hbad
    set B : Set ℝ := {t | t ∈ Icc (0:ℝ) T ∧ p + t • k ∈ (UU H V)ᶜ} with hB
    have hBc : IsClosed B :=
      isClosed_Icc.inter ((UU_open h V).isClosed_compl.preimage hγc)
    have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
    have h1 : sInf B ∈ B := hBc.csInf_mem ⟨T, ⟨hT, le_refl T⟩, hbad⟩ hBb
    set t₁ := sInf B
    have hpos : 0 < t₁ := by
      rcases h1.1.1.lt_or_eq with h2 | h2
      · exact h2
      · exfalso; apply h1.2; rw [← h2]; simpa using hpU
    have hlt : ∀ s, 0 ≤ s → s < t₁ → p + s • k ∈ UU H V := by
      intro s hs hs'
      by_contra hc
      exact notMem_of_lt_csInf hs' hBb ⟨⟨hs, hs'.le.trans h1.1.2⟩, hc⟩
    have hev : ∀ᶠ t in 𝓝[<] t₁,
        (H (p + t • k)).comp (ContinuousLinearMap.id ℝ E + t • C) = H p := by
      filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
      rw [hC]
      exact transport h hmin hk hpU hpk ht.1.le (fun s hs => hlt s hs.1 (hs.2.trans_lt ht.2))
    have hcont : ContinuousAt
        (fun t : ℝ => (H (p + t • k)).comp (ContinuousLinearMap.id ℝ E + t • C)) t₁ := by
      have c1 : ContinuousAt (fun t : ℝ => H (p + t • k)) t₁ :=
        ContinuousAt.comp (f := fun t : ℝ => p + t • k) (g := H)
          (h.cda (hne t₁)).continuousAt hγc.continuousAt
      exact c1.clm_comp (by fun_prop)
    have h3 := tendsto_nhds_unique ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      tendsto_const_nhds
    exact h1.2 (lemA t₁ h3)
  have hF : ∀ t : ℝ, 0 ≤ t → F (p + t • k) = F p := fun t ht =>
    straight h hmin hk hpk (fun s hs => hall s hs.1) t ⟨ht, le_refl t⟩
  have hdc : Continuous (fun s : ℝ => k + s • p) := by fun_prop
  have hre : ∀ s : ℝ, 0 < s → k + s • p = s • (p + s⁻¹ • k) := by
    intro s hs
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_comm]
  refine ⟨hF, ?_, ?_⟩
  · have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), F (k + s • p) = F p := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hre s hs, h.F_smul (hne _) hs, hF _ (inv_nonneg.mpr (le_of_lt hs))]
    have c1 : ContinuousAt (fun s : ℝ => F (k + s • p)) 0 :=
      ContinuousAt.comp (f := fun s : ℝ => k + s • p) (g := F)
        (by simpa using (h.der k hk0).continuousAt) hdc.continuousAt
    have h3 := tendsto_nhds_unique ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      tendsto_const_nhds
    simpa using h3
  · have hev : ∀ᶠ s in 𝓝[>] (0:ℝ),
        (H (k + s • p)).comp (s • ContinuousLinearMap.id ℝ E + C) = H p := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s := hs
      have h1 := transport h hmin hk hpU hpk (inv_nonneg.mpr hs0.le) (fun s hs => hall s hs.1)
      rw [← hC, ← h.H_smul (hne s⁻¹) hs0, ← hre s hs0] at h1
      rw [← h1]
      ext v
      simp [smul_smul, inv_mul_cancel₀ hs0.ne']
    have c1 : ContinuousAt (fun s : ℝ => (H (k + s • p)).comp (s • ContinuousLinearMap.id ℝ E + C)) 0 := by
      have c1 : ContinuousAt (fun s : ℝ => H (k + s • p)) 0 :=
        ContinuousAt.comp (f := fun s : ℝ => k + s • p) (g := H)
          (by simpa using (h.cda hk0).continuousAt) hdc.continuousAt
      exact c1.clm_comp (by fun_prop)
    have h3 := tendsto_nhds_unique ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      tendsto_const_nhds
    simp only [zero_smul, add_zero, zero_add] at h3
    exact ker_eq_of_comp (h.symm k hk0) (h.symm p hp) h3 (hminr k hk0)

lemma plane (h : Core F H) {p k : E} (hp : p ≠ 0)
    (hmin : ∀ x, x ≠ 0 → finrank ℝ (LinearMap.ker (H p : E →ₗ[ℝ] E)) ≤
      finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E)))
    (hk : k ∈ LinearMap.ker (H p : E →ₗ[ℝ] E))
    (hind : ∀ a b : ℝ, a • p + b • k = 0 → a = 0 ∧ b = 0) :
    ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → F (a • p + b • k) = F p := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := (hind 0 1 (by simp)).2
    norm_num at this
  have hpk : p ∈ LinearMap.ker (H p : E →ₗ[ℝ] E) := h.rad p hp
  obtain ⟨a1, b1, c1⟩ := quarter h hp hmin hk (fun t ht => by
    have := (hind 1 t (by simpa using ht)).1; norm_num at this) hk0
  obtain ⟨a2, b2, c2⟩ := quarter h hk0 (k := -p) (by rwa [c1]) (by rw [c1]; exact neg_mem hpk)
    (fun t ht => by
      have := (hind (-t) 1 (by rw [← ht]; module)).2; norm_num at this) (neg_ne_zero.mpr hp)
  obtain ⟨a3, b3, c3⟩ := quarter h (neg_ne_zero.mpr hp) (k := -k) (by rwa [c2, c1])
    (by rw [c2, c1]; exact neg_mem hk)
    (fun t ht => by
      have := (hind (-1) (-t) (by rw [← ht]; module)).1; norm_num at this) (neg_ne_zero.mpr hk0)
  obtain ⟨a4, b4, c4⟩ := quarter h (neg_ne_zero.mpr hk0) (k := p) (by rwa [c3, c2, c1])
    (by rw [c3, c2, c1]; exact hpk)
    (fun t ht => by
      have := (hind t (-1) (by rw [← ht]; module)).2; norm_num at this) hp
  have gen : ∀ q r : E, (∀ t : ℝ, 0 ≤ t → F (q + t • r) = F q) → (∀ t : ℝ, 0 ≤ t → q + t • r ≠ 0) →
      ∀ a b : ℝ, 0 < a → 0 ≤ b → F (a • q + b • r) = F q := by
    intro q r hq hn a b ha hb
    have : a • q + b • r = a • (q + (b / a) • r) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne']
    rw [this, h.F_smul (hn _ (by positivity)) ha, hq _ (by positivity)]
  intro a b hab
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases le_or_gt b 0 with hb | hb
    · have := gen (-p) (-k) a3 (fun t _ ht => by
        have := (hind (-1) (-t) (by rw [← ht]; module)).1; norm_num at this) (-a) (-b)
        (by linarith) (by linarith)
      rw [b2, b1] at this; rw [← this]; congr 1; module
    · have := gen k (-p) a2 (fun t _ ht => by
        have := (hind (-t) 1 (by rw [← ht]; module)).2; norm_num at this) b (-a) hb (by linarith)
      rw [b1] at this; rw [← this]; congr 1; module
  · subst ha
    have hb0 : b ≠ 0 := by simpa using hab
    rcases lt_or_gt_of_ne hb0 with hb | hb
    · have := gen (-k) p a4 (fun t _ ht => by
        have := (hind t (-1) (by rw [← ht]; module)).2; norm_num at this) (-b) 0 (by linarith) le_rfl
      rw [b3, b2, b1] at this; rw [← this]; congr 1; module
    · have := gen k (-p) a2 (fun t _ ht => by
        have := (hind (-t) 1 (by rw [← ht]; module)).2; norm_num at this) b 0 hb le_rfl
      rw [b1] at this; rw [← this]; congr 1; module
  · rcases le_or_gt 0 b with hb | hb
    · exact gen p k a1 (fun t _ ht => by
        have := (hind 1 t (by simpa using ht)).1; norm_num at this) a b ha hb
    · have := gen (-k) p a4 (fun t _ ht => by
        have := (hind t (-1) (by rw [← ht]; module)).2; norm_num at this) (-b) a (by linarith) ha.le
      rw [b3, b2, b1] at this; rw [← this]; congr 1; module

end quarter

lemma second_nonpos {ψ ψ' : ℝ → ℝ} {c : ℝ} (hmax : IsLocalMax ψ 0) (h1 : ∀ t, HasDerivAt ψ (ψ' t) t)
    (h2 : HasDerivAt ψ' c 0) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have hd : deriv ψ = ψ' := funext fun t => (h1 t).deriv
  have h0 : deriv ψ 0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin ψ 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hd, h2.deriv]; exact hc) h0 (h1 0).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), ψ t = ψ 0 := by
    filter_upwards [hmax, hmin] with t a b using le_antisymm a b
  have hev2 : ψ' =ᶠ[𝓝 0] fun _ => 0 := by
    have : deriv ψ =ᶠ[𝓝 0] deriv (fun _ => ψ 0) := Filter.EventuallyEq.deriv hev
    rw [hd] at this
    simpa using this
  have := h2.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hev2)
  linarith

section maxprinciple
variable {F : E → E} {H : E → E →L[ℝ] E}

lemma Core.neg (h : Core F H) : Core (fun x => - F x) (fun x => - H x) where
  der := fun x hx => (h.der x hx).neg
  smooth := h.smooth.neg
  symm := fun x hx u v => by simpa using h.symm x hx u v
  rad := fun x hx => by simpa using h.rad x hx
  saddle := fun x hx u v => by simpa using h.saddle x hx u v

lemma phi_der (h : Core F H) (c : E) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y => ⟪F y - c, y⟫) (innerSL ℝ (F x - c)) x := by
  have h1 := ((h.der x hx).sub_const c).inner ℝ (hasFDerivAt_id x)
  refine h1.congr_fderiv ?_
  ext w
  simp [h.symm x hx, h.rad x hx, inner_sub_left]

lemma vanish (h : Core F H) {c p k : E}
    (hind : ∀ a b : ℝ, a • p + b • k = 0 → a = 0 ∧ b = 0)
    (hpl : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → F (a • p + b • k) = c) {e : E}
    (he : ∀ y ∈ Submodule.span ℝ ({p, k} : Set E), e + y ≠ 0) : ⟪F e - c, e⟫ ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set P := Submodule.span ℝ ({p, k} : Set E) with hP
  set φ : E → ℝ := fun y => ⟪F y - c, y⟫ with hφ
  have hpP : p ∈ P := Submodule.subset_span (by simp)
  have hkP : k ∈ P := Submodule.subset_span (by simp)
  have hFc : ∀ y ∈ P, y ≠ 0 → F y = c := by
    intro y hy hy0
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    apply hpl
    by_contra hab
    push Not at hab
    apply hy0; simp [hab.1, hab.2]
  have hPc : IsClosed (P : Set E) := P.closed_of_finiteDimensional
  have he0 : e ≠ 0 := by simpa using he 0 P.zero_mem
  set a₀ := φ e with ha₀
  have ha : 0 < a₀ := hcon
  have hne : 0 < ‖e‖ := norm_pos_iff.mpr he0
  -- smallness of `F - c` near the unit circle of `P`
  obtain ⟨η, hη⟩ : ∃ η, η = a₀ / (4 * ‖e‖) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hFcont : ContinuousOn F {0}ᶜ := fun x hx => (h.der x hx).continuousAt.continuousWithinAt
  have hWo : IsOpen ({0}ᶜ ∩ F ⁻¹' (ball c η)) :=
    hFcont.isOpen_inter_preimage isOpen_compl_singleton isOpen_ball
  have hK0 : IsCompact ((P : Set E) ∩ sphere 0 1) := (isCompact_sphere 0 1).inter_left hPc
  have hKW : (P : Set E) ∩ sphere 0 1 ⊆ {0}ᶜ ∩ F ⁻¹' (ball c η) := by
    rintro y ⟨hy, hy1⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
    refine ⟨hy0, ?_⟩
    rw [mem_preimage, hFc y hy hy0]; exact mem_ball_self hη0
  obtain ⟨δ, hδ, hδW⟩ := hK0.exists_thickening_subset_open hWo hKW
  obtain ⟨R, hR⟩ : ∃ R, R = ‖e‖ / δ + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRδ : ‖e‖ / R < δ := by
    rw [div_lt_iff₀ hR0, hR, mul_add, mul_div_cancel₀ _ hδ.ne']; linarith
  have hbd : ∀ y ∈ P, ‖y‖ = R → φ (e + y) ≤ a₀ / 4 := by
    intro y hy hyR
    have hz : R⁻¹ • y ∈ (P : Set E) ∩ sphere 0 1 := by
      refine ⟨P.smul_mem _ hy, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, hyR, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hR0.ne']
    have hz0 : R⁻¹ • y ≠ 0 := (hKW hz).1
    have hball : ball (R⁻¹ • y) δ ⊆ {0}ᶜ ∩ F ⁻¹' (ball c η) := fun w hw =>
      hδW (mem_thickening_iff.mpr ⟨_, hz, hw⟩)
    have h1 := (convex_ball (R⁻¹ • y) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := φ) (f' := fun x => innerSL ℝ (F x - c)) (C := η)
      (fun x hx => (phi_der h c (hball hx).1).hasFDerivWithinAt)
      (fun x hx => by
        have := (hball hx).2
        rw [mem_preimage, mem_ball, dist_eq_norm] at this
        change ‖innerSL ℝ (F x - c)‖ ≤ η
        rw [innerSL_apply_norm]
        exact this.le)
      (mem_ball_self hδ) (y := R⁻¹ • y + R⁻¹ • e) (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
        exact hRδ)
    have h2 : φ (R⁻¹ • y) = 0 := by
      simp only [hφ]; rw [hFc _ (P.smul_mem _ hy) hz0, sub_self, inner_zero_left]
    have h3 : φ (R⁻¹ • y + R⁻¹ • e) = R⁻¹ * φ (e + y) := by
      simp only [hφ]
      rw [← smul_add, add_comm y e, h.F_smul (he y hy) (by positivity), inner_smul_right]
    rw [h2, h3, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (show (0:ℝ) ≤ R⁻¹ by positivity), Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (show (0:ℝ) ≤ R⁻¹ by positivity)] at h1
    have h4 : |φ (e + y)| ≤ η * ‖e‖ := by
      have h5 : R⁻¹ * |φ (e + y)| ≤ R⁻¹ * (η * ‖e‖) := by linarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    have h6 : η * ‖e‖ = a₀ / 4 := by rw [hη]; field_simp
    linarith [le_abs_self (φ (e + y))]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = a₀ / (4 * R ^ 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεR : ε * R ^ 2 = a₀ / 4 := by rw [hε]; field_simp
  have hK1 : IsCompact ((P : Set E) ∩ closedBall 0 R) := (isCompact_closedBall 0 R).inter_left hPc
  have hφc : ∀ y ∈ P, ContinuousAt (fun y => φ (e + y)) y := fun y hy =>
    ContinuousAt.comp (f := fun y => e + y) (g := φ) (phi_der h c (he y hy)).continuousAt
      (by fun_prop)
  obtain ⟨y₀, hy₀, hmax⟩ := hK1.exists_isMaxOn ⟨0, P.zero_mem, by simpa using hR0.le⟩
    (f := fun y => φ (e + y) + ε * ‖y‖ ^ 2)
    (fun y hy => ((hφc y hy.1).add (by fun_prop)).continuousWithinAt)
  have hy₀P : y₀ ∈ P := hy₀.1
  have hlt : ‖y₀‖ < R := by
    have hle : ‖y₀‖ ≤ R := by simpa using hy₀.2
    rcases hle.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have h2 := hmax (show (0:E) ∈ (P : Set E) ∩ closedBall 0 R from
        ⟨P.zero_mem, by simpa using hR0.le⟩)
      have h3 := hbd y₀ hy₀P h1
      simp only [mem_setOf_eq, add_zero, norm_zero, h1, hεR] at h2
      have h4 : φ e = a₀ := rfl
      rw [h4] at h2
      norm_num at h2
      linarith
  have hneg : ∀ q ∈ P, ⟪H (e + y₀) q, q⟫ + ε * (2 * ⟪q, q⟫) ≤ 0 := by
    intro q hq
    have hmem : ∀ t : ℝ, y₀ + t • q ∈ P := fun t => P.add_mem hy₀P (P.smul_mem _ hq)
    have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y₀ + t • q) q t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const q).const_add y₀
    have hl2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => e + (y₀ + t • q)) q t := fun t =>
      (hl t).const_add e
    refine second_nonpos (ψ := fun t => φ (e + (y₀ + t • q)) + ε * ‖y₀ + t • q‖ ^ 2)
      (ψ' := fun t => ⟪F (e + (y₀ + t • q)) - c, q⟫ + ε * (2 * ⟪y₀ + t • q, q⟫)) ?_ ?_ ?_
    · have hev : ∀ᶠ t : ℝ in 𝓝 0, y₀ + t • q ∈ ball (0:E) R := by
        apply (hl 0).continuousAt.preimage_mem_nhds
        apply isOpen_ball.mem_nhds
        simpa using hlt
      filter_upwards [hev] with t ht
      have := hmax (show y₀ + t • q ∈ (P : Set E) ∩ closedBall 0 R from
        ⟨hmem t, ball_subset_closedBall ht⟩)
      simpa using this
    · intro t
      have h1 := (phi_der h c (he _ (hmem t))).comp_hasDerivAt t (hl2 t)
      have h2 := ((hl t).norm_sq).const_mul ε
      exact h1.add h2
    · have h1 := (((h.der _ (he _ (hmem 0))).comp_hasDerivAt (0:ℝ) (hl2 0)).sub_const c).inner ℝ
        (hasDerivAt_const (0:ℝ) q)
      have h2 := (((hl 0).inner ℝ (hasDerivAt_const (0:ℝ) q)).const_mul 2).const_mul ε
      exact (h1.add h2).congr_deriv (by simp)
  -- contradiction with the saddle condition
  have hx := he y₀ hy₀P
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := (hind 1 0 (by simp)).1
    norm_num at this
  have npos : ∀ q ∈ P, q ≠ 0 → ⟪H (e + y₀) q, q⟫ < 0 := by
    intro q hq hq0
    have h1 := hneg q hq
    have h2 : 0 < ⟪q, q⟫ := real_inner_self_pos.mpr hq0
    have : 0 < ε * (2 * ⟪q, q⟫) := by positivity
    linarith
  have hpp := npos p hpP hp0
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⟪H (e + y₀) p, k⟫ / ⟪H (e + y₀) p, p⟫ := ⟨_, rfl⟩
  have hv0 : k - τ • p ≠ 0 := by
    intro h0
    have := (hind (-τ) 1 (by rw [← h0]; module)).2
    norm_num at this
  have hvv := npos (k - τ • p) (P.sub_mem hkP (P.smul_mem _ hpP)) hv0
  have hpv : ⟪H (e + y₀) p, k - τ • p⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, hτ, div_mul_cancel₀ _ hpp.ne, sub_self]
  have hs := h.saddle _ hx p (k - τ • p)
  rw [hpv, zero_pow two_ne_zero] at hs
  have := mul_pos_of_neg_of_neg hpp hvv
  linarith

end maxprinciple

section final
variable {F : E → E} {H : E → E →L[ℝ] E}

lemma three {a b c : ℝ} (h1 : a * b ≤ 0) (h2 : a * c ≤ 0) (h3 : b * c ≤ 0) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb, hc⟩ := hcon
  rcases lt_or_gt_of_ne ha with a1 | a1 <;> rcases lt_or_gt_of_ne hb with b1 | b1 <;>
    rcases lt_or_gt_of_ne hc with c1 | c1 <;>
    first
    | exact absurd (mul_pos_of_neg_of_neg a1 b1) (not_lt.mpr h1)
    | exact absurd (mul_pos_of_neg_of_neg a1 c1) (not_lt.mpr h2)
    | exact absurd (mul_pos_of_neg_of_neg b1 c1) (not_lt.mpr h3)
    | exact absurd (mul_pos a1 b1) (not_lt.mpr h1)
    | exact absurd (mul_pos a1 c1) (not_lt.mpr h2)
    | exact absurd (mul_pos b1 c1) (not_lt.mpr h3)

lemma exists_kernel (h : Core F H) (hdim : 4 ≤ finrank ℝ E) {p : E} (hp : p ≠ 0) :
    ∃ k ∈ LinearMap.ker (H p : E →ₗ[ℝ] E), ∀ a b : ℝ, a • p + b • k = 0 → a = 0 ∧ b = 0 := by
  have hs : LinearMap.IsSymmetric (H p : E →ₗ[ℝ] E) := h.symm p hp
  obtain ⟨n, hn⟩ : ∃ n, finrank ℝ E = n := ⟨_, rfl⟩
  let b := hs.eigenvectorBasis hn
  let d := hs.eigenvalues hn
  have hb : ∀ i, H p (b i) = d i • b i := fun i => by
    exact hs.apply_eigenvectorBasis hn i
  have hd : ∀ i j, i ≠ j → d i * d j ≤ 0 := by
    intro i j hij
    have h1 := h.saddle p hp (b i) (b j)
    rw [hb, hb, inner_smul_left, inner_smul_left, inner_smul_left, b.orthonormal.2 hij,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      b.orthonormal.1 j] at h1
    simpa using h1
  have hpair : ∃ i j, i ≠ j ∧ d i = 0 ∧ d j = 0 := by
    have h4 : 4 ≤ n := hn ▸ hdim
    let f : Fin 4 → Fin n := Fin.castLE h4
    have hf : ∀ i j, i ≠ j → f i ≠ f j := fun i j hij hh => hij (Fin.castLE_injective h4 hh)
    have h01 := hf 0 1 (by decide)
    have h02 := hf 0 2 (by decide)
    have h03 := hf 0 3 (by decide)
    have h12 := hf 1 2 (by decide)
    have h13 := hf 1 3 (by decide)
    have h23 := hf 2 3 (by decide)
    rcases three (hd _ _ h01) (hd _ _ h02) (hd _ _ h12) with z | z | z
    · rcases three (hd _ _ h12) (hd _ _ h13) (hd _ _ h23) with w | w | w
      · exact ⟨_, _, h01, z, w⟩
      · exact ⟨_, _, h02, z, w⟩
      · exact ⟨_, _, h03, z, w⟩
    · rcases three (hd _ _ h02) (hd _ _ h03) (hd _ _ h23) with w | w | w
      · exact ⟨_, _, h01, w, z⟩
      · exact ⟨_, _, h12, z, w⟩
      · exact ⟨_, _, h13, z, w⟩
    · rcases three (hd _ _ h01) (hd _ _ h03) (hd _ _ h13) with w | w | w
      · exact ⟨_, _, h02, w, z⟩
      · exact ⟨_, _, h12, w, z⟩
      · exact ⟨_, _, h23, z, w⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hpair
  have hk : ∃ k ∈ LinearMap.ker (H p : E →ₗ[ℝ] E), ∀ α : ℝ, k ≠ α • p := by
    by_contra hcon
    push Not at hcon
    obtain ⟨α, hα⟩ := hcon (b i) (show H p (b i) = 0 by rw [hb, hi, zero_smul])
    obtain ⟨β, hβ⟩ := hcon (b j) (show H p (b j) = 0 by rw [hb, hj, zero_smul])
    have h1 : ⟪b i, b j⟫ = 0 := b.orthonormal.2 hij
    have hi1 := b.orthonormal.1 i
    have hj1 := b.orthonormal.1 j
    rw [hα, hβ, inner_smul_left, inner_smul_right] at h1
    rw [hα] at hi1
    rw [hβ] at hj1
    have hpp : ⟪p, p⟫ ≠ 0 := (real_inner_self_pos.mpr hp).ne'
    rcases mul_eq_zero.mp h1 with h2 | h2
    · have : α = 0 := by simpa using h2
      rw [this] at hi1; simp at hi1
    · have : β = 0 := (mul_eq_zero.mp h2).resolve_right hpp
      rw [this] at hj1; simp at hj1
  obtain ⟨k, hk1, hk2⟩ := hk
  refine ⟨k, hk1, fun a b hab => ?_⟩
  have hb0 : b = 0 := by
    by_contra hb0
    apply hk2 (-(a / b))
    have h1 : b • k = -(a • p) := eq_neg_of_add_eq_zero_right hab
    calc k = b⁻¹ • (b • k) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
      _ = _ := by rw [h1, smul_neg, smul_smul, neg_smul, inv_mul_eq_div]
  subst hb0
  refine ⟨?_, rfl⟩
  simpa [hp] using hab

theorem core_const (h : Core F H) (hdim : 4 ≤ finrank ℝ E) : ∃ c, ∀ x, x ≠ 0 → F x = c := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  classical
  have hex : ∃ n, ∃ x, x ≠ 0 ∧ finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E)) = n := ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨p, hp, hpn⟩ := Nat.find_spec hex
  have hmin : ∀ x, x ≠ 0 → finrank ℝ (LinearMap.ker (H p : E →ₗ[ℝ] E)) ≤
      finrank ℝ (LinearMap.ker (H x : E →ₗ[ℝ] E)) := fun x hx => by
    rw [hpn]; exact Nat.find_min' hex ⟨x, hx, rfl⟩
  obtain ⟨k, hk, hind⟩ := exists_kernel h hdim hp
  have hpl := plane h hp hmin hk hind
  have hφ : ∀ x, x ≠ 0 → ⟪F x - F p, x⟫ = 0 := by
    intro x hx
    by_cases hxP : x ∈ Submodule.span ℝ ({p, k} : Set E)
    · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxP
      rw [hpl a b, sub_self, inner_zero_left]
      by_contra hab
      push Not at hab
      apply hx; simp [hab.1, hab.2]
    · have he : ∀ y ∈ Submodule.span ℝ ({p, k} : Set E), x + y ≠ 0 := by
        intro y hy h0
        apply hxP
        rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem hy
      have h1 := vanish h hind hpl he
      have h2 := vanish h.neg (c := - F p) hind (fun a b hab => by rw [hpl a b hab]) he
      have h3 : ⟪-F x - -F p, x⟫ = - ⟪F x - F p, x⟫ := by
        rw [← inner_neg_left]; congr 1; abel
      rw [h3] at h2
      linarith
  refine ⟨F p, fun x hx => ?_⟩
  have h1 := phi_der h (F p) hx
  have h2 : (fun y => ⟪F y - F p, y⟫) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ne_nhds hx] with y hy using hφ y hy
  have h3 := h1.unique ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq h2)
  have h4 := congrArg (fun L => L (F x - F p)) h3
  simp only [innerSL_apply_apply, ContinuousLinearMap.zero_apply] at h4
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)

end final

section potential

/-- the star-shaped region of `q` -/
def SS (q : E) : Set E := {x | ∃ e : E, 0 < ⟪e, q⟫ ∧ 0 < ⟪e, x⟫}

lemma half_open (e : E) : IsOpen {x : E | 0 < ⟪e, x⟫} := isOpen_lt continuous_const (by fun_prop)

lemma half_convex (e : E) : Convex ℝ {x : E | 0 < ⟪e, x⟫} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq, inner_add_right, inner_smul_right] at *
  rcases ha.lt_or_eq with h1 | h1
  · nlinarith [mul_pos h1 hx, mul_nonneg hb hy.le]
  · rw [← h1] at hab ⊢
    have : b = 1 := by linarith
    rw [this]; linarith

lemma local_potential {H : E → E →L[ℝ] E} (hd : DifferentiableOn ℝ H {0}ᶜ)
    (hsym : ∀ x, x ≠ 0 → ∀ u v, fderiv ℝ H x u v = fderiv ℝ H x v u) (q : E) :
    ∃ F : E → E, ∀ x ∈ SS q, HasFDerivAt F (H x) x := by
  have h1 : ∀ e : E, ∃ G : E → E, G q = 0 ∧ ∀ x, 0 < ⟪e, x⟫ → HasFDerivAt G (H x) x := by
    intro e
    have hn : ∀ x ∈ {x : E | 0 < ⟪e, x⟫}, x ≠ 0 := by
      rintro x hx rfl; simp at hx
    obtain ⟨G, hG⟩ := (half_convex e).exists_forall_hasFDerivAt_of_fderiv_symmetric (half_open e)
      (hd.mono hn) (fun a ha => hsym a (hn a ha))
    exact ⟨fun x => G x - G q, by simp, fun x hx => (hG x hx).sub_const _⟩
  choose G hG0 hG using h1
  have hag : ∀ e e' x : E, 0 < ⟪e, q⟫ → 0 < ⟪e', q⟫ → 0 < ⟪e, x⟫ → 0 < ⟪e', x⟫ → G e x = G e' x := by
    intro e e' x he he' hx hx'
    have hc := ((half_convex e).inter (half_convex e')).isPreconnected
    refine ((half_open e).inter (half_open e')).eqOn_of_fderiv_eq hc
      (fun y hy => (hG e y hy.1).differentiableAt.differentiableWithinAt)
      (fun y hy => (hG e' y hy.2).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hG e y hy.1).fderiv, (hG e' y hy.2).fderiv]) (x := q) ⟨he, he'⟩
      (by rw [hG0, hG0]) ⟨hx, hx'⟩
  classical
  refine ⟨fun x => if hx : x ∈ SS q then G hx.choose x else 0, fun x hx => ?_⟩
  obtain ⟨e, he, hex⟩ := hx
  refine (hG e x hex).congr_of_eventuallyEq ?_
  filter_upwards [(half_open e).mem_nhds hex] with y hy
  have hy' : y ∈ SS q := ⟨e, he, hy⟩
  rw [dif_pos hy']
  exact hag _ _ _ hy'.choose_spec.1 he hy'.choose_spec.2 hy

lemma SS_open (q : E) : IsOpen (SS q) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨e, he, hx⟩
  filter_upwards [(half_open e).mem_nhds hx] with y hy using ⟨e, he, hy⟩

lemma SS_cover {q x : E} (hq : q ≠ 0) (hx : x ≠ 0) : x ∈ SS q ∨ x ∈ SS (-q) := by
  have h1 : 0 < ⟪q, q⟫ := real_inner_self_pos.mpr hq
  have h2 : 0 < ⟪x, x⟫ := real_inner_self_pos.mpr hx
  rcases lt_trichotomy ⟪q, x⟫ 0 with h | h | h
  · right; exact ⟨-q, by simpa using h1, by simpa using h⟩
  · left; refine ⟨q + x, ?_, ?_⟩
    · rw [inner_add_left, real_inner_comm q x, h]; linarith
    · rw [inner_add_left, h]; linarith
  · left; exact ⟨q, h1, h⟩

lemma SS_ne {q x : E} (hx : x ∈ SS q) : x ≠ 0 := by
  rintro rfl
  obtain ⟨e, _, h⟩ := hx
  simp at h

lemma SS_inter {q : E} (hq : q ≠ 0) : SS q ∩ SS (-q) = ((Submodule.span ℝ {q} : Submodule ℝ E) : Set E)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨e, he, hx⟩, ⟨e', he', hx'⟩⟩ hmem
    obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [inner_smul_right] at hx hx'
    rw [inner_neg_right] at he'
    have h1 : 0 < l := by
      by_contra hl; push Not at hl; nlinarith [mul_nonneg (neg_nonneg.mpr hl) he.le]
    nlinarith
  · intro hx
    have key : ∀ q : E, q ≠ 0 → x ∉ (Submodule.span ℝ {q} : Submodule ℝ E) → x ∈ SS q := by
      intro q hq hx
      have hqq : 0 < ⟪q, q⟫ := real_inner_self_pos.mpr hq
      obtain ⟨l, hl⟩ : ∃ l, l = ⟪q, x⟫ / ⟪q, q⟫ := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = x - l • q := ⟨_, rfl⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        apply hx
        rw [sub_eq_zero.mp hy.symm]
        exact Submodule.mem_span_singleton.mpr ⟨l, rfl⟩
      have hyy : 0 < ⟪y, y⟫ := real_inner_self_pos.mpr hy0
      have hqy : ⟪q, y⟫ = 0 := by
        rw [hy, inner_sub_right, inner_smul_right, hl, div_mul_cancel₀ _ hqq.ne', sub_self]
      have hyq : ⟪y, q⟫ = 0 := by rw [real_inner_comm, hqy]
      have hxy : x = l • q + y := by rw [hy]; abel
      obtain ⟨N, hN⟩ : ∃ N, N = (1 + |l| * ⟪q, q⟫) / ⟪y, y⟫ := ⟨_, rfl⟩
      have hN' : N * ⟪y, y⟫ = 1 + |l| * ⟪q, q⟫ := by rw [hN, div_mul_cancel₀ _ hyy.ne']
      refine ⟨q + N • y, ?_, ?_⟩
      · rw [inner_add_left, inner_smul_left, hyq]; simpa using hqq
      · rw [hxy]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
          hqy, hyq, hN']
        nlinarith [neg_abs_le l]
    refine ⟨key q hq hx, key (-q) (neg_ne_zero.mpr hq) ?_⟩
    intro h
    apply hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    exact Submodule.mem_span_singleton.mpr ⟨-a, by rw [← ha]; simp⟩

theorem exists_potential (hdim : 3 ≤ finrank ℝ E) {H : E → E →L[ℝ] E}
    (hd : DifferentiableOn ℝ H {0}ᶜ)
    (hsym : ∀ x, x ≠ 0 → ∀ u v, fderiv ℝ H x u v = fderiv ℝ H x v u) :
    ∃ F : E → E, ∀ x, x ≠ 0 → HasFDerivAt F (H x) x := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨q, hq⟩ := exists_ne (0 : E)
  obtain ⟨F₁, h₁⟩ := local_potential hd hsym q
  obtain ⟨F₂, h₂⟩ := local_potential hd hsym (-q)
  have hconn : IsPreconnected (SS q ∩ SS (-q)) := by
    rw [SS_inter hq]
    apply (isConnected_compl_of_one_lt_codim _).isPreconnected
    apply one_lt_rank_of_one_lt_finrank
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {q} : Submodule ℝ E)
    rw [finrank_span_singleton hq] at h1
    omega
  obtain ⟨c, hc⟩ := ((SS_open q).inter (SS_open (-q))).exists_is_const_of_fderiv_eq_zero hconn
    (f := fun x => F₂ x - F₁ x)
    (fun x hx => ((h₂ x hx.2).sub (h₁ x hx.1)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have := ((h₂ x hx.2).sub (h₁ x hx.1)).fderiv
      rw [sub_self] at this
      exact this)
  classical
  refine ⟨fun x => if x ∈ SS q then F₁ x else F₂ x - c, fun x hx => ?_⟩
  rcases SS_cover hq hx with h | h
  · refine (h₁ x h).congr_of_eventuallyEq ?_
    filter_upwards [(SS_open q).mem_nhds h] with y hy
    rw [if_pos hy]
  · refine ((h₂ x h).sub_const c).congr_of_eventuallyEq ?_
    filter_upwards [(SS_open (-q)).mem_nhds h] with y hy
    by_cases hy1 : y ∈ SS q
    · rw [if_pos hy1, ← hc y ⟨hy1, hy⟩]; abel
    · rw [if_neg hy1]

end potential

section versions

/-- extension constant along rays -/
noncomputable def ray {G : Type*} (f : E → G) : E → G := fun y => f (‖y‖⁻¹ • y)

lemma ray_smul {G : Type*} (f : E → G) {t : ℝ} (ht : 0 < t) (y : E) : ray f (t • y) = ray f y := by
  unfold ray
  congr 1
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
  congr 1
  field_simp

lemma ray_unit {G : Type*} (f : E → G) {x : E} (hx : ‖x‖ = 1) : ray f x = f x := by
  simp [ray, hx]

lemma norm_der {x : E} (hx : x ≠ 0) : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h1 : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    (contDiffAt_norm ℝ (n := 1) hx).differentiableAt (by norm_num)
  have h2 := h1.hasFDerivAt
  have h3 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h4 : (fun y : E => ‖y‖ ^ 2) = fun y : E => ‖y‖ * ‖y‖ := by ext y; ring
  rw [h4] at h3
  have h5 := (h2.mul h2).unique h3
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine h2.congr_fderiv ?_
  ext w
  have h6 := congrArg (fun L : E →L[ℝ] ℝ => L w) h5
  simp at h6
  simp
  field_simp
  linarith

lemma exists_dual : ∃ L : (E →L[ℝ] ℝ) →L[ℝ] E, ∀ ω v, ⟪L ω, v⟫ = ω v := by
  let L₀ : (E →L[ℝ] ℝ) →ₗ[ℝ] E :=
    { toFun := fun ω => (InnerProductSpace.toDual ℝ E).symm ω
      map_add' := fun a b => map_add _ a b
      map_smul' := fun a b => by simp }
  exact ⟨LinearMap.toContinuousLinearMap L₀, fun ω v => InnerProductSpace.toDual_symm_apply⟩

theorem func_version (hdim : 4 ≤ finrank ℝ E) (f : E → ℝ) (hsm : ContDiffOn ℝ 3 (ray f) {0}ᶜ)
    (hsad : ∀ x : E, ‖x‖ = 1 → ∀ X Y : E, ⟪x, X⟫ = 0 → ⟪x, Y⟫ = 0 → ‖X‖ = 1 → ‖Y‖ = 1 → ⟪X, Y⟫ = 0 →
      (fderiv ℝ (fderiv ℝ (ray f)) x X X + f x * ⟪X, X⟫) *
        (fderiv ℝ (fderiv ℝ (ray f)) x Y Y + f x * ⟪Y, Y⟫) -
      (fderiv ℝ (fderiv ℝ (ray f)) x X Y + f x * ⟪X, Y⟫) *
        (fderiv ℝ (fderiv ℝ (ray f)) x Y X + f x * ⟪Y, X⟫) ≤ 0) :
    ∃ z : E, ∀ x : E, ‖x‖ = 1 → f x = ⟪z, x⟫ := by
  obtain ⟨L, hL⟩ := exists_dual (E := E)
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ, g = fun y => ‖y‖ * ray f y := ⟨_, rfl⟩
  have hfa : ∀ x : E, x ≠ 0 → ContDiffAt ℝ 3 (ray f) x := fun x hx => hsm.contDiffAt (ne_nhds hx)
  have hga : ∀ x : E, x ≠ 0 → ContDiffAt ℝ 3 g x := fun x hx => by
    rw [hg]; exact (contDiffAt_norm ℝ hx).mul (hfa x hx)
  have hga1 : ∀ x : E, x ≠ 0 → ContDiffAt ℝ 2 (fderiv ℝ g) x := fun x hx =>
    (hga x hx).fderiv_right (by norm_num)
  have hfa1 : ∀ x : E, x ≠ 0 → ContDiffAt ℝ 2 (fderiv ℝ (ray f)) x := fun x hx =>
    (hfa x hx).fderiv_right (by norm_num)
  have hga2 : ∀ x : E, x ≠ 0 → ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ g)) x := fun x hx =>
    (hga1 x hx).fderiv_right (by norm_num)
  have hg1 : ∀ x : E, x ≠ 0 → HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x := fun x hx =>
    ((hga1 x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hf1 : ∀ x : E, x ≠ 0 → HasFDerivAt (fderiv ℝ (ray f)) (fderiv ℝ (fderiv ℝ (ray f)) x) x :=
    fun x hx => ((hfa1 x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hg0 : ∀ x : E, x ≠ 0 → HasFDerivAt g (fderiv ℝ g x) x := fun x hx =>
    ((hga x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hf0 : ∀ x : E, x ≠ 0 → HasFDerivAt (ray f) (fderiv ℝ (ray f) x) x := fun x hx =>
    ((hfa x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : ∀ x : E, x ≠ 0 → ∀ u v, fderiv ℝ (fderiv ℝ g) x u v = fderiv ℝ (fderiv ℝ g) x v u :=
    fun x hx u v => ((hga x hx).isSymmSndFDerivAt (by simp; norm_num)) u v
  -- homogeneity
  have hgh : ∀ (t : ℝ), 0 < t → ∀ y, g (t • y) = t * g y := by
    intro t ht y
    simp only [hg]
    rw [ray_smul f ht, norm_smul, Real.norm_of_nonneg ht.le, mul_assoc]
  have hdh : ∀ (t : ℝ), 0 < t → ∀ y, y ≠ 0 → fderiv ℝ g (t • y) = fderiv ℝ g y := by
    intro t ht y hy
    have h1 : HasFDerivAt (fun y => g (t • y)) ((fderiv ℝ g (t • y)).comp (t • ContinuousLinearMap.id ℝ E)) y :=
      (hg0 (t • y) (smul_ne_zero ht.ne' hy)).comp y ((hasFDerivAt_id y).const_smul t)
    have h2 : (fun y => g (t • y)) = fun y => t * g y := funext (hgh t ht)
    rw [h2] at h1
    have h3 := h1.unique ((hg0 y hy).const_mul t)
    ext v
    have h4 := congrArg (fun L : E →L[ℝ] ℝ => L v) h3
    simp at h4
    rcases h4 with h4 | h4
    · exact h4
    · exact absurd h4 ht.ne'
  have hrad : ∀ x : E, x ≠ 0 → fderiv ℝ (fderiv ℝ g) x x = 0 := by
    intro x hx
    have h0 : HasDerivAt (fun s : ℝ => s • x) ((1:ℝ) • x) 1 := (hasDerivAt_id (1:ℝ)).smul_const x
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ g (s • x)) (fderiv ℝ (fderiv ℝ g) x ((1:ℝ) • x)) 1 := by
      have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) ((1:ℝ) • x) := by
        rw [one_smul]; exact hg1 x hx
      exact h2.comp_hasDerivAt (1:ℝ) h0
    have h3 : (fun s : ℝ => fderiv ℝ g (s • x)) =ᶠ[𝓝 1] fun _ => fderiv ℝ g x := by
      filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with s hs using hdh s hs x hx
    have h4 := h1.unique ((hasDerivAt_const (1:ℝ) _).congr_of_eventuallyEq h3)
    rwa [one_smul] at h4
  -- the Hessian of `g` on tangent vectors
  have hhess : ∀ x : E, ‖x‖ = 1 → ∀ X Y : E, ⟪x, X⟫ = 0 → ⟪x, Y⟫ = 0 →
      fderiv ℝ (fderiv ℝ g) x X Y = fderiv ℝ (fderiv ℝ (ray f)) x X Y + f x * ⟪X, Y⟫ := by
    intro x hx X Y hX hY
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have h1 : (fun y => fderiv ℝ g y Y) =ᶠ[𝓝 x]
        fun y => ‖y‖ * fderiv ℝ (ray f) y Y + (ray f y * ‖y‖⁻¹) * ⟪y, Y⟫ := by
      filter_upwards [ne_nhds hx0] with y hy
      have h2 := (norm_der hy).mul (hf0 y hy)
      have h3 : g = (fun y : E => ‖y‖) * ray f := by rw [hg]; rfl
      rw [h3, h2.fderiv]
      simp
      ring
    have h2 := (hg1 x hx0).clm_apply (hasFDerivAt_const Y x)
    have hu : DifferentiableAt ℝ (fun y => ray f y * ‖y‖⁻¹) x :=
      (hf0 x hx0).differentiableAt.mul
        ((norm_der hx0).differentiableAt.inv (norm_ne_zero_iff.mpr hx0))
    have h3 := ((norm_der hx0).mul ((hf1 x hx0).clm_apply (hasFDerivAt_const Y x))).add
      (hu.hasFDerivAt.mul ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const Y x)))
    have h4 := h2.unique (h3.congr_of_eventuallyEq h1)
    have h5 := congrArg (fun L : E →L[ℝ] ℝ => L X) h4
    simpa [hx, hX, hY, ray_unit f hx] using h5
  have hcore : Core (fun y => L (fderiv ℝ g y)) (fun x => L.comp (fderiv ℝ (fderiv ℝ g) x)) := by
    refine Core.mk' (fun x hx => L.hasFDerivAt.comp x (hg1 x hx))
      (fun x hx => (contDiffAt_const.clm_comp (hga2 x hx)).contDiffWithinAt) ?_ ?_ ?_
    · intro x hx u v
      rw [real_inner_comm]
      simp only [ContinuousLinearMap.comp_apply]
      rw [real_inner_comm, hL, hsymm x hx, ← hL, real_inner_comm]
    · intro x hx
      simp [hrad x hx]
    · intro x hx X Y hX hY hX1 hY1 hXY
      have := hsad x hx X Y hX hY hX1 hY1 hXY
      simp only [ContinuousLinearMap.comp_apply, hL]
      rw [hhess x hx X X hX hX, hhess x hx Y Y hY hY, hhess x hx X Y hX hY, hhess x hx Y X hY hX]
      exact this
  obtain ⟨c, hc⟩ := core_const hcore hdim
  refine ⟨c, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : L (fderiv ℝ g x) = c := hc x hx0
  rw [← h1, hL]
  -- Euler's identity
  have h0 : HasDerivAt (fun s : ℝ => s • x) ((1:ℝ) • x) 1 := (hasDerivAt_id (1:ℝ)).smul_const x
  have h2 : HasDerivAt (fun s : ℝ => g (s • x)) (fderiv ℝ g x ((1:ℝ) • x)) 1 := by
    have h2 : HasFDerivAt g (fderiv ℝ g x) ((1:ℝ) • x) := by rw [one_smul]; exact hg0 x hx0
    exact h2.comp_hasDerivAt (1:ℝ) h0
  have h3 : (fun s : ℝ => g (s • x)) =ᶠ[𝓝 1] fun s => s * g x := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with s hs using hgh s hs x
  have h4 := h2.unique (((hasDerivAt_id (1:ℝ)).mul_const (g x)).congr_of_eventuallyEq h3)
  rw [one_smul, one_mul] at h4
  rw [h4, hg]
  simp [hx, ray_unit f hx]

theorem tensor_version (hdim : 4 ≤ finrank ℝ E) (A : E → E →L[ℝ] E)
    (hsm : ContDiffOn ℝ 1 (ray A) {0}ᶜ)
    (hA0 : ∀ x : E, ‖x‖ = 1 → A x x = 0)
    (hAs : ∀ x : E, ‖x‖ = 1 → ∀ u v : E, ⟪A x u, v⟫ = ⟪u, A x v⟫)
    (hcod : ∀ x : E, ‖x‖ = 1 → ∀ X Y : E, ⟪x, X⟫ = 0 → ⟪x, Y⟫ = 0 →
      fderiv ℝ (ray A) x X Y - ⟪x, fderiv ℝ (ray A) x X Y⟫ • x =
      fderiv ℝ (ray A) x Y X - ⟪x, fderiv ℝ (ray A) x Y X⟫ • x)
    (hsad : ∀ x : E, ‖x‖ = 1 → ∀ X Y : E, ⟪x, X⟫ = 0 → ⟪x, Y⟫ = 0 → ‖X‖ = 1 → ‖Y‖ = 1 → ⟪X, Y⟫ = 0 →
      ⟪A x X, X⟫ * ⟪A x Y, Y⟫ - ⟪A x X, Y⟫ * ⟪A x Y, X⟫ ≤ 0) :
    ∀ x : E, ‖x‖ = 1 → A x = 0 := by
  obtain ⟨H, hH⟩ : ∃ H : E → E →L[ℝ] E, H = fun y => ‖y‖⁻¹ • ray A y := ⟨_, rfl⟩
  have hun : ∀ x : E, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := by
    intro x hx
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hrA0 : ∀ x : E, x ≠ 0 → ray A x x = 0 := by
    intro x hx
    have h1 := hA0 _ (hun x hx)
    rw [map_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hx))
  have hrAs : ∀ x : E, x ≠ 0 → ∀ u v : E, ⟪ray A x u, v⟫ = ⟪u, ray A x v⟫ := fun x hx u v =>
    hAs _ (hun x hx) u v
  have hAa : ∀ x : E, x ≠ 0 → ContDiffAt ℝ 1 (ray A) x := fun x hx => hsm.contDiffAt (ne_nhds hx)
  have hA1 : ∀ x : E, x ≠ 0 → HasFDerivAt (ray A) (fderiv ℝ (ray A) x) x := fun x hx =>
    ((hAa x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hHa : ∀ x : E, x ≠ 0 → ContDiffAt ℝ 1 H x := fun x hx => by
    rw [hH]; exact ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul (hAa x hx)
  have hHd : ∀ x : E, x ≠ 0 → HasFDerivAt H (fderiv ℝ H x) x := fun x hx =>
    ((hHa x hx).differentiableAt (by norm_num)).hasFDerivAt
  have hHh : ∀ t : ℝ, 0 < t → ∀ y, H (t • y) = t⁻¹ • H y := by
    intro t ht y
    simp only [hH]
    rw [ray_smul A ht, norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
  -- symmetry at unit vectors
  have hsym1 : ∀ x : E, ‖x‖ = 1 → ∀ u v, fderiv ℝ H x u v = fderiv ℝ H x v u := by
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    obtain ⟨T, hT⟩ : ∃ T, T = fderiv ℝ (ray A) x := ⟨_, rfl⟩
    have hAx : ray A x = A x := ray_unit A hx
    have hinv : HasFDerivAt (fun y : E => ‖y‖⁻¹) (-(innerSL ℝ x)) x := by
      have h1 := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx0)).comp_hasFDerivAt x (norm_der hx0)
      refine h1.congr_fderiv ?_
      ext w; simp [hx]
    have hD : ∀ u v, fderiv ℝ H x u v = T u v - ⟪x, u⟫ • A x v := by
      intro u v
      have h1 := hinv.smul (hA1 x hx0)
      have h2 : H = (fun y : E => ‖y‖⁻¹) • ray A := by rw [hH]; rfl
      rw [h2, h1.fderiv, ← hT]
      simp [hx, hAx, sub_eq_add_neg]
    have hTx : T x = 0 := by
      have h0 : HasDerivAt (fun s : ℝ => s • x) ((1:ℝ) • x) 1 := (hasDerivAt_id (1:ℝ)).smul_const x
      have h1 : HasDerivAt (fun s : ℝ => ray A (s • x)) (T ((1:ℝ) • x)) 1 := by
        have h2 : HasFDerivAt (ray A) T ((1:ℝ) • x) := by rw [one_smul, hT]; exact hA1 x hx0
        exact HasFDerivAt.comp_hasDerivAt (l := ray A) (f := fun s : ℝ => s • x) (1:ℝ) h2 h0
      have h3 : (fun s : ℝ => ray A (s • x)) =ᶠ[𝓝 1] fun _ => ray A x := by
        filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with s hs using ray_smul A hs x
      have h4 := h1.unique ((hasDerivAt_const (1:ℝ) _).congr_of_eventuallyEq h3)
      rwa [one_smul] at h4
    have hTX : ∀ u, T u x = - A x u := by
      intro u
      have h1 := (hA1 x hx0).clm_apply (hasFDerivAt_id x)
      have h2 : (fun y => ray A y (id y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [ne_nhds hx0] with y hy using hrA0 y hy
      have h3 := h1.unique ((hasFDerivAt_const (0:E) x).congr_of_eventuallyEq h2)
      have h4 := congrArg (fun L : E →L[ℝ] E => L u) h3
      simp [hAx, ← hT] at h4
      exact eq_neg_of_add_eq_zero_right h4
    have hTn : ∀ u v, ⟪x, T u v⟫ = - ⟪u, A x v⟫ := by
      intro u v
      have h1 := (hasFDerivAt_id x).inner ℝ ((hA1 x hx0).clm_apply (hasFDerivAt_const v x))
      have h2 : (fun y => ⟪id y, ray A y v⟫) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [ne_nhds hx0] with y hy
        rw [id, ← hrAs y hy, hrA0 y hy, inner_zero_left]
      have h3 := h1.unique ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq h2)
      have h4 := congrArg (fun L : E →L[ℝ] ℝ => L u) h3
      simp [hAx, ← hT] at h4
      linarith
    have hXY : ∀ X Y, ⟪x, X⟫ = 0 → ⟪x, Y⟫ = 0 → T X Y = T Y X := by
      intro X Y hX hY
      have h1 := hcod x hx X Y hX hY
      rw [← hT, hTn, hTn, ← hAs x hx, real_inner_comm] at h1
      exact sub_left_injective h1
    have hdec : ∀ u : E, ∃ α : ℝ, ∃ X : E, ⟪x, X⟫ = 0 ∧ u = α • x + X := fun u =>
      ⟨⟪x, u⟫, u - ⟪x, u⟫ • x, by rw [inner_sub_right, inner_smul_right, hxx]; ring, by abel⟩
    intro u v
    obtain ⟨α, X, hX, rfl⟩ := hdec u
    obtain ⟨β, Y, hY, rfl⟩ := hdec v
    rw [hD, hD]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hTx,
      hTX, inner_add_right, inner_smul_right, hxx, hX, hY, hA0 x hx, ContinuousLinearMap.zero_apply,
      hXY X Y hX hY]
    module
  have hsym : ∀ x : E, x ≠ 0 → ∀ u v, fderiv ℝ H x u v = fderiv ℝ H x v u := by
    intro x hx u v
    have hn : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
    have h1 : HasFDerivAt (fun y => H (‖x‖⁻¹ • y))
        ((fderiv ℝ H (‖x‖⁻¹ • x)).comp (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      (hHd _ (smul_ne_zero hn.ne' hx)).comp x ((hasFDerivAt_id x).const_smul _)
    have h2 : (fun y => H (‖x‖⁻¹ • y)) = fun y => (‖x‖⁻¹)⁻¹ • H y := funext (hHh _ hn)
    rw [h2] at h1
    have h0 : HasFDerivAt (fun y => (‖x‖⁻¹)⁻¹ • H y) ((‖x‖⁻¹)⁻¹ • fderiv ℝ H x) x :=
      (hHd x hx).const_smul (‖x‖⁻¹)⁻¹
    have h3 := h1.unique h0
    have h4 : ∀ u v, ‖x‖⁻¹ • fderiv ℝ H (‖x‖⁻¹ • x) u v = (‖x‖⁻¹)⁻¹ • fderiv ℝ H x u v := by
      intro u v
      have h5 := congrArg (fun L : E →L[ℝ] E →L[ℝ] E => L u v) h3
      simpa using h5
    have h5 := h4 u v
    rw [hsym1 _ (hun x hx), h4 v u] at h5
    exact (smul_right_injective E (inv_ne_zero hn.ne') h5).symm
  obtain ⟨F, hF⟩ := exists_potential (by omega) (H := H)
    (fun x hx => (hHd x hx).differentiableAt.differentiableWithinAt) hsym
  have hHu : ∀ x : E, ‖x‖ = 1 → H x = A x := fun x hx => by
    simp [hH, hx, ray_unit A hx]
  have hcore : Core F H := by
    refine Core.mk' hF (fun x hx => (hHa x hx).contDiffWithinAt) ?_ ?_ ?_
    · intro x hx u v
      simp only [hH, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right, hrAs x hx u v,
        conj_trivial]
    · intro x hx
      simp [hH, hrA0 x hx]
    · intro x hx X Y hX hY hX1 hY1 hXY
      rw [hHu x hx]
      exact hsad x hx X Y hX hY hX1 hY1 hXY
  obtain ⟨c, hc⟩ := core_const hcore hdim
  intro x hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  rw [← hHu x hx]
  refine (hF x hx0).unique ((hasFDerivAt_const c x).congr_of_eventuallyEq ?_)
  filter_upwards [ne_nhds hx0] with y hy using hc y hy

end versions

end SaddleCore

section transfer
open scoped Manifold ContDiff

/-- a smooth function on the sphere has a smooth extension constant along rays -/
lemma ray_smooth {m : ℕ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℝ (Fin (m + 1)) → G)
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ, G) ∞
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 => f x)) :
    ContDiffOn ℝ ∞ (fun y => f (‖y‖⁻¹ • y)) {0}ᶜ := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have h1 : ∀ x : U, ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • (x : EuclideanSpace ℝ (Fin (m + 1)))
      ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    intro x
    have hx : (x : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := x.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (fun x : U => ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖⁻¹ • (x : EuclideanSpace ℝ (Fin (m + 1)))) := by
    intro x
    have hx : (x : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := x.2
    refine contMDiffAt_subtype_iff (f := fun y : EuclideanSpace ℝ (Fin (m + 1)) => ‖y‖⁻¹ • y).mpr ?_
    rw [contMDiffAt_iff_contDiffAt]
    exact ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨by simp⟩
  have h3 := hf.comp (h2.codRestrict_sphere h1)
  intro y hy
  have h4 := h3 (⟨y, hy⟩ : U)
  have h5 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, G) ∞
      (fun x : U => (fun y : EuclideanSpace ℝ (Fin (m + 1)) => f (‖y‖⁻¹ • y)) x) (⟨y, hy⟩ : U) := h4
  exact ((contMDiffAt_subtype_iff (f := fun y : EuclideanSpace ℝ (Fin (m + 1)) => f (‖y‖⁻¹ • y))).mp
    h5).contDiffAt.contDiffWithinAt

end transfer

open OMA.S_arxiv_2610_25035_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035_c2.main := by
  intro m hm
  have hdim : 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  constructor
  · intro A hsm hself hcod hsad x hx
    have hu : ∀ y : Amb m, ‖y‖ = 1 → y ∈ Sph m := fun y hy => mem_sphere_zero_iff_norm.mpr hy
    have hs := ray_smooth A hsm
    exact SaddleCore.tensor_version hdim A (hs.of_le (by exact_mod_cast le_top))
      (fun y hy => (hself y (hu y hy)).1) (fun y hy => (hself y (hu y hy)).2)
      (fun y hy X Y hX hY => hcod y (hu y hy) X Y hX hY)
      (fun y hy X Y hX hY h1 h2 h3 => hsad y (hu y hy) X Y hX hY h1 h2 h3)
      x (mem_sphere_zero_iff_norm.mp hx)
  · intro f hsm hsad
    have hu : ∀ y : Amb m, ‖y‖ = 1 → y ∈ Sph m := fun y hy => mem_sphere_zero_iff_norm.mpr hy
    have hs := ray_smooth f hsm
    obtain ⟨z, hz⟩ := SaddleCore.func_version hdim f (hs.of_le (by
      exact (WithTop.coe_le_coe.mpr le_top : (((3:ℕ∞)) : WithTop ℕ∞) ≤ ((⊤:ℕ∞) : WithTop ℕ∞))))
      (fun y hy X Y hX hY h1 h2 h3 => hsad y (hu y hy) X Y hX hY h1 h2 h3)
    exact ⟨z, fun x hx => hz x (mem_sphere_zero_iff_norm.mp hx)⟩
