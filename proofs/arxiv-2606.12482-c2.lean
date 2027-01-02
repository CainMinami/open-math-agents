import OMAStatements.S_arxiv_2606_12482_c2
import Mathlib

/-!
Proof of arxiv-2606.12482-c2. Source of the argument: Construction 6.5 of Ali Khalili Samani, Categorical Hopf map,
https://arxiv.org/abs/2606.12482 (after Pressley and Segal, Loop groups, Propositions 4.4.2 and 4.5.3). The proof below
is an elementary version with unit quaternions.

1. A unit quaternion `q` acts on `S³` by `p ↦ q p`, it covers a rotation `rot q`, and every rotation is some `rot q`.
   The maps `p ↦ q p z` are symmetries, because `ζ` is invariant under left multiplication by unit quaternions and
   under right multiplication by the circle.
2. If `(1, φ)` is a symmetry, then `φ p = p u(p)` with `u(p)` in the circle. Along a smooth curve, `φ^* ζ = ζ` says
   that the derivative of `u` is zero; every point is joined to `1` by a great circle, so `u` is constant.
3. Hence `(q, z) ↦ (rot q, p ↦ q p z)` is onto the symmetries; its kernel is `{±(1, 1)}`.
4. The evaluation at a base point is a continuous bijection from a compact space to a Hausdorff space.
5. In `Spin^c(3)` the commutator of `i` and `j` is the central element `-1`, different from `1`. In `SO(3) × U(1)` a
   central commutator is trivial, since the centre of `SO(3)` is trivial.
-/

namespace OMA.HopfSymmetries

open scoped Quaternion Manifold ContDiff Matrix
open OMA.S_arxiv_2606_12482_c2

lemma nsq (q : S3) : q.1.re^2 + q.1.imI^2 + q.1.imJ^2 + q.1.imK^2 = 1 := by
  have h : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  have k := Quaternion.normSq_eq_norm_mul_self q.1
  rw [h, Quaternion.normSq_def'] at k
  linarith

lemma mem_of_nsq (q : ℍ[ℝ]) (h : q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 = 1) :
    q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
  have k := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def', h] at k
  exact mem_sphere_zero_iff_norm.2 ((mul_self_eq_one_iff.1 k.symm).resolve_right
      fun h0 => by linarith [norm_nonneg q])

lemma csq (z : Circle) : (z : ℂ).re^2 + (z : ℂ).im^2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

lemma exists_circle (a b : ℝ) (h : a^2 + b^2 = 1) : ∃ z : Circle, (z : ℂ).re = a ∧ (z : ℂ).im = b := by
  have hz : (⟨a, b⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    have k : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, show a*a+b*b = 1 by linarith, Real.sqrt_one]
    exact mem_sphere_zero_iff_norm.2 k
  exact ⟨⟨_, hz⟩, rfl, rfl⟩

@[simp] lemma c_re (z : Circle) : (circleToS3 z).1.re = (z:ℂ).re := rfl
@[simp] lemma c_imI (z : Circle) : (circleToS3 z).1.imI = 0 := rfl
@[simp] lemma c_imJ (z : Circle) : (circleToS3 z).1.imJ = 0 := rfl
@[simp] lemma c_imK (z : Circle) : (circleToS3 z).1.imK = (z:ℂ).im := rfl

def rotM (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re^2 + q.imI^2 - q.imJ^2 - q.imK^2, 2*(q.imI*q.imJ - q.re*q.imK), 2*(q.imI*q.imK + q.re*q.imJ);
     2*(q.imI*q.imJ + q.re*q.imK), q.re^2 - q.imI^2 + q.imJ^2 - q.imK^2, 2*(q.imJ*q.imK - q.re*q.imI);
     2*(q.imI*q.imK - q.re*q.imJ), 2*(q.imJ*q.imK + q.re*q.imI), q.re^2 - q.imI^2 - q.imJ^2 + q.imK^2]

lemma rotM_mul (a b : ℍ[ℝ]) : rotM (a*b) = rotM a * rotM b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma rotM_mem (q : S3) : rotM q.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := nsq q
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  generalize q.1 = p at h
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;> first | ring1 | 
      linear_combination (p.re^2 + p.imI^2 + p.imJ^2 + p.imK^2 + 1) * h
  · rw [Matrix.det_fin_three]
    simp [rotM]
    linear_combination ((p.re^2 + p.imI^2 + p.imJ^2 + p.imK^2)^2 + (p.re^2 + p.imI^2 + p.imJ^2 + p.imK^2) + 1) * h

def rot (q : S3) : SO3 := ⟨rotM q.1, rotM_mem q⟩

lemma rot_mul (a b : S3) : rot (a*b) = rot a * rot b := Subtype.ext (rotM_mul a.1 b.1)

lemma rotM_one : rotM 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM]

lemma rot_one : rot 1 = 1 := Subtype.ext rotM_one

lemma hopf_mul (q p : S3) : hopf (q * p) = rotM q.1 *ᵥ hopf p := by
  have e : (q * p).1 = q.1 * p.1 := rfl
  ext i
  fin_cases i <;>
    simp [hopf, rotM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, e] <;> ring

lemma hopf_circle (p : S3) (z : Circle) : hopf (p * circleToS3 z) = hopf p := by
  have h := csq z
  have e : (p * circleToS3 z).1 = p.1 * (circleToS3 z).1 := rfl
  have e1 : (circleToS3 z).1.re = (z:ℂ).re := rfl
  have e2 : (circleToS3 z).1.imI = 0 := rfl
  have e3 : (circleToS3 z).1.imJ = 0 := rfl
  have e4 : (circleToS3 z).1.imK = (z:ℂ).im := rfl
  ext i
  fin_cases i
  · simp [hopf, e, e1, e2, e3, e4]
    linear_combination (p.1.imI * p.1.imK + p.1.imJ * p.1.re) * h
  · simp [hopf, e, e1, e2, e3, e4]
    linear_combination (p.1.imJ * p.1.imK - p.1.imI * p.1.re) * h
  · simp [hopf, e, e1, e2, e3, e4]
    linear_combination (- p.1.imI ^ 2 - p.1.imJ ^ 2 + p.1.imK ^ 2 + p.1.re ^ 2) * h

lemma circleToS3_mul (z w : Circle) : circleToS3 (z*w) = circleToS3 z * circleToS3 w := by
  have e : (circleToS3 z * circleToS3 w).1 = (circleToS3 z).1 * (circleToS3 w).1 := rfl
  refine Subtype.ext ?_
  rw [e]
  ext <;> simp <;> ring

lemma circleToS3_one : circleToS3 1 = 1 := by
  refine Subtype.ext ?_
  change _ = (1 : ℍ[ℝ])
  ext <;> simp

lemma hopf_one : hopf 1 = ![0, 0, 1] := by
  have e : (1 : S3).1 = (1 : ℍ[ℝ]) := rfl
  ext i
  fin_cases i <;> simp [hopf, e]

lemma fibre (p p' : S3) (h : hopf p = hopf p') : ∃ z : Circle, p' = p * circleToS3 z := by
  have k : hopf (p⁻¹ * p') = hopf 1 := by
    rw [hopf_mul, ← h, ← hopf_mul, inv_mul_cancel]
  have k2 := congrFun k 2
  have n := nsq (p⁻¹ * p')
  rw [hopf_one] at k2
  obtain ⟨r, hr⟩ : ∃ r, r = p⁻¹ * p' := ⟨_, rfl⟩
  rw [← hr] at k2 n
  have k3 : - r.1.imI ^ 2 - r.1.imJ ^ 2 + r.1.imK ^ 2 + r.1.re ^ 2 = 1 := k2
  have hI : r.1.imI = 0 := by nlinarith [sq_nonneg r.1.imI, sq_nonneg r.1.imJ]
  have hJ : r.1.imJ = 0 := by nlinarith [sq_nonneg r.1.imI, sq_nonneg r.1.imJ]
  obtain ⟨z, h1, h2⟩ := exists_circle r.1.re r.1.imK (by rw [hI, hJ] at n; linarith)
  refine ⟨z, ?_⟩
  have : r = circleToS3 z := by
    refine Subtype.ext ?_
    ext <;> simp [h1, h2, hI, hJ]
  rw [← this, hr, mul_inv_cancel_left]

lemma hopf_surj (a b c : ℝ) (h : a^2 + b^2 + c^2 = 1) : ∃ q : S3, hopf q = ![a, b, c] := by
  by_cases hc : 1 + c = 0
  · have hc' : c = -1 := by linarith
    have ha : a = 0 := by subst hc'; nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by subst hc'; nlinarith [sq_nonneg a, sq_nonneg b]
    refine ⟨⟨⟨0, 1, 0, 0⟩, mem_of_nsq _ (by norm_num)⟩, ?_⟩
    ext i
    fin_cases i <;> simp [hopf, ha, hb, hc']
  · have hc1 : 0 < 1 + c := by
      have : -1 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b]
      rcases lt_or_eq_of_le (show 0 ≤ 1 + c by linarith) with h | h
      · exact h
      · exact absurd h.symm hc
    obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 < w ∧ w^2 = (1+c)/2 :=
      ⟨Real.sqrt ((1+c)/2), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
    have hcw : c = 2*w^2 - 1 := by linarith
    have hab : a^2 + b^2 = 4*w^2*(1-w^2) := by rw [hcw] at h; linarith
    have hn : w^2 + (-b/(2*w))^2 + (a/(2*w))^2 + 0^2 = 1 := by
      field_simp
      linarith
    refine ⟨⟨⟨w, -b/(2*w), a/(2*w), 0⟩, mem_of_nsq _ hn⟩, ?_⟩
    ext i
    fin_cases i
    · simp [hopf]; field_simp
    · simp [hopf]; field_simp
    · simp [hopf]; rw [hcw]; linarith

lemma sq_eq_one_aux (n : ℝ) (h0 : 0 ≤ n) (h : n^2 = 1) : n = 1 := by
  nlinarith

set_option maxHeartbeats 1000000 in
lemma rot_surj (A : SO3) : ∃ q : S3, rot q = A := by
  have hA := A.2
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hA
  have h22 := congrFun (congrFun hA.1 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] at h22
  obtain ⟨q, hq⟩ := hopf_surj (A.1 0 2) (A.1 1 2) (A.1 2 2) (by linarith)
  have hv : hopf q = A.1 *ᵥ hopf 1 := by
    rw [hq, hopf_one]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨B, hB⟩ : ∃ B : SO3, B = rot q⁻¹ * A := ⟨_, rfl⟩
  have hBe : B.1 *ᵥ hopf 1 = hopf 1 := by
    have : B.1 = rotM (q⁻¹ : S3).1 * A.1 := by rw [hB]; rfl
    rw [this, ← Matrix.mulVec_mulVec, ← hv, ← hopf_mul, inv_mul_cancel]
  rw [hopf_one] at hBe
  have b0 := congrFun hBe 0
  have b1 := congrFun hBe 1
  have b2 := congrFun hBe 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at b0 b1 b2
  have hB' := B.2
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hB'
  obtain ⟨hB1, hdet⟩ := hB'
  have r22 := congrFun (congrFun hB1 2) 2
  have r00 := congrFun (congrFun hB1 0) 0
  have r11 := congrFun (congrFun hB1 1) 1
  rw [Matrix.det_fin_three] at hdet
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, b0, b1, b2] at r22 r00 r11 hdet
  have c0 : B.1 2 0 = 0 := by nlinarith [sq_nonneg (B.1 2 0), sq_nonneg (B.1 2 1)]
  have c1 : B.1 2 1 = 0 := by nlinarith [sq_nonneg (B.1 2 0), sq_nonneg (B.1 2 1)]
  have d : (B.1 0 0 - B.1 1 1)^2 + (B.1 0 1 + B.1 1 0)^2 = 0 := by
    linear_combination r00 + r11 - 2 * hdet
  have d1 : B.1 1 1 = B.1 0 0 := by nlinarith [sq_nonneg (B.1 0 0 - B.1 1 1), sq_nonneg (B.1 0 1 + B.1 1 0)]
  have d2 : B.1 0 1 = - B.1 1 0 := by nlinarith [sq_nonneg (B.1 0 0 - B.1 1 1), sq_nonneg (B.1 0 1 + B.1 1 0)]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (⟨B.1 0 0, B.1 1 0⟩ : ℂ) (n := 2) two_pos
  have ure := congrArg Complex.re hu
  have uim := congrArg Complex.im hu
  simp [sq] at ure uim
  have un : u.re^2 + u.im^2 = 1 := by
    have : (u.re^2 + u.im^2)^2 = 1 := by
      have : B.1 0 0 ^2 + B.1 1 0 ^2 = 1 := by rw [d2] at r00; linarith
      rw [← ure, ← uim] at this
      linear_combination this
    exact sq_eq_one_aux _ (by positivity) this
  obtain ⟨z, hz1, hz2⟩ := exists_circle _ _ un
  have hBz : rot (circleToS3 z) = B := by
    refine Subtype.ext ?_
    change rotM (circleToS3 z).1 = B.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotM, b0, b1, b2, c0, c1, d1, d2, hz1, hz2] <;> linarith
  refine ⟨q * circleToS3 z, ?_⟩
  rw [rot_mul, hBz, hB, ← mul_assoc, ← rot_mul, mul_inv_cancel, rot_one, one_mul]

lemma form_left (q : S3) (p v : ℍ[ℝ]) : ambientForm (q.1 * p) (q.1 * v) = ambientForm p v := by
  have h := nsq q
  generalize q.1 = r at h
  simp [ambientForm]
  linear_combination (- p.imJ * v.imI + p.imI * v.imJ - p.re * v.imK + p.imK * v.re) * h

lemma form_right (z : Circle) (p v : ℍ[ℝ]) :
    ambientForm (p * (circleToS3 z).1) (v * (circleToS3 z).1) = ambientForm p v := by
  have h := csq z
  simp [ambientForm]
  linear_combination (- p.imJ * v.imI + p.imI * v.imJ - p.re * v.imK + p.imK * v.re) * h

noncomputable def act (q : S3) (z : Circle) : Function.End S3 := fun p => q * p * circleToS3 z

noncomputable def actL (q : S3) (z : Circle) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ] q.1) ∘L ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (circleToS3 z).1)

lemma actL_apply (q : S3) (z : Circle) (v : ℍ[ℝ]) : actL q z v = q.1 * (v * (circleToS3 z).1) := rfl

lemma act_coe (q : S3) (z : Circle) (p : S3) : (act q z p).1 = actL q z p.1 := by
  rw [actL_apply, ← mul_assoc]; rfl

lemma coe_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (Subtype.val : S3 → ℍ[ℝ]) := contMDiff_coe_sphere

lemma act_smooth (q : S3) (z : Circle) : ContMDiff (𝓡 3) (𝓡 3) ∞ (act q z : S3 → S3) := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : S3 => actL q z p.1) :=
    (actL q z).contDiff.contMDiff.comp coe_smooth
  have h2 := h.codRestrict_sphere (n := 3) (fun p => by rw [← act_coe]; exact (act q z p).2)
  have e : (act q z : S3 → S3) = Set.codRestrict (fun p : S3 => actL q z p.1) _
      (fun p => by rw [← act_coe]; exact (act q z p).2) := funext fun p => Subtype.ext (act_coe q z p)
  rw [e]
  exact h2

lemma form_comp (ψ : S3 → S3) (h : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (p : S3) (v : TangentSpace (𝓡 3) p) :
    connectionForm (ψ p) (mfderiv (𝓡 3) (𝓡 3) ψ p v) =
      ambientForm (ψ p).1 (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x => (ψ x).1) p v) := by
  have e : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val ∘ ψ) p =
    (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : S3 → ℍ[ℝ]) (ψ p)).comp (mfderiv (𝓡 3) (𝓡 3) ψ p) :=
    mfderiv_comp p (coe_smooth.mdifferentiable (by simp) (ψ p)) (h.mdifferentiable (by simp) p)
  change _ = ambientForm (ψ p).1 (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val ∘ ψ) p v)
  rw [e]
  rfl

lemma act_sym (q : S3) (z : Circle) : IsSymmetry (rot q) (act q z) := by
  refine ⟨act_smooth q z, fun p => ?_, fun p v => ?_⟩
  · change hopf (q * p * circleToS3 z) = rotM q.1 *ᵥ hopf p
    rw [hopf_circle, hopf_mul]
  · rw [form_comp _ (act_smooth q z)]
    have e0 : (fun x => (act q z x).1) = (actL q z) ∘ (Subtype.val : S3 → ℍ[ℝ]) := funext (act_coe q z)
    have e : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((actL q z) ∘ (Subtype.val : S3 → ℍ[ℝ])) p =
      (mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (actL q z) p.1).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : S3 → ℍ[ℝ]) p) :=
      mfderiv_comp p ((actL q z).contMDiff.mdifferentiable (n := 1) (by simp) p.1)
        (coe_smooth.mdifferentiable (by simp) p)
    rw [e0, e, ContinuousLinearMap.mfderiv_eq, act_coe]
    have k : ∀ w : ℍ[ℝ], ambientForm (actL q z p.1) (actL q z w) = ambientForm p.1 w := fun w => by
      rw [actL_apply, actL_apply, form_left, form_right]
    exact k _

noncomputable def pRe : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => by simp }
noncomputable def pI : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun q => q.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => by simp }
noncomputable def pJ : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun q => q.imJ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => by simp }
noncomputable def pK : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun q => q.imK, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => by simp }

noncomputable def pS : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := fun q => star q, map_add' := fun _ _ => star_add _ _,
    map_smul' := fun _ _ => by ext <;> simp }

lemma curve_form (φ : S3 → S3) (hφ : IsSymmetry 1 φ) (c : ℝ → S3) (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (t : ℝ) :
    ∃ e' f' : ℍ[ℝ], HasDerivAt (fun t => (c t).1) e' t ∧ HasDerivAt (fun t => (φ (c t)).1) f' t ∧
      ambientForm (φ (c t)).1 f' = ambientForm (c t).1 e' := by
  have h1 := (hc.mdifferentiable (by simp) t).hasMFDerivAt
  have h2 := (coe_smooth.mdifferentiable (by simp) (c t)).hasMFDerivAt
  have h3 := (hφ.1.mdifferentiable (by simp) (c t)).hasMFDerivAt
  have h4 := (coe_smooth.mdifferentiable (by simp) (φ (c t))).hasMFDerivAt
  have k1 : HasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℍ[ℝ]) (fun t => (c t).1) _ t :=
    (HasMFDerivAt.comp t h2 h1).hasFDerivAt
  have k2 : HasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℍ[ℝ]) (fun t => (φ (c t)).1) _ t :=
    (HasMFDerivAt.comp t h4 (HasMFDerivAt.comp t h3 h1)).hasFDerivAt
  exact ⟨_, _, HasFDerivAt.hasDerivAt (F := ℍ[ℝ]) k1, HasFDerivAt.hasDerivAt (F := ℍ[ℝ]) k2, hφ.2.2 (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ))⟩

lemma star_mul_self_S3 (p : S3) : star p.1 * p.1 = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_def', nsq p]
  rfl

lemma curve_const (φ : S3 → S3) (hφ : IsSymmetry 1 φ) (c : ℝ → S3) (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    (t : ℝ) : star (c t).1 * (φ (c t)).1 = star (c 0).1 * (φ (c 0)).1 := by
  have key : ∀ t, HasDerivAt (fun t => star (c t).1 * (φ (c t)).1) 0 t := by
    intro t
    obtain ⟨e', f', he, hf, hform⟩ := curve_form φ hφ c hc t
    have hz : ∀ s, ∃ z : Circle, φ (c s) = c s * circleToS3 z := fun s => by
      refine fibre _ _ ?_
      rw [hφ.2.1]
      exact (Matrix.one_mulVec _).symm
    choose z hz using hz
    have hG : ∀ s, star (c s).1 * (φ (c s)).1 = (circleToS3 (z s)).1 := fun s => by
      rw [hz s]
      change star (c s).1 * ((c s).1 * (circleToS3 (z s)).1) = _
      rw [← mul_assoc, star_mul_self_S3, one_mul]
    have hst : HasDerivAt (fun s => star (c s).1) (star e') t := pS.hasFDerivAt.comp_hasDerivAt t he
    have hd := hst.mul hf
    obtain ⟨w, hw⟩ : ∃ w, w = star e' * (φ (c t)).1 + star (c t).1 * f' := ⟨_, rfl⟩
    have hd' : HasDerivAt (fun s => (circleToS3 (z s)).1) w t := by
      rw [hw]
      refine HasDerivAt.congr_of_eventuallyEq hd (Filter.Eventually.of_forall fun s => (hG s).symm)
    have wI : w.imI = 0 := by
      have := (pI.hasFDerivAt.comp_hasDerivAt t hd')
      exact this.unique (hasDerivAt_const t (0:ℝ))
    have wJ : w.imJ = 0 := by
      have := (pJ.hasFDerivAt.comp_hasDerivAt t hd')
      exact this.unique (hasDerivAt_const t (0:ℝ))
    have wa : HasDerivAt (fun s => (z s : ℂ).re) w.re t := pRe.hasFDerivAt.comp_hasDerivAt t hd'
    have wb : HasDerivAt (fun s => (z s : ℂ).im) w.imK t := pK.hasFDerivAt.comp_hasDerivAt t hd'
    have hn := (wa.mul wa).add (wb.mul wb)
    have hn' : HasDerivAt (fun _ : ℝ => (1:ℝ)) _ t :=
      HasDerivAt.congr_of_eventuallyEq hn (Filter.Eventually.of_forall fun s => by
        have := csq (z s)
        simp only [Pi.add_apply, Pi.mul_apply]
        linarith)
    have hn1 := hn'.unique (hasDerivAt_const t (1:ℝ))
    have hff : HasDerivAt (fun s => (φ (c s)).1) (e' * (circleToS3 (z t)).1 + (c t).1 * w) t :=
      HasDerivAt.congr_of_eventuallyEq (he.mul hd') (Filter.Eventually.of_forall fun s => by
        exact congrArg Subtype.val (hz s))
    have hf' := hf.unique hff
    rw [hf', hz t] at hform
    change ambientForm ((c t).1 * (circleToS3 (z t)).1) _ = _ at hform
    have hadd : ∀ p u v : ℍ[ℝ], ambientForm p (u + v) = ambientForm p u + ambientForm p v := by
      intro p u v; simp [ambientForm]; ring
    rw [hadd, form_right, form_left] at hform
    have h0 : ambientForm (circleToS3 (z t)).1 w = 0 := by linarith
    simp [ambientForm, wI, wJ] at h0
    have hc1 := csq (z t)
    obtain ⟨a, ha⟩ : ∃ a, a = (z t : ℂ).re := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (z t : ℂ).im := ⟨_, rfl⟩
    rw [← ha, ← hb] at hn1 h0 hc1
    have w0 : w.re = 0 := by linear_combination (-w.re) * hc1 + (a/2) * hn1 + b * h0
    have w3 : w.imK = 0 := by linear_combination (-w.imK) * hc1 + (b/2) * hn1 - a * h0
    have hw0 : w = 0 := by ext <;> simp [w0, w3, wI, wJ]
    have hfin := hd
    rw [← hw, hw0] at hfin
    exact hfin
  exact is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt) (fun t => (key t).deriv) t 0

lemma polar (p : S3) : ∃ (n : ℍ[ℝ]) (t : ℝ), n.re = 0 ∧ n.imI^2 + n.imJ^2 + n.imK^2 = 1 ∧
    p.1 = Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • n := by
  have h := nsq p
  have hre : p.1.re^2 ≤ 1 := by nlinarith [sq_nonneg p.1.imI, sq_nonneg p.1.imJ, sq_nonneg p.1.imK]
  have h1 := abs_le_one_iff_mul_self_le_one.2 (by linarith [sq p.1.re] : p.1.re * p.1.re ≤ 1)
  have hcos := Real.cos_arccos (abs_le.1 h1).1 (abs_le.1 h1).2
  have hsin := Real.sin_arccos p.1.re
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sin (Real.arccos p.1.re) := ⟨_, rfl⟩
  have hs2 : s^2 = p.1.imI^2 + p.1.imJ^2 + p.1.imK^2 := by
    rw [hs, hsin, Real.sq_sqrt (by linarith)]; linarith
  by_cases h0 : s = 0
  · rw [h0] at hs2
    have i0 : p.1.imI = 0 := by nlinarith [sq_nonneg p.1.imI, sq_nonneg p.1.imJ, sq_nonneg p.1.imK]
    have j0 : p.1.imJ = 0 := by nlinarith [sq_nonneg p.1.imI, sq_nonneg p.1.imJ, sq_nonneg p.1.imK]
    have k0 : p.1.imK = 0 := by nlinarith [sq_nonneg p.1.imI, sq_nonneg p.1.imJ, sq_nonneg p.1.imK]
    obtain ⟨n, n0, n1, n2, n3⟩ : ∃ n : ℍ[ℝ], n.re = 0 ∧ n.imI = 1 ∧ n.imJ = 0 ∧ n.imK = 0 :=
      ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨n, Real.arccos p.1.re, n0, by rw [n1, n2, n3]; norm_num, ?_⟩
    rw [hcos, ← hs, h0]
    ext <;> simp [i0, j0, k0]
  · obtain ⟨n, n0, n1, n2, n3⟩ : ∃ n : ℍ[ℝ], n.re = 0 ∧ n.imI = p.1.imI / s ∧ n.imJ = p.1.imJ / s ∧
      n.imK = p.1.imK / s := ⟨⟨0, _, _, _⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨n, Real.arccos p.1.re, n0, by rw [n1, n2, n3]; field_simp; exact hs2.symm, ?_⟩
    rw [hcos, ← hs]
    ext <;> simp [n0, n1, n2, n3] <;> field_simp

lemma rigid (φ : S3 → S3) (hφ : IsSymmetry 1 φ) : ∃ z : Circle, ∀ p, φ p = p * circleToS3 z := by
  obtain ⟨z, hz⟩ : ∃ z : Circle, φ 1 = 1 * circleToS3 z := fibre _ _ (by
    rw [hφ.2.1]; exact (Matrix.one_mulVec _).symm)
  refine ⟨z, fun p => ?_⟩
  obtain ⟨n, t, n0, n1, hp⟩ := polar p
  have hmem : ∀ t : ℝ, Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • n ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
    intro t
    refine mem_of_nsq _ ?_
    simp [n0]
    linear_combination (Real.sin t)^2 * n1 + Real.sin_sq_add_cos_sq t
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun t : ℝ => Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • n) :=
    ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)).contMDiff
  have hc := hsm.codRestrict_sphere (n := 3) hmem
  have hk := curve_const φ hφ _ hc t
  have e0 : Set.codRestrict (fun t : ℝ => Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • n) _ hmem 0 = (1 : S3) := by
    refine Subtype.ext ?_
    change Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • n = (1 : ℍ[ℝ])
    simp
  have et : Set.codRestrict (fun t : ℝ => Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • n) _ hmem t = p :=
    Subtype.ext hp.symm
  rw [e0, et, hz, one_mul] at hk
  change star p.1 * (φ p).1 = star (1 : ℍ[ℝ]) * (circleToS3 z).1 at hk
  rw [star_one, one_mul] at hk
  refine Subtype.ext ?_
  change (φ p).1 = p.1 * (circleToS3 z).1
  rw [← hk, ← mul_assoc]
  have : p.1 * star p.1 = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_def', nsq p]; rfl
  rw [this, one_mul]

lemma act_mul (q q' : S3) (z z' : Circle) (p : S3) : act (q * q') (z * z') p = act q z (act q' z' p) := by
  change q * q' * p * circleToS3 (z * z') = q * (q' * p * circleToS3 z') * circleToS3 z
  rw [mul_comm z z', circleToS3_mul]
  simp only [mul_assoc]

noncomputable def toSym : S3 × Circle →* hopfSymmetries where
  toFun g := ⟨(rot g.1, act g.1 g.2), act_sym g.1 g.2⟩
  map_one' := by
    refine Subtype.ext (Prod.ext rot_one (funext fun p => ?_))
    change 1 * p * circleToS3 1 = p
    rw [circleToS3_one, one_mul, mul_one]
  map_mul' g g' := by
    refine Subtype.ext (Prod.ext (rot_mul _ _) (funext fun p => ?_))
    exact act_mul _ _ _ _ p

lemma toSym_fst (g : S3 × Circle) : (toSym g).1.1 = rot g.1 := rfl
lemma toSym_snd (g : S3 × Circle) (p : S3) : (toSym g).1.2 p = g.1 * p * circleToS3 g.2 := rfl

lemma circleToS3_neg_one : (circleToS3 (-1)).1 = -1 := by
  ext <;> simp

lemma signs_le : signs ≤ toSym.ker := by
  refine (Subgroup.zpowers_le).2 ?_
  rw [MonoidHom.mem_ker]
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) (funext fun p => Subtype.ext ?_))
  · change rotM (-1 : ℍ[ℝ]) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotM]
  · change (-1 : ℍ[ℝ]) * p.1 * (circleToS3 (-1)).1 = p.1
    rw [circleToS3_neg_one, mul_neg, mul_one, neg_mul, one_mul, neg_neg]

lemma mem_signs_of (q : S3) (z : Circle) (h : ∀ p : S3, q * p * circleToS3 z = p) : (q, z) ∈ signs := by
  have h1 := h 1
  rw [mul_one] at h1
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : S3, i.1.re = 0 ∧ i.1.imI = 1 ∧ i.1.imJ = 0 ∧ i.1.imK = 0 :=
    ⟨⟨⟨0, 1, 0, 0⟩, mem_of_nsq _ (by norm_num)⟩, rfl, rfl, rfl, rfl⟩
  have h2 := h i
  have hq : q = (circleToS3 z)⁻¹ := eq_inv_of_mul_eq_one_left h1
  have h3 : i * circleToS3 z = circleToS3 z * i := by
    conv_rhs => rw [← h2, hq]
    rw [mul_assoc, mul_inv_cancel_left]
  have h4 : (i.1 * (circleToS3 z).1).imJ = ((circleToS3 z).1 * i.1).imJ :=
    congrArg (fun x : S3 => x.1.imJ) h3
  simp [i0, i1, i2, i3] at h4
  have hb : (z : ℂ).im = 0 := by linarith
  have hz := csq z
  rw [hb] at hz
  have ha : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
    refine mul_self_eq_one_iff.1 ?_
    linarith
  have h5 : q.1 * (circleToS3 z).1 = 1 := congrArg Subtype.val h1
  rcases ha with ha | ha
  · have hz1 : z = 1 := Circle.ext (Complex.ext (by simp [ha]) (by simp [hb]))
    rw [hz1, circleToS3_one, inv_one] at hq
    rw [hq, hz1]
    exact one_mem _
  · have hz1 : z = -1 := Circle.ext (Complex.ext (by simp [ha]) (by simp [hb]))
    have hq1 : q = -1 := by
      refine Subtype.ext ?_
      change q.1 = (-1 : ℍ[ℝ])
      rw [hz1, circleToS3_neg_one, mul_neg, mul_one] at h5
      rw [← h5, neg_neg]
    rw [hq1, hz1]
    exact Subgroup.mem_zpowers _

lemma sym_eq (A : SO3) (ψ : Function.End S3) (h : IsSymmetry A ψ) (q : S3) (hq : rot q = A) :
    ∃ z : Circle, ψ = act q z := by
  have h1 : ((rot q⁻¹, act q⁻¹ 1) * (A, ψ) : SO3 × Function.End S3) ∈ hopfSymmetries :=
    hopfSymmetries.mul_mem (act_sym q⁻¹ 1) h
  have h2 : IsSymmetry (rot q⁻¹ * A) (fun p => act q⁻¹ 1 (ψ p)) := h1
  rw [← hq, ← rot_mul, inv_mul_cancel, rot_one] at h2
  obtain ⟨z, hz⟩ := rigid _ h2
  refine ⟨z, funext fun p => ?_⟩
  have h3 : q⁻¹ * ψ p * circleToS3 1 = p * circleToS3 z := hz p
  rw [circleToS3_one, mul_one] at h3
  change ψ p = q * p * circleToS3 z
  rw [mul_assoc, ← h3, mul_inv_cancel_left]

noncomputable def liftSym : SpinC3 →* hopfSymmetries := QuotientGroup.lift signs toSym signs_le

lemma liftSym_mk (g : S3 × Circle) : liftSym (QuotientGroup.mk g) = toSym g := rfl

lemma liftSym_inj : Function.Injective liftSym := by
  refine (injective_iff_map_eq_one liftSym).2 fun g => ?_
  refine QuotientGroup.induction_on g fun x => ?_
  intro h
  rw [liftSym_mk] at h
  refine (QuotientGroup.eq_one_iff x).2 ?_
  refine mem_signs_of x.1 x.2 fun p => ?_
  rw [← toSym_snd, h]
  rfl

lemma liftSym_surj : Function.Surjective liftSym := by
  rintro ⟨⟨A, ψ⟩, h⟩
  obtain ⟨q, hq⟩ := rot_surj A
  obtain ⟨z, hz⟩ := sym_eq A ψ h q hq
  refine ⟨QuotientGroup.mk (q, z), ?_⟩
  rw [liftSym_mk]
  exact Subtype.ext (Prod.ext hq hz.symm)

noncomputable def symEquiv : SpinC3 ≃* hopfSymmetries :=
  MulEquiv.ofBijective liftSym ⟨liftSym_inj, liftSym_surj⟩

lemma symEquiv_mk (g : S3 × Circle) : symEquiv (QuotientGroup.mk g) = toSym g := rfl

noncomputable def toFib (a : S3) (g : SpinC3) : {x : SO3 × S3 // hopf x.2 = x.1.1 *ᵥ hopf a} :=
  ⟨((symEquiv g).1.1, (symEquiv g).1.2 a), (symEquiv g).2.2.1 a⟩

lemma toFib_inj (a : S3) : Function.Injective (toFib a) := by
  intro g g'
  refine QuotientGroup.induction_on g fun x => ?_
  refine QuotientGroup.induction_on g' fun y => ?_
  intro h
  have h1 : rot x.1 = rot y.1 := congrArg (fun t => t.1.1) h
  have h2 : x.1 * a * circleToS3 x.2 = y.1 * a * circleToS3 y.2 := congrArg (fun t => t.1.2) h
  obtain ⟨z, hz⟩ := sym_eq (rot y.1) (act x.1 x.2) (h1 ▸ act_sym x.1 x.2) y.1 rfl
  have h3 : x.1 * a * circleToS3 x.2 = y.1 * a * circleToS3 z := congrFun hz a
  have h4 : circleToS3 z = circleToS3 y.2 := mul_left_cancel (h3.symm.trans h2)
  have h5 : z = y.2 := Circle.ext (Complex.ext (congrArg (fun t : S3 => t.1.re) h4)
    (congrArg (fun t : S3 => t.1.imK) h4))
  refine symEquiv.injective ?_
  rw [symEquiv_mk, symEquiv_mk]
  refine Subtype.ext (Prod.ext h1 ?_)
  rw [h5] at hz
  exact hz

lemma toFib_surj (a : S3) : Function.Surjective (toFib a) := by
  rintro ⟨⟨A, b⟩, h⟩
  obtain ⟨q, hq⟩ := rot_surj A
  have h' : hopf b = rotM q.1 *ᵥ hopf a := by
    have : rotM q.1 = A.1 := congrArg Subtype.val hq
    rw [this]; exact h
  rw [← hopf_mul] at h'
  obtain ⟨z, hz⟩ := fibre _ _ h'.symm
  exact ⟨QuotientGroup.mk (q, z), Subtype.ext (Prod.ext hq hz.symm)⟩

lemma cont_val : Continuous (fun p : S3 => p.1) := continuous_subtype_val

def kQ : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
@[simp] lemma kQ_re : kQ.re = 0 := rfl
@[simp] lemma kQ_imI : kQ.imI = 0 := rfl
@[simp] lemma kQ_imJ : kQ.imJ = 0 := rfl
@[simp] lemma kQ_imK : kQ.imK = 1 := rfl

lemma circ_cont : Continuous (fun z : Circle => (z : ℂ)) := by
  first
    | exact continuous_induced_dom
    | exact continuous_subtype_val
    | fun_prop

lemma circleToS3_cont : Continuous circleToS3 := by
  refine Continuous.subtype_mk ?_ _
  have e : ∀ z : Circle, circleToQuaternion z =
      ((z : ℂ).re) • (1 : ℍ[ℝ]) + ((z : ℂ).im) • kQ := fun z => by
    have e1 : (circleToQuaternion z).re = (z : ℂ).re := rfl
    have e2 : (circleToQuaternion z).imI = 0 := rfl
    have e3 : (circleToQuaternion z).imJ = 0 := rfl
    have e4 : (circleToQuaternion z).imK = (z : ℂ).im := rfl
    ext <;> simp [e1, e2, e3, e4]
  rw [funext e]
  exact ((Complex.continuous_re.comp circ_cont).smul continuous_const).add
    ((Complex.continuous_im.comp circ_cont).smul continuous_const)

lemma rot_cont : Continuous rot := by
  refine Continuous.subtype_mk ?_ _
  have c0 : Continuous fun q : S3 => q.1.re := pRe.continuous.comp cont_val
  have c1 : Continuous fun q : S3 => q.1.imI := pI.continuous.comp cont_val
  have c2 : Continuous fun q : S3 => q.1.imJ := pJ.continuous.comp cont_val
  have c3 : Continuous fun q : S3 => q.1.imK := pK.continuous.comp cont_val
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [rotM] <;> fun_prop

lemma toFib_cont (a : S3) : Continuous (toFib a) := by
  refine (QuotientGroup.isQuotientMap_mk signs).continuous_iff.2 ?_
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk (rot_cont.comp continuous_fst) ?_
  change Continuous fun g : S3 × Circle => g.1 * a * circleToS3 g.2
  exact (continuous_fst.mul continuous_const).mul (circleToS3_cont.comp continuous_snd)

lemma center_SO3 (C : SO3) (h : ∀ A : SO3, C * A = A * C) : C = 1 := by
  have hd : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      C.1 * M = M * C.1 := fun M hM => congrArg Subtype.val (h ⟨M, hM⟩)
  have m1 := hd !![1,0,0;0,-1,0;0,0,-1] (by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · rw [Matrix.det_fin_three]; simp)
  have m2 := hd !![-1,0,0;0,-1,0;0,0,1] (by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · rw [Matrix.det_fin_three]; simp)
  have m3 := hd !![0,0,1;1,0,0;0,1,0] (by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply]
    · rw [Matrix.det_fin_three]; simp)
  have a01 := congrFun (congrFun m1 0) 1
  have a02 := congrFun (congrFun m1 0) 2
  have a10 := congrFun (congrFun m1 1) 0
  have a20 := congrFun (congrFun m1 2) 0
  have a12 := congrFun (congrFun m2 1) 2
  have a21 := congrFun (congrFun m2 2) 1
  have b0 := congrFun (congrFun m3 1) 0
  have b1 := congrFun (congrFun m3 2) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at a01 a02 a10 a20 a12 a21 b0 b1
  have z01 : C.1 0 1 = 0 := by linarith
  have z02 : C.1 0 2 = 0 := by linarith
  have z10 : C.1 1 0 = 0 := by linarith
  have z20 : C.1 2 0 = 0 := by linarith
  have z12 : C.1 1 2 = 0 := by linarith
  have z21 : C.1 2 1 = 0 := by linarith
  have hdet := C.2.2
  have hdet' : C.1.det = 1 := hdet
  rw [Matrix.det_fin_three, z01, z02, z10, z20, z12, z21, b1, b0] at hdet'
  have hc : C.1 0 0 = 1 := by
    have h3 : (C.1 0 0 - 1) * ((C.1 0 0 + 1/2)^2 + 3/4) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h3 | h3
    · linarith
    · nlinarith [sq_nonneg (C.1 0 0 + 1/2)]
  refine Subtype.ext ?_
  change C.1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [z01, z02, z10, z20, z12, z21, b0, b1, hc]

lemma neg_one_notMem : ((-1 : S3), (1 : Circle)) ∉ signs := by
  intro h
  have h1 := signs_le h
  rw [MonoidHom.mem_ker] at h1
  have h2 : (toSym (-1, 1)).1.2 1 = (1 : S3) := by rw [h1]; rfl
  rw [toSym_snd] at h2
  have h3 : ((-1 : ℍ[ℝ]) * 1 * (circleToS3 1).1).re = (1 : ℍ[ℝ]).re := congrArg (fun t : S3 => t.1.re) h2
  simp at h3
  norm_num at h3

lemma not_split (e : SpinC3 ≃* SO3 × Circle) : False := by
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : S3, i.1.re = 0 ∧ i.1.imI = 1 ∧ i.1.imJ = 0 ∧ i.1.imK = 0 :=
    ⟨⟨⟨0, 1, 0, 0⟩, mem_of_nsq _ (by norm_num)⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, j0, j1, j2, j3⟩ : ∃ i : S3, i.1.re = 0 ∧ i.1.imI = 0 ∧ i.1.imJ = 1 ∧ i.1.imK = 0 :=
    ⟨⟨⟨0, 0, 1, 0⟩, mem_of_nsq _ (by norm_num)⟩, rfl, rfl, rfl, rfl⟩
  have hij : i * j = -1 * (j * i) := by
    refine Subtype.ext ?_
    change i.1 * j.1 = (-1 : ℍ[ℝ]) * (j.1 * i.1)
    rw [neg_mul, one_mul]
    ext <;> simp [i0, i1, i2, i3, j0, j1, j2, j3]
  let mk : S3 × Circle →* SpinC3 := QuotientGroup.mk' signs
  have hc : ∀ g, mk (-1, 1) * g = g * mk (-1, 1) := by
    intro g
    refine QuotientGroup.induction_on g fun x => ?_
    change mk (-1, 1) * mk x = mk x * mk (-1, 1)
    rw [← map_mul, ← map_mul]
    refine congrArg mk (Prod.ext (Subtype.ext ?_) ?_)
    · change (-1 : ℍ[ℝ]) * x.1.1 = x.1.1 * (-1 : ℍ[ℝ])
      rw [neg_mul, one_mul, mul_neg, mul_one]
    · change 1 * x.2 = x.2 * 1
      rw [one_mul, mul_one]
  have h1 : mk (i, 1) * mk (j, 1) = mk (-1, 1) * (mk (j, 1) * mk (i, 1)) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    refine congrArg mk (Prod.ext hij ?_)
    change (1 : Circle) * 1 = 1 * (1 * 1)
    simp
  have h2 := congrArg e h1
  rw [map_mul, map_mul, map_mul] at h2
  have h3 : (e (mk (-1, 1))).2 = 1 := by
    have h4 := congrArg Prod.snd h2
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, mul_comm (e (mk (i, 1))).2] at h4
    exact right_eq_mul.1 h4
  have h5 : (e (mk (-1, 1))).1 = 1 := by
    refine center_SO3 _ fun A => ?_
    obtain ⟨g, hg⟩ := e.surjective (A, 1)
    have h6 := congrArg (fun t => (e t).1) (hc g)
    simp only [map_mul, Prod.fst_mul, hg] at h6
    exact h6
  have h7 : mk (-1, 1) = 1 := e.injective ((Prod.ext h5 h3).trans (map_one e).symm)
  exact neg_one_notMem ((QuotientGroup.eq_one_iff _).1 h7)

lemma circle_worth (A : SO3) : ∃ ψ : S3 → S3, IsSymmetry A ψ ∧
    ∀ ψ' : S3 → S3, IsSymmetry A ψ' ↔ ∃ z : Circle, ∀ p : S3, ψ' p = ψ p * circleToS3 z := by
  obtain ⟨q, rfl⟩ := rot_surj A
  have e : ∀ z p, act q z p = act q 1 p * circleToS3 z := fun z p => by
    change q * p * circleToS3 z = q * p * circleToS3 1 * circleToS3 z
    rw [circleToS3_one, mul_one]
  refine ⟨act q 1, act_sym q 1, fun ψ' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨z, hz⟩ := sym_eq (rot q) ψ' h q rfl
    exact ⟨z, fun p => (congrFun hz p).trans (e z p)⟩
  · rintro ⟨z, hz⟩
    have hz' : ψ' = act q z := funext fun p => (hz p).trans (e z p).symm
    rw [hz']
    exact act_sym q z

end OMA.HopfSymmetries

open OMA.HopfSymmetries in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482_c2.main := by
  refine ⟨⟨symEquiv, fun q z p => rfl, fun a => ?_⟩, circle_worth, ⟨fun e => not_split (symEquiv.trans e)⟩⟩
  have hb : Continuous (Equiv.ofBijective (toFib a) ⟨toFib_inj a, toFib_surj a⟩) := toFib_cont a
  exact ⟨hb.homeoOfEquivCompactToT2, fun g => rfl⟩
