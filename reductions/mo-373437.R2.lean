import OMAStatements.S_mo_373437

-- Reduction mo-373437.R2
-- Credit: @kumagi

/-!
# Propagating inertia using arbitrary local frames
-/
namespace OMA.R_mo_373437_R2

open OMA.S_mo_373437 Matrix Filter
open scoped Matrix.Norms.Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The identity plus a homogeneous quadratic term covers a neighborhood of zero. -/
lemma quadOpen {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (L R : E →L[ℝ] E) :
    ∀ᶠ D in 𝓝 (0 : E), ∃ X, X + L X * R X = D := by
  let f : E → E := fun X => X + L X * R X
  have h : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) 0 := by
    have hq := (L.hasStrictFDerivAt (x := 0)).mul' R.hasStrictFDerivAt
    have hs := (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : E)).add hq
    simpa [f, Pi.add_def, Pi.mul_def] using hs
  have hmap : Filter.map f (𝓝 0) = 𝓝 0 := by
    rw [h.map_nhds_eq_of_surj (by simp)]
    simp [f]
  rw [← hmap, eventually_map]
  exact Eventually.of_forall (fun X => ⟨X, rfl⟩)

lemma liftNearby (A : Matrix ι ι ℝ) (ha : Aᵀ = A) (hu : IsUnit A.det) :
    ∀ᶠ B in 𝓝 A, Bᵀ = B → ∃ P : Matrix ι ι ℝ, Pᵀ * A * P = B := by
  let Q : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A⁻¹).comp
      ((1/2 : ℝ) • ContinuousLinearMap.id ℝ _)
  let T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let L := T.comp Q
  let R := (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A).comp Q
  have ht : Tendsto (fun B => B - A) (𝓝 A) (𝓝 0) := by
    simpa using (tendsto_id (α := Matrix ι ι ℝ) (x := 𝓝 A)).sub_const A
  filter_upwards [ht.eventually (quadOpen L R)] with B hB
  intro hb
  obtain ⟨X, hx⟩ := hB
  change X + (Q X)ᵀ * (A * Q X) = B - A at hx
  have hs : Xᵀ = X := by
    have he := congrArg Matrix.transpose hx
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, ha,
      transpose_sub, hb, ha, Matrix.mul_assoc] at he
    exact add_right_cancel (he.trans hx.symm)
  have hq : A * Q X = (1/2 : ℝ) • X := by
    change A * (A⁻¹ * ((1/2 : ℝ) • X)) = _
    rw [← Matrix.mul_assoc, mul_nonsing_inv A hu, Matrix.one_mul]
  have hq' := congrArg Matrix.transpose hq
  rw [transpose_mul, ha, transpose_smul, hs] at hq'
  refine ⟨1 + Q X, ?_⟩
  rw [transpose_add, transpose_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc]
  rw [hq', hq, add_assoc, ← add_assoc ((1/2:ℝ) • X)]
  rw [← add_smul, show (1/2:ℝ)+1/2 = 1 by norm_num, one_smul]
  rw [hq] at hx
  rw [hx, add_sub_cancel]

lemma congrChain {A B C P Q : Matrix ι ι ℝ} (hp : IsUnit P.det) (hp' : Pᵀ*A*P=B)
    (hq : IsUnit Q.det) (hq' : Qᵀ*B*Q=C) :
    ∃ U : Matrix ι ι ℝ, IsUnit U.det ∧ Uᵀ*A*U=C := by
  refine ⟨P*Q, by rw [det_mul]; exact hp.mul hq, ?_⟩
  rw [← hp'] at hq'
  simpa only [transpose_mul, Matrix.mul_assoc] using hq'

lemma congrIff {A B C P : Matrix ι ι ℝ} (hp : IsUnit P.det) (he : Pᵀ*A*P=B) :
    (∃ U : Matrix ι ι ℝ, IsUnit U.det ∧ Uᵀ*A*U=C) ↔
    (∃ U : Matrix ι ι ℝ, IsUnit U.det ∧ Uᵀ*B*U=C) := by
  constructor
  · rintro ⟨U, hu, hU⟩
    have hinv : IsUnit P⁻¹.det := by
      rw [det_nonsing_inv, Ring.inverse_eq_inv]
      exact hp.inv
    refine congrChain hinv ?_ hu hU
    rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      mul_nonsing_inv P hp, transpose_one, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv P hp, Matrix.mul_one]
  · rintro ⟨U, hu, hU⟩
    exact congrChain hp he hu hU

lemma nearCongr {A : Matrix ι ι ℝ} (ha : Aᵀ = A) (hu : IsUnit A.det) :
    ∀ᶠ B in 𝓝 A, Bᵀ = B → IsUnit B.det →
      ∃ P : Matrix ι ι ℝ, IsUnit P.det ∧ Pᵀ * A * P = B := by
  filter_upwards [liftNearby A ha hu] with B hB
  intro hb hb'
  obtain ⟨P, he⟩ := hB hb
  refine ⟨P, ?_, he⟩
  rw [← he, det_mul] at hb'
  exact isUnit_of_mul_isUnit_right hb'

lemma propagate {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (H : X → Matrix ι ι ℝ)
    (hs : ∀ x, (H x)ᵀ = H x) (hu : ∀ x, IsUnit (H x).det)
    (hc : ∀ x, ∃ F : X → Matrix ι ι ℝ, ContinuousAt F x ∧
      ∀ᶠ y in 𝓝 x, ∃ P : Matrix ι ι ℝ,
        IsUnit P.det ∧ Pᵀ * H y * P = F y)
    (a : X) : ∀ x, ∃ P : Matrix ι ι ℝ, IsUnit P.det ∧ Pᵀ * H x * P = H a := by
  let W (B : Matrix ι ι ℝ) := ∃ U : Matrix ι ι ℝ, IsUnit U.det ∧ Uᵀ*B*U = H a
  have h0 : ∃ x, W (H x) := ⟨a, 1, by simp, by simp⟩
  have hloc (x : X) : ∀ᶠ y in 𝓝 x, W (H x) ↔ W (H y) := by
    obtain ⟨F, hf, h⟩ := hc x
    have haux (y : X) (P : Matrix ι ι ℝ)
        (hp : IsUnit P.det) (he : Pᵀ * H y * P = F y) :
        (F y)ᵀ = F y ∧ IsUnit (F y).det ∧ (W (H y) ↔ W (F y)) := by
      refine ⟨?_, ?_, congrIff hp he⟩
      · rw [← he, transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]
      · rw [← he, det_mul, det_mul, det_transpose]
        exact (hp.mul (hu y)).mul hp
    obtain ⟨P, hp, he⟩ := h.self_of_nhds
    obtain ⟨h1, h2, h3⟩ := haux x P hp he
    filter_upwards [h, hf.eventually (nearCongr h1 h2)] with y hy hn
    obtain ⟨Q, hq, heq⟩ := hy
    obtain ⟨h4, h5, h6⟩ := haux y Q hq heq
    obtain ⟨U, hu, heU⟩ := hn h4 h5
    exact h3.trans ((congrIff hu heU).trans h6.symm)
  let S := {x | W (H x)}
  have hcl : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      exact (hloc x).mono (fun _ he hy => hx (he.mpr hy))
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      exact (hloc x).mono (fun _ he => he.mp hx)
  intro x
  change x ∈ S
  rw [hcl.eq_univ h0]
  exact Set.mem_univ x

lemma sphereConnected : PreconnectedSpace Sphere6 := by
  apply isPreconnected_iff_preconnectedSpace.mp
  apply isPreconnected_sphere
  rw [← Module.finrank_eq_rank]
  norm_num

/-- The angle condition between A and the comparison form J is preserved
along their straight segment. In particular there can be no singular point. -/
lemma segmentUnit {A J : Matrix ι ι ℝ}
    (h : ∀ v : ι → ℝ, v ≠ 0 → 0 < (J *ᵥ v) ⬝ᵥ (A *ᵥ v))
    (t : Set.Icc (0:ℝ) 1) : IsUnit (((1-t.val) • J + t.val • A).det) := by
  rw [isUnit_iff_ne_zero]
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hJ : J *ᵥ v ≠ 0 := by
    intro h0
    simpa [h0] using h v hv
  have hpos : 0 < (J *ᵥ v) ⬝ᵥ (J *ᵥ v) := by
    apply lt_of_le_of_ne
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · exact Ne.symm (mt dotProduct_self_eq_zero.mp hJ)
  rw [add_mulVec, smul_mulVec, smul_mulVec] at he
  have hh := congrArg (fun w => (J *ᵥ v) ⬝ᵥ w) he
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hh
  rcases t.property.1.eq_or_lt with ht | ht
  · rw [← ht] at hh
    linarith
  · exact (ne_of_gt (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) hpos.le) (mul_pos ht (h v hv)))) hh

lemma segmentCongr {A J : Matrix ι ι ℝ} (ha : Aᵀ = A) (hj : Jᵀ = J)
    (h : ∀ v : ι → ℝ, v ≠ 0 → 0 < (J *ᵥ v) ⬝ᵥ (A *ᵥ v)) :
    ∃ P : Matrix ι ι ℝ, IsUnit P.det ∧ Pᵀ*A*P = J := by
  let F (t : Set.Icc (0:ℝ) 1) := (1-t.val) • J + t.val • A
  have hc : Continuous F := by unfold F; fun_prop
  have hs : ∀ t, (F t)ᵀ = F t := by
    intro t
    simp only [F, transpose_add, transpose_smul, hj, ha]
  have he := propagate F hs (segmentUnit h)
    (fun t => ⟨F, hc.continuousAt, Eventually.of_forall (fun y => ⟨1, by simp, by simp⟩)⟩)
    ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
  simpa [F] using he

lemma bijectiveProduct {α β γ : Type} [Fintype β] [Fintype γ]
    {P : Matrix α β ℝ} {Q : Matrix β γ ℝ}
    (hp : Function.Bijective P.mulVec) (hq : Function.Bijective Q.mulVec) :
    Function.Bijective (P * Q).mulVec := by
  have hf : (P * Q).mulVec = P.mulVec ∘ Q.mulVec :=
    funext (fun v => (mulVec_mulVec v P Q).symm)
  rw [hf]
  exact hp.comp hq

lemma unitBijective {P : Matrix ι ι ℝ} (hp : IsUnit P.det) :
    Function.Bijective P.mulVec := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mpr hp
  exact ⟨mulVec_injective_of_isUnit h, mulVec_surjective_iff_isUnit.mpr h⟩

/-- Pair symmetry for the coordinate curvature expression. -/
def H1 : Prop :=
  ∀ (g : SmoothMetric 6 Sphere6) (x : Sphere6), (curvatureForm g x)ᵀ = curvatureForm g x

/-- Only the representatives in a local frame must be continuous at the center.
No regularity is required of the chart choice or of the transition matrices. -/
def H2 : Prop :=
  ∀ (g : SmoothMetric 6 Sphere6) (x : Sphere6),
    ∃ F : Sphere6 → Matrix BivectorIndex BivectorIndex ℝ, ContinuousAt F x ∧
      ∀ᶠ y in 𝓝 x, ∃ P : Matrix BivectorIndex BivectorIndex ℝ,
        IsUnit P.det ∧ Pᵀ * curvatureForm g y * P = F y

/-- Global scalar nonvanishing and one local test. For a symmetric matrix the
mixed 6-by-9 terms cancel from the test, so the two diagonal blocks need only
be positive and negative definite respectively, without normalization. -/
def H3 : Prop :=
  ∃ g : SmoothMetric 6 Sphere6, (∀ x, (curvatureForm g x).det ≠ 0) ∧
    ∃ (a : Sphere6) (U : Matrix BivectorIndex (Fin 6 ⊕ Fin 9) ℝ),
      Function.Bijective U.mulVec ∧
      let J : Matrix (Fin 6 ⊕ Fin 9) (Fin 6 ⊕ Fin 9) ℝ :=
        diagonal (Sum.elim (fun _ => 1) (fun _ => -1))
      ∀ v : (Fin 6 ⊕ Fin 9) → ℝ, v ≠ 0 →
        0 < (J *ᵥ v) ⬝ᵥ ((Uᵀ * curvatureForm g a * U) *ᵥ v)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_373437.main := by
  intro h₁ h₂ h₃
  obtain ⟨g, hd, a, U, hu, h⟩ := h₃
  have hs : (Uᵀ * curvatureForm g a * U)ᵀ = Uᵀ * curvatureForm g a * U := by
    rw [transpose_mul, transpose_mul, transpose_transpose, h₁, Matrix.mul_assoc]
  obtain ⟨Q, hq, heq⟩ := segmentCongr hs (diagonal_transpose _) h
  let : PreconnectedSpace Sphere6 := sphereConnected
  refine ⟨g, fun x => ?_⟩
  obtain ⟨P, hp, hep⟩ := propagate (curvatureForm g) (h₁ g)
    (fun y => isUnit_iff_ne_zero.mpr (hd y)) (h₂ g) a x
  refine ⟨P * (U * Q), bijectiveProduct (unitBijective hp)
    (bijectiveProduct hu (unitBijective hq)), ?_⟩
  rw [← hep] at heq
  simpa only [transpose_mul, Matrix.mul_assoc] using heq
end OMA.R_mo_373437_R2

