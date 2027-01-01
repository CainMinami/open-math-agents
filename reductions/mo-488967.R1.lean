import OMAStatements.S_mo_488967
import Mathlib

-- Reduction mo-488967.R1 of Universal group C*-algebra with the WEP
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_488967_R1

open OMA.S_mo_488967
open scoped InnerProductSpace ComplexConjugate CStarAlgebra
open Filter Topology
universe u
variable {G H : Type u} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- The two relations of Thompson's group F. The nonamenability input is separate
-- from the operator inequality below. See OpenAI, Thompson's group F is
-- nonamenable, and the finite-subset argument by K. Juschenko (arXiv:2612.04474).
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G) (a b : G),
    Subgroup.closure ({a,b} : Set G) = ⊤ ∧
    Commute (a * b⁻¹) (a⁻¹ * b * a) ∧
    Commute (a * b⁻¹) ((a^2)⁻¹ * b * a^2) ∧
    ¬ Amenable G

-- One finite vector test. The four input vectors are x, y, Nx and the adjoint of N applied to y.
-- The output tuple need only decrease their Gram matrix in the positive order
-- and meet one real lower bound. We handle the other signs with zero or identity.
def H2 : Prop :=
  ∀ (G : Type) [Group G] (a b : G), Subgroup.closure ({a,b} : Set G) = ⊤ →
    Commute (a * b⁻¹) (a⁻¹ * b * a) →
    Commute (a * b⁻¹) ((a^2)⁻¹ * b * a^2) →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : G →* unitary (H →L[ℂ] H)), Universal ρ →
    ∀ N : H →L[ℂ] H, N ^ 3 = 0 → Commute (ρ a : H →L[ℂ] H) N →
      Commute (ρ b : H →L[ℂ] H) N →
    ∀ (J : Type) [Fintype J] (A T : J → (H →L[ℂ] H)) (x y : J → H) (c : J → ℝ),
      (∀ j, A j ∈ ({1, (ρ a : H →L[ℂ] H), (ρ b : H →L[ℂ] H)} : Set (H →L[ℂ] H))) →
      let X : J × Fin 4 → H := fun p => ![x p.1, y p.1, N (x p.1), star N (y p.1)] p.2
      let r := ∑ j, c j * RCLike.re ⟪A j (x j), y j⟫_ℂ
      0 < r →
      (∑ j, c j * RCLike.re ⟪(T j * N - N * T j) (x j), y j⟫_ℂ) < 0 →
      ∀ ε : ℝ, 0 < ε → ∃ Y : J × Fin 4 → H,
        (∀ d : J × Fin 4 → ℂ, ‖∑ p, d p • Y p‖ ≤ ‖∑ p, d p • X p‖) ∧
        r - ε ≤ ∑ j, c j * RCLike.re
          (⟪A j (Y (j,0)), Y (j,1)⟫_ℂ + ⟪T j (Y (j,2)), Y (j,1)⟫_ℂ -
            ⟪T j (Y (j,0)), Y (j,3)⟫_ℂ)

-- Pointwise weak operator compactness. Use scalar limits and the Riesz map.
open ContinuousLinearMap
variable {ι : Type*}

lemma op_limit (p : Ultrafilter ι) (A : ι → H →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ‖A i‖ ≤ C) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ C ∧
      ∀ x y, Tendsto (fun i => ⟪A i x, y⟫_ℂ) p (𝓝 ⟪T x, y⟫_ℂ) := by
  have aux (x y : H) : ∃ z : ℂ, ‖z‖ ≤ C * ‖x‖ * ‖y‖ ∧
      Tendsto (fun i => ⟪A i x, y⟫_ℂ) p (𝓝 z) := by
    let f := fun i => ⟪A i x, y⟫_ℂ
    have h : ↑(Ultrafilter.map f p) ≤ 𝓟 (Metric.closedBall (0 : ℂ) (C * ‖x‖ * ‖y‖)) := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      apply Filter.mem_map.mpr
      apply Filter.Eventually.of_forall
      intro i
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((A i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _))) (norm_nonneg _))
    obtain ⟨z,hz,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ h
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Ultrafilter.coe_map] at ht
    exact ⟨z,hz,ht⟩
  choose b hnorm ht using aux
  let B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
    { toFun := fun x =>
        { toFun := b x
          map_add' := by
            intro y z
            exact tendsto_nhds_unique (ht x (y + z))
              (by simpa only [inner_add_right] using (ht x y).add (ht x z))
          map_smul' := by
            intro r y
            simp only [RingHom.id_apply, smul_eq_mul]
            apply tendsto_nhds_unique (ht x (r • y))
            simp only [inner_smul_right]
            exact (ht x y).const_mul r }
      map_add' := by
        intro x y
        ext z
        change b (x + y) z = b x z + b y z
        apply tendsto_nhds_unique (ht (x+y) z)
        simp only [map_add, inner_add_left]
        exact (ht x z).add (ht y z)
      map_smul' := by
        intro r x
        ext z
        change b (r • x) z = _ * b x z
        apply tendsto_nhds_unique (ht (r • x) z)
        simp only [map_smul, inner_smul_left]
        exact (ht x z).const_mul _ }
  let T := InnerProductSpace.continuousLinearMapOfBilin (B.mkContinuous₂ C hnorm)
  have hT (x y : H) : ⟪T x, y⟫_ℂ = b x y :=
    InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _
  refine ⟨T, T.opNorm_le_bound hC (fun x => ?_), fun x y => by rw [hT]; exact ht _ _⟩
  have he := hnorm x (T x)
  rw [← hT, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq] at he
  rcases eq_or_ne (T x) 0 with hx | hx
  · rw [hx, norm_zero]; exact mul_nonneg hC (norm_nonneg _)
  · exact le_of_mul_le_mul_right he (norm_pos_iff.mpr hx)

-- Detect a negative part by compressing with that negative part.
open scoped CStarAlgebra
lemma positive_test {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : IsSelfAdjoint a)
    (ht : ∀ b : A, 0 ≤ -(star b * a * b) → star b * a * b = 0) : 0 ≤ a := by
  have hn := CFC.negPart_nonneg a
  have h : star a⁻ * a * a⁻ = -(star a⁻ * a⁻ * a⁻) := by
    conv_lhs => arg 1; arg 2; rw [← CFC.posPart_sub_negPart a ha]
    rw [mul_assoc, sub_mul, CFC.posPart_mul_negPart, zero_sub, mul_neg, mul_assoc]
  have h0 := ht a⁻ (by rw [h, neg_neg]; exact star_left_conjugate_nonneg hn _)
  rw [h, neg_eq_zero] at h0
  apply (CFC.negPart_eq_zero_iff a ha).mp
  have h1 := (IsSelfAdjoint.of_nonneg hn).star_eq
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  rw [h1] at h0
  rw [star_mul, star_star, ← mul_assoc, h1, h0, zero_mul]

-- A positive matrix with a zero diagonal entry has a zero corresponding row.
section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma zero_corner {n : Type*} [Fintype n] [Nonempty n] {M : CStarMatrix n n A} (h : 0 ≤ M)
    (i j : n) (hii : M i i = 0) : M i j = 0 := by
  rw [StarOrderedRing.nonneg_iff] at h
  suffices 0 ≤ M i i ∧ (M i i = 0 → M i j = 0) from this.2 hii
  clear hii
  induction h using AddSubmonoid.closure_induction with
  | zero => exact ⟨le_rfl, fun _ => rfl⟩
  | mem X hX =>
    obtain ⟨B,rfl⟩ := hX
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    refine ⟨Finset.sum_nonneg (fun k _ => star_mul_self_nonneg _), ?_⟩
    intro he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => star_mul_self_nonneg (B k i))).mp he
    exact Finset.sum_eq_zero fun k hk => by
      rw [(CStarRing.star_mul_self_eq_zero_iff _).mp (hz k hk), star_zero, zero_mul]
  | add X Y _ _ hx hy =>
    change 0 ≤ X i i + Y i i ∧ (X i i + Y i i = 0 → X i j + Y i j = 0)
    refine ⟨add_nonneg hx.1 hy.1, fun he => ?_⟩
    obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).mp he
    rw [hx.2 h1, hy.2 h2, add_zero]

-- A three-by-three Gram matrix proves the fixed-unitary identity.
lemma cp_left (Φ : A →CP A) (h1 : Φ 1 = 1) (U : unitary A)
    (hf : Φ U = U) (hs : Φ (star (U : A)) = star (U : A)) (T : A) :
    Φ (star (U : A) * T) = star (U : A) * Φ T := by
  let X : CStarMatrix (Fin 3) (Fin 3) A :=
    CStarMatrix.ofMatrix !![1, (U : A), T; 0, 0, 0; 0, 0, 0]
  let D : CStarMatrix (Fin 3) (Fin 3) A :=
    CStarMatrix.ofMatrix !![-(U : A), 0, 0; 1, 0, 0; 0, 1, 0]
  have hm := Φ.map_cstarMatrix_nonneg _ (star_mul_self_nonneg X)
  have hh := star_left_conjugate_nonneg hm D
  have h0 : (star D * (star X * X).map Φ * D) 0 0 = 0 := by
    simp [X, D, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.map_apply,
      CStarMatrix.ofMatrix_apply, Fin.sum_univ_succ, h1, hf, hs, U.property.1]
  have h := zero_corner hh 0 1 h0
  simp [X, D, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.map_apply,
    CStarMatrix.ofMatrix_apply, Fin.sum_univ_succ] at h
  exact (neg_add_eq_zero.mp h).symm

end

-- Check matrix positivity using diagonal entries of all congruences.
lemma pos_diag {n : Type*} [Fintype n] {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {M : CStarMatrix n n A} (h : 0 ≤ M) (i : n) : 0 ≤ M i i := by
  rw [StarOrderedRing.nonneg_iff] at h
  induction h using AddSubmonoid.closure_induction with
  | zero => exact le_rfl
  | mem X hX =>
    obtain ⟨B,rfl⟩ := hX
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg _
  | add X Y _ _ hx hy => exact add_nonneg hx hy

lemma pos_matrix {n : Type*} [Fintype n] {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {M : CStarMatrix n n A} (h : IsSelfAdjoint M)
    (hd : ∀ (B : CStarMatrix n n A) i, 0 ≤ (star B * M * B) i i) : 0 ≤ M := by
  classical
  cases isEmpty_or_nonempty n with
  | inl hn =>
    have hm : M = 0 := CStarMatrix.ext fun i => isEmptyElim i
    exact hm.symm.le
  | inr hn =>
    refine positive_test M h (fun b hb => neg_eq_zero.mp ?_)
    apply CStarMatrix.ext
    intro i j
    apply zero_corner hb
    exact le_antisymm (neg_nonpos.mpr (hd b i)) (pos_diag hb i)

-- These tests are closed under entrywise weak operator limits.
lemma limit_nonneg {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : Filter ι} [p.NeBot] {T : H →L[ℂ] H}
    {f : ι → H →L[ℂ] H} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ x, Tendsto (fun i => ⟪f i x, x⟫_ℂ) p (𝓝 ⟪T x, x⟫_ℂ)) : 0 ≤ T := by
  rw [nonneg_iff_isPositive,isPositive_iff_complex]
  intro x
  have hi (i : ι) := (isPositive_iff_complex _).mp ((nonneg_iff_isPositive _).mp (hf i)) x
  have hr := (RCLike.continuous_re.tendsto _).comp (h x)
  refine ⟨?_,ge_of_tendsto hr (Eventually.of_forall fun i => (hi i).2)⟩
  apply tendsto_nhds_unique _ (h x)
  exact ((RCLike.continuous_ofReal.tendsto _).comp hr).congr'
    (Eventually.of_forall fun i => (hi i).1)

lemma matrix_limit {p : Filter ι} [p.NeBot] {n : Type*} [Fintype n]
    {M : CStarMatrix n n (H →L[ℂ] H)} {f : ι → CStarMatrix n n (H →L[ℂ] H)}
    (hf : ∀ i, 0 ≤ f i)
    (h : ∀ j k x y, Tendsto (fun i => ⟪f i j k x, y⟫_ℂ) p (𝓝 ⟪M j k x,y⟫_ℂ)) : 0 ≤ M := by
  apply pos_matrix
  · apply CStarMatrix.ext
    intro j k
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    apply tendsto_nhds_unique _ (h j k x y)
    rw [CStarMatrix.star_apply, star_eq_adjoint, adjoint_inner_left, ← inner_conj_symm]
    apply (h k j y x).star.congr'
    apply Eventually.of_forall
    intro i
    change conj ⟪f i k j y, x⟫_ℂ = _
    rw [inner_conj_symm, ← adjoint_inner_left, ← star_eq_adjoint, ← CStarMatrix.star_apply,
      (IsSelfAdjoint.of_nonneg (hf i)).star_eq]
  · intro B j
    apply limit_nonneg (p := p) (f := fun i => (star B * f i * B) j j)
      (fun i => pos_diag (star_left_conjugate_nonneg (hf i) _) j)
    intro x
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, mul_apply_eq_comp,
      _root_.sum_apply, sum_inner, star_eq_adjoint, adjoint_inner_left]
    refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
    exact h _ _ _ _

lemma cp_limit (p : Ultrafilter ι) (f : ι → (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hb : ∀ i T, ‖f i T‖ ≤ ‖T‖) :
    ∃ Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ T, ‖Φ T‖ ≤ ‖T‖) ∧
      ∀ T x y, Tendsto (fun i => ⟪f i T x,y⟫_ℂ) p (𝓝 ⟪Φ T x,y⟫_ℂ) := by
  choose L hL ht using fun T => op_limit p (fun i => f i T) (norm_nonneg T) (fun i => hb i T)
  let F : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := L
      map_add' := by
        intro T S
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_right ℂ
        intro y
        apply tendsto_nhds_unique (ht (T+S) x y)
        simp only [map_add, add_apply, inner_add_left]
        exact (ht T x y).add (ht S x y)
      map_smul' := by
        intro c T
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_right ℂ
        intro y
        apply tendsto_nhds_unique (ht (c • T) x y)
        simp only [map_smul, smul_apply, inner_smul_left, RingHom.id_apply]
        exact (ht T x y).const_mul _ }
  have hcp (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) (hM : 0 ≤ M) :
      0 ≤ M.map F :=
    matrix_limit (ι := ι) (p := (p : Filter ι)) (M := M.map F) (f := fun i => M.map (f i))
      (fun i => (f i).map_cstarMatrix_nonneg M hM) (fun j k x y => ht (M j k) x y)
  exact ⟨⟨F,hcp⟩,hL,ht⟩

-- Convex combinations and single contractions supply the comparison maps.
lemma mix_cp (Φ Ψ : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hb : ∀ T, ‖Φ T‖ ≤ ‖T‖) (hc : ∀ T, ‖Ψ T‖ ≤ ‖T‖) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1) :
    ∃ L : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ T, ‖L T‖ ≤ ‖T‖) ∧
      ∀ T, L T = r • Φ T + s • Ψ T := by
  let F : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) := r • Φ.toLinearMap + s • Ψ.toLinearMap
  have hcp (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) (hM : 0 ≤ M) :
      0 ≤ M.map F := by
    have he : M.map F = r • M.map Φ + s • M.map Ψ := CStarMatrix.ext fun _ _ => rfl
    rw [he]
    exact add_nonneg (smul_nonneg hr (Φ.map_cstarMatrix_nonneg M hM))
      (smul_nonneg hs (Ψ.map_cstarMatrix_nonneg M hM))
  refine ⟨⟨F,hcp⟩, fun T => ?_, fun T => rfl⟩
  change ‖r • Φ T + s • Ψ T‖ ≤ ‖T‖
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs]
  calc
    _ ≤ r * ‖T‖ + s * ‖T‖ := add_le_add (mul_le_mul_of_nonneg_left (hb T) hr)
      (mul_le_mul_of_nonneg_left (hc T) hs)
    _ = ‖T‖ := by rw [← add_mul, hrs,one_mul]

lemma one_cp (V : H →L[ℂ] H) (hv : ‖V‖ ≤ 1) :
    ∃ L : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ T, ‖L T‖ ≤ ‖T‖) ∧
      ∀ T, L T = star V * T * V := by
  let F : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun X => star V * X * V
      map_add' := by intros; rw [mul_add,add_mul]
      map_smul' := by intros; rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  have hcp (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) (hM : 0 ≤ M) :
      0 ≤ M.map F := by
    let D : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) := CStarMatrix.ofMatrix (Matrix.diagonal fun _ => V)
    have he : M.map F = star D * M * D := by
      apply CStarMatrix.ext
      intro i j
      simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, D, CStarMatrix.ofMatrix_apply,
        Matrix.diagonal_apply, apply_ite star, ite_mul, F, CStarMatrix.map_apply]
    rw [he]
    exact star_left_conjugate_nonneg hM D
  refine ⟨⟨F,hcp⟩, fun T => ?_, fun T => rfl⟩
  change ‖star V * T * V‖ ≤ ‖T‖
  calc
    _ ≤ ‖star V‖ * ‖T‖ * ‖V‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖T‖ * 1 := by rw [norm_star]; gcongr
    _ = ‖T‖ := by simp

-- Separate finite real coefficient tests, then pass from finite to all tests.
lemma obs_mix (T S A : H →L[ℂ] H) (x y : H)
    (F P Q : (H →L[ℂ] H) →CP (H →L[ℂ] H)) (a b : ℝ)
    (he : ∀ T, F T = a • P T + b • Q T) :
    RCLike.re ⟪(F A + F T * S - S * F T) x, y⟫_ℂ =
    a * RCLike.re ⟪(P A + P T * S - S * P T) x, y⟫_ℂ +
    b * RCLike.re ⟪(Q A + Q T * S - S * Q T) x, y⟫_ℂ := by
  have aux (c : ℝ) (u : H) : RCLike.re ⟪c • u, y⟫_ℂ = c * RCLike.re ⟪u,y⟫_ℂ := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_real_left]
    exact Complex.smul_re c _
  simp only [he, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_apply, sub_apply,
    smul_apply, inner_add_left, inner_sub_left, map_add, map_sub, aux]
  ring

lemma obs_closed {J : Type*} (A T S : J → (H →L[ℂ] H)) (x y : J → H) :
    IsClosed {z : J → ℝ | ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ B, ‖F B‖ ≤ ‖B‖) ∧
      ∀ j, RCLike.re ⟪(F (A j) + F (T j) * S j - S j * F (T j)) (x j), y j⟫_ℂ = z j} := by
  let K := {z : J → ℝ | ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ B, ‖F B‖ ≤ ‖B‖) ∧
      ∀ j, RCLike.re ⟪(F (A j) + F (T j) * S j - S j * F (T j)) (x j), y j⟫_ℂ = z j}
  apply isClosed_of_closure_subset
  intro w hw
  have : (comap (Subtype.val : K → J → ℝ) (𝓝 w)).NeBot :=
    mem_closure_iff_comap_neBot.mp hw
  let p := Ultrafilter.of (comap (Subtype.val : K → J → ℝ) (𝓝 w))
  have ht : Tendsto (Subtype.val : K → J → ℝ) p (𝓝 w) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  choose f hb he using fun z : K => z.property
  obtain ⟨F,hF,hf⟩ := cp_limit p f hb
  refine ⟨F,hF,fun j => ?_⟩
  apply tendsto_nhds_unique _ ((tendsto_pi_nhds.mp ht) j)
  simp only [sub_apply, add_apply, mul_apply_eq_comp, inner_sub_left, inner_add_left,
    ← adjoint_inner_right (S j)]
  have hlim := ((hf (A j) (x j) (y j)).add
    (hf (T j) (S j (x j)) (y j))).sub (hf (T j) (x j) (adjoint (S j) (y j)))
  apply ((RCLike.continuous_re.tendsto _).comp hlim).congr'
  apply Eventually.of_forall
  intro z
  simpa only [Function.comp_apply, sub_apply, add_apply, mul_apply_eq_comp, inner_sub_left, inner_add_left,
    ← adjoint_inner_right (S j)] using he z j

lemma realize_scores {J : Type*} (A T S : J → (H →L[ℂ] H)) (x y : J → H)
    (h : ∀ (L : (J → ℝ) →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
      ∃ V : H →L[ℂ] H, ‖V‖ ≤ 1 ∧
      L (fun j => RCLike.re ⟪A j (x j), y j⟫_ℂ) - ε ≤
        L (fun j => RCLike.re ⟪(star V * A j * V +
          star V * T j * V * S j - S j * (star V * T j * V)) (x j), y j⟫_ℂ)) :
    ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ B, ‖F B‖ ≤ ‖B‖) ∧
      ∀ j, RCLike.re ⟪(F (A j) + F (T j) * S j - S j * F (T j)) (x j), y j⟫_ℂ =
        RCLike.re ⟪A j (x j), y j⟫_ℂ := by
  let K := {z : J → ℝ | ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ B, ‖F B‖ ≤ ‖B‖) ∧
      ∀ j, RCLike.re ⟪(F (A j) + F (T j) * S j - S j * F (T j)) (x j), y j⟫_ℂ = z j}
  have hc : Convex ℝ K := by
    rintro u ⟨P,hP,hp⟩ v ⟨Q,hQ,hq⟩ a b ha hb hab
    obtain ⟨F,hF,he⟩ := mix_cp P Q hP hQ a b ha hb hab
    refine ⟨F,hF,fun j => ?_⟩
    rw [obs_mix _ _ _ _ _ F P Q a b he,hp,hq]
    rfl
  let z := fun j => RCLike.re ⟪A j (x j), y j⟫_ℂ
  change z ∈ K
  by_contra hn
  obtain ⟨L,c,hc',hz⟩ := geometric_hahn_banach_closed_point hc (obs_closed A T S x y) hn
  obtain ⟨V,hv,hL⟩ := h L (L z - c) (sub_pos.mpr hz)
  obtain ⟨F,hF,he⟩ := one_cp V hv
  have hle := hc' (fun j => RCLike.re ⟪(star V * A j * V +
      star V * T j * V * S j - S j * (star V * T j * V)) (x j), y j⟫_ℂ)
    ⟨F,hF,fun j => by rw [he,he]⟩
  change L z - (L z - c) ≤ _ at hL
  rw [sub_sub_cancel] at hL
  exact (not_lt_of_ge hL) hle

lemma all_scores {J : Type u} (A T S : J → (H →L[ℂ] H)) (x y : J → H)
    (h : ∀ (s : Finset J) (c : (↥s) → ℝ) (ε : ℝ), 0 < ε →
      ∃ V : H →L[ℂ] H, ‖V‖ ≤ 1 ∧
      (∑ j : ↥s, c j * RCLike.re ⟪A j (x j), y j⟫_ℂ) - ε ≤
        ∑ j : ↥s, c j * RCLike.re ⟪(star V * A j * V +
          star V * T j * V * S j - S j * (star V * T j * V)) (x j), y j⟫_ℂ) :
    ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ B, ‖F B‖ ≤ ‖B‖) ∧
      ∀ j, RCLike.re ⟪(F (A j) + F (T j) * S j - S j * F (T j)) (x j), y j⟫_ℂ =
        RCLike.re ⟪A j (x j), y j⟫_ℂ := by
  classical
  let w := fun j => RCLike.re ⟪A j (x j), y j⟫_ℂ
  let K := {z : J → ℝ | ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ B, ‖F B‖ ≤ ‖B‖) ∧
      ∀ j, RCLike.re ⟪(F (A j) + F (T j) * S j - S j * F (T j)) (x j), y j⟫_ℂ = z j}
  have aux (s : Finset J) : ∃ z ∈ K, ∀ j ∈ s, z j = w j := by
    have h0 : ∀ (L : (↥s → ℝ) →L[ℝ] ℝ) (ε : ℝ), 0 < ε →
        ∃ V : H →L[ℂ] H, ‖V‖ ≤ 1 ∧ L (fun j => w j) - ε ≤
        L (fun j => RCLike.re ⟪(star V * A j * V +
          star V * T j * V * S j - S j * (star V * T j * V)) (x j), y j⟫_ℂ) := by
      intro L ε hε
      let c (j : ↥s) := L (Pi.single j 1)
      have he (u : ↥s → ℝ) : L u = ∑ j, c j * u j := by
        conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        change L (Pi.single j (u j)) = L (Pi.single j 1) * u j
        rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      simp only [he]
      exact h s c ε hε
    obtain ⟨F,hF,he⟩ := realize_scores (fun j : ↥s => A j) (fun j => T j) (fun j => S j)
      (fun j => x j) (fun j => y j) h0
    exact ⟨_,⟨F,hF,fun _ => rfl⟩,fun j hj => he ⟨j,hj⟩⟩
  choose z hz he using aux
  have ht : Tendsto z atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply Filter.EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop ({j} : Finset J)] with s hs
    exact he s j (hs (Finset.mem_singleton_self _))
  exact (obs_closed A T S x y).mem_of_tendsto ht (Eventually.of_forall hz)

-- Fixing the generators suffices by the multiplicative domain calculation above.
variable {ρ : G →* unitary (H →L[ℂ] H)}

lemma fixed_span (F : (H →L[ℂ] H) →CP (H →L[ℂ] H)) (hb : ∀ B, ‖F B‖ ≤ ‖B‖)
    (hf : ∀ g, F (ρ g) = ρ g) : ∀ B ∈ groupAlgebra ρ, F B = B := by
  let L := F.toLinearMap.mkContinuous 1 (fun B => by rw [one_mul]; exact hb B)
  intro B hB
  refine (closure_minimal (t := {a : H →L[ℂ] H | L a = a}) ?_
    (isClosed_eq L.continuous continuous_id)) hB
  intro a ha
  change a ∈ Submodule.span ℂ _ at ha
  change F a = a
  induction ha using Submodule.span_induction with
  | mem _ hx => obtain ⟨g,rfl⟩ := hx; exact hf g
  | zero => exact map_zero F
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,hx]

lemma fixed_of_generators (F : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (h1 : F 1 = 1) (a b : G) (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (ha : F (ρ a) = ρ a) (hb : F (ρ b) = ρ b) (g : G) : F (ρ g) = ρ g := by
  have hg : g ∈ Subgroup.closure ({a,b} : Set G) := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases (show x = a ∨ x = b from hx) with rfl|rfl
    · exact ha
    · exact hb
  | one => rw [map_one]; exact h1
  | mul x y _ _ hx hy =>
    rw [map_mul]
    change F ((ρ x : H →L[ℂ] H) * ρ y) = (ρ x : H →L[ℂ] H) * ρ y
    have he := cp_left F h1 (star (ρ x)) (by rw [Unitary.coe_star, map_star, hx])
      (by rw [Unitary.coe_star, star_star, hx]) (ρ y)
    rwa [Unitary.coe_star, star_star, hy] at he
  | inv x _ hx =>
    rw [map_inv]
    change F (star (ρ x : H →L[ℂ] H)) = star (ρ x : H →L[ℂ] H)
    rw [map_star,hx]

lemma re_ext {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V : H →L[ℂ] H) (h : ∀ x y, RCLike.re ⟪U x,y⟫_ℂ = RCLike.re ⟪V x,y⟫_ℂ) :
    U = V := by
  apply ContinuousLinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he : ‖U x - V x‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner_sub_left,map_sub,h,sub_self]
  exact sq_eq_zero_iff.mp he

lemma of_scores (D : Set (H →L[ℂ] H)) (hd : D.Nonempty) (a b : G) (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (h : ∀ (J : Type u) [Fintype J] (A T S : J → (H →L[ℂ] H)) (x y : J → H) (c : J → ℝ),
      (∀ j, A j ∈ ({1, (ρ a : H →L[ℂ] H), (ρ b : H →L[ℂ] H)} : Set (H →L[ℂ] H))) →
      (∀ j, S j ∈ D) →
      ∀ ε : ℝ, 0 < ε →
      ∃ V : H →L[ℂ] H, ‖V‖ ≤ 1 ∧
      (∑ j, c j * RCLike.re ⟪A j (x j), y j⟫_ℂ) - ε ≤
        ∑ j, c j * RCLike.re ⟪(star V * A j * V +
          star V * T j * V * S j - S j * (star V * T j * V)) (x j), y j⟫_ℂ) :
    ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ B, ‖F B‖ ≤ ‖B‖) ∧
      (∀ g, F (ρ g) = ρ g) ∧ ∀ t s, s ∈ D → Commute (F t) s := by
  let U : Set (H →L[ℂ] H) := {1, (ρ a : H →L[ℂ] H), (ρ b : H →L[ℂ] H)}
  let J := ↥U × (H →L[ℂ] H) × ↥D × H × H
  let A : J → (H →L[ℂ] H) := fun j => j.1
  let T : J → (H →L[ℂ] H) := fun j => j.2.1
  let S : J → (H →L[ℂ] H) := fun j => j.2.2.1
  let x : J → H := fun j => j.2.2.2.1
  let y : J → H := fun j => j.2.2.2.2
  obtain ⟨F,hF,he⟩ := all_scores A T S x y (fun s c =>
    h (↥s) (fun j => A j) (fun j => T j) (fun j => S j) (fun j => x j) (fun j => y j) c
      (fun j => j.val.1.property) (fun j => j.val.2.2.1.property))
  have he' (u : H →L[ℂ] H) (hu : u ∈ U) (t s : H →L[ℂ] H) (hs : s ∈ D) :
      F u + F t * s - s * F t = u :=
    re_ext _ _ (fun v w => he (⟨u,hu⟩,t,⟨s,hs⟩,v,w))
  obtain ⟨d,hd⟩ := hd
  have hf (u : H →L[ℂ] H) (hu : u ∈ U) : F u = u := by
    simpa using he' u hu 0 d hd
  have h1 := hf 1 (by simp [U])
  refine ⟨F,hF,fixed_of_generators F h1 a b hgen
    (hf (ρ a) (by simp [U])) (hf (ρ b) (by simp [U])),fun t s hs => ?_⟩
  have ht := he' 1 (by simp [U]) t s hs
  rw [h1,sub_eq_iff_eq_add] at ht
  exact add_left_cancel ht

-- Extend a finite tuple contraction on its span by zero on the orthogonal complement.
lemma realize_vectors {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Type*} [Fintype J] (X Y : J → H)
    (h : ∀ c : J → ℂ, ‖∑ j, c j • Y j‖ ≤ ‖∑ j, c j • X j‖) :
    ∃ V : H →L[ℂ] H, ‖V‖ ≤ 1 ∧ ∀ j, V (X j) = Y j := by
  classical
  let L (Z : J → H) : (J → ℂ) →ₗ[ℂ] H :=
    { toFun := fun c => ∑ j, c j • Z j
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  let A := L X
  let B := L Y
  change ∀ c, ‖B c‖ ≤ ‖A c‖ at h
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hA (v : LinearMap.range A) : A (R v) = v.val :=
    congrArg Subtype.val (DFunLike.congr_fun hR v)
  have hb (v : LinearMap.range A) : ‖B (R v)‖ ≤ ‖v‖ := (h (R v)).trans (by rw [hA]; exact le_rfl)
  let P := (LinearMap.range A).orthogonalProjectionOnto
  let V : H →L[ℂ] H := ((B.comp R).mkContinuous 1 (fun v => by rw [one_mul]; exact hb v)).comp P
  have hv : ‖V‖ ≤ 1 := by
    apply V.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul]
    exact (hb (P x)).trans (Submodule.norm_orthogonalProjectionOnto_apply_le _ x)
  have he (c : J → ℂ) : V (A c) = B c := by
    have hp : P (A c) = A.rangeRestrict c :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (A.rangeRestrict c)
    have hh := h (R (P (A c)) - c)
    rw [map_sub,map_sub,hA,hp] at hh
    change ‖B (R (A.rangeRestrict c)) - B c‖ ≤ ‖A c - A c‖ at hh
    rw [sub_self,norm_zero] at hh
    change B (R (P (A c))) = B c
    rw [hp]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  exact ⟨V,hv,fun j => by simpa [A,B,L,Pi.single_apply] using he (Pi.single j 1)⟩

lemma get_scores {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : G →* unitary (H →L[ℂ] H)} (hh : H2) (a b : G) (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (hp : Commute (a * b⁻¹) (a⁻¹ * b * a)) (hq : Commute (a * b⁻¹) ((a^2)⁻¹ * b * a^2))
    (hu : Universal ρ) (N : H →L[ℂ] H) (hn : N ^ 3 = 0)
    (hc : ∀ g, Commute (ρ g : H →L[ℂ] H) N) :
    ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ B, ‖F B‖ ≤ ‖B‖) ∧
      (∀ g, F (ρ g) = ρ g) ∧ ∀ t s, s ∈ ({N} : Set (H →L[ℂ] H)) → Commute (F t) s := by
  apply of_scores {N} (Set.singleton_nonempty _) a b hgen
  intro J _ A T S x y c hA hS ε hε
  have hs : S = fun _ => N := funext fun j => hS j
  subst S
  dsimp only
  let r := ∑ j, c j * RCLike.re ⟪A j (x j), y j⟫_ℂ
  by_cases hr : 0 < r
  · by_cases hneg : (∑ j, c j * RCLike.re ⟪(T j * N - N * T j) (x j), y j⟫_ℂ) < 0
    · obtain ⟨Y,hY,hy⟩ := hh G a b hgen hp hq H ρ hu N hn (hc a) (hc b) J A T x y c hA
        hr hneg ε hε
      obtain ⟨V,hv,he⟩ := realize_vectors _ Y hY
      refine ⟨V,hv,?_⟩
      have he0 (j : J) : V (x j) = Y (j,0) := he (j,0)
      have he1 (j : J) : V (y j) = Y (j,1) := he (j,1)
      have he2 (j : J) : V (N (x j)) = Y (j,2) := he (j,2)
      have he3 (j : J) : V (adjoint (N) (y j)) = Y (j,3) := he (j,3)
      refine hy.trans (le_of_eq (Finset.sum_congr rfl ?_))
      intro j _
      simp only [sub_apply, add_apply, mul_apply_eq_comp, inner_sub_left, inner_add_left,
        ← adjoint_inner_right (N), star_eq_adjoint, adjoint_inner_left, he0, he1, he2, he3]
    · refine ⟨1, (1 : H →L[ℂ] H).opNorm_le_bound zero_le_one (fun x => by simp), ?_⟩
      simp only [star_one, one_mul, mul_one, add_sub_assoc, add_apply, inner_add_left,
        map_add, mul_add, Finset.sum_add_distrib]
      exact (sub_le_self _ hε.le).trans (le_add_of_nonneg_right (le_of_not_gt hneg))
  · refine ⟨0, by simp, ?_⟩
    simp only [star_zero, zero_mul, mul_zero, zero_add, sub_zero, zero_apply, inner_zero_left,
      map_zero, Finset.sum_const_zero]
    exact (sub_le_self _ hε.le).trans (le_of_not_gt hr)

-- Take one representative for each coefficient function. This index lives in the
-- same universe as the group, even though the class of representations need not.
lemma u_norm {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : unitary (K →L[ℂ] K)) (v : K) : ‖(U : K →L[ℂ] K) v‖ = ‖v‖ := by
  have he : ⟪(U : K →L[ℂ] K) v,(U : K →L[ℂ] K) v⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, U.property.1]
    rfl
  have e := congrArg RCLike.re he
  rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

lemma sum_rep {I : Type*} (K : I → Type u) [∀ i, NormedAddCommGroup (K i)]
    [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
    (σ : ∀ i, G →* unitary (K i →L[ℂ] K i)) :
    ∃ R : G →* unitary (lp K 2 →L[ℂ] lp K 2), ∀ g (x : lp K 2) i,
      ((R g : lp K 2 →L[ℂ] lp K 2) x) i = (σ i g : K i →L[ℂ] K i) (x i) := by
  let U (g : G) : lp K 2 →ₗᵢ[ℂ] lp K 2 :=
    { toFun := fun x => ⟨fun i => (σ i g : K i →L[ℂ] K i) (x i),
        (lp.memℓp x).norm.mono (fun i => (u_norm (σ i g) (x i)).le)⟩
      map_add' := fun x y => lp.ext <| funext fun i => map_add (σ i g : K i →L[ℂ] K i) _ _
      map_smul' := fun c x => lp.ext <| funext fun i => map_smul (σ i g : K i →L[ℂ] K i) c _
      norm_map' := by
        intro x
        rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num) x]
        congr 1
        exact tsum_congr fun i => congrArg (fun a : ℝ => a ^ (2 : ENNReal).toReal)
          (u_norm (σ i g) (x i)) }
  have hm (g h : G) (x : lp K 2) : U (g * h) x = U g (U h x) := by
    apply lp.ext
    funext i
    change (σ i (g*h) : K i →L[ℂ] K i) (x i) = _
    rw [map_mul]; rfl
  have he (x : lp K 2) : U 1 x = x := by
    apply lp.ext
    funext i
    change (σ i 1 : K i →L[ℂ] K i) (x i) = _
    rw [map_one]; rfl
  let R (g : G) : unitary (lp K 2 →L[ℂ] lp K 2) :=
    ⟨(U g).toContinuousLinearMap, by
      refine ⟨(U g).adjoint_comp_self, ?_⟩
      apply ContinuousLinearMap.ext
      intro x
      have hs : Function.Surjective (U g) := fun z => ⟨U g⁻¹ z, by rw [← hm,mul_inv_cancel,he]⟩
      obtain ⟨y,rfl⟩ := hs x
      exact congrArg (U g) (DFunLike.congr_fun (U g).adjoint_comp_self y)⟩
  exact ⟨{ toFun := R
           map_one' := Subtype.ext <| ContinuousLinearMap.ext he
           map_mul' := fun g h => Subtype.ext <| ContinuousLinearMap.ext (hm g h) },
    fun _ _ _ => rfl⟩

lemma exists_universal (G : Type u) [Group G] :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (R : G →* unitary (K →L[ℂ] K)), Universal R := by
  classical
  let I := {f : G → ℂ // ∃ (K : Type u) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (σ : G →* unitary (K →L[ℂ] K)) (v : K),
    ‖v‖ = 1 ∧ ∀ g, f g = ⟪v,(σ g : K →L[ℂ] K) v⟫_ℂ}
  choose K hK iK cK σ v hv hc using fun i : I => i.property
  obtain ⟨R,hR⟩ := sum_rep K σ
  refine ⟨lp K 2, inferInstance, inferInstance, inferInstance, R, ?_⟩
  intro E _ _ _ τ w hw
  let i : I := ⟨fun g => ⟪w,(τ g : E →L[ℂ] E) w⟫_ℂ,
    E,inferInstance,inferInstance,inferInstance,τ,w,hw,fun _ => rfl⟩
  refine ⟨lp.single 2 i (v i), ?_, fun g => ?_⟩
  · rw [lp.norm_single (by norm_num), hv]
  · rw [lp.inner_single_left,hR,lp.single_apply,Pi.single_eq_same]
    exact (hc i g).symm

-- Countable amplification supplies disjoint intertwining isometries.
lemma copies (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (σ : G →* unitary (K →L[ℂ] K)) (hu : Universal σ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (R : G →* unitary (H →L[ℂ] H)), Universal R ∧
    ∃ V : ℕ → H →L[ℂ] H, (∀ i j, star (V i) * V j = if i = j then 1 else 0) ∧
      ∀ i g, Commute (R g : H →L[ℂ] H) (V i) := by
  classical
  let E := fun _ : ℕ => K
  let H := lp E 2
  obtain ⟨R,hR⟩ := sum_rep (G := G) (fun _ : ℕ => K) (fun _ => σ)
  refine ⟨H,inferInstance,inferInstance,inferInstance,R,?_,?_⟩
  · intro L _ _ _ τ x hx
    obtain ⟨w,hw,hc⟩ := hu _ τ x hx
    refine ⟨lp.single 2 0 w,?_,fun g => ?_⟩
    · rw [lp.norm_single (by norm_num), hw]
    · rw [lp.inner_single_left,hR,lp.single_apply_self]; exact hc g
  let k (i j : ℕ) := Nat.pairEquiv (i,j)
  have hk (i j m n : ℕ) : k i j = k m n ↔ i = m ∧ j = n := by
    simp [k]
  let W (i j : ℕ) : K →ₗᵢ[ℂ] H :=
    { toFun := fun x => lp.single 2 (k i j) x
      map_add' := fun x y => lp.single_add _ _ _ _
      map_smul' := fun c x => lp.single_smul _ _ _ _
      norm_map' := fun x => lp.norm_single (by norm_num) _ _ }
  have ho (i : ℕ) : OrthogonalFamily ℂ E (W i) := by
    intro j n hj x y
    change ⟪(lp.single 2 (k i j) x : H), (lp.single 2 (k i n) y : H)⟫_ℂ = 0
    simp [lp.inner_single_left,lp.single_apply,hk,hj]
  let V := fun i => (ho i).linearIsometry.toContinuousLinearMap
  have hv (i m n : ℕ) (x : H) : (V i x) (k m n) = if i = m then x n else 0 := by
    let D := lp.evalCLM ℂ E 2 (k m n)
    change D ((ho i).linearIsometry x) = _
    rw [OrthogonalFamily.linearIsometry_apply]
    have hs := ((lp.hasSum_single (by norm_num) x).map (V i) (V i).continuous).summable
    have hs' : Summable (fun j => W i j (x j)) := by
      exact hs.congr (fun j => (ho i).linearIsometry_apply_single _)
    rw [D.map_tsum hs']
    have he (j : ℕ) : D (W i j (x j)) = if j = n then (if i = m then x n else 0) else 0 := by
      change (lp.single 2 (k i j) (x j) : H) (k m n) = _
      by_cases h : i = m
      · subst m
        by_cases t : j = n
        · subst j; simp
        · simp [lp.single_apply,hk, t, Ne.symm t]
      · simp [lp.single_apply,hk,h,Ne.symm h]
    simp_rw [he]
    simp
  refine ⟨V, fun i j => ?_,fun i g => ?_⟩
  · split
    · rename_i e; subst j; exact (ho i).linearIsometry.adjoint_comp_self
    · rename_i h
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, zero_apply, inner_zero_left,
        lp.inner_eq_tsum]
      refine (tsum_congr (g := fun _ : ℕ => (0:ℂ)) ?_).trans (by simp)
      intro q
      obtain ⟨⟨m,n⟩,rfl⟩ := Nat.pairEquiv.surjective q
      change ⟪(V j x) (k m n), (V i y) (k m n)⟫_ℂ = 0
      rw [hv,hv]
      by_cases hi : i = m
      · subst m; simp [Ne.symm h]
      · simp [hi]
  · apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext q
    obtain ⟨⟨m,n⟩,rfl⟩ := Nat.pairEquiv.surjective q
    change ((R g : H →L[ℂ] H) (V i x)) (k m n) = (V i ((R g : H →L[ℂ] H) x)) (k m n)
    rw [hR,hv,hv,hR]
    split <;> simp

-- Block encoding. The highest nonzero power links the two end blocks.
-- Compression of lower powers recovers the entries we put in the first row.
section
variable {A : Type*} [Ring A] [StarRing A]

lemma adj_comm {R : G →* unitary A} {B : A}
    (h : ∀ g, Commute (R g : A) B) (g : G) : Commute (R g : A) (star B) := by
  apply Commute.star_right
  have he := h g⁻¹
  rw [map_inv] at he
  exact he

lemma compress_rel {Z X p q : A} (hp : star p * p = 1) (hq : star q * q = 1)
    (n : ℕ) (hn : Z^n = p * star q)
    (hx : Commute X Z) (hs : Commute X (star Z))
    (m : ℕ) : Commute (star p * X * p) (star p * Z^m * q) := by
  have h := (hx.pow_right n).eq
  rw [hn] at h
  have h' := (hs.pow_right n).eq
  rw [← star_pow, hn, star_mul,star_star] at h'
  have hd : star p * X * p = star q * X * q := by
    calc
      _ = star p * (X * (p * star q)) * q := by simp [mul_assoc,hq]
      _ = star p * (p * star q * X) * q := by rw [h]
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hp,one_mul]
  have hl : star p * X * p * star p = star p * X := by
    rw [hd]
    calc
      _ = star q * (X * (q * star p)) := by simp only [mul_assoc]
      _ = star q * (q * star p * X) := by rw [h']
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hq, one_mul]
  have hr : q * (star p * X * p) = X * q := by
    rw [← mul_assoc, ← mul_assoc, ← h', mul_assoc, mul_assoc, hp, mul_one]
  change star p * X * p * (star p * Z ^ m * q) = star p * Z ^ m * q * (star p * X * p)
  rw [← mul_assoc, ← mul_assoc, hl, mul_assoc _ q, hr, mul_assoc (star p) X, (hx.pow_right m).eq]
  simp only [mul_assoc]

lemma prod_eval (V : ℕ → A) (hv : ∀ i j, star (V i) * V j = if i = j then 1 else 0)
    (i j : ℕ) (x : A) :
    star (V i) * (V j * x) = if i = j then x else 0 := by
  rw [← mul_assoc,hv]
  split <;> simp

lemma code_pair (V : ℕ → A) (hv : ∀ i j, star (V i) * V j = if i = j then 1 else 0)
    {R : G →* unitary A}
    (hc : ∀ i g, Commute (R g : A) (V i))
    {B C : A} (hb : ∀ g, Commute (R g : A) B) (hd : ∀ g, Commute (R g : A) C) :
    ∃ Z : A, (∀ g, Commute (R g : A) Z) ∧
    ∀ X : A, Commute X Z → Commute X (star Z) →
      Commute (star (V 0) * X * V 0) B ∧ Commute (star (V 0) * X * V 0) C := by
  let Z := V 0 * star (V 1) + V 1 * star (V 2) + V 2 * star (V 3) +
    V 0 * B * star (V 2) + V 0 * C * star (V 3)
  have h2 : Z^2 = V 0 * star (V 2) + V 1 * star (V 3) + V 0 * B * star (V 3) := by
    simp [Z, sq, mul_add, add_mul,add_assoc,mul_assoc,prod_eval V hv]
  have h3 : Z^3 = V 0 * star (V 3) := by
    rw [pow_succ,h2]
    simp [Z,mul_add,add_mul,mul_assoc,prod_eval V hv]
  have hB : star (V 0) * Z^2 * V 3 = B := by
    rw [h2]; simp [mul_add,add_mul,mul_assoc,prod_eval V hv,hv]
  have hC : star (V 0) * Z^1 * V 3 = C := by
    simp [Z,mul_add,add_mul,mul_assoc,prod_eval V hv,hv]
  refine ⟨Z, fun g => ?_,fun X hx hs => ?_⟩
  · dsimp [Z]
    repeat' first | apply Commute.add_right | apply Commute.mul_right | exact hc _ g |
      exact adj_comm (hc _) g | exact hb g | exact hd g
  · have he := compress_rel (by simp [hv] : star (V 0) * V 0 = 1)
      (by simp [hv] : star (V 3) * V 3 = 1) 3 h3 hx hs
    exact ⟨hB ▸ he 2, hC ▸ he 1⟩

-- Pack any finite list recursively, then put its code in a three-block shift.
-- Thus only a single operator with cube zero occurs in the finite test.
lemma code_set (V : ℕ → A) (hv : ∀ i j, star (V i) * V j = if i = j then 1 else 0)
    {R : G →* unitary A}
    (hc : ∀ i g, Commute (R g : A) (V i))
    (s : Finset A) (hs : ∀ B ∈ s, ∀ g, Commute (R g : A) B) :
    ∃ Z W : A, (∀ g, Commute (R g : A) Z) ∧ (∀ g, Commute (R g : A) W) ∧
      star W * W = 1 ∧
      ∀ X : A, Commute X Z → Commute X (star Z) →
        ∀ B ∈ s, Commute (star W * X * W) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,fun _ => Commute.one_right _,fun _ => Commute.one_right _,
      by simp, fun _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert B s _ ih =>
    obtain ⟨Z,W,hz,hw,hi,ht⟩ := ih (fun D h => hs D (Finset.mem_insert_of_mem h))
    have hb : ∀ g, Commute (R g : A) (W * B * star W) := fun g =>
      ((hw g).mul_right (hs B (Finset.mem_insert_self _ _) g)).mul_right (adj_comm hw g)
    obtain ⟨P,hp,he⟩ := code_pair V hv hc hz hb
    refine ⟨P,V 0 * W,hp,fun g => (hc 0 g).mul_right (hw g),?_,?_⟩
    · simp [star_mul,mul_assoc,prod_eval V hv,hi]
    intro X hx hy D hd
    have e := he X hx hy
    have ec : Commute (star (V 0) * X * V 0) (star Z) := by
      apply Commute.star_right
      simpa only [star_mul,star_star,mul_assoc] using
        (he (star X) (Commute.star_left hy) hx.star_star).1
    have ht' : star (V 0 * W) * X * (V 0 * W) = star W * (star (V 0) * X * V 0) * W := by
      simp only [star_mul,mul_assoc]
    rw [ht']
    rcases Finset.mem_insert.mp hd with rfl | hd
    · have hc' := congrArg (fun a => star W * a * W) e.2.eq
      simp only [mul_assoc,hi, mul_one] at hc'
      have hxw (Y : A) : star W * (W * Y) = Y := by rw [← mul_assoc,hi,one_mul]
      simpa only [Commute, SemiconjBy, mul_assoc, hxw,hi,mul_one] using hc'
    · exact ht _ e.1 ec _ hd

lemma code_cube (V : ℕ → A) (hv : ∀ i j, star (V i) * V j = if i = j then 1 else 0)
    {R : G →* unitary A}
    (hc : ∀ i g, Commute (R g : A) (V i))
    (s : Finset A) (hs : ∀ B ∈ s, ∀ g, Commute (R g : A) B) :
    ∃ N W : A, N^3 = 0 ∧ (∀ g, Commute (R g : A) N) ∧ (∀ g, Commute (R g : A) W) ∧
      star W * W = 1 ∧
      ∀ X : A, Commute X N → Commute X (star N) →
        ∀ B ∈ s, Commute (star W * X * W) B := by
  obtain ⟨Z,W,hz,hw,hi,ht⟩ := code_set V hv hc s hs
  let N := V 0 * star (V 1) + V 1 * star (V 2) + V 0 * Z * star (V 2)
  have h2 : N^2 = V 0 * star (V 2) := by
    simp [N,sq,mul_add,add_mul,mul_assoc,prod_eval V hv]
  have hZ : star (V 0) * N^1 * V 2 = Z := by
    simp [N,mul_add,add_mul,mul_assoc,prod_eval V hv,hv]
  have he (X : A) (hx : Commute X N) (hy : Commute X (star N)) :
      Commute (star (V 0) * X * V 0) Z :=
    hZ ▸ compress_rel (by simp [hv] : star (V 0) * V 0 = 1)
      (by simp [hv] : star (V 2) * V 2 = 1) 2 h2 hx hy 1
  refine ⟨N,V 0 * W,?_,fun g => ?_,fun g => (hc 0 g).mul_right (hw g),?_,?_⟩
  · rw [pow_succ,h2]; simp [N,mul_add,mul_assoc,prod_eval V hv]
  · dsimp [N]
    repeat' first | apply Commute.add_right | apply Commute.mul_right | exact hc _ g |
      exact adj_comm (hc _) g | exact hz g
  · simp [star_mul,mul_assoc,prod_eval V hv,hi]
  · intro X hx hy B hb
    have ec : Commute (star (V 0) * X * V 0) (star Z) := by
      apply Commute.star_right
      simpa only [star_mul,star_star,mul_assoc] using
        he (star X) (Commute.star_left hy) hx.star_star
    simpa only [star_mul,mul_assoc] using ht _ (he X hx hy) ec _ hb
end

-- Compress a map whose values commute with the code and its adjoint.
-- A second compactness argument handles the entire commutant.
lemma compressed {N W : H →L[ℂ] H} (hw : ∀ g, Commute (ρ g : H →L[ℂ] H) W)
    (hi : star W * W = 1) {s : Finset (H →L[ℂ] H)}
    (he : ∀ X, Commute X N → Commute X (star N) → ∀ B ∈ s, Commute (star W * X * W) B)
    (F : (H →L[ℂ] H) →CP (H →L[ℂ] H)) (hb : ∀ T, ‖F T‖ ≤ ‖T‖)
    (hf : ∀ g, F (ρ g) = ρ g)
    (hc : ∀ t z, z ∈ ({N} : Set (H →L[ℂ] H)) → Commute (F t) z) :
    ∃ P : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ T, ‖P T‖ ≤ ‖T‖) ∧
      (∀ g, P (ρ g) = ρ g) ∧ ∀ t z, z ∈ s → Commute (P t) z := by
  have hw1 : ‖W‖ ≤ 1 := by
    have h0 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      (1 : H →L[ℂ] H).opNorm_le_bound zero_le_one fun x => by simp
    have hq := CStarRing.norm_star_mul_self (x := W)
    rw [hi] at hq
    nlinarith
  obtain ⟨Q,hQ,hq⟩ := one_cp W hw1
  let L := Q.toLinearMap.comp F.toLinearMap
  have hl (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)) (hm : 0 ≤ M) :
      0 ≤ M.map L :=
    Q.map_cstarMatrix_nonneg (M.map F) (F.map_cstarMatrix_nonneg M hm)
  refine ⟨⟨L,hl⟩,fun T => (hQ (F T)).trans (hb T),?_,?_⟩
  · intro g
    change Q (F (ρ g)) = _
    rw [hq,hf,mul_assoc,(hw g).eq,← mul_assoc,hi,one_mul]
  · intro t z hz
    change Commute (Q (F t)) z
    rw [hq]
    apply he _ (hc t _ rfl) _ z hz
    apply Commute.star_right
    rw [← map_star]
    exact hc _ _ rfl

lemma weak_of_cube (V : ℕ → H →L[ℂ] H)
    (hv : ∀ i j, star (V i) * V j = if i = j then 1 else 0)
    (hc : ∀ i g, Commute (ρ g : H →L[ℂ] H) (V i))
    (hl : ∀ N : H →L[ℂ] H, N^3 = 0 → (∀ g, Commute (ρ g : H →L[ℂ] H) N) →
      ∃ F : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ T, ‖F T‖ ≤ ‖T‖) ∧
      (∀ g, F (ρ g) = ρ g) ∧ ∀ t z, z ∈ ({N} : Set (H →L[ℂ] H)) → Commute (F t) z) :
    HasWeakExpectation (groupAlgebra ρ) := by
  classical
  let D := Set.centralizer (groupAlgebra ρ)
  have hp (s : Finset ↥D) :
      ∃ P : (H →L[ℂ] H) →CP (H →L[ℂ] H), (∀ T, ‖P T‖ ≤ ‖T‖) ∧
        (∀ g, P (ρ g) = ρ g) ∧ ∀ t (z : ↥D), z ∈ s → Commute (P t) z.val := by
    have hs : ∀ B ∈ s.image Subtype.val, ∀ g, Commute (ρ g : H →L[ℂ] H) B := by
      intro B h g
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact Set.mem_centralizer_iff.mp z.property _
        (subset_closure (Submodule.subset_span ⟨g,rfl⟩))
    obtain ⟨N,W,hn,hc',hw,hi,he⟩ := code_cube V hv hc _ hs
    obtain ⟨F,hb,hf,ht⟩ := hl N hn hc'
    obtain ⟨P,hP,hj,hk⟩ := compressed hw hi he F hb hf ht
    exact ⟨P,hP,hj, fun t z hz => hk t _ (Finset.mem_image_of_mem _ hz)⟩
  choose P hP hf ht using hp
  let p := Ultrafilter.of (atTop : Filter (Finset ↥D))
  obtain ⟨F,hb,hlim⟩ := cp_limit p P hP
  have hfix (g : G) : F (ρ g) = ρ g := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    apply tendsto_nhds_unique (hlim _ _ _)
    simp only [hf]
    exact tendsto_const_nhds
  have h1 := hfix 1
  rw [map_one] at h1
  refine ⟨F,h1,fixed_span F hb hfix, fun T => Set.mem_centralizer_iff.mpr fun Z hZ => ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← adjoint_inner_right Z]
  apply tendsto_nhds_unique (hlim T x (adjoint Z y))
  apply (hlim T (Z x) y).congr'
  have hh : ∀ᶠ s in (p : Filter (Finset ↥D)), (⟨Z,hZ⟩ : ↥D) ∈ s :=
    (eventually_ge_atTop ({⟨Z,hZ⟩} : Finset ↥D)).mono (fun _ h => h (Finset.mem_singleton_self _))
      |>.filter_mono (Ultrafilter.of_le _)
  filter_upwards [hh] with s hs
  rw [adjoint_inner_right,← mul_apply_eq_comp,← mul_apply_eq_comp]
  exact congrArg (fun a : H →L[ℂ] H => ⟪a x,y⟫_ℂ) (ht s T _ hs).eq

-- Keep the two finite-test hypotheses in Type. For the arbitrary target universe,
-- shrink the closed orbit span of one vector by its separating coefficients,
-- then transfer the group action and the weak expectation by isometries.
universe v w

lemma transport_inner {E : Type v} (e : E ≃ H) :
    ∃ (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E),
      Nonempty (E ≃ₗᵢ[ℂ] H) := by
  let _ : NormedAddCommGroup E := e.normedAddCommGroup
  let _ : NormedSpace ℂ E := e.normedSpace ℂ
  let L : E ≃ₗ[ℂ] H := e.linearEquiv ℂ
  let U : E ≃ₗᵢ[ℂ] H := ⟨L, fun x => rfl⟩
  let _ : InnerProductSpace ℂ E :=
    { inner := fun x y => ⟪U x,U y⟫_ℂ
      norm_sq_eq_re_inner := fun x => by rw [inner_self_eq_norm_sq,U.norm_map]
      conj_inner_symm := fun x y => inner_conj_symm _ _
      add_left := fun x y z => by rw [map_add, inner_add_left]
      smul_left := fun x y c => by rw [map_smul, inner_smul_left] }
  exact ⟨inferInstance,inferInstance,U.toIsometryEquiv.completeSpace_iff.mpr inferInstance,⟨U⟩⟩

lemma pull_rep {D : Type w} [Group D] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →ₗᵢ[ℂ] H)
    (τ : D →* unitary (H →L[ℂ] H))
    (hi : ∀ g x, ∃ y, U y = (τ g : H →L[ℂ] H) (U x)) :
    ∃ π : D →* unitary (E →L[ℂ] E),
      ∀ g x, U ((π g : E →L[ℂ] E) x) = (τ g : H →L[ℂ] H) (U x) := by
  let V := U.toContinuousLinearMap
  let B := fun g => ((adjoint V).comp (τ g : H →L[ℂ] H)).comp V
  have hi' (x : E) : adjoint V (U x) = x := DFunLike.congr_fun U.adjoint_comp_self x
  have he (g : D) (x : E) : U (B g x) = (τ g : H →L[ℂ] H) (U x) := by
    obtain ⟨y,hy⟩ := hi g x
    change U (adjoint V ((τ g : H →L[ℂ] H) (U x))) = _
    rw [← hy,hi']
  have hm (g h : D) : B (g*h) = B g * B h := by
    apply ContinuousLinearMap.ext
    intro x
    apply U.injective
    rw [mul_apply_eq_comp, he, he, he, map_mul]
    rfl
  have h1 : B 1 = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply U.injective
    rw [he,map_one]
    rfl
  have hs (g : D) : star (B g) = B g⁻¹ := by
    simp only [B,star_eq_adjoint,adjoint_comp,adjoint_adjoint, map_inv]
    rfl
  let R (g : D) : unitary (E →L[ℂ] E) :=
    ⟨B g, by constructor <;> rw [hs,← hm] <;> simp [h1]⟩
  exact ⟨{toFun := R, map_one' := Subtype.ext h1, map_mul' := fun g h => Subtype.ext (hm g h)}, he⟩

lemma small_coeff {D : Type} [Group D] (σ : D →* unitary (H →L[ℂ] H)) (x : H) (hx : ‖x‖ = 1) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (π : D →* unitary (E →L[ℂ] E)) (y : E), ‖y‖ = 1 ∧
      ∀ g, ⟪y, (π g : E →L[ℂ] E) y⟫_ℂ = ⟪x,(σ g : H →L[ℂ] H) x⟫_ℂ := by
  let f := fun g => (σ g : H →L[ℂ] H) x
  let M := Submodule.span ℂ (Set.range f)
  let K := M.topologicalClosure
  have hK : IsClosed (K : Set H) := M.isClosed_topologicalClosure
  have hf (g : D) : f g ∈ K := M.le_topologicalClosure (Submodule.subset_span ⟨g,rfl⟩)
  have hxK : x ∈ K := by simpa [f] using hf 1
  have hi (g : D) (z : H) (hz : z ∈ K) : (σ g : H →L[ℂ] H) z ∈ K := by
    refine closure_minimal (s := (M : Set H)) (t := (σ g : H →L[ℂ] H) ⁻¹' (K : Set H))
      ?_ (hK.preimage (σ g : H →L[ℂ] H).continuous) hz
    intro a ha
    change a ∈ Submodule.span ℂ (Set.range f) at ha
    change (σ g : H →L[ℂ] H) a ∈ K
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j,rfl⟩ := hb
      have he := hf (g*j)
      unfold f at he
      rw [map_mul] at he
      exact he
    | zero => rw [map_zero]; exact K.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact K.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact K.smul_mem _ ha
  have hinj : Function.Injective (fun z : K => fun g => ⟪f g, z.val⟫_ℂ) := by
    intro a b he
    have heq (z : H) (hz : z ∈ K) : ⟪z, a.val⟫_ℂ = ⟪z,b.val⟫_ℂ := by
      refine closure_minimal (s := (M : Set H)) (t := {v : H | ⟪v,a.val⟫_ℂ = ⟪v,b.val⟫_ℂ})
        ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hz
      intro v h
      change v ∈ Submodule.span ℂ (Set.range f) at h
      change ⟪v,a.val⟫_ℂ = ⟪v,b.val⟫_ℂ
      induction h using Submodule.span_induction with
      | mem v hv => obtain ⟨g,rfl⟩ := hv; exact congrFun he g
      | zero => simp
      | add v w _ _ hv hw => rw [inner_add_left,inner_add_left,hv,hw]
      | smul c v _ hv => rw [inner_smul_left,inner_smul_left,hv]
    exact ext_inner_left ℂ fun z => heq z.val z.property
  have : Small.{0} ↥K := small_of_injective hinj
  let _ : CompleteSpace ↥K := hK.completeSpace_coe
  obtain ⟨E,⟨e⟩⟩ : ∃ E : Type, Nonempty (E ≃ ↥K) := ⟨_,⟨(equivShrink.{0} ↥K).symm⟩⟩
  obtain ⟨nE,iE,cE,⟨U⟩⟩ := transport_inner e
  let L := K.subtypeₗᵢ.comp U.toLinearIsometry
  have hl (g : D) (v : E) : ∃ y, L y = (σ g : H →L[ℂ] H) (L v) := by
    let w : K := ⟨_,hi g (L v) (U v).property⟩
    exact ⟨U.symm w,congrArg Subtype.val (U.apply_symm_apply w)⟩
  obtain ⟨π,hπ⟩ := pull_rep L σ hl
  let y := U.symm ⟨x,hxK⟩
  have hy : L y = x := congrArg Subtype.val (U.apply_symm_apply _)
  refine ⟨_,nE,iE,cE,π,y,?_,fun g => ?_⟩
  · rw [← L.norm_map,hy,hx]
  · rw [← L.inner_map_map,hπ,hy]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
lemma alg_transport {D E : Type v} [Group D] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : G →* unitary (H →L[ℂ] H)) (π : D →* unitary (E →L[ℂ] E))
    (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (E →L[ℂ] E))
    (h : ∀ g, ∃ d, e (R g) = π d) {T : H →L[ℂ] H} (ht : T ∈ groupAlgebra R) :
    e T ∈ groupAlgebra π := by
  let M := Submodule.span ℂ (Set.range (fun d => (π d : E →L[ℂ] E)))
  refine closure_minimal (t := e ⁻¹' groupAlgebra π) ?_
    (isClosed_closure.preimage (StarAlgEquiv.isometry (A := H →L[ℂ] H) (B := E →L[ℂ] E) e).continuous) ht
  intro X hx
  change X ∈ Submodule.span ℂ _ at hx
  suffices e X ∈ M from subset_closure this
  induction hx using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨g,rfl⟩ := hy
    obtain ⟨d,hd⟩ := h g
    exact Submodule.subset_span ⟨d,hd.symm⟩
  | zero => rw [map_zero]; exact M.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact M.add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact M.smul_mem _ ha

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
lemma wep_transport {D E : Type v} [Group D] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : G →* unitary (H →L[ℂ] H)) (π : D →* unitary (E →L[ℂ] E))
    (e : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (E →L[ℂ] E)) (d : G ≃* D)
    (h : ∀ g, e (R g) = π (d g)) (hw : HasWeakExpectation (groupAlgebra π)) :
    HasWeakExpectation (groupAlgebra R) := by
  obtain ⟨F,h1,hf,hc⟩ := hw
  let P := e.symm.toStarAlgHom.toAlgHom.toLinearMap.comp
    (F.toLinearMap.comp e.toStarAlgHom.toAlgHom.toLinearMap)
  have hp (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) (hm : 0 ≤ M) :
      0 ≤ M.map P := by
    have h0 := @CompletelyPositiveMapClass.map_cstarMatrix_nonneg'
      ((H →L[ℂ] H) →⋆ₐ[ℂ] (E →L[ℂ] E)) (H →L[ℂ] H) (E →L[ℂ] E)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance e.toStarAlgHom k M hm
    exact @CompletelyPositiveMapClass.map_cstarMatrix_nonneg'
      ((E →L[ℂ] E) →⋆ₐ[ℂ] (H →L[ℂ] H)) (E →L[ℂ] E) (H →L[ℂ] H)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance e.symm.toStarAlgHom k _
      (F.map_cstarMatrix_nonneg _ h0)
  refine ⟨⟨P,hp⟩,?_,?_,?_⟩
  · change e.symm (F (e 1)) = 1
    rw [map_one,h1,map_one]
  · intro a ha
    change e.symm (F (e a)) = a
    rw [hf _ (alg_transport R π e (fun g => ⟨d g,h g⟩) ha), e.symm_apply_apply]
  · intro T
    change e.symm (F (e T)) ∈ _
    apply Set.mem_centralizer_iff.mpr
    intro B hb
    have hc' : e B ∈ Set.centralizer (groupAlgebra π) := by
      apply Set.mem_centralizer_iff.mpr
      intro b hB
      have h' (z : D) : ∃ g, e.symm (π z) = R g :=
        ⟨d.symm z, by apply EquivLike.injective e; rw [e.apply_symm_apply, h,d.apply_symm_apply]⟩
      apply EquivLike.injective e.symm
      rw [map_mul,map_mul,e.symm_apply_apply]
      exact Set.mem_centralizer_iff.mp hb _ (alg_transport π R e.symm h' hB)
    apply EquivLike.injective e
    rw [map_mul,map_mul,e.apply_symm_apply]
    exact Set.mem_centralizer_iff.mp (hc _) _ hc'

lemma amen_transport {D : Type v} [Group D] (d : G ≃* D) (ha : Amenable G) :
    Amenable D := by
  obtain ⟨m,h0,h1,hp,hadd,hi⟩ := ha
  refine ⟨fun S => m (d ⁻¹' S),h0,h1,fun S => hp _,
    fun S T h => hadd _ _ (Disjoint.preimage d h),?_⟩
  intro g S
  have he : d ⁻¹' ((fun t => g * t) '' S) =
      (fun t => d.symm g * t) '' (d ⁻¹' S) := by
    ext z
    constructor
    · rintro ⟨x,hx,h⟩
      refine ⟨d.symm x, by simpa using hx, d.injective ?_⟩
      rw [map_mul, d.apply_symm_apply, d.apply_symm_apply]
      exact h
    · rintro ⟨x,hx,rfl⟩
      exact ⟨d x,hx,by simp⟩
  exact (congrArg m he).trans (hi _ _)

lemma lift_example {D K : Type} [Group D] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ha : ¬ Amenable D)
    (π : D →* unitary (K →L[ℂ] K)) (hu : Universal π)
    (hw : HasWeakExpectation (groupAlgebra π)) :
    ∃ (Γ : Type u) (_ : Group Γ), ¬ Amenable Γ ∧
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (_ : CompleteSpace E) (R : Γ →* unitary (E →L[ℂ] E)),
        Universal R ∧ HasWeakExpectation (groupAlgebra R) := by
  let d : ULift.{u} D ≃* D := MulEquiv.ulift
  obtain ⟨E,⟨e⟩⟩ : ∃ E : Type u, Nonempty (E ≃ K) := ⟨ULift.{u} K,⟨Equiv.ulift⟩⟩
  obtain ⟨nE,iE,cE,⟨U⟩⟩ := transport_inner e
  obtain ⟨R,hR⟩ := pull_rep U.toLinearIsometry (π.comp d.toMonoidHom)
    (fun _ _ => U.surjective _)
  have h (g : ULift.{u} D) (x : E) :
      U ((R g : E →L[ℂ] E) x) = (π (d g) : K →L[ℂ] K) (U x) := hR g x
  refine ⟨ULift.{u} D,inferInstance,fun ht => ha (amen_transport d ht),E,nE,iE,cE,R,?_,?_⟩
  · intro L _ _ _ τ x hx
    obtain ⟨M,nM,iM,cM,σ,y,hy,he⟩ := small_coeff (τ.comp d.symm.toMonoidHom) x hx
    obtain ⟨w,hw',h'⟩ := hu M σ y hy
    refine ⟨U.symm w,by rw [U.symm.norm_map,hw'],fun g => ?_⟩
    rw [← U.inner_map_map,h,U.apply_symm_apply,h',he]
    change ⟪x,(τ (d.symm (d g)) : L →L[ℂ] L) x⟫_ℂ = _
    rw [d.symm_apply_apply]
  · apply wep_transport R π U.conjStarAlgEquiv d _ hw
    intro g
    apply ContinuousLinearMap.ext
    intro x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
    change U ((R g : E →L[ℂ] E) (U.symm x)) = _
    rw [h,U.apply_symm_apply]

theorem main : H1 → H2 → type_of% @OMA.S_mo_488967.main := by
  rintro ⟨G,hG,a,b,hgen,hp,hq,hna⟩ hh
  obtain ⟨K,hK,iK,cK,σ,hs⟩ := exists_universal G
  obtain ⟨E,hE,iE,cE,R,hu,V,hv,hc⟩ := copies K σ hs
  exact lift_example hna R hu (weak_of_cube V hv hc (get_scores hh a b hgen hp hq hu))

end OMA.R_mo_488967_R1
