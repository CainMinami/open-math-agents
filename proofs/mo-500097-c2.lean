import OMAStatements.S_mo_500097_c2
import Mathlib

open OMA.S_mo_500097_c2 InnerProductSpace

namespace Monodromy

section positive
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma half {S : ℝ → H →L[ℂ] H} (hS : IsSymmetricCompactSemigroup S) {t : ℝ} (ht : 0 ≤ t) :
    S t = S (t / 2) * S (t / 2) := by
  rw [← hS.add _ _ (by linarith) (by linarith), add_halves]

/-- Symmetric semigroups are injective (backward uniqueness). -/
lemma semigroup_injective {S : ℝ → H →L[ℂ] H} (hS : IsSymmetricCompactSemigroup S) {t : ℝ} (ht : 0 ≤ t) (v : H)
    (hv : S t v = 0) : v = 0 := by
  have step : ∀ s, 0 ≤ s → S s v = 0 → S (s / 2) v = 0 := by
    intro s hs h
    have h1 : ⟪S (s / 2) v, S (s / 2) v⟫_ℂ = 0 := by
      have hsym := (hS.selfAdjoint (s / 2) (by linarith)).isSymmetric v (S (s / 2) v)
      simp only [ContinuousLinearMap.coe_coe] at hsym
      rw [hsym]
      have : S (s / 2) (S (s / 2) v) = S s v := by rw [half hS hs]; rfl
      rw [this, h, inner_zero_right]
    exact inner_self_eq_zero.1 h1
  have hall : ∀ n : ℕ, S (t / 2 ^ n) v = 0 := by
    intro n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      have := step _ (by positivity) ih
      rwa [div_div, ← pow_succ] at this
  have hlim : Filter.Tendsto (fun n : ℕ => t / 2 ^ n) Filter.atTop (nhdsWithin 0 (Set.Ici 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => by
      simp only [Set.mem_Ici]; positivity⟩
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul t
    simpa [div_eq_mul_inv] using this
  have h2 : Filter.Tendsto (fun n : ℕ => S (t / 2 ^ n) v) Filter.atTop (nhds (S 0 v)) :=
    ((hS.continuous v) 0 Set.self_mem_Ici).tendsto.comp hlim
  simp only [hall, hS.zero] at h2
  exact (tendsto_nhds_unique h2 tendsto_const_nhds : (1 : H →L[ℂ] H) v = 0)

/-- `B² A²` has a dense span of eigenvectors when `A`, `B` are self-adjoint, injective and `A` is compact. -/
lemma dense_of_squares (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : IsCompactOperator A)
    (hBi : ∀ v, B v = 0 → v = 0) :
    Dense (generalizedEigenspan ((B * B) * (A * A)) : Set H) := by
  have sA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := hA.isSymmetric
  have sB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB.isSymmetric
  let K : H →L[ℂ] H := (B * A) * (A * B)
  have hK : ∀ x, K x = B (A (A (B x))) := fun _ => rfl
  have hKc : IsCompactOperator K := by
    have h1 : IsCompactOperator (A ∘ B) := hc.comp_clm B
    exact h1.clm_comp (B * A)
  have hKs : (K : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, hK]
    rw [sB, sA, sA, sB]
  have hspec := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hKc hKs
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  apply hBi
  have : B y ∈ (⨆ μ, Module.End.eigenspace (K : Module.End ℂ H) μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ
    rw [Submodule.mem_orthogonal]
    intro e he
    have he' : K e = μ • e := Module.End.mem_eigenspace_iff.1 he
    rw [← sB]
    refine hy _ (Submodule.subset_span ⟨μ, 1, ?_⟩)
    have h1 : ((B * B) * (A * A)) (B e) = B (K e) := rfl
    rw [pow_one]
    change ((B * B) * (A * A)) (B e) - μ • B e = 0
    rw [h1, he', map_smul, sub_self]
  rw [hspec] at this
  exact (Submodule.mem_bot ℂ).1 this

end positive

section shift

noncomputable abbrev E := lp (fun _ : ℤ => ℂ) 2

noncomputable def b : HilbertBasis ℤ ℂ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ E)

/-- The weights. -/
noncomputable def wt (n : ℤ) : ℝ := (1 / 2) ^ n.natAbs

lemma wt_pos (n : ℤ) : 0 < wt n := by unfold wt; positivity

lemma wt_summable : Summable wt := by
  have h : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa [wt] using h
  · simpa [wt] using h

/-- The summands of the weighted shift. -/
noncomputable def term (n : ℤ) : E →L[ℂ] E := ((wt n : ℝ) : ℂ) • rankOne ℂ (b n) (b (n - 1))

lemma term_summable : Summable term := by
  refine Summable.of_norm_bounded wt_summable fun n => ?_
  rw [term, norm_smul, norm_rankOne, b.orthonormal.1, b.orthonormal.1, mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (wt_pos n).le]

/-- The weighted bilateral shift `e_{n-1} ↦ 2^{-|n|} e_n`. -/
noncomputable def T : E →L[ℂ] E := ∑' n, term n

lemma term_apply (n : ℤ) (x : E) : term n x = ((wt n : ℂ) * ⟪b (n - 1), x⟫_ℂ) • b n := by
  change (wt n : ℂ) • (⟪b (n - 1), x⟫_ℂ • b n) = _
  rw [smul_smul]

lemma coord (m : ℤ) (x : E) : ⟪b m, T x⟫_ℂ = (wt m : ℂ) * ⟪b (m - 1), x⟫_ℂ := by
  have h1 : HasSum (fun n => term n x) (T x) :=
    term_summable.hasSum.mapL (ContinuousLinearMap.apply ℂ E x)
  have h2 : HasSum (fun n => ⟪b m, term n x⟫_ℂ) ⟪b m, T x⟫_ℂ := h1.mapL (innerSL ℂ (b m))
  have h3 : HasSum (fun n => ⟪b m, term n x⟫_ℂ) ⟪b m, term m x⟫_ℂ := by
    refine hasSum_single m fun n hn => ?_
    rw [term_apply, inner_smul_right, b.orthonormal.2 hn.symm, mul_zero]
  rw [h2.unique h3, term_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
  simp

lemma T_compact : IsCompactOperator T := by
  have h1 : ∀ n, IsCompactOperator (term n) := by
    intro n
    have h2 : IsCompactOperator (rankOne ℂ (b n) (b (n - 1)) : E →L[ℂ] E) := by
      have h3 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℂ (b n) : ℂ →L[ℂ] E) :=
        isCompactOperator_of_locallyCompactSpace_rng _
      have h4 := h3.comp_clm (innerSL ℂ (b (n - 1)) : E →L[ℂ] ℂ)
      exact h4
    exact h2.smul (wt n : ℂ)
  refine isCompactOperator_of_tendsto (l := Filter.atTop) term_summable.hasSum
    (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem (compactOperator (RingHom.id ℂ) E E) fun n _ => h1 n

lemma ext_coord {x : E} (h : ∀ m, ⟪b m, x⟫_ℂ = 0) : x = 0 := by
  apply b.repr.injective
  ext m
  rw [b.repr_apply_apply, h, map_zero]
  rfl

lemma T_injective (x : E) (hx : T x = 0) : x = 0 := by
  refine ext_coord fun m => ?_
  have h := coord (m + 1) x
  rw [hx, inner_zero_right, add_sub_cancel_right] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast (wt_pos _).ne')

lemma T_dense : DenseRange T := by
  have h : Dense ((T : E →ₗ[ℂ] E).range : Set E) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    refine ext_coord fun m => ?_
    have h1 := hy (T (b (m - 1))) ⟨_, rfl⟩
    have h2 : T (b (m - 1)) = (wt m : ℂ) • b m := by
      rw [← sub_eq_zero]
      refine ext_coord fun j => ?_
      rw [inner_sub_right, coord, inner_smul_right]
      by_cases hj : j = m
      · subst hj
        simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      · rw [b.orthonormal.2 hj, b.orthonormal.2 (show j - 1 ≠ m - 1 by omega)]
        simp
    rw [h2, inner_smul_left] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simpa using (wt_pos m).ne')
  rwa [LinearMap.coe_range] at h

/-- The shift has no eigenvalue. -/
lemma T_no_eigen (μ : ℂ) (x : E) (hx : T x = μ • x) : x = 0 := by
  by_cases hμ : μ = 0
  · exact T_injective x (by rw [hx, hμ, zero_smul])
  have rec1 : ∀ m, (wt m : ℂ) * ⟪b (m - 1), x⟫_ℂ = μ * ⟪b m, x⟫_ℂ := by
    intro m
    rw [← coord, hx, inner_smul_right]
  have rec2 : ∀ m, wt m * ‖⟪b (m - 1), x⟫_ℂ‖ = ‖μ‖ * ‖⟪b m, x⟫_ℂ‖ := by
    intro m
    have := congrArg norm (rec1 m)
    rwa [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos m).le] at this
  have hμ' : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  -- far to the left the coordinates grow
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ‖μ‖ := exists_pow_lt_of_lt_one hμ' (by norm_num)
  have grow : ∀ j : ℕ, ‖⟪b (-(N : ℤ)), x⟫_ℂ‖ ≤ ‖⟪b (-(N : ℤ) - j), x⟫_ℂ‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine ih.trans ?_
      have h1 := rec2 (-(N : ℤ) - j)
      have h2 : wt (-(N : ℤ) - j) ≤ ‖μ‖ := by
        refine le_trans ?_ hN.le
        unfold wt
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : -(N : ℤ) - j - 1 = -(N : ℤ) - (j + 1 : ℕ) := by push_cast; ring
      rw [h3] at h1
      have h4 : ‖μ‖ * ‖⟪b (-(N : ℤ) - j), x⟫_ℂ‖ ≤ ‖μ‖ * ‖⟪b (-(N : ℤ) - (j + 1 : ℕ)), x⟫_ℂ‖ := by
        rw [← h1]
        exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      exact le_of_mul_le_mul_left h4 hμ'
  have hzero : ⟪b (-(N : ℤ)), x⟫_ℂ = 0 := by
    have hs : Summable fun m => ‖⟪b m, x⟫_ℂ‖ ^ 2 := b.orthonormal.inner_products_summable x
    have h1 : Filter.Tendsto (fun j : ℕ => ‖⟪b (-(N : ℤ) - j), x⟫_ℂ‖ ^ 2) Filter.atTop (nhds 0) :=
      (hs.comp_injective (i := fun j : ℕ => -(N : ℤ) - j) fun i j h => by simpa using h).tendsto_atTop_zero
    have h2 : ‖⟪b (-(N : ℤ)), x⟫_ℂ‖ ^ 2 ≤ 0 :=
      ge_of_tendsto' h1 fun j => pow_le_pow_left₀ (norm_nonneg _) (grow j) 2
    have h3 : ‖⟪b (-(N : ℤ)), x⟫_ℂ‖ = 0 := by nlinarith [norm_nonneg ⟪b (-(N : ℤ)), x⟫_ℂ]
    exact norm_eq_zero.1 h3
  have up : ∀ m, ⟪b m, x⟫_ℂ = 0 → ⟪b (m + 1), x⟫_ℂ = 0 := by
    intro m h
    have h1 := rec1 (m + 1)
    rw [add_sub_cancel_right, h, mul_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hμ
  have down : ∀ m, ⟪b m, x⟫_ℂ = 0 → ⟪b (m - 1), x⟫_ℂ = 0 := by
    intro m h
    have h1 := rec1 m
    rw [h, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast (wt_pos m).ne')
  exact ext_coord fun m => Int.inductionOn' m (-(N : ℤ)) hzero (fun k _ h => up k h) (fun k _ h => down k h)

lemma T_span : generalizedEigenspan T = ⊥ := by
  rw [generalizedEigenspan, Submodule.span_eq_bot]
  rintro v ⟨μ, k, h⟩
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ'] at h
    refine ih (T_no_eigen μ _ ?_)
    exact sub_eq_zero.1 h

end shift

end Monodromy

open Monodromy in
theorem OMA.solution : type_of% @OMA.S_mo_500097_c2.main := by
  refine ⟨fun H _ _ _ S₁ S₂ h₁ h₂ τ h0 h1 => ?_, T, T_compact, ?_, T_dense, T_span⟩
  · rw [half h₁ h0.le, half h₂ (show 0 ≤ 1 - τ by linarith)]
    exact dense_of_squares _ _ (h₁.selfAdjoint _ (by linarith)) (h₂.selfAdjoint _ (by linarith))
      (h₁.compact _ (by linarith)) fun v hv => semigroup_injective h₂ (by linarith) v hv
  · exact (injective_iff_map_eq_zero T).2 T_injective
