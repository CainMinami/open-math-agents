import OMAStatements.S_mo_401175_c2

open Filter ZeroAtInftyContinuousMap
open scoped ZeroAtInfty Topology

namespace NullDiagonal

variable {K : Type} [NontriviallyNormedField K]

private lemma coord (x : C₀(ℕ, K)) (i : ℕ) : ‖x i‖ ≤ ‖x‖ :=
  x.toBCF.norm_coe_le_norm i

private lemma bound (x : C₀(ℕ, K)) (c : ℝ) (h : ∀ i, ‖x i‖ ≤ c) : ‖x‖ ≤ c :=
  (BoundedContinuousFunction.norm_le_of_nonempty (f := x.toBCF)).2 h

private def unitVec (K : Type) [NontriviallyNormedField K] (n : ℕ) : C₀(ℕ, K) where
  toFun i := if i = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne n] with i hi
    simp [hi]

private lemma entry (i n : ℕ) : unitVec K n i = if i = n then 1 else 0 := rfl

private lemma expansion (x : C₀(ℕ, K)) : HasSum (fun n => x n • unitVec K n) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hx := zero_at_infty x
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hx (ε/2) (half_pos hε))
  filter_upwards [eventually_ge_atTop (Finset.range N)] with s hs
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply bound
  intro i
  let ev : C₀(ℕ, K) →+ K := ⟨⟨fun z => z i, rfl⟩, fun _ _ => rfl⟩
  change ‖ev (∑ n ∈ s, x n • unitVec K n) - x i‖ ≤ ε / 2
  rw [map_sum]
  have he (n : ℕ) : ev (x n • unitVec K n) = if i = n then x i else 0 := by
    change x n * unitVec K n i = _
    by_cases h : i = n <;> simp [entry, h]
  simp_rw [he]
  by_cases hi : i ∈ s
  · simpa [hi] using (half_pos hε).le
  · have hNi : N ≤ i := le_of_not_gt fun h => hi (hs (Finset.mem_range.mpr h))
    simpa [hi, dist_zero_right] using (hN i hNi).le

variable [IsUltrametricDist K] [CompleteSpace K]

private lemma summ (x y : C₀(ℕ, K)) : Summable (fun n => x n * y n) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  simpa only [cocompact_eq_cofinite] using! zero_at_infty (x * y)

private noncomputable def form : C₀(ℕ, K) →ₗ[K] C₀(ℕ, K) →ₗ[K] K where
  toFun x :=
    { toFun := fun y => ∑' n, x n * y n
      map_add' := by
        intro y z
        simp only [ZeroAtInftyContinuousMap.add_apply, mul_add, (summ x y).tsum_add (summ x z)]
      map_smul' := by
        intro a y
        simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, ← tsum_mul_left]
        exact tsum_congr fun i => mul_left_comm _ _ _ }
  map_add' := by
    intro x y
    ext z
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.add_apply,
      add_mul, (summ x z).tsum_add (summ y z)]
  map_smul' := by
    intro a x
    ext z
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_assoc, tsum_mul_left]

private lemma eval_form (x y : C₀(ℕ, K)) : form x y = ∑' n, x n * y n := rfl

end NullDiagonal

open NullDiagonal

theorem OMA.solution : type_of% @OMA.S_mo_401175_c2.main := by
  intro p hp K _ _ _ _
  let D := ContinuousLinearMap.mul K C₀(ℕ, K)
  have hu (i : ℕ) : ‖unitVec K i‖ ≤ 1 := by
    apply bound
    intro j
    rw [entry]
    split <;> simp
  have iso (a : C₀(ℕ, K)) : ‖D a‖ = ‖a‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_mul_apply_le K _ a) (bound a _ ?_)
    intro i
    calc
      ‖a i‖ = ‖(a * unitVec K i) i‖ := by simp [entry]
      _ ≤ ‖D a (unitVec K i)‖ := coord _ i
      _ ≤ ‖D a‖ * ‖unitVec K i‖ := (D a).le_opNorm _
      _ ≤ ‖D a‖ := mul_le_of_le_one_right (norm_nonneg _) (hu i)
  have compD (a b : C₀(ℕ, K)) : D (a * b) = (D a).comp (D b) := by
    apply ContinuousLinearMap.ext
    intro x
    exact mul_assoc a b x
  have est (x y : C₀(ℕ, K)) : ‖form x y‖ ≤ ‖x‖ * ‖y‖ := by
    apply le_of_tendsto (summ x y).hasSum.norm
    filter_upwards with s
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [norm_mul]
    exact mul_le_mul (coord x i) (coord y i) (norm_nonneg _) (norm_nonneg _)
  refine ⟨inferInstance, unitVec K, form, D, fun _ _ => rfl, expansion,
    fun x y => (summ x y).hasSum, ?_, est, ?_, ?_, fun _ _ => rfl, compD, ?_, iso, ?_⟩
  · intro x y
    simp only [eval_form, mul_comm]
  · intro x c
    constructor
    · intro h y hy
      exact (est x y).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans h)
    · intro h
      apply bound
      intro i
      simpa [eval_form, entry] using h (unitVec K i) (hu i)
  · intro x hx
    ext i
    simpa [eval_form, entry] using hx (unitVec K i)
  · intro a x y
    simp only [D, ContinuousLinearMap.mul_apply', eval_form, ZeroAtInftyContinuousMap.mul_apply, mul_assoc,
      mul_left_comm]
  · intro a
    rw [← compD, iso, iso]
    apply le_antisymm
    · simpa only [pow_two] using norm_mul_le a a
    · apply (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mp
      apply bound
      intro i
      apply (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr
      simpa only [ZeroAtInftyContinuousMap.mul_apply, norm_mul, pow_two] using coord (a * a) i
