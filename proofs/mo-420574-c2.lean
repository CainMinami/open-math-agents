import OMAStatements.S_mo_420574_c2

open MeasureTheory

private abbrev Plane := ℝ × ℝ

private theorem plane_reflexive :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Plane) := by
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  intro L
  refine ⟨(L p, L q), ?_⟩
  ext f
  change f (L p, L q) = L f
  have decomp (x y : ℝ) : f (x, y) = x * f (1, 0) + y * f (0, 1) := by
    have e : ((x, y) : Plane) = x • ((1, 0) : Plane) + y • ((0, 1) : Plane) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h : f (1, 0) • p + f (0, 1) • q = f := by
    apply ContinuousLinearMap.ext
    intro z
    change f (1, 0) * z.1 + f (0, 1) * z.2 = f (z.1, z.2)
    rw [decomp z.1 z.2]
    ring
  calc
    _ = L (f (1, 0) • p + f (0, 1) • q) := by
      rw [decomp (L p) (L q), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    _ = _ := congrArg L h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420574_c2.main) := by
  intro h
  let u : Plane := (1, 0)
  let v : Plane := (0, 1)
  specialize h Unit Plane Plane Plane plane_reflexive (ContinuousLinearMap.mul ℝ Plane)
    (VectorMeasure.dirac () u) (VectorMeasure.dirac () v)
  have hu : ‖u‖ = 1 := by simp [u, Prod.norm_def]
  have hb : ∃ C : ℝ, ∀ E : Set Unit, MeasurableSet E →
      ‖VectorMeasure.dirac () u E‖ ≤ C := by
    refine ⟨1, fun E hE => ?_⟩
    by_cases he : () ∈ E
    · rw [VectorMeasure.dirac_apply_of_mem hE he, hu]
    · rw [VectorMeasure.dirac_apply_of_notMem he, norm_zero]
      exact zero_le_one
  have hf : IsFiniteMeasure (VectorMeasure.dirac () v).variation := by
    rw [VectorMeasure.variation_dirac]
    constructor
    simp
  obtain ⟨g, _, hg⟩ := h hb hf (by
    intro ε hε
    refine ⟨1, zero_lt_one, fun E hE he => ?_⟩
    by_cases hm : () ∈ E
    · rw [VectorMeasure.dirac_apply_of_mem hE hm, hu] at he
      exact (lt_irrefl _ he).elim
    · rw [VectorMeasure.dirac_apply_of_notMem hm, norm_zero]
      exact hε)
  specialize hg Set.univ MeasurableSet.univ
  rw [VectorMeasure.restrict_univ, VectorMeasure.integral_dirac,
    VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ ())] at hg
  have bad := congrArg Prod.snd hg
  change (1 : ℝ) = (g ()).2 * 0 at bad
  simp at bad
