import OMAStatements.S_mo_280970_c2
open OMA.S_mo_280970_c2 MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

private def domain (μ : Measure Plane) (d : ℕ) : Submodule ℝ (polys d) where
  carrier := {p | MemLp p.val 2 μ}
  zero_mem' := MemLp.zero
  add_mem' := fun {_ _} hp hq => MemLp.add hp hq
  smul_mem' := fun c _ hp => MemLp.const_smul hp c

private def realize (μ : Measure Plane) (d : ℕ) : domain μ d →ₗ[ℝ] Lp ℝ 2 μ where
  toFun p := (show MemLp p.val.val 2 μ from p.property).toLp _
  map_add' p q := MemLp.toLp_add (f := p.val.val) (g := q.val.val) p.property q.property
  map_smul' c p := MemLp.toLp_const_smul c (f := p.val.val) p.property

private theorem expandLaw (μ : Measure Plane) : HasExpansion μ := by
  intro d
  let : FiniteDimensional ℝ (polys d) := by
    unfold polys
    exact Module.Finite.span_of_finite ℝ (Set.finite_range _)
  let V := LinearMap.range (realize μ d)
  let : FiniteDimensional ℝ V := by unfold V; infer_instance
  let n := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin n) ℝ V := stdOrthonormalBasis ℝ V
  let e : Fin n → Lp ℝ 2 μ := fun i => (b i).val
  have pre (i : Fin n) : ∃ p : domain μ d, realize μ d p = e i :=
    (b i).property
  choose q hq using pre
  refine ⟨n, fun i => (q i).val.val, e, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(q i).val.property, ?_⟩
    rw [← hq i]
    exact MemLp.coeFn_toLp (f := (q i).val.val) (q i).property
  · exact b.orthonormal
  · have proj (x : Lp ℝ 2 μ) :
        (∑ i, ⟪e i, x⟫ • e i) = V.starProjection x := by
      rw [← V.coe_orthogonalProjectionOnto_apply, b.orthogonalProjectionOnto_apply_eq_sum]
      exact (map_sum V.subtype (fun i => ⟪e i, x⟫ • b i) Finset.univ).trans
        (by simp only [map_smul]; rfl) |>.symm
    intro p h hp
    have mem : hp.toLp p ∈ V := ⟨⟨⟨p, h⟩, hp⟩, rfl⟩
    constructor
    · rw [proj]
      exact V.starProjection_eq_self_iff.mpr mem
    · intro f
      rw [proj]
      exact (V.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal f) _ mem

theorem OMA.solution : type_of% @OMA.S_mo_280970_c2.main :=
  ⟨expandLaw, fun _ _ _ _ _ => expandLaw _, fun _ _ _ _ _ => expandLaw _⟩

end
