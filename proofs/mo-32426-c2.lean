import OMAStatements.S_mo_32426_c2

open OMA.S_mo_32426_c2

namespace CubeProof

abbrev Cube := ℝ → Bool
noncomputable abbrev V := Submodule.span ℝ (Set.range cylinder)

private theorem independent : LinearIndependent ℝ cylinder := by
  rw [linearIndependent_iff']
  intro t c h s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    let x : Cube := fun i => decide (i ∈ s)
    have eval (u : Finset ℝ) : cylinder u x = if u ⊆ s then 1 else 0 := by
      simp [cylinder, x, Finset.subset_iff]
    have e := congrFun h x
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem s hs] at e
    · simpa [Pi.smul_apply, eval] using e
    · intro u hu ne
      rw [Pi.smul_apply, eval]
      split
      next sub => rw [ih u ⟨sub, fun rev => ne (Finset.Subset.antisymm sub rev)⟩ hu, zero_smul]
      next => exact smul_zero _

private theorem finite_coords (f : Cube → ℝ) (hf : IsLocallyConstant f) :
    ∃ s : Finset ℝ, ∀ x y : Cube, (∀ i ∈ s, x i = y i) → f x = f y := by
  let bad := {p : Cube × Cube | f p.1 ≠ f p.2}
  have hc : IsCompact bad := by
    have ho : IsOpen {p : Cube × Cube | f p.1 = f p.2} :=
      ((hf.comp_continuous continuous_fst).prodMk
        (hf.comp_continuous continuous_snd)) {q : ℝ × ℝ | q.1 = q.2}
    exact ho.isClosed_compl.isCompact
  let U (i : ℝ) := {p : Cube × Cube | p.1 i ≠ p.2 i}
  have hu : ∀ i, IsOpen (U i) := fun i =>
    isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  have cover : bad ⊆ ⋃ i, U i := by
    intro p hp
    by_contra hn
    apply hp
    congr 1
    funext i
    exact of_not_not fun ne => hn (Set.mem_iUnion.mpr ⟨i, ne⟩)
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hu cover
  refine ⟨s, fun x y h => ?_⟩
  by_contra ne
  obtain ⟨i, hi, he⟩ := Set.mem_iUnion₂.mp (hs (show (x,y) ∈ bad from ne))
  exact he (h i hi)

private theorem insert_eq (i : ℝ) (s : Finset ℝ) :
    cylinder (insert i s) = cylinder {i} * cylinder s := by
  funext x
  by_cases h : x i = true <;> simp [cylinder, h]

private theorem mul_mem (i : ℝ) (f : Cube → ℝ) (hf : f ∈ V) :
    cylinder {i} * f ∈ V := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s, rfl⟩ := hg
    rw [← insert_eq]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [mul_zero]; exact V.zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact V.smul_mem r ha

private theorem span_of_coords (s : Finset ℝ) (f : Cube → ℝ)
    (h : ∀ x y : Cube, (∀ i ∈ s, x i = y i) → f x = f y) : f ∈ V := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have e : f = f (fun _ => false) • cylinder ∅ := by
      funext x
      simpa [cylinder] using h x (fun _ => false) (by simp)
    rw [e]
    exact V.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  | @insert i s _ ih =>
    let g (b : Bool) (x : Cube) := f (Function.update x i b)
    have hg (b : Bool) : g b ∈ V := by
      apply ih
      intro x y he
      apply h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · by_cases e : j = i
        · simp [e]
        · simp [Function.update_of_ne e, he j hj]
    have e : f = g false + cylinder {i} * (g true - g false) := by
      funext x
      have hx : g (x i) x = f x := by simp [g]
      cases hb : x i <;> simp [cylinder, hb] at hx ⊢ <;> exact hx.symm
    rw [e]
    exact V.add_mem (hg false) (mul_mem i _ (V.sub_mem (hg true) (hg false)))

private theorem local_cylinder (s : Finset ℝ) : IsLocallyConstant (cylinder s) := by
  induction s using Finset.induction_on with
  | empty =>
    apply IsLocallyConstant.of_constant
    simp [cylinder]
  | @insert i s _ ih =>
    rw [insert_eq]
    refine IsLocallyConstant.mul ?_ ih
    have hi : IsLocallyConstant (fun x : Cube => x i) :=
      (IsLocallyConstant.iff_continuous _).mpr (continuous_apply i)
    unfold cylinder
    simpa [Function.comp_def] using
      hi.comp (fun b => if b = true then (1 : ℝ) else 0)

private theorem local_span (f : Cube → ℝ) (hf : f ∈ V) : IsLocallyConstant f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s, rfl⟩ := hg
    exact local_cylinder s
  | zero => exact IsLocallyConstant.const 0
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul r a _ ha => exact ha.comp (fun x => r • x)

end CubeProof

open CubeProof

theorem OMA.solution : type_of% @OMA.S_mo_32426_c2.main := by
  have hi : Function.Injective (fun i : ℝ => ({i} : Finset ℝ)) := by
    intro i j h
    simpa using h
  refine ⟨hi.uncountable, independent, fun f => ⟨local_span f, fun hf => ?_⟩⟩
  obtain ⟨s, hs⟩ := finite_coords f hf
  exact span_of_coords s f hs
