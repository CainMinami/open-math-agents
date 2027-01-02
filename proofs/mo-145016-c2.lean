import OMAStatements.S_mo_145016_c2

open OMA.S_mo_145016_c2
open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_145016_c2.main := by
  classical
  let e : X → X →₀ ℚ := fun f => Finsupp.single f 1
  let R : Set (X →₀ ℚ) := {z | ∃ f g h, ProductAt f g h ∧ z = e h - (e f + e g)}
  let P := Submodule.span ℚ R
  let v := P.mkQ ∘ e
  have hv : Submodule.span ℚ (Set.range v) = ⊤ := by
    have he : Submodule.span ℚ (Set.range e) = ⊤ := by
      apply top_unique
      rw [← Finsupp.span_single_eq_top]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,q,rfl⟩
      have hi : e i ∈ Submodule.span ℚ (Set.range e) :=
        Submodule.subset_span (Set.mem_range_self i)
      simpa [e, Finsupp.smul_single] using (Submodule.span ℚ (Set.range e)).smul_mem q hi
    unfold v
    rw [Set.range_comp, ← Submodule.map_span, he, Submodule.map_top,
      LinearMap.range_eq_top.mpr P.mkQ_surjective]
  obtain ⟨ι,u,hu,hs,hl⟩ := exists_linearIndependent' ℚ v
  have ht : ⊤ ≤ Submodule.span ℚ (Set.range (v ∘ u)) := by rw [hs,hv]
  let b := Module.Basis.mk hl ht
  refine ⟨ι,u,b.repr ∘ v,hu,?_,?_⟩
  · intro i
    simpa [b, Module.Basis.mk_apply] using b.repr_self i
  intro H
  constructor
  · intro hH
    let L := Finsupp.linearCombination ℚ H
    have hL : P ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,g,h,hp,rfl⟩
      change L (e h - (e f + e g)) = 0
      rw [map_sub, map_add]
      simp [L,e,hH f g h hp]
    let D := P.liftQ L hL
    refine ⟨D ∘ b, fun f => ?_⟩
    have hd : D (v f) = H f := by
      change L (e f) = H f
      simp [L,e]
    have eq := congrArg D (b.linearCombination_repr (v f))
    rw [hd, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at eq
    simpa [Finsupp.sum] using eq.symm
  · rintro ⟨a,ha⟩ f g h hp
    have hz : e h - (e f + e g) ∈ P :=
      Submodule.subset_span (show e h - (e f + e g) ∈ R from ⟨f,g,h,hp,rfl⟩)
    have heq : v h = v f + v g := by
      have hk : e h - (e f + e g) ∈ LinearMap.ker P.mkQ := by
        rw [Submodule.ker_mkQ]
        exact hz
      rw [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at hk
      exact hk
    rw [ha h,ha f,ha g]
    simp only [Function.comp_apply, ← Finsupp.linearCombination_apply, heq, map_add]
