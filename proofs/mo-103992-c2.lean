import OMAStatements.S_mo_103992_c2
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_103992_c2.main := by
  intro A _ _ r f B left right
  have hsurj : Function.Surjective (algebraMap A B) := Ideal.Quotient.mk_surjective
  refine ⟨?_, KaehlerDifferential.mapBaseChange_surjective ℂ A B hsurj⟩
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℂ A B hsurj
  -- key identity
  have key : ∀ a : Fin r → A, left (fun j => algebraMap A B (a j)) =
      (1 : B) ⊗ₜ[A] KaehlerDifferential.D ℂ A (∑ j, a j * f j) := by
    intro a
    simp only [left, Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun, map_sum,
      Derivation.leibniz, TensorProduct.tmul_sum, TensorProduct.tmul_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : (1 : B) ⊗ₜ[A] (f j • KaehlerDifferential.D ℂ A (a j)) = 0 := by
      rw [← TensorProduct.smul_tmul]
      have : (f j • (1 : B)) = 0 := by
        rw [Algebra.smul_def, mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
      rw [this, TensorProduct.zero_tmul]
    rw [h0, add_zero, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
    rfl
  intro y
  rw [hex y]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
    have hx : (x : A) ∈ Ideal.span (Set.range f) := by
      exact Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp x.2)
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hx
    refine ⟨fun j => algebraMap A B (a j), ?_⟩
    rw [key, ha, KaehlerDifferential.kerCotangentToTensor_toCotangent]
  · rintro ⟨c, rfl⟩
    have : ∃ a : Fin r → A, c = fun j => algebraMap A B (a j) :=
      ⟨fun j => (hsurj (c j)).choose, funext fun j => (hsurj (c j)).choose_spec.symm⟩
    obtain ⟨a, rfl⟩ := this
    have hmem : (∑ j, a j * f j) ∈ RingHom.ker (algebraMap A B) := by
      rw [RingHom.mem_ker]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨a, rfl⟩
    refine ⟨Ideal.toCotangent _ ⟨_, hmem⟩, ?_⟩
    rw [key, KaehlerDifferential.kerCotangentToTensor_toCotangent]
