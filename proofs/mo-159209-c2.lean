import OMAStatements.S_mo_159209_c2

open OMA.S_mo_159209_c2
open scoped TensorProduct

private theorem exampleOfIdempotent (R : Type) [CommSemiring R] (e : R)
    (hee : e * e = e) (h0 : e ≠ 0) (h1 : e ≠ 1) :
    ExampleOver R (fixedPart e) := by
  let u : fixedPart e := ⟨e, hee⟩
  refine ⟨⟨⟨u, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩,
    ⟨u, (fixedPart e).subtype, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    change x.val * e = x.val
    rw [mul_comm]
    exact x.property
  · intro N M _ _ _ _ _ _ p hp
    have hEnd : e • (1 : Module.End R (fixedPart e)) = 1 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact x.property
    have hm (m : M) : e • m = m := by
      have h := smul_assoc e (1 : Module.End R (fixedPart e)) m
      rw [hEnd, one_smul] at h
      exact h.symm
    have ht (t : N ⊗[R] M) : e • t = t := by
      induction t using TensorProduct.induction_on with
      | zero => exact smul_zero _
      | tmul n m => rw [← TensorProduct.tmul_smul, hm]
      | add x y hx hy => rw [smul_add, hx, hy]
    obtain ⟨t, ht1⟩ := hp 1
    have h := congrArg p (ht t)
    rw [map_smul, ht1, smul_eq_mul, mul_one] at h
    exact h1 h

theorem OMA.solution : type_of% @OMA.S_mo_159209_c2.main := by
  refine ⟨exampleOfIdempotent, exampleOfIdempotent ℕ∞ ⊤ ?_ ?_ ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro a b _ hab
    exact mul_eq_zero.mp hab
