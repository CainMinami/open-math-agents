import OMAStatements.S_mo_204702_c2

open OMA.S_mo_204702_c2

theorem OMA.solution : type_of% @OMA.S_mo_204702_c2.main := by
  intro p hp F hf fin dec alg
  have prim : (phase p F).IsPrimitive := by
    apply AddChar.IsPrimitive.of_ne_one
    obtain ⟨u, hu⟩ := Algebra.trace_surjective (ZMod p) F 1
    apply AddChar.ne_one_iff.mpr
    refine ⟨u, ?_⟩
    change ZMod.stdAddChar (Algebra.trace (ZMod p) F u) ≠ 1
    rw [hu, ← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne one_ne_zero
  refine ⟨?_, ?_, fun χ h => gaussSum_mul_gaussSum_eq_card h prim⟩
  · intro X Y i j f g a
    unfold count
    refine ⟨by simp, ?_, ?_, ?_⟩
    · rw [Fintype.sum_sum_type]
      rfl
    · simp only [Fintype.sum_prod_type, mul_add, AddChar.map_add_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    · intro b
      simp only [Finset.sum_mul, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
      rw [Finset.sum_comm]
      simp_rw [fun x => AddChar.sum_mulShift (f x - b) prim, sub_eq_zero]
      simp only [Nat.cast_ite, Nat.cast_zero]
      rw [← Finset.sum_filter]
      simp [mul_comm]
  · intro two a ha
    unfold count
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
    have shift (y : F) :
        (∑ x : F, phase p F (a * x ^ 2 + -a * y ^ 2)) =
        ∑ t : F, phase p F (a * t ^ 2) * phase p F (y * (2 * a * t)) := by
      symm
      apply Fintype.sum_equiv (Equiv.addRight y)
      intro t
      rw [← AddChar.map_add_eq_mul]
      congr 1
      change _ = a * (t + y) ^ 2 + -a * y ^ 2
      ring
    simp_rw [shift]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun t => AddChar.sum_mulShift (2 * a * t) prim]
    simp [two, ha, mul_ite]
