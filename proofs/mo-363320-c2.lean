import OMAStatements.S_mo_363320_c2

open OMA.S_mo_363320_c2 Filter

private def triple (x y z : ℂ × ℂ) : ℂ × ℂ :=
  (x.1 * y.2 * z.1, x.2 * y.1 * z.2)

private theorem validTriple : Ternary triple := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z w
    simp [triple, add_mul, mul_add]
  · intro r x y z
    simp [triple, mul_left_comm, mul_comm]
  · intro x y z
    simp only [triple, Prod.norm_def, norm_mul, max_le_iff]
    constructor
    · exact mul_le_mul (mul_le_mul (le_max_left _ _) (le_max_right _ _)
        (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _)))
        (le_max_left _ _) (norm_nonneg _) (by positivity)
    · exact mul_le_mul (mul_le_mul (le_max_right _ _) (le_max_left _ _)
        (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _)))
        (le_max_right _ _) (norm_nonneg _) (by positivity)
  · intro x y z u v
    simp [triple, mul_assoc]

private theorem impossible : ¬ ∃ m, Compatible triple m := by
  rintro ⟨m, h⟩
  let a : ℂ × ℂ := (1, 0)
  let b : ℂ × ℂ := (0, 1)
  let p := m a b
  have pa : m p a = a := by
    rw [show p = m a b from rfl, (h a b a).1]
    simp [triple, a, b]
  have pab : triple p a b = p := by rw [← (h p a b).1, pa]
  have pp : m p p = p := (h p a b).2.trans pab
  have ppa : triple p p a = a := by rw [← (h p p a).1, pp, pa]
  have hp : p.1 = 0 := by
    simpa [triple, a, b] using (congrArg Prod.fst pab).symm
  have bad := congrArg Prod.fst ppa
  simp [triple, a, hp] at bad

theorem OMA.solution : type_of% @OMA.S_mo_363320_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A ι _ _ _ _ _ _ e f
    simp [isBounded_iff_forall_norm_le, Prod.norm_def]
  · refine ⟨triple, fun _ => (1, 1), fun _ => (1, 1), validTriple, ?_, ?_, impossible⟩
    · simp [Set.range_const]
    · intro x
      simp [triple]
  · refine ⟨fun x y z => x * y * z, fun x y => x * y, fun x y => -(x * y),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [add_mul, mul_add]
      · simp [mul_left_comm, mul_comm]
      · simp
      · simp [mul_assoc]
    · simp
    · unfold ContractiveProduct
      simp [mul_add, mul_left_comm, mul_comm]
    · unfold ContractiveProduct
      simp [mul_add, mul_left_comm, mul_comm, add_comm]
    · simp [Compatible, mul_assoc]
    · simp [Compatible, mul_assoc]
    · norm_num
