import OMAStatements.S_mo_434961_c2

open OMA.S_mo_434961_c2 Matrix
open scoped Kronecker

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private lemma expDiagonal (w : I → ℂ) :
    hExp (diagonal (fun i => PowerSeries.C (w i))) =
      diagonal (fun i => expWeight (w i)) := by
  ext i j n
  simp only [hExp, of_apply, PowerSeries.coeff_mk, diagonal_pow]
  by_cases hij : i = j
  · subst j
    simp only [diagonal_apply_eq, Pi.pow_apply, ← map_pow, PowerSeries.coeff_C,
      expWeight, PowerSeries.coeff_rescale]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
    · simp
    · intro k hk hkn
      have hne : n - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
      simp [hne]
  · simp [diagonal_apply_ne _ hij]

private lemma flip_left (A : Matrix (I × J) (I × J) R) (i : J × I) (j : I × J) :
    (tensorFlip I J * A) i j = A i.swap j := by
  simp [Matrix.mul_apply, tensorFlip]

private lemma flip_right (A : Matrix (J × I) (J × I) R) (i : J × I) (j : I × J) :
    (A * tensorFlip I J) i j = A i j.swap := by
  have h (k : J × I) : k.swap = j ↔ k = j.swap := by
    rw [← Prod.swap_inj (p := k) (q := j.swap), Prod.swap_swap]
  simp [Matrix.mul_apply, tensorFlip, h]

private lemma stdRelations : ClassicalRep standard := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [standard]
  all_goals ring

private lemma primitive_comm (A B : Matrix I I R) (C D : Matrix J J R) :
    primitive A C * primitive B D - primitive B D * primitive A C =
      primitive (A * B - B * A) (C * D - D * C) := by
  simp only [primitive, add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
  ring

private lemma primitive_flip (A : Matrix I I R) (B : Matrix J J R) :
    tensorFlip I J * primitive A B = primitive B A * tensorFlip I J := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  rw [flip_left, flip_right]
  simp only [primitive, Prod.swap_prod_mk, Matrix.add_apply, kronecker_apply]
  ring

private lemma classical_closed (V : Action I) (W : Action J)
    (v : ClassicalRep V) (w : ClassicalRep W) :
    ClassicalRep (classicalTensor V W) ∧
    Intertwines (classicalTensor V W) (classicalTensor W V) (tensorFlip I J) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, primitive_flip _ _, primitive_flip _ _, primitive_flip _ _⟩
  · simp only [classicalTensor, primitive_comm, v.1.1, w.1.1]
    simp only [primitive, add_kronecker, kronecker_add]
    abel
  · simp only [classicalTensor, primitive_comm, v.1.2, w.1.2]
    apply Matrix.ext
    rintro ⟨i, j⟩ ⟨k, l⟩
    simp only [primitive, Matrix.add_apply, Matrix.neg_apply, kronecker_apply]
    ring
  · simp only [classicalTensor, primitive_comm, v.2, w.2]

private lemma expTensor (w : I → ℂ) (A : Matrix I I R)
    (ha : A = diagonal (fun i => PowerSeries.C (w i))) :
    hExp (primitive A A) = hExp A ⊗ₖ hExp A := by
  have hp : primitive A A = diagonal (fun p : I × I => PowerSeries.C (w p.1 + w p.2)) := by
    rw [ha, primitive, ← diagonal_one, diagonal_kronecker_diagonal,
      diagonal_kronecker_diagonal, diagonal_add]
    congr 1
    funext p
    simp
  rw [hp, expDiagonal, ha, expDiagonal, diagonal_kronecker_diagonal]
  congr 1
  funext p
  exact (PowerSeries.exp_mul_exp_eq_exp_add _ _).symm

private lemma stdH :
    standard.H = diagonal (fun i => PowerSeries.C ((![1, -1] : Fin 2 → ℂ) i)) := by
  simp only [standard]
  congr 1
  funext i
  fin_cases i <;> simp

private lemma stdNegH :
    -standard.H = diagonal (fun i => PowerSeries.C ((![-1, 1] : Fin 2 → ℂ) i)) := by
  rw [stdH, diagonal_neg]
  congr 1
  funext i
  fin_cases i <;> simp

private lemma Kplus :
    hExp standard.H = diagonal ![expWeight 1, expWeight (-1)] := by
  rw [stdH, expDiagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma Kminus :
    hExp (-standard.H) = diagonal ![expWeight (-1), expWeight 1] := by
  rw [stdNegH, expDiagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma quantum_std : QuantumRep standard := by
  refine ⟨stdRelations.1, ?_⟩
  rw [stdRelations.2, Kplus, Kminus]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [standard]

private lemma not_flip :
    ¬ Intertwines (quantumTensor standard standard) (quantumTensor standard standard)
      (tensorFlip (Fin 2) (Fin 2)) := by
  intro h
  have e := congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R =>
    A (0, 0) (1, 0)) h.2.1
  simp only [flip_left, flip_right, quantumTensor, Kplus, Prod.swap_prod_mk] at e
  simp [standard] at e
  have he := congrArg (PowerSeries.coeff 1) e
  norm_num [expWeight, PowerSeries.coeff_one, PowerSeries.coeff_rescale] at he

private lemma neg_primitive (A : Matrix I I R) :
    -primitive A A = primitive (-A) (-A) := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  simp [primitive]
  exact add_comm _ _

private lemma quantum_cartan : CartanRelations (quantumTensor standard standard) := by
  have hp : standard.H * hExp standard.H = hExp standard.H * standard.H := by
    rw [Kplus, stdH, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hm : standard.H * hExp (-standard.H) = hExp (-standard.H) * standard.H := by
    rw [Kminus, stdH, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  constructor
  · simp only [quantumTensor, primitive, add_mul, mul_add, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hp, sub_eq_iff_eq_add.mp stdRelations.1.1,
      add_kronecker, kronecker_add]
    abel
  · simp only [quantumTensor, primitive, add_mul, mul_add, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hm, sub_eq_iff_eq_add.mp stdRelations.1.2]
    apply Matrix.ext
    rintro ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, kronecker_apply]
    ring

private lemma cross_terms :
    (hExp standard.H * standard.F) ⊗ₖ (standard.E * hExp (-standard.H)) =
    (standard.F * hExp standard.H) ⊗ₖ (hExp (-standard.H) * standard.E) := by
  rw [Kplus, Kminus]
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  simp only [kronecker_apply, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [standard, mul_comm]

private lemma quantum_square : QuantumRep (quantumTensor standard standard) := by
  refine ⟨quantum_cartan, ?_⟩
  have bracket :
      (quantumTensor standard standard).E * (quantumTensor standard standard).F -
      (quantumTensor standard standard).F * (quantumTensor standard standard).E =
      (standard.E * standard.F - standard.F * standard.E) ⊗ₖ hExp (-standard.H) +
      hExp standard.H ⊗ₖ (standard.E * standard.F - standard.F * standard.E) := by
    simp only [quantumTensor, add_mul, mul_add, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, cross_terms]
    apply Matrix.ext
    rintro ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
    ring
  rw [bracket, smul_add, ← smul_kronecker, ← kronecker_smul, quantum_std.2]
  simp only [quantumTensor, neg_primitive, expTensor _ _ stdH, expTensor _ _ stdNegH]
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_434961_c2.main := by
  refine ⟨?_, stdRelations, quantum_std, quantum_square, ?_, not_flip, ?_⟩
  · intro h
    have he := congrArg (PowerSeries.coeff 1) (sub_eq_zero.mp h)
    norm_num [expWeight, PowerSeries.coeff_rescale] at he
  · intro I J _ _ _ _ V W v w
    exact classical_closed V W v w
  · intro W w h
    apply not_flip
    exact Set.ext_iff.mp h (tensorFlip (Fin 2) (Fin 2)) |>.mpr (classical_closed W W w w).2
