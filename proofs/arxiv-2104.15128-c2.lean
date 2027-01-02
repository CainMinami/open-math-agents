import OMAStatements.S_arxiv_2104_15128_c2

open OMA.S_arxiv_2104_15128_c2 Polynomial Matrix

private theorem norm_eval {A B ι : Type} [CommRing A] [CommRing B]
    [Algebra A B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B)
    (T N : B) (a : A) :
    (normPolynomial b T N).eval a = Algebra.norm A (a • N + T ^ 2) := by
  rw [normPolynomial, Algebra.norm_eq_matrix_det b, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, add_mul, smul_mul_assoc, mul_comm (b.repr (N * b j) i) a]

private theorem discr_tower {A B D ι κ : Type} [CommRing A] [CommRing B]
    [CommRing D] [Algebra A B] [Algebra B D] [Algebra A D] [IsScalarTower A B D]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι A B) (c : Module.Basis κ B D) :
    Algebra.discr A (b.smulTower c) =
      Algebra.discr A b ^ Fintype.card κ * Algebra.norm A (Algebra.discr B c) := by
  let G := Algebra.traceMatrix A b
  let H := Algebra.traceMatrix B c
  let L : Matrix (ι × κ) (ι × κ) A :=
    Matrix.of fun i j => Algebra.leftMulMatrix b (H i.2 j.2) i.1 j.1
  have hL : L.det = Algebra.norm A H.det := by
    rw [Algebra.norm_eq_matrix_det b, ← AlgHom.coe_toRingHom, Matrix.det_det]
    rw [← Matrix.det_reindex_self (Equiv.prodComm κ ι)]
    rfl
  have hG : Algebra.traceMatrix A (b.smulTower c) = Matrix.blockDiagonal (fun _ : κ => G) * L := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Matrix.blockDiagonal_apply, L, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← Algebra.trace_trace_of_basis b c]
    simp only [Module.Basis.smulTower_apply, smul_mul_smul_comm, map_smul, G, H,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply, smul_eq_mul,
      Algebra.leftMulMatrix_eq_repr_mul]
    simpa [Matrix.mulVec, dotProduct, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      mul_assoc, mul_left_comm, mul_comm] using
      (congrFun (Algebra.traceMatrix_of_basis_mulVec b
        (Algebra.trace B D (c k * c l) * b j)) i).symm
  rw [Algebra.discr_def, hG, Matrix.det_mul, Matrix.det_blockDiagonal, hL]
  simp [G, H, Algebra.discr_def]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_15128_c2.main := by
  intro A B D ι _ _ _ _ _ _ _ _ _ b c T N h0 h1
  classical
  have hdisc : Algebra.discr B c = T ^ 2 - 4 * N := by
    have hu : Algebra.trace B D 1 = 2 := by
      simpa [two_nsmul, one_add_one_eq_two] using
        Algebra.trace_algebraMap_of_basis c (1 : B)
    have hx : Algebra.trace B D (c 1) = T := by
      rw [Algebra.trace_eq_matrix_trace c, Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
      rw [h1, ← h0, h0, mul_one, ← h0]
      simp
    have hxx : Algebra.trace B D (c 1 * c 1) = T * T - N * 2 := by
      rw [h1, map_sub, map_smul, map_smul, hx, hu]
      rfl
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0, one_mul, mul_one,
      hu, hx, hxx]
    ring
  have hd : Algebra.discr A (b.smulTower c) =
      Algebra.discr A b ^ 2 * Algebra.norm A (T ^ 2 - 4 * N) := by
    simpa [hdisc] using discr_tower b c
  refine ⟨hd, ?_⟩
  let p := normPolynomial b T N
  have he : Algebra.norm A (T ^ 2 - 4 * N) =
      (Algebra.norm A T)^2 - 4 * normConst b T N := by
    have h := congrArg (fun q : A[X] => q.eval (-4)) (X_mul_divX_add p)
    simp only [eval_add, eval_mul, eval_X, eval_C] at h
    have hzero : p.coeff 0 = (Algebra.norm A T)^2 := by
      rw [coeff_zero_eq_eval_zero]
      change (normPolynomial b T N).eval 0 = _
      rw [norm_eval]
      simp [map_pow]
    rw [hzero] at h
    change _ = (normPolynomial b T N).eval (-4) at h
    rw [norm_eval] at h
    simpa [normConst, p, Algebra.smul_def, map_neg, map_ofNat, sub_eq_add_neg,
      add_comm, add_left_comm, add_assoc, neg_mul] using h.symm
  let y : NormAlg b T N :=
    Algebra.discr A b • (⟨-Algebra.norm A T, 2⟩ : NormAlg b T N)
  have hy : y * y = algebraMap A (NormAlg b T N) (Algebra.discr A (b.smulTower c)) := by
    apply QuadraticAlgebra.ext <;>
      simp only [y, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, hd, he] <;> ring
  let f : SqrtAlg (Algebra.discr A (b.smulTower c)) →ₐ[A] NormAlg b T N :=
    QuadraticAlgebra.lift ⟨y, by simpa [Algebra.algebraMap_eq_smul_one] using hy⟩
  refine ⟨f, by simp [f, y], ?_⟩
  intro h2
  have hform (z : SqrtAlg (Algebra.discr A (b.smulTower c))) :
      f z = ⟨z.re - z.im * (Algebra.discr A b * Algebra.norm A T),
        z.im * (Algebra.discr A b * 2)⟩ := by
    ext <;> simp [f, y, QuadraticAlgebra.lift, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring
  constructor
  · intro hf
    obtain ⟨z, hz⟩ := hf.surjective ⟨0, 1⟩
    have hz' := congrArg QuadraticAlgebra.im hz
    rw [hform] at hz'
    exact IsUnit.of_mul_eq_one (z.im * 2) (by simpa [mul_assoc, mul_comm, mul_left_comm] using hz')
  · intro hu
    obtain ⟨u, hu⟩ := hu.mul h2
    constructor
    · intro z w h
      have hi := congrArg QuadraticAlgebra.im h
      have hr := congrArg QuadraticAlgebra.re h
      rw [hform, hform, ← hu] at hi
      have hi' : z.im = w.im := by
        simpa [mul_assoc] using congrArg (fun a : A => a * ↑u⁻¹) hi
      rw [hform, hform] at hr
      exact QuadraticAlgebra.ext (by simpa [hi'] using hr) hi'
    · intro z
      refine ⟨⟨z.re + z.im * ↑u⁻¹ * (Algebra.discr A b * Algebra.norm A T), z.im * ↑u⁻¹⟩, ?_⟩
      rw [hform, ← hu]
      ext <;> simp [mul_assoc]
