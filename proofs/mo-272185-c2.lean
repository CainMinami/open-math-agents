import OMAStatements.S_mo_272185_c2
open Matrix OMA.S_mo_272185_c2
open scoped Kronecker Matrix.Norms.L2Operator

private theorem compactSU : CompactSpace SU := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : M) 1).of_isClosed_subset ?_ ?_
  · change IsClosed {A : M | (Aᴴ * A = 1 ∧ A * Aᴴ = 1) ∧ A.det = 1}
    exact ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro A h
    have hu : A ∈ unitary M := h.1
    simp [Metric.mem_closedBall, CStarRing.norm_of_mem_unitary hu]

private theorem cont (X Y : H) : Continuous (overlap X Y) := by
  have hw : Continuous (fun p : SU × SU => p.1.val ⊗ₖ p.2.val) := by
    apply continuous_matrix
    intro i j
    simp only [kroneckerMap_apply]
    exact ((continuous_subtype_val.comp continuous_fst).matrix_elem _ _).mul
      ((continuous_subtype_val.comp continuous_snd).matrix_elem _ _)
  unfold overlap
  apply Continuous.matrix_trace
  fun_prop


private theorem orth (X : H) (A : M) :
    trace ((A ⊗ₖ (1 : M))ᴴ * (X - component X)) = 0 := by
  simp [trace, diag, mul_apply, Fintype.sum_prod_type, component,
    kroneckerMap_apply, Matrix.one_apply, Q, Fin.sum_univ_two]
  ring

private theorem pairing (X Y : H) :
    inner ℂ (WithLp.toLp 2 X.vec : EuclideanSpace ℂ _) (WithLp.toLp 2 Y.vec) =
      trace (Xᴴ * Y) := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, star_vec_dotProduct_vec]

private theorem cs (X Y : H) : ‖trace (Xᴴ * Y)‖ ≤ hs X * hs Y := by
  rw [← pairing]
  exact norm_inner_le_norm _ _

private theorem hs_conj (W Y : H) (h : W * Wᴴ = 1) :
    hs (Wᴴ * Y * W) = hs Y := by
  have eq : trace ((Wᴴ * Y * W)ᴴ * (Wᴴ * Y * W)) = trace (Yᴴ * Y) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, h, one_mul, trace_mul_comm]
    simp only [Matrix.mul_assoc, h, mul_one]
  have sq : ∀ A : H, hs A ^ 2 = (trace (Aᴴ * A)).re := by
    intro A
    unfold hs
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), pairing]
    rfl
  exact (sq_eq_sq₀ (show 0 ≤ hs (Wᴴ * Y * W) from norm_nonneg _)
    (show 0 ≤ hs Y from norm_nonneg _)).mp (by rw [sq, sq, eq])

private theorem stable (U V : M) (hv : Vᴴ * V = 1) (Y : H) :
    ∃ A : M, (U ⊗ₖ V)ᴴ * component Y * (U ⊗ₖ V) = A ⊗ₖ (1 : M) := by
  unfold component
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, hv]
  exact ⟨_, rfl⟩

private theorem estimate (X Y : H) (p : SU × SU) :
    ‖overlap X Y p‖ ≤ bound X Y := by
  let U : M := p.1.val
  let V : M := p.2.val
  let W := U ⊗ₖ V
  have hu : U * Uᴴ = 1 := p.1.property.1.2
  have hv : V * Vᴴ = 1 := p.2.property.1.2
  have hw : W * Wᴴ = 1 := by
    unfold W
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]
  have zero₁ : trace ((component X)ᴴ * (Wᴴ * (Y - component Y) * W)) = 0 := by
    obtain ⟨A, ha⟩ := stable Uᴴ Vᴴ (by rw [conjTranspose_conjTranspose, hv]) X
    rw [← conjTranspose_kronecker, conjTranspose_conjTranspose] at ha
    change W * component X * Wᴴ = _ at ha
    have z := orth Y A
    rw [← ha, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at z
    rw [← Matrix.mul_assoc, trace_mul_cycle]
    simpa only [Matrix.mul_assoc] using z
  have zero₂ : trace ((X - component X)ᴴ * (Wᴴ * component Y * W)) = 0 := by
    obtain ⟨A, ha⟩ := stable U V p.2.property.1.1 Y
    rw [ha]
    simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      star_zero] using congrArg star (orth X A)
  have split : overlap X Y p =
      trace ((component X)ᴴ * (Wᴴ * component Y * W)) +
      trace ((X - component X)ᴴ * (Wᴴ * (Y - component Y) * W)) := by
    change trace (Xᴴ * (Wᴴ * Y * W)) = _
    simp only [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, trace_sub] at zero₁ zero₂ ⊢
    linear_combination zero₁ + zero₂
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have aux (A B : H) : ‖trace (Aᴴ * (Wᴴ * B * W))‖ ≤ hs A * hs B := by
    simpa only [hs_conj W B hw] using cs A (Wᴴ * B * W)
  exact add_le_add (aux _ _) (aux _ _)

theorem OMA.solution : type_of% @OMA.S_mo_272185_c2.main := by
  intro X Y _ _
  let _ : CompactSpace SU := compactSU
  constructor
  · obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (Complex.continuous_re.comp (cont X Y)).continuousOn
    exact ⟨p, fun q => hp (Set.mem_univ q), (Complex.re_le_norm _).trans (estimate X Y p)⟩
  · obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((cont X Y).norm.pow 2).continuousOn
    exact ⟨p, fun q => hp (Set.mem_univ q), pow_le_pow_left₀ (norm_nonneg _) (estimate X Y p) 2⟩
