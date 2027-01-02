import OMAStatements.S_mo_54295_c2

open Matrix Filter Topology OMA.S_mo_54295_c2
open scoped Kronecker

private theorem powerLimit {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ, L ≠ 0 ∧
    ∀ u : ℕ → ι → ℝ, L (u 0) ≠ 0 →
    (∀ k, u (k+1) = u k + A *ᵥ (A *ᵥ u k)) →
    ∃ w : ι → ℝ, Tendsto (fun k => ‖u k‖⁻¹ • u k) atTop (𝓝 w) ∧
      ‖w‖ = 1 ∧ ∃ d : ℝ, 0 ≤ d ∧ A *ᵥ (A *ᵥ w) = d • w ∧
        ∀ μ ∈ spectrum ℝ A, μ^2 ≤ d := by
  let b := h.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (ι → ℝ))
  let e := h.eigenvalues
  have hb (i : ι) : A *ᵥ b i = e i • b i := by
    simpa only [b, Module.Basis.map_apply] using! h.mulVec_eigenvectorBasis i
  have diag (i : ι) (x : ι → ℝ) : b.coord i (A *ᵥ x) = e i * b.coord i x := by
    conv_lhs => rw [← b.sum_repr x]
    rw [mulVec_sum, map_sum]
    simp_rw [mulVec_smul, hb, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]
    simp [mul_comm]
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => e i ^ 2)
    Finset.univ_nonempty
  let d := e j ^ 2
  have hd : 0 ≤ d := sq_nonneg _
  have bound (i : ι) : e i ^ 2 ≤ d := hj i (Finset.mem_univ _)
  refine ⟨b.coord j, ?_, ?_⟩
  · intro hz
    have := DFunLike.congr_fun hz (b j)
    simp [Module.Basis.coord_apply] at this
  intro u hu recu
  let c := (1 + d)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let z := fun k : ℕ => c ^ k • u k
  let q := fun i => (1 + e i ^ 2) / (1 + d)
  have form (i : ι) (k : ℕ) :
      b.coord i (z k) = q i ^ k * b.coord i (u 0) := by
    induction k with
    | zero => simp [z]
    | succ k ih =>
      simp only [z, map_smul, smul_eq_mul] at ih ⊢
      rw [recu, map_add, diag, diag, pow_succ, pow_succ, mul_right_comm (q i ^ k),
        ← ih]
      unfold q c
      rw [div_eq_mul_inv]
      ring
  let a := fun i => if e i ^ 2 = d then b.coord i (u 0) else 0
  let y := b.equivFun.symm a
  have ya (i : ι) : b.coord i y = a i := congrFun (b.equivFun.apply_symm_apply a) i
  have hy : y ≠ 0 := by
    intro hz
    have t := ya j
    rw [hz, map_zero] at t
    exact hu (by simpa [a, d] using t.symm)
  have lim : Tendsto (fun k => b.equivFun (z k)) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun k => b.coord i (z k)) atTop (𝓝 (a i))
    simp_rw [form]
    by_cases hi : e i ^ 2 = d
    · have hq : q i = 1 := by unfold q; rw [hi, div_self (by positivity)]
      simp [hq, a, hi]
    · have hq : q i < 1 := (div_lt_one (by positivity)).mpr
        (add_lt_add_right (lt_of_le_of_ne (bound i) hi) 1)
      simpa [a, hi] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ q i by unfold q; positivity) hq).mul_const (b.coord i (u 0))
  have ly : Tendsto z atTop (𝓝 y) := by
    simpa [Function.comp_def, y] using
      (b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.tendsto a).comp lim
  have hn := norm_ne_zero_iff.mpr hy
  refine ⟨‖y‖⁻¹ • y, ?_, ?_, d, hd, ?_, ?_⟩
  · apply ((ly.norm.inv₀ hn).smul ly).congr'
    filter_upwards with k
    dsimp [z]
    rw [norm_smul, Real.norm_of_nonneg (pow_pos hc k).le, smul_smul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_pos hc k).ne', mul_one]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  · apply b.equivFun.injective
    ext i
    change b.coord i _ = b.coord i _
    rw [diag, diag, map_smul, map_smul, map_smul, ya]
    simp only [smul_eq_mul]
    by_cases hi : e i ^ 2 = d
    · rw [← hi]
      ring
    · simp [a, hi]
  · rw [h.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact bound i

theorem OMA.solution : type_of% @OMA.S_mo_54295_c2.main := by
  intro n hn X A
  let : NeZero n := ⟨hn.ne'⟩
  have h : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [A, kroneckerMap_apply, add_comm]
  have act (Z : Matrix (Fin n) (Fin n) ℝ) : (step X Z).vec = A *ᵥ Z.vec := by
    simp only [A, step, add_mulVec, kronecker_mulVec_vec, transpose_transpose, vec_add]
  obtain ⟨L, hL, hp⟩ := powerLimit A h
  refine ⟨L, hL, ?_⟩
  intro Y hY u
  have recu (k : ℕ) : u (k+1) = u k + A *ᵥ (A *ᵥ u k) := by
    unfold u
    rw [Function.iterate_succ_apply', vec_add, act, act]
  obtain ⟨w, lim, hw, d, hd, eig, bd⟩ := hp u hY recu
  obtain ⟨W, rfl⟩ := (Matrix.vec_bijective).surjective w
  refine ⟨W, lim, hw, ?_⟩
  dsimp only
  rw [act, act, eig, norm_smul, hw, mul_one, Real.norm_of_nonneg hd]
  constructor
  · intro μ hμ
    exact (Real.le_sqrt (abs_nonneg μ) hd).mpr (by rw [sq_abs]; exact bd μ hμ)
  · by_cases hz : A *ᵥ W.vec + Real.sqrt d • W.vec = 0
    · right
      refine ⟨norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero), ?_⟩
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hz
    · left
      refine ⟨hz, ?_⟩
      rw [mulVec_add, eig, mulVec_smul, smul_add, smul_smul, ← sq, Real.sq_sqrt hd,
        add_comm]
