import OMAStatements.S_mo_488646_c2

open Matrix OMA.S_mo_488646_c2

namespace VariableProjection

variable {n m : ℕ}

private theorem unit_ne {u : Fin n → ℝ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  rintro rfl
  simp at hu

private theorem outer_rank {u v : Fin n → ℝ} (hu : ‖u‖ = 1) (hv : v ≠ 0) :
    (vecMulVec u v).rank = 1 := by
  apply le_antisymm (rank_vecMulVec_le u v)
  apply Nat.one_le_iff_ne_zero.mpr
  rw [rank_eq_finrank_span_cols, ne_eq, Submodule.finrank_eq_zero]
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (unit_ne hu)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hc : (vecMulVec u v).col j ∈
      Submodule.span ℝ (Set.range (vecMulVec u v).col) :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [h, Submodule.mem_bot] at hc
  exact mul_ne_zero hi hj (congrFun hc i)

private theorem factor {X : Matrix (Fin n) (Fin n) ℝ} (h : X.rank = 1) :
    ∃ u v, ‖u‖ = 1 ∧ v ≠ 0 ∧ X = vecMulVec u v := by
  have hx := h
  rw [rank_eq_finrank_span_cols, finrank_eq_one_iff'] at h
  obtain ⟨a, ha, gen⟩ := h
  have ha' : a.val ≠ 0 := fun e => ha (Subtype.ext e)
  have cols (j : Fin n) : ∃ c : ℝ, c • a.val = X.col j := by
    obtain ⟨c, hc⟩ := gen ⟨X.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose b hb using cols
  have eq : X = vecMulVec a.val b := by
    ext i j
    rw [vecMulVec_apply, mul_comm]
    exact (congrFun (hb j) i).symm
  have hb' : b ≠ 0 := by
    rintro rfl
    rw [eq, vecMulVec_zero, rank_zero] at hx
    contradiction
  have hn := norm_ne_zero_iff.mpr ha'
  refine ⟨‖a.val‖⁻¹ • a.val, ‖a.val‖ • b, ?_, smul_ne_zero hn hb', ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]
  · rw [smul_vecMulVec, vecMulVec_smul, inv_smul_smul₀ hn, ← eq]

variable (A : Matrix (Fin m) (Fin n × Fin n) ℝ) (y : Fin m → ℝ)

private noncomputable def design (u : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 (A *ᵥ (vecMulVec u v).vec)
  map_add' v w := by rw [vecMulVec_add, vec_add, mulVec_add, WithLp.toLp_add]
  map_smul' c v := by rw [vecMulVec_smul, vec_smul, mulVec_smul, WithLp.toLp_smul]; rfl

private theorem loss_eq (u v : Fin n → ℝ) :
    loss A y (vecMulVec u v) = ‖WithLp.toLp 2 y - design A u v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem inner_min (u : Fin n → ℝ) :
    ∃ v, ∀ w, loss A y (vecMulVec u v) ≤ loss A y (vecMulVec u w) := by
  let K := LinearMap.range (design A u)
  obtain ⟨z, hz, he⟩ := K.exists_norm_eq_iInf_of_complete_subspace
    K.closed_of_finiteDimensional.isComplete (WithLp.toLp 2 y)
  obtain ⟨v, rfl⟩ := hz
  refine ⟨v, fun w => ?_⟩
  rw [loss_eq, loss_eq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [he]
  exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    (⟨design A u w, ⟨w, rfl⟩⟩ : K)

private theorem extend_bound [Nonempty (Fin n)] {r : ℝ}
    (hr : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.rank = 1 → r ≤ loss A y X)
    {u : Fin n → ℝ} (hu : ‖u‖ = 1) (v : Fin n → ℝ) :
    r ≤ loss A y (vecMulVec u v) := by
  have hc : Continuous (fun w => loss A y (vecMulVec u w)) := by
    simp_rw [loss_eq]
    exact (continuous_const.sub (design A u).continuous_of_finiteDimensional).norm.pow 2
  have hs : ({0}ᶜ : Set (Fin n → ℝ)) ⊆ {w | r ≤ loss A y (vecMulVec u w)} :=
    fun w hw => hr _ (outer_rank hu hw)
  exact closure_minimal hs (isClosed_le continuous_const hc) (dense_compl_singleton 0 v)

end VariableProjection

open VariableProjection

theorem OMA.solution : type_of% @OMA.S_mo_488646_c2.main := by
  intro n m hnm hmn A _hA y
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hmn
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose solve hsolve using inner_min A y
  refine ⟨solve, ?_⟩
  let reduced := fun u => loss A y (vecMulVec u (solve u))
  let S := {u : Fin n → ℝ // ‖u‖ = 1}
  let : Nonempty S := ⟨⟨1, norm_one⟩⟩
  let best := ⨅ u : S, reduced u.val
  have lower (u : Fin n → ℝ) (hu : ‖u‖ = 1) : best ≤ reduced u := by
    have hb : BddBelow (Set.range (fun w : S => reduced w.val)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ciInf_le hb (⟨u, hu⟩ : S)
  have bound (X : Matrix (Fin n) (Fin n) ℝ) (hx : X.rank = 1) : best ≤ loss A y X := by
    obtain ⟨u, v, hu, _, rfl⟩ := factor hx
    exact (lower u hu).trans (hsolve u v)
  have greatest (r : ℝ)
      (hr : ∀ X : Matrix (Fin n) (Fin n) ℝ, X.rank = 1 → r ≤ loss A y X) :
      r ≤ best := by
    apply le_ciInf
    intro u
    exact extend_bound A y hr u.property (solve u.val)
  refine ⟨hsolve, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨X, hx, rfl⟩
    exact bound X hx
  · intro r hr
    exact greatest r fun X hx => hr ⟨X, hx, rfl⟩
  · intro X
    constructor
    · rintro ⟨hx, hmin⟩
      obtain ⟨u, v, hu, hv, rfl⟩ := factor hx
      have hi := greatest _ hmin
      have lo := lower u hu
      have mid : reduced u ≤ loss A y (vecMulVec u v) := hsolve u v
      exact ⟨u, v, hu, hv, rfl, le_antisymm (mid.trans hi) lo,
        le_antisymm (hi.trans lo) mid⟩
    · rintro ⟨u, v, hu, hv, rfl, hbest, heq⟩
      refine ⟨outer_rank hu hv, fun Y hy => ?_⟩
      exact (heq.trans hbest).le.trans (bound Y hy)
