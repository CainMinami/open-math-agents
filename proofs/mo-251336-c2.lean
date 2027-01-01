import OMAStatements.S_mo_251336_c2

open MeasureTheory OMA.S_mo_251336_c2

private theorem least {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : I → E) (f : E) (A : Matrix I I ℝ) (b : I → ℝ)
    (hA : ∀ i j, A i j = inner ℝ (v i) (v j)) (hb : ∀ i, b i = inner ℝ (v i) f) :
    (∃ c, A.mulVec c = b) ∧ ∀ c, A.mulVec c = b → ∀ a : I → ℝ,
      ‖f - ∑ i, c i • v i‖ ^ 2 ≤ ‖f - ∑ i, a i • v i‖ ^ 2 := by
  let K := Submodule.span ℝ (Set.range v)
  have eqn (c : I → ℝ) : A.mulVec c = b ↔
      ∀ i, inner ℝ (v i) (f - ∑ j, c j • v j) = 0 := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    simp only [Matrix.mulVec, dotProduct, hA, hb, inner_sub_right, inner_sum,
      real_inner_smul_right, sub_eq_zero, mul_comm (c _)]
    exact eq_comm
  have mem (a : I → ℝ) : (∑ i, a i • v i) ∈ K :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a, rfl⟩
  constructor
  · have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    obtain ⟨u, hu, hmin⟩ := K.exists_norm_eq_iInf_of_complete_subspace
      K.closed_of_finiteDimensional.isComplete f
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    refine ⟨c, (eqn c).mpr ?_⟩
    intro i
    rw [hc, real_inner_comm]
    exact (K.norm_eq_iInf_iff_real_inner_eq_zero hu).mp hmin _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro c hc a
    have hmin := (K.norm_eq_iInf_iff_real_inner_eq_zero (u := f) (mem c)).mpr (by
      intro w hw
      obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
      rw [real_inner_comm, sum_inner]
      simp only [real_inner_smul_left, (eqn c).mp hc, mul_zero, Finset.sum_const_zero])
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [hmin]
    exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨_, mem a⟩ : K)

variable {G : Type} [Group G] [TopologicalSpace G] {ℓ : ℕ}
  {d : Fin (ℓ + 1) → ℕ} [MeasurableSpace G] [CompactSpace G] [BorelSpace G]

private theorem recover (R : Band G d) (ν : Measure G) [IsFiniteMeasure ν]
    (x y : Idx d) :
    rebuild (ν.real Set.univ) (table R ν) x y =
      ∫ g, entry R x g * entry R y g ∂ν := by
  unfold rebuild
  split
  · rename_i h
    obtain ⟨a,i,k⟩ := x
    obtain ⟨b,j,l⟩ := y
    change a = b ∧ k = 0 ∧ l = 0 at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    have total : (∑ t, ∫ g, R.ρ a g i t * R.ρ a g j t ∂ν) =
        if i = j then ν.real Set.univ else 0 := by
      rw [← integral_finsetSum _ (f := fun t g => R.ρ a g i t * R.ρ a g j t)
        (fun t _ => ((R.cont a i t).mul (R.cont a j t)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp_rw [R.orth]
      split <;> simp [MeasureTheory.integral_const]
    rw [Fin.sum_univ_succ] at total
    simp [table, Sym2.lift_mk, entry]
    exact sub_eq_of_eq_add total.symm
  · rename_i h
    simp [table, Sym2.lift_mk, h]

private theorem optimize (R : Band G d) (ν : Measure G) [IsFiniteMeasure ν]
    (f : Lp ℝ 2 ν) (A : Matrix (Idx d) (Idx d) ℝ)
    (h : ∀ x y, A x y = ∫ g, entry R x g * entry R y g ∂ν) :
    let b := fun x => ∫ g, entry R x g * f g ∂ν
    (∃ c, A.mulVec c = b) ∧
    ∀ c, A.mulVec c = b → ∀ a, loss R ν f c ≤ loss R ν f a := by
  intro b
  let L := ContinuousMap.toLp (E := ℝ) 2 ν ℝ
  let v := fun x => L (entry R x)
  have ae (w : C(G, ℝ)) : ⇑(L w) =ᵐ[ν] ⇑w :=
    ContinuousMap.coeFn_toLp ν w
  have gram (x y) : A x y = inner ℝ (v x) (v y) := by
    rw [h, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae (entry R x), ae (entry R y)] with g hx hy
    simp only [v, Real.inner_apply, hx, hy]
  have rhs (x) : b x = inner ℝ (v x) f := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae (entry R x)] with g hx
    simp only [v, Real.inner_apply, hx]
  have err (c : Idx d → ℝ) :
      loss R ν f c = ‖f - ∑ x, c x • v x‖ ^ 2 := by
    let w := ∑ x, c x • entry R x
    have hw : (∑ x, c x • v x) = L w := by simp [w, v]
    rw [hw, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f (L w), ae w] with g hg hw'
    rw [Real.inner_apply, hg, Pi.sub_apply, hw', sq]
    simp [w, ContinuousMap.sum_apply]
  obtain ⟨ex, min⟩ := least v f A b gram rhs
  refine ⟨ex, fun c hc a => ?_⟩
  rw [err, err]
  exact min c hc a

theorem OMA.solution : type_of% @OMA.S_mo_251336_c2.main := by
  intro H _ _ n dims _ _ _ _ _ μ _ _ R S _ ν A
  exact ⟨recover R ν, fun f => optimize R ν f A (recover R ν)⟩
