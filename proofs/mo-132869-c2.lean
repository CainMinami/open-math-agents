import OMAStatements.S_mo_132869_c2

open OMA.S_mo_132869_c2

variable {𝕜 H F : Type} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem nonemptyErrors (J : H →L[𝕜] F) (n : ℕ) : (errors J n).Nonempty :=
  ⟨‖J - 0‖, 0, ⊥, inferInstance, by simp, by simp, rfl⟩

private theorem lowerErrors (J : H →L[𝕜] F) (n : ℕ) : 0 ∈ lowerBounds (errors J n) := by
  rintro _ ⟨A, V, _, _, _, rfl⟩
  exact norm_nonneg _

private theorem projectedBound (J : H →L[𝕜] F) (n : ℕ) (V : Submodule 𝕜 F)
    [FiniteDimensional 𝕜 V] (hd : Module.finrank 𝕜 V ≤ n)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ x : H, ‖x‖ ≤ 1 → ∃ y : V, ‖J x - (y : F)‖ ≤ e) :
    singularValue J n ≤ e := by
  let A := V.starProjection.comp J
  have ha : ‖J - A‖ ∈ errors J n :=
    ⟨A, V, inferInstance, hd, fun x => V.starProjection_apply_mem (J x), rfl⟩
  refine (csInf_le ⟨0, lowerErrors J n⟩ ha).trans ?_
  apply ContinuousLinearMap.opNorm_le_of_unit_norm he
  intro x hx
  obtain ⟨y, hy⟩ := h x hx.le
  change ‖J x - V.starProjection (J x)‖ ≤ e
  rw [Submodule.starProjection_minimal]
  have hb : BddBelow (Set.range fun z : V => ‖J x - (z : F)‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _
  exact (ciInf_le hb y).trans hy

theorem OMA.solution : type_of% @OMA.S_mo_132869_c2.main := by
  intro 𝕜 H Ω _ _ _ _ _ μ J _hinj
  have hn (n : ℕ) : 0 ≤ singularValue J n :=
    le_csInf (nonemptyErrors J n) (lowerErrors J n)
  have hm : Antitone (singularValue J) := by
    intro m n hmn
    apply le_csInf (nonemptyErrors J m)
    rintro _ ⟨A, V, hf, hd, ha, rfl⟩
    exact csInf_le ⟨0, lowerErrors J n⟩ ⟨A, V, hf, hd.trans hmn, ha, rfl⟩
  unfold TraceClass
  rw [← summable_condensed_iff_of_nonneg hn (fun _ _ _ h => hm h)]
  constructor
  · intro hs
    refine ⟨fun k => singularValue J (2^k) + (1/4 : ℝ)^k,
      fun k => add_nonneg (hn _) (by positivity), ?_, ?_⟩
    · have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 * (1/4))
        (by norm_num : (2 : ℝ) * (1/4) < 1)
      simpa only [mul_add, mul_pow] using hs.add hg
    · intro k
      have ht : sInf (errors J (2^k)) < singularValue J (2^k) + (1/4 : ℝ)^k :=
        lt_add_of_pos_right _ (by positivity)
      obtain ⟨_, ⟨A, V, hf, hd, ha, rfl⟩, hr⟩ :=
        exists_lt_of_csInf_lt (nonemptyErrors J _) ht
      refine ⟨V, hf, hd, fun x hx => ⟨⟨A x, ha x⟩, ?_⟩⟩
      exact ((J - A).le_opNorm x).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hr.le)
  · rintro ⟨ε, he, hs, h⟩
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hn _)) ?_ hs
    intro k
    obtain ⟨V, hf, hd, hv⟩ := h k
    exact mul_le_mul_of_nonneg_left (projectedBound J _ V hd (he k) hv) (by positivity)
