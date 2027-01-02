import OMAStatements.S_mo_241944_c2

open OMA.S_mo_241944_c2

theorem OMA.solution : type_of% @OMA.S_mo_241944_c2.main := by
  intro V E _ _ _ tail head s t _ cap c hc
  let F := feasible tail head s t cap
  have hn (v : V) : Continuous (fun f => net tail head f v) := by
    unfold net
    apply Continuous.sub <;> apply continuous_finsetSum <;> intro e _
    · by_cases h : tail e = v <;> simp only [h, ↓reduceIte] <;> fun_prop
    · by_cases h : head e = v <;> simp only [h, ↓reduceIte] <;> fun_prop
  have hk : IsCompact F := by
    apply isCompact_Icc.inter_right
    refine isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_eq (hn v) continuous_const
  have hz : (0 : E → ℝ) ∈ F := by
    refine ⟨⟨le_rfl, hc⟩, ?_⟩
    simp [Set.mem_iInter, net]
  obtain ⟨a, ha, hmax⟩ := hk.exists_isMaxOn ⟨0, hz⟩ (hn s).continuousOn
  let M := F ∩ {g | net tail head g s = net tail head a s}
  have hm : IsCompact M := hk.inter_right (isClosed_eq (hn s) continuous_const)
  have hcost : Continuous (cost (-c)) := by
    unfold cost
    fun_prop
  obtain ⟨f, hf, hmin⟩ := hm.exists_isMinOn ⟨a, ha, rfl⟩ hcost.continuousOn
  have neg (g : E → ℝ) : cost (-c) g = -cost c g := by
    simp [cost, neg_mul, Finset.sum_neg_distrib]
  refine ⟨net tail head a s, fun _ hg => hmax hg, f, hf.1, hf.2,
    fun _ hg he => hmin ⟨hg, he⟩, ?_, by rw [neg, neg_neg], ?_⟩
  · intro g hg he
    have h : cost (-c) f ≤ cost (-c) g := hmin ⟨hg, he⟩
    rwa [neg, neg, neg_le_neg_iff] at h
  · intro g _ _
    rw [neg, neg, neg_inj]
