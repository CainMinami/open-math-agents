import OMAStatements.S_mo_47942

-- Problem: mo-47942
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Set

private lemma increment {δ t : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Icc 0 δ, HasDerivAt f (g x) x) (ht : t ∈ Ioo 0 δ) :
    ∃ s ∈ Ioo 0 t, f t - f 0 = g s * t := by
  have h := fun x (hx : x ∈ Icc 0 t) => hd x (Icc_subset_Icc_right ht.2.le hx)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  rw [sub_zero] at he
  exact ⟨s, hs, ((eq_div_iff ht.1.ne').mp he).symm⟩

-- Project the simultaneous failures at the endpoint and at the mean-value point.
-- Compactness of the parameter space makes the projection closed.
private lemma uniform_pair {G : Type*} [TopologicalSpace G] [CompactSpace G]
    {δ : ℝ} {K D : ℝ → G → ℝ}
    (hK : ContinuousOn (fun p : ℝ × G => K p.1 p.2) (Icc 0 δ ×ˢ univ))
    (hD : ContinuousOn (fun p : ℝ × G => D p.1 p.2) (Icc 0 δ ×ˢ univ))
    (h0 : ∀ P, 0 ≤ K 0 P) (hpos : ∀ P, K 0 P = 0 → 0 < D 0 P) :
    ∃ r > 0, ∀ t ∈ Icc 0 δ, ∀ s ∈ Ioo 0 t, ∀ P, t < r → K t P ≤ 0 → 0 < D s P := by
  let bad (F : ℝ → G → ℝ) := {p : ℝ × G | p ∈ Icc 0 δ ×ˢ univ ∧ F p.1 p.2 ≤ 0}
  let B := {p : (ℝ × ℝ) × G | (p.1.1, p.2) ∈ bad K ∧ (p.1.2, p.2) ∈ bad D}
  have hc : IsClosed (Icc (0 : ℝ) δ ×ˢ (univ : Set G)) := isClosed_Icc.prod isClosed_univ
  have hB : IsClosed B := by
    have h₁ : IsClosed (bad K) := hc.isClosed_le hK continuousOn_const
    have h₂ : IsClosed (bad D) := hc.isClosed_le hD continuousOn_const
    exact (h₁.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (h₂.preimage (continuous_fst.snd.prodMk continuous_snd))
  have hn : ((0, 0) : ℝ × ℝ) ∈ (Prod.fst '' B)ᶜ := by
    rintro ⟨⟨⟨t, s⟩, P⟩, ⟨⟨_, ht⟩, _, hs⟩, he⟩
    change (t, s) = ((0, 0) : ℝ × ℝ) at he
    cases he
    exact (hpos P (le_antisymm ht (h0 P))).not_ge hs
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp
    (isClosedMap_fst_of_compactSpace B hB).isOpen_compl _ hn
  refine ⟨r, hr, ?_⟩
  intro t ht s hs P htr hKt
  have hm : (t, s) ∈ Metric.ball ((0, 0) : ℝ × ℝ) r := by
    simp [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_nonneg ht.1,
      abs_of_pos hs.1, htr, hs.2.trans htr]
  by_contra! hDs
  exact hb hm ⟨((t, s), P), ⟨⟨⟨ht, mem_univ _⟩, hKt⟩,
    ⟨⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, mem_univ _⟩, hDs⟩⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_47942.main := by
  constructor
  · intro G _ _ δ K D hδ hK hD hd h0 hpos
    obtain ⟨r, hr, hu⟩ := uniform_pair hK hD h0 hpos
    refine ⟨min δ r, lt_min hδ hr, min_le_left _ _, ?_⟩
    intro t ht P
    obtain ⟨htδ, htr⟩ := lt_min_iff.mp ht.2
    obtain ⟨s, hs, he⟩ := increment (f := fun x => K x P) (g := fun x => D x P)
      (fun x hx => hd x hx P) (show t ∈ Ioo 0 δ from ⟨ht.1, htδ⟩)
    by_contra! h
    have hp := hu t ⟨ht.1.le, htδ.le⟩ s hs P htr h
    exact (sub_nonpos.mpr (h.trans (h0 P))).not_gt (he.symm ▸ mul_pos hp ht.1)
  · intro G δ K D P _ hd h0 hD t ht
    obtain ⟨s, hs, he⟩ := increment (f := fun x => K x P) (g := fun x => D x P) hd ht
    change K t P - K 0 P = D s P * t at he
    rw [h0, sub_zero] at he
    exact he.trans_le (mul_nonpos_of_nonpos_of_nonneg (hD s ⟨hs.1, hs.2.trans ht.2⟩) ht.1.le)
