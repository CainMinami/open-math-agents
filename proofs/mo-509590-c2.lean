import OMAStatements.S_mo_509590_c2

open Set OMA.S_mo_509590_c2
open scoped NNReal

private theorem factorSignal (x y : ℝ → ℝ)
    (h : ∀ t ∈ Ici (0 : ℝ), ∀ u ∈ Ici (0 : ℝ), x t = x u → y t = y u) :
    ∃ g : ℝ → ℝ, ∀ t ∈ Ici (0 : ℝ), g (x t) = y t := by
  classical
  let g := fun z => if hz : ∃ t ∈ Ici (0 : ℝ), x t = z then y hz.choose else 0
  refine ⟨g, fun t ht => ?_⟩
  have hz : ∃ u ∈ Ici (0 : ℝ), x u = x t := ⟨t, ht, rfl⟩
  dsimp only [g]
  rw [dif_pos hz]
  exact h _ hz.choose_spec.1 t ht hz.choose_spec.2

theorem OMA.solution : type_of% @OMA.S_mo_509590_c2.main := by
  intro n D f A B F a b
  have trace (φ : ℝ → ℝ) : (kernel D F a b φ).Nonempty ↔
      ∃ p : OMA.S_mo_509590_c2.Path D F, ∀ t ∈ Ici (0 : ℝ),
        φ (signal D F p t) = demand D F a b p t := by
    constructor
    · rintro ⟨x, S, M, _, h⟩
      refine ⟨⟨S, M, fun t => φ (D.ied (S t)) - a * M t - b * D.T (S t, M t),
        fun t ht => ⟨(h t ht).1, (h t ht).2.1⟩, fun t ht => (h t ht).2.2.1,
        fun t ht => (h t ht).2.2.2⟩, ?_⟩
      intro t _
      dsimp [signal, demand]
      ring
    · rintro ⟨p, hp⟩
      refine ⟨_, p.S, p.M, rfl, fun t ht =>
        ⟨(p.stays t ht).1, (p.stays t ht).2, p.first t ht, ?_⟩⟩
      have he := hp t ht
      unfold signal demand at he
      rw [he, show p.v t + a * p.M t + b * D.T (p.S t, p.M t) - a * p.M t -
        b * D.T (p.S t, p.M t) = p.v t by ring]
      exact p.speed t ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P φ
    rw [trace]
    constructor
    · rintro ⟨hm, p, hp⟩
      exact ⟨p, hm, hp⟩
    · rintro ⟨p, hm, hp⟩
      exact ⟨hm, p, hp⟩
  · constructor
    · rintro ⟨φ, hφ⟩
      obtain ⟨p, hp⟩ := (trace φ).mp hφ
      refine ⟨p, fun t ht u hu e => ?_⟩
      rw [← hp t ht, ← hp u hu, e]
    · rintro ⟨p, h⟩
      obtain ⟨φ, he⟩ := factorSignal _ _ h
      exact ⟨φ, (trace φ).mpr ⟨p, he⟩⟩
  · intro L
    constructor
    · rintro ⟨φ, hL, hφ⟩
      obtain ⟨p, hp⟩ := (trace φ).mp hφ
      refine ⟨p, fun t ht u hu => ?_⟩
      rw [← hp t ht, ← hp u hu]
      exact hL.dist_le_mul _ _
    · rintro ⟨p, h⟩
      obtain ⟨g, hg⟩ := factorSignal (signal D F p) (demand D F a b p) (by
        intro t ht u hu e
        have hh := h t ht u hu
        rw [e, dist_self, mul_zero] at hh
        exact dist_eq_zero.mp (le_antisymm hh dist_nonneg))
      have hl : LipschitzOnWith L g (signal D F p '' Ici 0) := by
        apply LipschitzOnWith.of_dist_le_mul
        rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
        rw [hg t ht, hg u hu]
        exact h t ht u hu
      obtain ⟨φ, hφ, he⟩ := hl.extend_real
      exact ⟨φ, hφ, (trace φ).mpr ⟨p, fun t ht =>
        (he (mem_image_of_mem _ ht)).symm.trans (hg t ht)⟩⟩
  · intro φ s hs m hm hf he
    refine ⟨fun _ => s, fun _ => m, rfl, fun t _ => ⟨hs, hm, ?_, ?_⟩⟩
    · rw [hf]
      exact hasDerivWithinAt_const _ _ _
    · rw [he, show a * m + b * D.T (s,m) - a * m - b * D.T (s,m) = 0 by ring]
      exact hasDerivWithinAt_const _ _ _
  · intro i c hc hF φ
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨S, M, _, h⟩
    have hd (t : ℝ) (ht : 0 ≤ t) :=
      hasDerivWithinAt_pi.mp (h t ht).2.2.1 i
    have hb : 0 < 3 / c := by positivity
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t => S t i)
      (fun t => F (S t, M t) i) hb
      (fun u hu => (hd u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun u hu => (hd u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1))
    have hl := hF _ (h t ht.1.le).1 _ (h t ht.1.le).2.1
    rw [he, sub_zero, le_div_iff₀ hb, mul_div_cancel₀ _ hc.ne'] at hl
    have h0 : 0 ≤ S 0 i := (D.box (h 0 (mem_Ici.mpr le_rfl)).1).1 i
    have h2 : S (3 / c) i ≤ 2 := (D.box (h _ hb.le).1).2 i
    linarith

