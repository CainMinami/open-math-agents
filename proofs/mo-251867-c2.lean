import OMAStatements.S_mo_251867_c2

namespace OMA.P_mo_251867_c2

open OMA.S_mo_251867_c2

private lemma closedNhd_cliqueJoin {p : ℕ} (A : SimpleGraph (Fin p)) (a : Fin p → ℕ)
    (x z : Σ i, Fin (a i)) :
    (z = x ∨ (cliqueJoin A a).Adj x z) ↔ (z.1 = x.1 ∨ A.Adj x.1 z.1) := by
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · rcases h with h | ⟨h1, _⟩
      · exact Or.inr h
      · exact Or.inl h1.symm
  · rintro (h1 | h2)
    · by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (Or.inr ⟨h1.symm, Ne.symm hzx⟩)
    · exact Or.inr (Or.inl h2)

private lemma same_closedNhd_iff_fst_eq {p : ℕ} (A : SimpleGraph (Fin p)) (a : Fin p → ℕ)
    (hA : TrueTwinFree A) (ha : ∀ i, 0 < a i) (x y : Σ i, Fin (a i)) :
    (∀ z, (z = x ∨ (cliqueJoin A a).Adj x z) ↔ (z = y ∨ (cliqueJoin A a).Adj y z)) ↔
    x.1 = y.1 := by
  constructor
  · intro h
    apply hA x.1 y.1
    intro w
    have hw := h ⟨w, ⟨0, ha w⟩⟩
    rwa [closedNhd_cliqueJoin, closedNhd_cliqueJoin] at hw
  · intro hxy z
    rw [closedNhd_cliqueJoin, closedNhd_cliqueJoin, hxy]

theorem main :
    ∀ (p q : ℕ) (A : SimpleGraph (Fin p)) (B : SimpleGraph (Fin q))
      (a : Fin p → ℕ) (b : Fin q → ℕ),
      TrueTwinFree A → TrueTwinFree B →
      (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      Nonempty (cliqueJoin A a ≃g cliqueJoin B b) →
      (∃ σ : A ≃g B, ∀ i, a i = b (σ i)) ∧ Set.range a = Set.range b := by
  intro p q A B a b hA hB ha hb ⟨e⟩
  have he_fst : ∀ x y : Σ i, Fin (a i), x.1 = y.1 ↔ (e x).1 = (e y).1 := by
    intro x y
    rw [← same_closedNhd_iff_fst_eq A a hA ha, ← same_closedNhd_iff_fst_eq B b hB hb]
    constructor
    · intro h z
      have h1 := h (e.symm z)
      have hzx : z = e x ↔ e.symm z = x := by
        constructor <;> intro h'
        · rw [h', e.symm_apply_apply]
        · rw [← h', e.apply_symm_apply]
      have hzy : z = e y ↔ e.symm z = y := by
        constructor <;> intro h'
        · rw [h', e.symm_apply_apply]
        · rw [← h', e.apply_symm_apply]
      have hadj1 : (cliqueJoin B b).Adj (e x) z ↔ (cliqueJoin A a).Adj x (e.symm z) := by
        conv_lhs => rw [← e.apply_symm_apply z]
        exact e.map_rel_iff
      have hadj2 : (cliqueJoin B b).Adj (e y) z ↔ (cliqueJoin A a).Adj y (e.symm z) := by
        conv_lhs => rw [← e.apply_symm_apply z]
        exact e.map_rel_iff
      rw [hzx, hzy, hadj1, hadj2]
      exact h1
    · intro h z
      have h1 := h (e z)
      have hzx : e z = e x ↔ z = x := e.injective.eq_iff
      have hzy : e z = e y ↔ z = y := e.injective.eq_iff
      rw [hzx, hzy, e.map_rel_iff, e.map_rel_iff] at h1
      exact h1
  let f : Fin p → Fin q := fun i => (e ⟨i, ⟨0, ha i⟩⟩).1
  let g : Fin q → Fin p := fun j => (e.symm ⟨j, ⟨0, hb j⟩⟩).1
  have hfg : ∀ i : Fin p, g (f i) = i := by
    intro i
    have h1 : (e ⟨g (f i), ⟨0, ha _⟩⟩).1 = (e ⟨i, ⟨0, ha i⟩⟩).1 := by
      have h2 : (e (e.symm ⟨f i, ⟨0, hb (f i)⟩⟩)).1 = f i := by rw [e.apply_symm_apply]
      have h3 : (e ⟨g (f i), ⟨0, ha _⟩⟩).1 = (e (e.symm ⟨f i, ⟨0, hb (f i)⟩⟩)).1 :=
        (he_fst _ _).mp rfl
      exact h3.trans h2
    exact (he_fst _ _).mpr h1
  have hgf : ∀ j : Fin q, f (g j) = j := by
    intro j
    have h1 : (e ⟨g j, ⟨0, ha (g j)⟩⟩).1 = (e (e.symm ⟨j, ⟨0, hb j⟩⟩)).1 :=
      (he_fst _ _).mp rfl
    rw [e.apply_symm_apply] at h1
    exact h1
  let σ_equiv : Fin p ≃ Fin q := ⟨f, g, hfg, hgf⟩
  have hσ_adj : ∀ {u v : Fin p}, B.Adj (σ_equiv u) (σ_equiv v) ↔ A.Adj u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp [A.loopless.irrefl, B.loopless.irrefl]
    · have hfne : f u ≠ f v := fun h => huv (σ_equiv.injective h)
      have h1 := e.map_rel_iff (a := (⟨u, ⟨0, ha u⟩⟩ : Σ i, Fin (a i)))
        (b := (⟨v, ⟨0, ha v⟩⟩ : Σ i, Fin (a i)))
      have hne' : (e ⟨u, ⟨0, ha u⟩⟩).1 ≠ (e ⟨v, ⟨0, ha v⟩⟩).1 := hfne
      simp only [cliqueJoin, huv, false_and, or_false] at h1
      exact ⟨fun h => h1.mp (Or.inl h), fun h => (h1.mpr h).resolve_right (fun ⟨h', _⟩ => hne' h')⟩
  let σ : A ≃g B := ⟨σ_equiv, hσ_adj⟩
  have hsizes : ∀ i : Fin p, a i = b (σ i) := by
    intro i
    have h1 : (Finset.univ : Finset (Fin (a i))).card =
        (Finset.univ.filter fun y : Σ k, Fin (b k) => y.1 = σ i).card := by
      refine Finset.card_bij (fun r _ => e ⟨i, r⟩) ?_ ?_ ?_
      · intro r _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (he_fst ⟨i, r⟩ ⟨i, ⟨0, ha i⟩⟩).mp rfl
      · intro r₁ _ r₂ _ h
        have h' := e.injective h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hfst : (e.symm y).1 = i := by
          have h' : (e (e.symm y)).1 = (e ⟨i, ⟨0, ha i⟩⟩).1 := by
            rw [e.apply_symm_apply]; exact hy
          exact (he_fst _ _).mpr h'
        cases h : e.symm y with
        | mk k r =>
          simp only [h] at hfst
          subst hfst
          refine ⟨r, Finset.mem_univ _, ?_⟩
          rw [← h, e.apply_symm_apply]
    have h2 : (Finset.univ : Finset (Fin (b (σ i)))).card =
        (Finset.univ.filter fun y : Σ k, Fin (b k) => y.1 = σ i).card := by
      refine Finset.card_bij (fun s _ => ⟨σ i, s⟩) ?_ ?_ ?_
      · intro s _; simp
      · intro s₁ _ s₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        cases y with
        | mk k s =>
          simp only at hy
          subst hy
          exact ⟨s, Finset.mem_univ _, rfl⟩
    have h3 : (Finset.univ : Finset (Fin (a i))).card =
        (Finset.univ : Finset (Fin (b (σ i)))).card := h1.trans h2.symm
    simpa using h3
  refine ⟨⟨σ, hsizes⟩, ?_⟩
  ext m
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σ i, (hsizes i).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨σ.symm j, ?_⟩
    rw [hsizes (σ.symm j), σ.apply_symm_apply]

end OMA.P_mo_251867_c2

theorem OMA.solution : type_of% @OMA.S_mo_251867_c2.main :=
  OMA.P_mo_251867_c2.main
