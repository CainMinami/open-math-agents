import OMAStatements.S_mo_34741_c2

open CategoryTheory OMA.S_mo_34741_c2

theorem OMA.solution : type_of% @OMA.S_mo_34741_c2.main := by
  constructor
  · intro X S a ha
    rwa [compl_compl]
  intro C cat P F alg q i mi closed stable
  obtain ⟨empty, full, joinClosed, meetClosed⟩ := closed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Δ Γ f a ha
    change member i Δ (f ≫ a)ᶜ
    rw [← q.neg]
    obtain ⟨b, hb⟩ := ha
    exact ⟨f ≫ b, by rw [Category.assoc, hb]⟩
  · intro Γ
    change member i Γ (⊥ : Γ ⟶ P)ᶜ
    rw [compl_bot]
    exact full Γ
  · intro Γ
    change member i Γ (⊤ : Γ ⟶ P)ᶜ
    rw [compl_top]
    exact empty Γ
  · intro Γ a b ha hb
    have h := stable Γ (aᶜ ⊔ bᶜ) (joinClosed Γ _ _ ha hb)
    rw [compl_sup_distrib, ← compl_compl_inf_distrib, compl_compl_compl] at h
    exact h
  · intro Δ Γ f a ha
    have e : (q.union f a)ᶜ = q.inter f aᶜ := by
      apply le_antisymm
      · rw [← q.rightAdj f, le_compl_comm, ← q.neg, ← q.leftAdj f]
        exact le_compl_compl
      · rw [le_compl_comm, q.leftAdj f]
        change a ≤ f ≫ (q.inter f aᶜ)ᶜ
        rw [q.neg, le_compl_comm, q.rightAdj f]
    change member i Γ (q.union f a)ᶜ
    rw [e]
    exact meetClosed f aᶜ ha
