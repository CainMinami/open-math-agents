import OMAReductions.R_Erdos274_erdos_274_R1

-- Step Erdos274.erdos_274.R1.H1: hypothesis H1 of reduction Erdos274.erdos_274.R1
-- Credit: @dayi233

theorem OMA.solution : OMA.R_Erdos274_erdos_274_R1.H1 := by
  intro A X _ f hsurj hfib s t hne
  by_cases hX : IsEmpty X
  · have hst : s = t := Set.ext fun x => (hX.false x).elim
    subst hst
    exact (hne rfl).elim
  · rw [not_isEmpty_iff] at hX
    obtain ⟨x₀⟩ := hX
    have hXfin : Finite X := Finite.of_surjective f hsurj
    have hfib_pos : 0 < Nat.card {a : A // f a = x₀} := by
      obtain ⟨a₀, ha₀⟩ := hsurj x₀
      have : Nonempty {a : A // f a = x₀} := ⟨⟨a₀, ha₀⟩⟩
      exact Nat.card_pos
    have hcard_pre : ∀ u : Set X,
        Nat.card (f ⁻¹' u) = Nat.card u * Nat.card {a : A // f a = x₀} := by
      intro u
      have e1 : (f ⁻¹' u) ≃ Σ x : u, {a : A // f a = x.1} :=
        { toFun := fun a => ⟨⟨f a.1, a.2⟩, ⟨a.1, rfl⟩⟩
          invFun := fun p => ⟨p.2.1, by
            change f p.2.1 ∈ u
            rw [p.2.2]
            exact p.1.2⟩
          left_inv := fun _ => rfl
          right_inv := by
            rintro ⟨⟨x, hx⟩, ⟨a, h⟩⟩
            change f a = x at h
            subst h
            rfl }
      have e2 : (Σ x : u, {a : A // f a = x.1}) ≃ u × {a : A // f a = x₀} :=
        Equiv.sigmaEquivProdOfEquiv (fun x => Classical.choice (hfib x.1 x₀))
      rw [Nat.card_congr (e1.trans e2), Nat.card_prod]
    intro heq
    rw [hcard_pre s, hcard_pre t] at heq
    exact hne (Nat.eq_of_mul_eq_mul_right hfib_pos heq)
