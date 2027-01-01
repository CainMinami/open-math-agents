import OMAStatements.S_mo_408532_c2

open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408532_c2.main) := by
  intro h
  let S := Set.Icc (0 : ℝ) 1
  letI : SemigroupWithZero S := {
    zero := ⊥
    mul := min
    mul_assoc := min_assoc
    zero_mul := fun _ => min_eq_left bot_le
    mul_zero := fun _ => min_eq_right bot_le
  }
  have hc : ∀ a : S, Continuous (fun b : S => min a b) ∧
      Continuous (fun b : S => min b a) :=
    fun _ => ⟨continuous_const.min continuous_id, continuous_id.min continuous_const⟩
  specialize h S hc
  have hs : ∀ I : Set S, image2 (min : S → S → S) I I = {⊥} → I.encard ≤ 2 := by
    intro I hi
    have sub : I ⊆ {⊥} := by
      intro x hx
      rw [← hi]
      exact ⟨x, hx, x, hx, min_self x⟩
    exact (encard_le_encard sub).trans (by simp)
  obtain ⟨e, he, _, hm⟩ := h (fun I _ => hs I)
  have he' : (⊥ : S) < e := bot_lt_iff_ne_bot.mpr he
  obtain ⟨f, hf, hfe⟩ := exists_between he'
  exact hfe.ne (hm f hf.ne' (min_self f) (min_eq_right hfe.le) (min_eq_left hfe.le))
