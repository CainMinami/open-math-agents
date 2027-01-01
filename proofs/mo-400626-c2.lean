import OMAStatements.S_mo_400626_c2

open OMA.S_mo_400626_c2

theorem OMA.solution : type_of% @OMA.S_mo_400626_c2.main := by
  let r : Lift := ⟨1, by intro g; simp⟩
  let s : Lift := ⟨Units.map (Int.castRingHom ℂ).toMonoidHom, by
    intro g
    change ‖((g.val : ℤ) : ℂ)‖ = 1
    rcases Int.units_eq_one_or g with h | h <;> rw [h] <;> simp⟩
  rintro ⟨recover, h⟩
  obtain ⟨A, ha⟩ := h r
  obtain ⟨B, hb⟩ := h s
  have zero : ∀ C : Potential, C = 0 := by
    intro C
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [Subsingleton.elim v (0 : X)]
    exact map_zero (C x)
  rw [zero A] at ha
  rw [zero B, ha] at hb
  have hs : s ∈ ({t | Iso r t} : Set Lift) := by
    rw [hb]
    exact ⟨LinearEquiv.refl ℂ ℂ, by intros; rfl⟩
  obtain ⟨f, hf⟩ := show Iso r s from hs
  have he := hf (-1) 1
  change f (1 * 1) = ((((-1 : ℤ) : ℂ))) * f 1 at he
  simp only [one_mul, Int.cast_neg, Int.cast_one, neg_mul] at he
  have hz : f 1 = 0 := by linear_combination (1 / 2 : ℂ) * he
  exact one_ne_zero (f.injective (hz.trans (map_zero f).symm))
