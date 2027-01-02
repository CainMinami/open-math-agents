import OMAStatements.S_mo_316812_c2

open OMA.S_mo_316812_c2

private theorem criterion {K : Type} [Field K] [CharZero K] {b d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) : OnlyTrivial (d ^ 2 * b) ↔ ¬ Exceptional b d := by
  constructor
  · rintro h ⟨t, s, rfl⟩
    have ha : t ^ 2 - b ≠ 0 := by
      intro e
      exact hd (by rw [e]; ring)
    have hs : s ≠ 0 := by
      intro e
      exact hd (by rw [e]; ring)
    exact (h ((t ^ 2 - b) * s) 1 ((t ^ 2 + b) * (t ^ 2 - b) * s ^ 2)
      (by ring)).elim (mul_ne_zero ha hs) one_ne_zero
  · intro h x y z he
    by_contra! hn
    obtain ⟨hx, hy⟩ := hn
    let t := (z + x ^ 2) / (d * y ^ 2)
    have ht : t ^ 2 - b = 2 * t * x ^ 2 / (d * y ^ 2) := by
      unfold t
      field_simp
      <;> linear_combination -he
    have hnz : t ≠ 0 := by
      intro e
      rw [e] at ht
      simp [hb] at ht
    have ha : t ^ 2 - b ≠ 0 := by
      rw [ht]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hnz) (pow_ne_zero _ hx)) (mul_ne_zero hd (pow_ne_zero _ hy))
    apply h
    refine ⟨t, x / (y * (t ^ 2 - b)), ?_⟩
    field_simp
    rw [ht]
    field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_316812_c2.main := by
  intro K _ _ _ b hb base
  constructor
  · intro d hd bad sq
    apply (criterion hb hd).mp _ bad
    obtain ⟨u, rfl⟩ := sq
    intro x y z he
    have hu : u ≠ 0 := by
      intro e
      exact hd (by rw [e]; ring)
    have h := base x (u * y) z (by linear_combination he)
    simpa [hu] using h
  · intro d hd
    exact criterion hb (fun e => hd ⟨0, by rw [e, zero_mul]⟩)
