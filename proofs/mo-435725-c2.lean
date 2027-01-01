import OMAStatements.S_mo_435725_c2

open OMA.S_mo_435725_c2

private theorem impossible (n : ℕ)
    (remove : (City n → City n → ℝ) → Finset (City n × City n)) :
    ∃ D, symmetricDistance D ∧ ((remove D ⊆ edges n) →
      (3 * (edges n).card ≤ 10 * (remove D).card) →
      ∃ p, (∀ q, cost D p ≤ cost D q) ∧ ∃ i, (p i, p (nextPos i)) ∈ remove D) := by
  let D : City n → City n → ℝ := fun x y => if x = y then 0 else 1
  refine ⟨D, ?_, ?_⟩
  · refine ⟨by simp [D], ?_, ?_⟩
    · intro i j hij; simp [D, hij]
    · intro i j; simp [D, eq_comm]
  intro sub lower
  have h01 : (0 : City n) < 1 := by change (0 : ℕ) < 1; decide
  have pos : 0 < (edges n).card :=
    Finset.card_pos.mpr ⟨(0, 1), by simp [edges, h01]⟩
  obtain ⟨⟨u,v⟩, huv⟩ := Finset.card_pos.mp (show 0 < (remove D).card by omega)
  have uv : u ≠ v := ne_of_lt (Finset.mem_filter.mp (sub huv)).2
  let a := Equiv.swap (0 : City n) u
  let p := a.trans (Equiv.swap (a 1) v)
  have au : a 0 = u := Equiv.swap_apply_left _ _
  have hu : u ≠ a 1 := au ▸ a.injective.ne h01.ne
  have same (q : Equiv.Perm (City n)) : cost D q = cost D p := by
    simp [cost, D]
  refine ⟨p, fun q => (same q).ge, 0, ?_⟩
  have step : nextPos (0 : City n) = 1 := by
    unfold nextPos
    rw [dif_pos (by simp)]
    rfl
  have pu : p 0 = u := by
    change Equiv.swap (a 1) v (a 0) = u
    rw [au, Equiv.swap_apply_of_ne_of_ne hu uv]
  have pv : p 1 = v := Equiv.swap_apply_left _ _
  rwa [step, pu, pv]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435725_c2.main) := by
  intro h
  obtain ⟨remove, hr⟩ := h 0
  obtain ⟨D, hd, bad⟩ := impossible 0 remove
  obtain ⟨sub, lower, _, safe⟩ := hr D hd
  obtain ⟨p, opt, i, hi⟩ := bad sub lower
  exact (safe p opt i).1 hi
