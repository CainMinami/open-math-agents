import OMAStatements.S_mo_169226_c2

open OMA.S_mo_169226_c2

private theorem normCriterion (n : ℕ) :
    (∃ x y : ℤ, normSq x y = n) ↔ admissible n := by
  unfold admissible
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x.natAbs, y.natAbs, h.symm⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, y, by simp [normSq]⟩

private theorem coordCriterion (u v n : ℕ) :
    (u, v) ∈ coords n ↔ u ^ 2 + v ^ 2 = n := by
  simp only [coords, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff, Nat.le_sqrt', Prod.mk.injEq]
  constructor
  · rintro ⟨i, ⟨hi, he⟩, rfl, rfl⟩
    rw [he, Nat.add_sub_of_le hi]
  · rintro rfl
    refine ⟨u, ?_⟩
    simp [Nat.sqrt_eq']

private theorem layers (a b t : ℕ) :
    (∃ x y z w : ℤ, normSq z w = t ∧ a * normSq x y = 1 + b * t) ↔ layer a b t := by
  constructor
  · rintro ⟨x, y, z, w, ht, h⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h; omega)
    refine ⟨⟨_, h.symm⟩, (normCriterion t).mp ⟨z, w, ht⟩, ?_⟩
    rw [← h, Nat.mul_div_cancel_left _ ha]
    exact (normCriterion _).mp ⟨x, y, rfl⟩
  · rintro ⟨hd, ht, hn⟩
    obtain ⟨z, w, hw⟩ := (normCriterion _).mpr ht
    obtain ⟨x, y, hy⟩ := (normCriterion _).mpr hn
    exact ⟨x, y, z, w, hw, by rw [hy, Nat.mul_div_cancel' hd]⟩

theorem OMA.solution : type_of% @OMA.S_mo_169226_c2.main := by
  refine ⟨layers, ?_, ?_⟩
  · intro a b x y z w
    simp only [coordCriterion, normSq]
    constructor
    · intro h
      have ha : 0 < a := Nat.pos_of_ne_zero (by intro hz; simp [hz] at h; omega)
      refine ⟨_, (layers _ _ _).mp ⟨x, y, z, w, rfl, h⟩, ?_, rfl⟩
      rw [normSq, ← h, Nat.mul_div_cancel_left _ ha]
    · rintro ⟨t, hl, hx, hz⟩
      rw [hz, hx, Nat.mul_div_cancel' hl.1]
  · intro p hp hmod x y z w h hne
    let : Fact p.Prime := ⟨hp⟩
    have ht : normSq z w ≠ 0 := by
      intro hz
      simp [hz] at h
      exact hne h
    have he : Even (padicValNat p (normSq z w)) := by
      by_cases hd : p ∣ normSq z w
      · exact (normCriterion _).mp ⟨z, w, rfl⟩ p
          (Nat.mem_primeFactors.mpr ⟨hp, hd, ht⟩) hmod
      · rw [padicValNat.eq_zero_of_not_dvd hd]
        exact Even.zero
    rw [h, Nat.add_sub_cancel_left, padicValNat.mul hp.ne_zero ht,
      padicValNat.self hp.one_lt]
    obtain ⟨k, hk⟩ := he
    exact ⟨k, by omega⟩
