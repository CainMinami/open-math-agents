import OMAStatements.S_oeis_a131649_c2

open OMA.S_oeis_a131649_c2 PowerSeries

private theorem improper11 (c : ZMod 11 → Bool) : Improper c := by
  by_contra h
  unfold Improper at h
  push Not at h
  have step (i : ZMod 11) : c (i + 1) = !(c i) := by
    have hi := h i
    cases h₁ : c i <;> cases h₂ : c (i + 1) <;> simp_all
  have two (i : ZMod 11) : c (i + 1 + 1) = c i := by
    rw [step, step, Bool.not_not]
  have loop : (0 : ZMod 11) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 0 := by decide
  have eq := congrArg c loop
  rw [two, two, two, two, two] at eq
  exact h 0 eq.symm

private theorem bound : 94 ≤ a 7 := by
  classical
  let C := ZMod 11 → Bool
  let R := Set.range (fun c : {c : C // Improper c} => orbit c.val)
  let f : R × (ZMod 11 × Bool) → C := fun p i =>
    (Classical.choose p.1.property).val (if p.2.2 then p.2.1 - i else p.2.1 + i)
  have surj : Function.Surjective f := by
    intro c
    let r : R := ⟨orbit c, ⟨⟨c, improper11 c⟩, rfl⟩⟩
    have mem : c ∈ orbit (Classical.choose r.property).val := by
      rw [show orbit (Classical.choose r.property).val = r.val from
        Classical.choose_spec r.property]
      change c ∈ orbit c
      exact ⟨(0, false), by funext i; simp⟩
    obtain ⟨g, hg⟩ := mem
    exact ⟨(r, g), hg⟩
  have b := Nat.card_le_card_of_surjective f surj
  rw [Nat.card_prod, Nat.card_prod] at b
  have hc : Nat.card C = 2048 := by
    simp [C, Nat.card_eq_fintype_card, ZMod.card]
  rw [hc, Nat.card_eq_fintype_card (α := ZMod 11), ZMod.card,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at b
  change 94 ≤ (Nat.card R : ℤ)
  omega

private theorem noSeries :
    PowerSeries.mk (fun k => a (k + 3)) * (X - 1) ^ 3 ≠
      (4 * (X - 1) ^ 3 + 2 * X * ((X - 2) ^ 2 * X - 4) : PowerSeries ℤ) := by
  intro h
  let p : PowerSeries ℤ := PowerSeries.mk (fun k => a (k + 3))
  have e : p * X ^ 3 - 3 * (p * X ^ 2) + 3 * (p * X ^ 1) - p =
      2 * X ^ 4 - 4 * X ^ 3 - 4 * X ^ 2 + 4 * X ^ 1 - 4 * X ^ 0 := by
    calc
      _ = p * (X - 1) ^ 3 := by ring
      _ = _ := h
      _ = _ := by ring
  have m3 (q : PowerSeries ℤ) : 3 * q = q + q + q := by ring
  have m4 (q : PowerSeries ℤ) : 4 * q = q + q + q + q := by ring
  have eqn (n : ℕ) := congrArg (coeff n) e
  have h0 := eqn 0
  have h1 := eqn 1
  have h2 := eqn 2
  have h3 := eqn 3
  have h4 := eqn 4
  simp only [p, map_sub, map_add, two_mul, m3, m4, coeff_mul_X_pow',
    coeff_X_pow, coeff_mk] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  have := bound
  omega

private theorem noQuadratic :
    ¬ (∀ n : ℕ, 4 < n → a n = 3 * (n : ℤ) ^ 2 - 17 * n + 26) := by
  intro h
  have e := h 7 (by decide)
  norm_num at e
  have := bound
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131649_c2.main) := by
  rintro ⟨hs, _⟩
  exact noSeries hs
