import OMAStatements.S_mo_302691_c2

open NormedSpace
open Complex (I)
open Real (pi)

namespace MO302691

variable {A : Type} [CStarAlgebra A]

/-- After removing the constant coefficient, the series is scalar times p. -/
private lemma period (p : A) (hp : IsStarProjection p) (z : ℂ)
    (hz : Complex.exp z = 1) : exp (z • p) = 1 := by
  rw [Complex.exp_eq_exp_ℂ] at hz
  have hs := ((hasSum_nat_add_iff' 1).mpr
    (exp_series_hasSum_exp' (𝕂 := ℂ) z)).smul_const p
  have ha := (hasSum_nat_add_iff' 1).mpr
    (exp_series_hasSum_exp' (𝕂 := ℂ) (z • p))
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, hz, sub_self, zero_smul, smul_eq_mul] at hs
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, one_smul, smul_pow, hp.isIdempotentElem.pow_succ_eq, smul_smul] at ha
  exact sub_eq_zero.mp (ha.unique hs)

/-- Projection loops force integral periods even without continuity. -/
private lemma integral (τ : A →L[ℂ] ℂ) (D : Aˣ →* ℂ)
    (law : ∀ (x : A) (u : Aˣ), (u : A) = exp x → D u = Complex.exp (τ x))
    (p : A) (hp : IsStarProjection p) : ∃ n : ℤ, τ p = n := by
  let z : ℂ := 2 * pi * I
  have hz : z ≠ 0 := by
    unfold z
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h := law (z • p) 1 (period p hp z Complex.exp_two_pi_mul_I).symm
  rw [map_one, map_smul, smul_eq_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h.symm
  exact ⟨n, mul_left_cancel₀ hz (hn.trans (mul_comm (n : ℂ) z))⟩

end MO302691

open MO302691

theorem OMA.solution : type_of% @OMA.S_mo_302691_c2.main := by
  rintro A _ _ ⟨_, splitProj⟩ τ cyclic _ nonzero ⟨D, _, law, _⟩
  have vanish : ∀ (k : ℕ) (p : A) (n : ℤ), IsStarProjection p →
      τ p = n → n.natAbs = k → τ p = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p n hp hn hk
      by_cases h : n = 0
      · simp [hn, h]
      obtain ⟨q, r, v, hq, _, _, e, ev, ew⟩ := splitProj p hp
      have eq : τ p = 2 * τ q := by
        rw [← e, map_add, ← ev, ← ew, cyclic v (star v), two_mul]
      obtain ⟨m, hm⟩ := integral τ D law q hq
      have nm : n = 2 * m := by
        rw [hn, hm] at eq
        exact_mod_cast eq
      have lt : m.natAbs < k := by
        rw [← hk, nm, Int.natAbs_mul]
        change m.natAbs < 2 * m.natAbs
        omega
      rw [eq, ih _ lt q m hq hm rfl, mul_zero]
  obtain ⟨n, hn⟩ := integral τ D law 1 (IsStarProjection.one A)
  exact nonzero (vanish _ 1 n (IsStarProjection.one A) hn rfl)
