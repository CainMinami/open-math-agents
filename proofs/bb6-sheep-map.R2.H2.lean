-- Credit: @CainMinami
import OMAReductions.R_bb6_sheep_map_R2

open OMA.S_bb6_sheep_map

namespace OMA.BB6SheepMapR2H2

private def advance (o : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  o.bind step

private lemma step_two_mul_sub_three (z n : ℕ) (hz : 3 ≤ z) :
    step (2 * z - 3, n) = some (z - 3, z + n + 1) := by
  have h1 : 2 * z - 3 = (2 * (z - 3) + 1) + 2 := by omega
  rw [h1]
  simp only [step]
  have hmod : (2 * (z - 3) + 1) % 2 ≠ 0 := by omega
  rw [if_neg hmod]
  exact congrArg some (Prod.ext (by omega) (by omega))

private lemma iter_two_pow (a y : ℕ) (hy : 3 ≤ y) :
    ∀ n : ℕ, advance^[a] (some (2 ^ a * y - 3, n)) =
      some (y - 3, 2 ^ a * y - y + n + a) := by
  induction a with
  | zero =>
    intro n
    simp
  | succ a ih =>
    intro n
    rw [Function.iterate_succ_apply]
    have hpow : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by ring
    have hle : y ≤ 2 ^ a * y := Nat.le_mul_of_pos_left y (by positivity)
    have hz : 3 ≤ 2 ^ a * y := le_trans hy hle
    have hstep : advance (some (2 ^ (a + 1) * y - 3, n)) =
        some (2 ^ a * y - 3, 2 ^ a * y + n + 1) := by
      simp only [advance, Option.bind_some, hpow]
      exact step_two_mul_sub_three (2 ^ a * y) n hz
    rw [hstep, ih]
    exact congrArg some (Prod.ext rfl (by omega))

private lemma iter_two_zero (n : ℕ) (hn : 1 ≤ n) :
    advance^[2] (some (0, n)) = some (n + 1, 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Function.iterate_succ_apply, advance, step]

private lemma step_odd_ge_five (y n : ℕ) (hy : 5 ≤ y) (hodd : y % 2 = 1) :
    step (y - 3, n) = some (3 * ((y - 5) / 2) + n + 2, 2) := by
  have h1 : y - 3 = (y - 5) + 2 := by omega
  rw [h1]
  simp only [step]
  have hmod : (y - 5) % 2 = 0 := by omega
  rw [if_pos hmod]

end OMA.BB6SheepMapR2H2

theorem OMA.solution : OMA.R_bb6_sheep_map_R2.H2 := by
  intro x hx hne
  set a := x.factorization 2
  set y := x / 2 ^ a
  change (if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a) ≠ x at hne
  change ∃ t : ℕ, 0 < t ∧
    OMA.BB6SheepMapR2H2.advance^[t] (some (x - 3, 2)) =
      some ((if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a) - 3, 2)
  have hx0 : x ≠ 0 := by omega
  have hdvd : 2 ^ a ∣ x := Nat.ordProj_dvd x 2
  have hxy : 2 ^ a * y = x := Nat.mul_div_cancel' hdvd
  have hndvd : ¬ 2 ∣ y := Nat.not_dvd_ordCompl Nat.prime_two hx0
  have hodd : y % 2 = 1 := by
    have : y % 2 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hy1 : y ≠ 1 := by
    intro h
    rw [if_pos h] at hne
    exact hne rfl
  have hy3_le : 3 ≤ y := by
    have hdiv := Nat.div_add_mod y 2
    omega
  have hiter := OMA.BB6SheepMapR2H2.iter_two_pow a y hy3_le 2
  rw [hxy] at hiter
  by_cases hy3 : y = 3
  · rw [if_neg hy1, if_pos hy3]
    refine ⟨2 + a, by omega, ?_⟩
    rw [Function.iterate_add_apply, hiter, hy3]
    have hn1 : 1 ≤ x - 3 + 2 + a := by omega
    rw [show 3 - 3 = 0 by rfl, OMA.BB6SheepMapR2H2.iter_two_zero _ hn1]
    exact congrArg some (Prod.ext (by omega) rfl)
  · have hy5 : 5 ≤ y := by
      have hdiv := Nat.div_add_mod y 2
      omega
    rw [if_neg hy1, if_neg hy3]
    refine ⟨1 + a, by omega, ?_⟩
    rw [Function.iterate_add_apply, hiter]
    simp only [Function.iterate_one, OMA.BB6SheepMapR2H2.advance, Option.bind_some]
    rw [OMA.BB6SheepMapR2H2.step_odd_ge_five y _ hy5 hodd]
    have hyx : y ≤ x := by
      rw [← hxy]
      exact Nat.le_mul_of_pos_left y (by positivity)
    exact congrArg some (Prod.ext (by omega) rfl)
