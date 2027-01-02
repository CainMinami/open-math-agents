import OMAReductions.R_oeis_a057659_R1_H1_R1
import Mathlib

/-! Read off the two available digits. Two multiples of three cannot occur alone. -/

open OMA.S_oeis_a057659

private lemma three_dvd_sum57659 (L : List ℕ) (h : ∀ a ∈ L, 3 ∣ a) : 3 ∣ L.sum := by
  induction L with
  | nil => exact dvd_zero _
  | cons a l ih =>
    rw [List.sum_cons]
    exact dvd_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem OMA.solution : OMA.R_oeis_a057659_R1_H1_R1.H1 := by
  intro p hp hlarge
  have prime := hp.1
  have hcard := hp.2
  let u := p^2 % 10
  let v := p^2 / 10 % 10
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp h
    omega
  have hlast : u = 1 ∨ u = 9 := by
    have h5 : ¬ 5 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp h
      omega
    dsimp [u]
    rw [Nat.pow_mod]
    have hr : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  have hv : 2 ∣ v := by
    have hmod : p ^ 2 % 4 = 1 := by
      have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rw [Nat.pow_mod]
      rcases h with h | h <;> rw [h]
    dsimp [u] at hlast
    dsimp [v]
    omega
  have hn : u ≠ v := by omega
  have hpos : 10 ≤ p^2 := by nlinarith
  have hmem : u ∈ Nat.digits 10 (p ^ 2) ∧ v ∈ Nat.digits 10 (p ^ 2) := by
    rw [Nat.digits_def' (by decide : 1 < 10) (show 0 < p^2 by omega),
        Nat.digits_def' (by decide : 1 < 10) (show 0 < p^2 / 10 by omega)]
    simp [u, v]
  have heq : ({u, v} : Finset ℕ) = (Nat.digits 10 (p ^ 2)).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hmem.1, hmem.2]
    · rw [hcard]
      simp [hn]
  have hall (b : ℕ) (hb : b ∈ Nat.digits 10 (p ^ 2)) : b = u ∨ b = v := by
    have h := List.mem_toFinset.mpr hb
    rw [← heq] at h
    simpa using h
  refine ⟨hall, ?_⟩
  rcases hlast with hl | hl
  · exact Or.inl hl
  refine Or.inr ⟨hl, fun hv3 => ?_⟩
  have h3 : 3 ∣ p ^ 2 := by
    apply (Nat.dvd_iff_dvd_digits_sum 3 10 (by decide) _).mpr
    apply three_dvd_sum57659
    intro b hb
    rcases hall b hb with hu | he
    · rw [hu, hl]; decide
    · rwa [he]
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
    (Nat.prime_three.dvd_of_dvd_pow h3)
  omega
