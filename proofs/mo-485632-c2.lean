import OMAStatements.S_mo_485632_c2
import Mathlib

open OMA.S_mo_485632_c2

namespace W13mo485632

lemma key (x : ℤ) (hx : x ≠ 0) (k : ℕ) : (3 : ℤ) ^ k ∣ x ↔ k ≤ padicValInt 3 x := by
  have := padicValInt_dvd_iff (p := 3) k x
  push_cast at this
  rw [this]; simp [hx]

lemma v9 : padicValRat 3 (9 : ℚ) = 2 := by
  rw [show (9 : ℚ) = ((3 : ℕ) : ℚ) ^ 2 by norm_num, padicValRat.pow, padicValRat.self (by norm_num)]
  norm_num

lemma v27 : padicValRat 3 (27 : ℚ) = 3 := by
  rw [show (27 : ℚ) = ((3 : ℕ) : ℚ) ^ 3 by norm_num, padicValRat.pow, padicValRat.self (by norm_num)]
  norm_num

end W13mo485632

open W13mo485632

theorem OMA.solution : type_of% @OMA.S_mo_485632_c2.main := by
  intro a b c hsum hab ha hb
  have hb' : b = c ^ 3 - a := by linear_combination hsum
  have hD : (E a c).Δ = 27 * a ^ 3 * b := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, E]
    rw [hb']; ring
  have hc : (E a c).c₄ = 9 * c * (a + 9 * b) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, E]
    rw [hb']; ring
  rw [hD, hc]
  push_cast
  have hnot : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b) := by
    rintro ⟨h1, h2⟩
    have := hab.isUnit_of_dvd' h1 h2
    rw [Int.isUnit_iff] at this
    omega
  by_cases hz : c = 0 ∨ a + 9 * b = 0
  · have h0 : ((9 : ℚ) * c * (a + 9 * b)) = 0 := by
      rcases hz with h | h
      · simp [h]
      · have : (a : ℚ) + 9 * b = 0 := by exact_mod_cast h
        simp [this]
    rw [h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, padicValRat.zero,
      lt_self_iff_false, false_iff]
    rcases hz with h | h
    · have hb2 : b = -a := by rw [h] at hsum; linarith
      have : IsUnit a := hab.isUnit_of_dvd' (dvd_refl a) (by rw [hb2]; exact (dvd_neg).2 (dvd_refl a))
      rw [Int.isUnit_iff] at this
      omega
    · have : IsUnit b := hab.isUnit_of_dvd' (by rw [show a = -9 * b by linarith]; exact dvd_mul_left b _)
        (dvd_refl b)
      rw [Int.isUnit_iff] at this
      omega
  push Not at hz
  obtain ⟨hc0, hs0⟩ := hz
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hsq : ((a + 9 * b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hs0
  have hval : padicValRat 3 (((9 : ℚ) * c * (a + 9 * b)) ^ 3 / (27 * a ^ 3 * b)) =
      3 * (2 + (padicValInt 3 c : ℤ) + (padicValInt 3 (a + 9 * b) : ℤ)) -
        (3 + 3 * (padicValInt 3 a : ℤ) + (padicValInt 3 b : ℤ)) := by
    have e : ((a : ℚ) + 9 * b) = ((a + 9 * b : ℤ) : ℚ) := by push_cast; ring
    rw [e, padicValRat.div (by positivity) (by positivity), padicValRat.pow,
      padicValRat.mul (by positivity) hsq, padicValRat.mul (by norm_num) hcq,
      padicValRat.mul (by positivity) hbq, padicValRat.mul (by norm_num) (by positivity),
      padicValRat.pow, v9, v27, padicValRat.of_int, padicValRat.of_int, padicValRat.of_int,
      padicValRat.of_int]
    push_cast
    ring
  rw [hval]
  set A := padicValInt 3 a with hA
  set B := padicValInt 3 b with hB
  set C := padicValInt 3 c with hC
  set S := padicValInt 3 (a + 9 * b) with hS
  have kA := key a ha
  have kB := key b hb
  have kC := key c hc0
  have kS := key (a + 9 * b) hs0
  have k81a : (81 : ℤ) ∣ a ↔ 4 ≤ A := by rw [← kA]; norm_num
  have k81b : (81 : ℤ) ∣ b ↔ 4 ≤ B := by rw [← kB]; norm_num
  have p1 : ∀ x : ℤ, (3 : ℤ) ^ 1 ∣ x ↔ 3 ∣ x := fun x => by norm_num
  by_cases h3a : (3 : ℤ) ∣ a
  · have h3b : ¬ (3 : ℤ) ∣ b := fun h => hnot ⟨h3a, h⟩
    have hB0 : B = 0 := by
      by_contra h; exact h3b ((p1 b).1 ((kB 1).2 (by omega)))
    have h3c : ¬ (3 : ℤ) ∣ c := fun h => h3b (by rw [hb']; exact dvd_sub (dvd_pow h (by norm_num)) h3a)
    have hC0 : C = 0 := by
      by_contra h; exact h3c ((p1 c).1 ((kC 1).2 (by omega)))
    rw [k81a, hB0, hC0]
    have hS2 : 2 ≤ A → 2 ≤ S := fun h => by
      have h9 : (3 : ℤ) ^ 2 ∣ a := (kA 2).2 h
      apply (kS 2).1
      norm_num at h9 ⊢
      omega
    have hS3 : 3 ≤ A → S < 3 := fun h => by
      have h27 : (3 : ℤ) ^ 3 ∣ a := (kA 3).2 h
      by_contra hh
      have : (3 : ℤ) ^ 3 ∣ a + 9 * b := (kS 3).2 (by omega)
      norm_num at h27 this
      omega
    constructor
    · intro h
      by_contra hA4
      push Not at hA4
      rcases le_or_gt 2 A with h2 | h2
      · have := hS2 h2; omega
      · omega
    · intro h
      have := hS2 (by omega)
      have := hS3 (by omega)
      omega
  · have hA0 : A = 0 := by
      by_contra h; exact h3a ((p1 a).1 ((kA 1).2 (by omega)))
    by_cases h3b : (3 : ℤ) ∣ b
    · have h3c : ¬ (3 : ℤ) ∣ c := fun h => h3a (by
        rw [show a = c ^ 3 - b by linarith]; exact dvd_sub (dvd_pow h (by norm_num)) h3b)
      have hC0 : C = 0 := by
        by_contra h; exact h3c ((p1 c).1 ((kC 1).2 (by omega)))
      have hS0 : S = 0 := by
        by_contra h
        have := (p1 _).1 ((kS 1).2 (by omega))
        omega
      rw [k81b, k81a, hA0, hC0, hS0]
      omega
    · have hB0 : B = 0 := by
        by_contra h; exact h3b ((p1 b).1 ((kB 1).2 (by omega)))
      rw [k81b, k81a, hA0, hB0]
      omega
