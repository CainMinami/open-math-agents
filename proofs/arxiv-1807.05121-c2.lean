import OMAStatements.S_arxiv_1807_05121_c2
import Mathlib

namespace OMA.P_arxiv_1807_05121_c2

open OMA.S_arxiv_1807_05121_c2

/-- The binomial identity behind the integral rank formula. -/
lemma choose_id (a t : ℕ) :
    (a + t + 4) * (t + 1) * Nat.choose (a + t + 2) a =
      (a + 2) * ((t + 1) * Nat.choose (a + t + 2) a +
        (a + 1) * Nat.choose (a + t + 2) (a + 2)) := by
  have h1 := Nat.choose_succ_right_eq (a + t + 2) a
  have h2 := Nat.choose_succ_right_eq (a + t + 2) (a + 1)
  have e1 : a + t + 2 - a = t + 2 := by omega
  have e2 : a + t + 2 - (a + 1) = t + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have h3 : Nat.choose (a + t + 2) (a + 2) * (a + 2) * (a + 1) =
      Nat.choose (a + t + 2) a * (t + 2) * (t + 1) := by
    rw [h2, mul_assoc, mul_comm (t + 1) (a + 1), ← mul_assoc, h1]
  nlinarith [h3]

lemma mult_le (a t : ℕ) :
    2 * Nat.choose (a + t) a ≤
      (t + 1) * Nat.choose (a + t + 2) a + (a + 1) * Nat.choose (a + t + 2) (a + 2) := by
  have h0 : Nat.choose (a + t) a ≤ Nat.choose (a + t + 2) a := Nat.choose_le_choose a (by omega)
  have h2 : Nat.choose (a + t) a ≤ Nat.choose (a + t + 2) (a + 2) := by
    rw [Nat.choose_symm_of_eq_add (n := a + t) (a := a) (b := t) rfl,
      Nat.choose_symm_of_eq_add (n := a + t + 2) (a := a + 2) (b := t) (by ring)]
    exact Nat.choose_le_choose t (by omega)
  nlinarith

end OMA.P_arxiv_1807_05121_c2

open OMA.S_arxiv_1807_05121_c2 OMA.P_arxiv_1807_05121_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121_c2.main := by
  intro n k j hn hj hk
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = a + t + 4 := ⟨k - a - 4, by omega⟩
  have ek2 : a + t + 4 - 2 = a + t + 2 := by omega
  have ek4 : a + t + 4 - 4 = a + t := by omega
  have ekj : a + t + 2 - (a + 1) = t + 1 := by omega
  have ej1 : a + 1 - 1 = a := by omega
  have ej2 : a + 1 + 1 = a + 2 := by omega
  have hR : rankNat (a + t + 4) (a + 1) =
      (t + 1) * Nat.choose (a + t + 2) a + (a + 1) * Nat.choose (a + t + 2) (a + 2) := by
    unfold rankNat
    rw [ek2, ekj, ej1, ej2]
  have hid := choose_id a t
  have hidZ : ((a : ℤ) + t + 4) * (t + 1) * (Nat.choose (a + t + 2) a : ℤ) =
      ((a : ℤ) + 2) * (rankNat (a + t + 4) (a + 1) : ℤ) := by
    rw [hR]; exact_mod_cast hid
  have hdeg : degN (n * (a + t + 4) + 1) (a + t + 4) (a + 1) =
      ((n : ℤ) - 1) * ((a : ℤ) + 1 + 1) * (rankNat (a + t + 4) (a + 1) : ℤ) := by
    unfold degN
    rw [ek2, ej1]
    push_cast
    linear_combination ((n : ℤ) - 1) * hidZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rankN
    rw [ek2, ej1]
    have hidQ : ((a : ℚ) + t + 4) * (t + 1) * (Nat.choose (a + t + 2) a : ℚ) =
        ((a : ℚ) + 2) * (rankNat (a + t + 4) (a + 1) : ℚ) := by
      rw [hR]; exact_mod_cast hid
    push_cast
    have ha : ((a : ℚ) + 1 + 1) ≠ 0 := by positivity
    field_simp
    linear_combination hidQ
  · push_cast at hdeg ⊢
    exact hdeg
  · rw [hR, ek4, ej1]
    exact mult_le a t
  · rw [hdeg]
    push_cast
    ring
