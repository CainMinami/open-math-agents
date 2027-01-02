import OMAReductions.R_oeis_a349997_R1
import Mathlib

theorem omaStep (j : ℕ) : ∀ n : ℕ, n ≤ j → (j + 1) ^ n * (j - n) ≤ j ^ (n + 1) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, j = n + 1 + t := ⟨j - (n + 1), by omega⟩
    have e1 : n + 1 + t - (n + 1) = t := by omega
    have e2 : n + 1 + t - n = t + 1 := by omega
    rw [e1]
    rw [e2] at h1
    have h2 : (n + 1 + t + 1) * t ≤ (t + 1) * (n + 1 + t) := by nlinarith
    calc (n + 1 + t + 1) ^ (n + 1) * t
        = (n + 1 + t + 1) ^ n * ((n + 1 + t + 1) * t) := by ring
      _ ≤ (n + 1 + t + 1) ^ n * ((t + 1) * (n + 1 + t)) := Nat.mul_le_mul_left _ h2
      _ = ((n + 1 + t + 1) ^ n * (t + 1)) * (n + 1 + t) := by ring
      _ ≤ (n + 1 + t) ^ (n + 1) * (n + 1 + t) := Nat.mul_le_mul_right _ h1
      _ = (n + 1 + t) ^ (n + 1 + 1) := by ring

theorem omaKey (j : ℕ) (hj : 600 < j) : ((j + 1) ^ 2) ^ 77 < (j ^ 2) ^ 78 := by
  have h := omaStep j 154 (by omega)
  rw [← pow_mul, ← pow_mul]
  have hA : 0 < (j + 1) ^ 154 := by positivity
  have hB : j ^ (2 * 78) = j ^ (154 + 1) * j := by rw [← pow_succ]
  rw [hB]
  have hc : 1 < (j - 154) * j := by
    have : 1 ≤ j - 154 := by omega
    nlinarith
  calc (j + 1) ^ (2 * 77) = (j + 1) ^ 154 := by norm_num
    _ < (j + 1) ^ 154 * ((j - 154) * j) := lt_mul_of_one_lt_right hA hc
    _ = ((j + 1) ^ 154 * (j - 154)) * j := by rw [mul_assoc]
    _ ≤ j ^ (154 + 1) * j := Nat.mul_le_mul_right _ h

theorem OMA.solution : OMA.R_oeis_a349997_R1.H2 := by
  unfold OMA.R_oeis_a349997_R1.H2
  intro j hj
  exact omaKey j hj
