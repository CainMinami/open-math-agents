import OMAReductions.R_mo_368866_R2

/-!
For z >= 22, 3^9 | z! forces 3 | u, reducing to 729 * (u1^2 + w^3) = z!, then splits on 3 | w
(giving u1 = +-1 mod 9 and w = 2 mod 3, or descending further to 19683 * (3 * u2^2 + w2^3) = z!).
-/

namespace OMA.R_mo_368866_R2_H2_R1

private lemma mod_nine_x {x y : ℕ} (hy : y % 3 = 2) (h9 : 9 ∣ x ^ 2 + y ^ 3) :
    x % 9 = 1 ∨ x % 9 = 8 := by
  have hmod : (x ^ 2 + y ^ 3) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
  have h1 : (x ^ 2 + y ^ 3) % 9 = ((x % 9) ^ 2 + (y % 9) ^ 3) % 9 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [h1] at hmod
  have hx9 : x % 9 < 9 := Nat.mod_lt _ (by omega)
  have hy9 : y % 9 < 9 := Nat.mod_lt _ (by omega)
  have hy3 : (y % 9) % 3 = 2 := by omega
  interval_cases hxa : x % 9 <;> interval_cases hya : y % 9 <;> omega

private lemma dvd_three_of_sq {n : ℕ} (h : 3 ∣ n ^ 2) : 3 ∣ n := by
  have hm : (n ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.pow_mod] at hm
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by omega)
  have h0 : n % 3 = 0 := by interval_cases hna : n % 3 <;> omega
  exact Nat.dvd_of_mod_eq_zero h0

private lemma mod_three_sum {a b : ℕ} (h3 : 3 ∣ a ^ 2 + b ^ 3) (hb : ¬ 3 ∣ b) :
    a % 3 ≠ 0 ∧ b % 3 = 2 := by
  have hmod : (a ^ 2 + b ^ 3) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have h1 : (a ^ 2 + b ^ 3) % 3 = ((a % 3) ^ 2 + (b % 3) ^ 3) % 3 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [h1] at hmod
  have ha3 : a % 3 < 3 := Nat.mod_lt _ (by omega)
  have hb3 : b % 3 < 3 := Nat.mod_lt _ (by omega)
  have hb0 : b % 3 ≠ 0 := fun h0 => hb (Nat.dvd_of_mod_eq_zero h0)
  interval_cases haa : a % 3 <;> interval_cases hba : b % 3 <;> omega

/-- 3-adic descent for z >= 22 when 3 does not divide w: 729 * (u1^2 + w^3) = z! with w = 2 (mod 3) and u1 = +-1 (mod 9). -/
def H1 : Prop :=
  ∀ u₁ w z : ℕ, 22 ≤ z → (u₁ % 9 = 1 ∨ u₁ % 9 = 8) → w % 3 = 2 →
    729 * (u₁ ^ 2 + w ^ 3) = z.factorial → False

/-- Deeper 3-adic descent for z >= 22 when 3 | w: 19683 * (3 * u2^2 + w2^3) = z!. -/
def H2 : Prop :=
  ∀ u₂ w₂ z : ℕ, 22 ≤ z → 19683 * (3 * u₂ ^ 2 + w₂ ^ 3) = z.factorial → False

theorem main : H1 → H2 → OMA.R_mo_368866_R2.H2 := by
  intro h1 h2 u w z heq
  by_contra hz
  have hz22 : 22 ≤ z := by omega
  have hfac : (21 : ℕ).factorial ∣ z.factorial := Nat.factorial_dvd_factorial (by omega)
  have h39 : 19683 ∣ z.factorial := dvd_trans (by decide : 19683 ∣ (21 : ℕ).factorial) hfac
  have h243 : 243 ∣ u ^ 2 + 9 * w ^ 3 := by
    rw [← heq] at h39
    have hmul : 81 * 243 ∣ 81 * (u ^ 2 + 9 * w ^ 3) := by simpa using h39
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 81)).mp hmul
  have h3u : 3 ∣ u := by
    have h3sq : 3 ∣ u ^ 2 := by
      have h9 : 9 ∣ u ^ 2 + 9 * w ^ 3 := dvd_trans (by decide : 9 ∣ 243) h243
      have h9u : 9 ∣ u ^ 2 := (Nat.dvd_add_left (dvd_mul_right 9 (w ^ 3))).mp h9
      exact dvd_trans (by decide : 3 ∣ 9) h9u
    exact dvd_three_of_sq h3sq
  obtain ⟨u₁, rfl⟩ := h3u
  have heq1 : 729 * (u₁ ^ 2 + w ^ 3) = z.factorial := by
    rw [← heq]; ring
  have h27 : 27 ∣ u₁ ^ 2 + w ^ 3 := by
    rw [← heq1] at h39
    have hmul : 729 * 27 ∣ 729 * (u₁ ^ 2 + w ^ 3) := by simpa using h39
    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 729)).mp hmul
  by_cases h3w : 3 ∣ w
  · obtain ⟨w₂, rfl⟩ := h3w
    have h27u1 : 27 ∣ u₁ ^ 2 := by
      have h27w : 27 ∣ (3 * w₂) ^ 3 := ⟨w₂ ^ 3, by ring⟩
      exact (Nat.dvd_add_left h27w).mp h27
    have h9u1 : 9 ∣ u₁ := by
      have h3u1 : 3 ∣ u₁ := dvd_three_of_sq (dvd_trans (by decide : 3 ∣ 27) h27u1)
      obtain ⟨t, rfl⟩ := h3u1
      have h3t2 : 3 ∣ t ^ 2 := by
        have hmul : 9 * 3 ∣ 9 * t ^ 2 := by
          have : (3 * t) ^ 2 = 9 * t ^ 2 := by ring
          rwa [this] at h27u1
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 9)).mp hmul
      have h3t : 3 ∣ t := dvd_three_of_sq h3t2
      obtain ⟨u₂, rfl⟩ := h3t
      exact ⟨u₂, by ring⟩
    obtain ⟨u₂, rfl⟩ := h9u1
    exact h2 u₂ w₂ z hz22 (by rw [← heq1]; ring)
  · have h3sum : 3 ∣ u₁ ^ 2 + w ^ 3 := dvd_trans (by decide : 3 ∣ 27) h27
    have ⟨_, hw3⟩ := mod_three_sum h3sum h3w
    have hu1_9 := mod_nine_x hw3 (dvd_trans (by decide : 9 ∣ 27) h27)
    exact h1 u₁ w z hz22 hu1_9 hw3 heq1

end OMA.R_mo_368866_R2_H2_R1
