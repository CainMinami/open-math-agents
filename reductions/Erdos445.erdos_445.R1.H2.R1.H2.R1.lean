import OMAReductions.R_Erdos445_erdos_445_R1_H2_R1

/-!
# Pure-`ℕ` Exponent Monotonicity (`k₁ ≤ k₂`) and `k = 3` vs. Dyadic `2^m` Split for `Erdos445.erdos_445.R1.H2.R1.H2`

Unconditionally proves that for any prime `p` (`1 ≤ p`) and `3 ≤ k₁ ≤ k₂`, the stricter window
bound `d ^ (2 * k₂) < p ^ (k₂ + 1)` implies `d ^ (2 * k₁) < p ^ (k₁ + 1)` via
`(d ^ (2 * k₁)) ^ k₂ = (d ^ (2 * k₂)) ^ k₁ < (p ^ (k₂ + 1)) ^ k₁ ≤ (p ^ (k₁ + 1)) ^ k₂`.
Dominating every `k ≥ 4` by `2 ^ k` splits `OMA.R_Erdos445_erdos_445_R1_H2_R1.H2` cleanly into:
- `H1`: `k = 3` (`(a - r) ^ 6 < p ^ 4`, window length `p ^ (2 / 3)`);
- `H2`: dyadic exponents `k = 2 ^ m` (`2 ≤ m`).
-/

namespace OMA.R_Erdos445_erdos_445_R1_H2_R1_H2_R1

private lemma window_mono {d p k₁ k₂ : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k₁) (hle : k₁ ≤ k₂)
    (h : d ^ (2 * k₂) < p ^ (k₂ + 1)) : d ^ (2 * k₁) < p ^ (k₁ + 1) := by
  have h1 : (d ^ (2 * k₁)) ^ k₂ = (d ^ (2 * k₂)) ^ k₁ := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have h2 : (d ^ (2 * k₂)) ^ k₁ < (p ^ (k₂ + 1)) ^ k₁ :=
    Nat.pow_lt_pow_left h (by omega)
  have h3 : (p ^ (k₂ + 1)) ^ k₁ ≤ (p ^ (k₁ + 1)) ^ k₂ := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by nlinarith)
  have hpow : (d ^ (2 * k₁)) ^ k₂ < (p ^ (k₁ + 1)) ^ k₂ := by
    rw [h1]
    exact lt_of_lt_of_le h2 h3
  exact lt_of_pow_lt_pow_left₀ k₂ (Nat.zero_le _) hpow

/-- Base cubic window exponent `k = 3` (`(a - r) ^ 6 < p ^ 4`). -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ 6 < p ^ 4 ∧
      r < b ∧ (b - r) ^ 6 < p ^ 4 ∧ a * b ≡ 1 [MOD p]

/-- Dyadic window exponents `k = 2 ^ m` (`2 ≤ m`). -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * 2 ^ m) < p ^ (2 ^ m + 1) ∧
      r < b ∧ (b - r) ^ (2 * 2 ^ m) < p ^ (2 ^ m + 1) ∧ a * b ≡ 1 [MOD p]

theorem main : H1 → H2 → OMA.R_Erdos445_erdos_445_R1_H2_R1.H2 := by
  intro h3 hdyad k hk
  by_cases hk3 : k = 3
  · subst hk3
    exact h3
  · obtain ⟨P, hP⟩ := hdyad k (by omega)
    have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨P, fun p hp hprime r hr => ?_⟩
    obtain ⟨a, b, hra, ha, hrb, hb, hmod⟩ := hP p hp hprime r hr
    exact ⟨a, b, hra, window_mono hprime.one_le (by omega) hle ha,
      hrb, window_mono hprime.one_le (by omega) hle hb, hmod⟩

end OMA.R_Erdos445_erdos_445_R1_H2_R1_H2_R1
