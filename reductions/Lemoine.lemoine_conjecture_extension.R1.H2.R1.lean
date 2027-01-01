import OMAReductions.R_Lemoine_lemoine_conjecture_extension_R1

/-!
# Congruence Class Split (`n ≡ 1 mod 4` vs. `n ≡ 3 mod 4`) with Forced `p mod 4` Parity for `Lemoine.lemoine_conjecture_extension.R1.H2`

For any odd integer `n > 1008`, either `n ≡ 1 (mod 4)` (so `n ≥ 1009`) or `n ≡ 3 (mod 4)`
(so `n ≥ 1011`). In any representation `n = p + 2 * q` with odd prime `q`, `2 * q ≡ 2 (mod 4)`
automatically forces `p ≡ 3 (mod 4)` when `n ≡ 1 (mod 4)` and `p ≡ 1 (mod 4)` when `n ≡ 3 (mod 4)`.

This splits `Lemoine.lemoine_conjecture_extension.R1.H2` cleanly into two residue-class branches:
- `H1`: `1009 ≤ n` with `n % 4 = 1` and `p % 4 = 3`;
- `H2`: `1011 ≤ n` with `n % 4 = 3` and `p % 4 = 1`.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_extension_R1_H2_R1

/-- Residue class `n ≡ 1 (mod 4)` (`1009 ≤ n`), with forced `p ≡ 3 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1009 ≤ n → n % 4 = 1 →
    ∃ (p q r s a b : ℕ), Lemoine.OddPrime p ∧ Lemoine.OddPrime q ∧ Lemoine.OddPrime r ∧ Lemoine.OddPrime s ∧
      p % 4 = 3 ∧ p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

/-- Residue class `n ≡ 3 (mod 4)` (`1011 ≤ n`), with forced `p ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1011 ≤ n → n % 4 = 3 →
    ∃ (p q r s a b : ℕ), Lemoine.OddPrime p ∧ Lemoine.OddPrime q ∧ Lemoine.OddPrime r ∧ Lemoine.OddPrime s ∧
      p % 4 = 1 ∧ p + 2 * q = n ∧ 2 + p * q = 2 ^ a + r ∧ 2 * p + q = 2 ^ b + s

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_extension_R1.H2 := by
  intro h1 h2 n _ hodd h1008
  obtain ⟨k, rfl⟩ := hodd
  have hmod : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
  rcases hmod with h1m | h3m
  · obtain ⟨p, q, r, s, a, b, hp, hq, hr, hs, _, heq1, heq2, heq3⟩ := h1 (2 * k + 1) (by omega) h1m
    exact ⟨p, q, r, s, a, b, hp, hq, hr, hs, heq1, heq2, heq3⟩
  · obtain ⟨p, q, r, s, a, b, hp, hq, hr, hs, _, heq1, heq2, heq3⟩ := h2 (2 * k + 1) (by omega) h3m
    exact ⟨p, q, r, s, a, b, hp, hq, hr, hs, heq1, heq2, heq3⟩

end OMA.R_Lemoine_lemoine_conjecture_extension_R1_H2_R1
