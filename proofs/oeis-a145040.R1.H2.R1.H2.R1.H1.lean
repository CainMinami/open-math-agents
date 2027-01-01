import OMAReductions.R_oeis_a145040_R1_H2_R1_H2_R1

/-!
Proof written by Claude Code (Claude Opus) agents.

For 301 < n ≤ 602 and n ≠ 521 the congruence 5 ^ M (n - 1) ≡ 1 [MOD M n] fails. This is checked
in the kernel with a square-and-multiply loop `pw`, proved equal to the power modulo M n. Since
M (n - 1) = 2 ^ (n - 1) - 1, the loop runs n - 1 squarings. For n = 521 the conclusion holds:
521 is prime, 2 ^ 521 - 1 is prime by the Lucas-Lehmer test, and 2 ^ 521 - 1 ≡ 31 [MOD 120].
-/

namespace A145040Mid

/-- `pw m k a x` multiplies `a` by `x, x^2, x^4, ..., x^(2^(k-1))`, reducing mod `m`. -/
def pw (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, x => pw m k (a * x % m) (x * x % m)

theorem pw_spec (m : ℕ) : ∀ k a x : ℕ, pw m k a x ≡ a * x ^ (2 ^ k - 1) [MOD m] := by
  intro k
  induction k with
  | zero => intro a x; simp [pw, Nat.ModEq]
  | succ k ih =>
    intro a x
    have h1 := ih (a * x % m) (x * x % m)
    have h2 : a * x % m * (x * x % m) ^ (2 ^ k - 1) ≡ a * x * (x * x) ^ (2 ^ k - 1) [MOD m] :=
      Nat.ModEq.mul (Nat.mod_modEq _ _) (Nat.ModEq.pow _ (Nat.mod_modEq _ _))
    have h3 : a * x * (x * x) ^ (2 ^ k - 1) = a * x ^ (2 ^ (k + 1) - 1) := by
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have he : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
      rw [he, pow_succ, pow_mul, sq]
      ring
    show pw m k (a * x % m) (x * x % m) ≡ _ [MOD m]
    exact h1.trans (h3 ▸ h2)

theorem chk : ∀ n < 603, 301 < n → n ≠ 521 →
    (pw (2 ^ n - 1) (n - 1) 1 5 % (2 ^ n - 1) != 1 % (2 ^ n - 1)) = true := by
  decide +kernel

theorem m521 : (2 ^ 521 - 1).Prime := by
  exact lucas_lehmer_sufficiency 521 (by norm_num) (by norm_num)

end A145040Mid

open A145040Mid OMA.S_oeis_a145040 in
theorem OMA.solution : OMA.R_oeis_a145040_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  by_cases h521 : n = 521
  · subst h521
    refine ⟨by norm_num, m521, ?_⟩
    decide +kernel
  · exfalso
    have hc := chk n (by omega) hlo h521
    have hs := pw_spec (2 ^ n - 1) (n - 1) 1 5
    rw [one_mul] at hs
    unfold M at hmod
    unfold Nat.ModEq at hs hmod
    rw [hs, hmod] at hc
    simp at hc
