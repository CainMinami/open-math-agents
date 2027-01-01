import OMAReductions.R_oeis_a362006_R2
import Mathlib

/-!
For H1 of #427695 by @winsid96, only test the two consecutive
degrees 3n and 3n+1. After the first carry test, a half-term
margin propagates by the recurrence using only natural numbers.

Source https://oeis.org/A362006, second conjecture of Luca Onnis.
Statement by @bear20252026. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a362006_R2_H1_R1

private lemma first_step (n k : ℕ) (P : ℕ → ℕ)
    (step : P (k+1) = (k+1) * P k + n ^ (k+1))
    (h : (k+1) * (P k % k.factorial) + n ^ (k+1) < (k+1).factorial) :
    P (k+1) / (k+1).factorial = P k / k.factorial := by
  have eq : P (k+1) = (k+1) * (P k % k.factorial) + n ^ (k+1) +
      (k+1).factorial * (P k / k.factorial) := by
    rw [step, Nat.factorial_succ]
    calc
      _ = (k+1) * (P k % k.factorial + k.factorial * (P k / k.factorial)) +
          n ^ (k+1) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [eq, Nat.add_mul_div_left _ _ (Nat.factorial_pos _), Nat.div_eq_of_lt h, zero_add]

private lemma stable_after (n m : ℕ) (P : ℕ → ℕ)
    (step : ∀ k, P (k+1) = (k+1) * P k + n ^ (k+1)) (hm : 3*n ≤ m)
    (gap : 2 * (P m % m.factorial) + n ^ m < 2 * m.factorial)
    (k : ℕ) (hk : m ≤ k) : P k / k.factorial = P m / m.factorial := by
  let q := P m / m.factorial
  have bounds : q * k.factorial ≤ P k ∧
      2 * P k + n ^ k < 2 * ((q+1) * k.factorial) := by
    induction k, hk using Nat.le_induction with
    | base =>
      have e : P m % m.factorial + m.factorial * q = P m := Nat.mod_add_div _ _
      constructor <;> nlinarith only [gap, e, Nat.zero_le (P m % m.factorial)]
    | succ k hk ih =>
      rw [step, Nat.factorial_succ, pow_succ]
      constructor
      · have lo := Nat.mul_le_mul_left (k+1) ih.1
        nlinarith only [lo, Nat.zero_le (n ^ k * n)]
      · have hi := Nat.mul_lt_mul_of_pos_left ih.2 (Nat.succ_pos k)
        have tail := Nat.mul_le_mul_left (n^k) (show 3*n ≤ k+1 by omega)
        nlinarith only [hi, tail]
  change P k / k.factorial = q
  apply Nat.le_antisymm
  · have hlt : P k / k.factorial < q + 1 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.factorial_pos _)).mpr
      nlinarith only [bounds.2, Nat.zero_le (n ^ k)]
    omega
  · apply (Nat.le_div_iff_mul_le (Nat.factorial_pos _)).mpr
    exact bounds.1

/-- Adding the first term after 3n produces no integer carry. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : ℕ → ℕ), P 0 = 1 →
    (∀ k, P (k + 1) = (k + 1) * P k + n ^ (k + 1)) →
    (3*n+1) * (P (3*n) % (3*n).factorial) + n ^ (3*n+1) < (3*n+1).factorial

/-- Clearance at the next degree, without using any higher numerator. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : ℕ → ℕ), P 0 = 1 →
    (∀ k, P (k + 1) = (k + 1) * P k + n ^ (k + 1)) →
    2 * (P (3*n+1) % (3*n+1).factorial) + n ^ (3*n+1) < 2 * (3*n+1).factorial

theorem main : H1 → H2 → OMA.R_oeis_a362006_R2.H1 := by
  intro hc hg n P h0 step
  by_cases hn : n = 0
  · subst n
    rfl
  have hm : 3*n+1 ≤ 10*n*n := by
    have hn' : 1 ≤ n := by omega
    nlinarith
  exact (stable_after n (3*n+1) P step (by omega) (hg n P h0 step) _ hm).trans
    (first_step n (3*n) P (step _) (hc n P h0 step))

end OMA.R_oeis_a362006_R2_H1_R1
