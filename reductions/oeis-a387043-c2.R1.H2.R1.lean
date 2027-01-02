import OMAReductions.R_oeis_a387043_c2_R1

/-!
Structural split of `oeis-a387043-c2.R1.H2` on the first four prime triples `k ∈ {1, 2, 3, 4}`.

The sums `prime k + prime (k + 1) + prime (k + 2)` for `k = 1, 2, 3, 4` are `10, 15, 23, 31`.
`H1` is the case where `2n - s` is prime for one of these sums `s`; then `(2n - s, k)` is a witness.
It is proved below as `H1_holds`. `H2` is the open remainder, where all four are composite.
-/

namespace OMA.R_oeis_a387043_c2_R1_H2_R1

open OMA.S_oeis_a387043_c2

private theorem pk {k q : ℕ} (hq : q.Prime) (hc : Nat.count Nat.Prime q = k - 1) :
    prime k = q := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hq

private theorem q1 : prime 1 = 2 := pk (by norm_num) (by decide)
private theorem q2 : prime 2 = 3 := pk (by norm_num) (by decide)
private theorem q3 : prime 3 = 5 := pk (by norm_num) (by decide)
private theorem q4 : prime 4 = 7 := pk (by norm_num) (by decide)
private theorem q5 : prime 5 = 11 := pk (by norm_num) (by decide)
private theorem q6 : prime 6 = 13 := pk (by norm_num) (by decide)

def H1 : Prop :=
  ∀ n : ℕ, 300 < n →
    ((2 * n - 10).Prime ∨ (2 * n - 15).Prime ∨ (2 * n - 23).Prime ∨ (2 * n - 31).Prime) →
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ 2 * n = p + prime k + prime (k + 1) + prime (k + 2)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    ¬ (2 * n - 10).Prime → ¬ (2 * n - 15).Prime → ¬ (2 * n - 23).Prime → ¬ (2 * n - 31).Prime →
    ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ 2 * n = p + prime k + prime (k + 1) + prime (k + 2)

theorem H1_holds : H1 := by
  intro n hn h
  rcases h with h | h | h | h
  · exact ⟨_, 1, h, le_refl 1, by rw [q1, q2, q3]; omega⟩
  · exact ⟨_, 2, h, by norm_num, by rw [q2, q3, q4]; omega⟩
  · exact ⟨_, 3, h, by norm_num, by rw [q3, q4, q5]; omega⟩
  · exact ⟨_, 4, h, by norm_num, by rw [q4, q5, q6]; omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a387043_c2_R1.H2 := by
  intro h1 h2 n hn
  by_cases a : (2 * n - 10).Prime
  · exact h1 n hn (Or.inl a)
  by_cases b : (2 * n - 15).Prime
  · exact h1 n hn (Or.inr (Or.inl b))
  by_cases c : (2 * n - 23).Prime
  · exact h1 n hn (Or.inr (Or.inr (Or.inl c)))
  by_cases d : (2 * n - 31).Prime
  · exact h1 n hn (Or.inr (Or.inr (Or.inr d)))
  exact h2 n hn a b c d

end OMA.R_oeis_a387043_c2_R1_H2_R1
