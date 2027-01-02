import OMAStatements.S_wp_values_of_g_k_and_g_k_in_waring_s_problem
import Mathlib

/-!
# Reduction: elementary values versus the deep part of the Waring table

The statement is a conjunction of many separate claims. H1 collects the ones that need no
existence theorem: the exponents one and two (Lagrange's four squares and the residue `7` modulo
`8`) and the comparison `G k ≤ g k`, which holds even when no finite number of powers suffices,
because `sInf` of the empty set is `0`. H2 collects the remaining values and bounds. Each of them
needs the Hilbert-Waring theorem (otherwise `g k` or `G k` is `0`) or deeper results.
-/

namespace OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1

open OMA.S_wp_values_of_g_k_and_g_k_in_waring_s_problem

/-- The elementary part: exponents one and two, and `G k ≤ g k`. -/
def H1 : Prop :=
  g 1 = 1 ∧ g 2 = 4 ∧ G 1 = 1 ∧ G 2 = 4 ∧ (∀ k, G k ≤ g k)

/-- The remaining values and bounds of the table. -/
def H2 : Prop :=
    g 3 = 9 ∧ g 4 = 19 ∧ g 5 = 37 ∧ g 6 = 73 ∧ g 7 = 143 ∧
    (∀ k ≥ 1, 2 ^ k + q k - 2 ≤ g k) ∧
    (∀ k, q k + r k ≤ 2 ^ k → g k = 2 ^ k + q k - 2) ∧
    (∀ k, q k + r k > 2 ^ k → q k * d k + q k + d k = 2 ^ k → g k = 2 ^ k + q k + d k - 2) ∧
    (∀ k, q k + r k > 2 ^ k → q k * d k + q k + d k > 2 ^ k → g k = 2 ^ k + q k + d k - 3) ∧
    G 4 = 16 ∧
    (∀ r ≥ 2, 2 ^ (r + 2) ≤ G (2 ^ r)) ∧
    (∀ r, 2 ^ (r + 2) ≤ G (3 * 2 ^ r)) ∧
    (∀ p r, Nat.Prime p → 2 < p → p ^ (r + 1) ≤ G (p ^ r * (p - 1))) ∧
    (∀ p r, Nat.Prime p → 2 < p → (p ^ (r + 1) - 1) / 2 ≤ G (p ^ r * ((p - 1) / 2))) ∧
    (∀ k ≥ 2, k + 1 ≤ G k) ∧
    (4 ≤ G 3 ∧ G 3 ≤ 7) ∧ (6 ≤ G 5 ∧ G 5 ≤ 17) ∧ (9 ≤ G 6 ∧ G 6 ≤ 24) ∧
    (8 ≤ G 7 ∧ G 7 ≤ 33) ∧ (32 ≤ G 8 ∧ G 8 ≤ 42) ∧ (13 ≤ G 9 ∧ G 9 ≤ 50) ∧
    (12 ≤ G 10 ∧ G 10 ≤ 59) ∧ (12 ≤ G 11 ∧ G 11 ≤ 67) ∧ (16 ≤ G 12 ∧ G 12 ≤ 76) ∧
    (14 ≤ G 13 ∧ G 13 ≤ 84) ∧ (15 ≤ G 14 ∧ G 14 ≤ 92) ∧ (16 ≤ G 15 ∧ G 15 ≤ 100) ∧
    (64 ≤ G 16 ∧ G 16 ≤ 109) ∧ (18 ≤ G 17 ∧ G 17 ≤ 117) ∧ (27 ≤ G 18 ∧ G 18 ≤ 125) ∧
    (20 ≤ G 19 ∧ G 19 ≤ 134) ∧ (25 ≤ G 20 ∧ G 20 ≤ 142)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_values_of_g_k_and_g_k_in_waring_s_problem.main := by
  intro h1 h2
  obtain ⟨a1, a2, a12, a13, a15⟩ := h1
  obtain ⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a14, a16, a17, a18, a19, a20, rest⟩ := h2
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, rest⟩

end OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1
