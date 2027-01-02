import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1

/-!
# Strict monotonicity, residue disjointness, and finite-prefix vs asymptotic split for Antihydra (`H1`)

Refines `OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1.H1` by proving
unconditionally for the Antihydra sequence `a 0 = 8`, `a (n + 1) = 3 * a n / 2`:
1. `∀ n, 8 ≤ a n` and strict growth `∀ n, a n < a (n + 1)`.
2. Every index `i` satisfies `¬ (a i % 4 = 0 ∧ a i % 8 = 2)` (disjointness of the even-even and
   even-odd-even credit classes).
3. Splits the lower credit bound for `n > 100000` into:
   * `H1`: Finite verification window `100000 < n ≤ 1000000`.
   * `H2`: Asymptotic credit regime `1000000 < n`.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H1_R1

private lemma antihydra_ge_eight_and_strictMono {a : ℕ → ℕ} (ha0 : a 0 = 8)
    (harec : ∀ n, a (n + 1) = 3 * a n / 2) :
    (∀ n, 8 ≤ a n) ∧ (∀ n, a n < a (n + 1)) := by
  have hge : ∀ n, 8 ≤ a n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      rw [harec n]
      omega
  refine ⟨hge, fun n => ?_⟩
  have hn := hge n
  rw [harec n]
  omega

private lemma antihydra_credit_disjoint (a : ℕ → ℕ) (i : ℕ) :
    ¬ (a i % 4 = 0 ∧ a i % 8 = 2) := by
  omega

/-- Finite verification window `100000 < n ≤ 1000000` for the Antihydra combined credit bound. -/
def H1 : Prop :=
  ∀ (a : Nat → Nat), a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    (∀ n, 8 ≤ a n) → (∀ n, a n < a (n + 1)) →
    (∀ i, ¬ (a i % 4 = 0 ∧ a i % 8 = 2)) →
    ∀ n, 100000 < n → n ≤ 1000000 →
      n ≤ 4 * (2 * (List.range (n - 1)).countP (fun i => a i % 4 == 0) +
        (List.range (n - 2)).countP (fun i => a i % 8 == 2))

/-- Asymptotic regime `1000000 < n` for the Antihydra combined credit bound. -/
def H2 : Prop :=
  ∀ (a : Nat → Nat), a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    (∀ n, 8 ≤ a n) → (∀ n, a n < a (n + 1)) →
    (∀ i, ¬ (a i % 4 = 0 ∧ a i % 8 = 2)) →
    ∀ n, 1000000 < n →
      n ≤ 4 * (2 * (List.range (n - 1)).countP (fun i => a i % 4 == 0) +
        (List.range (n - 2)).countP (fun i => a i % 8 == 2))

theorem main : H1 → H2 →
    OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1.H1 := by
  intro hfin hasym a ha0 harec n hn
  obtain ⟨hge, hmono⟩ := antihydra_ge_eight_and_strictMono ha0 harec
  by_cases hle : n ≤ 1000000
  · exact hfin a ha0 harec hge hmono (antihydra_credit_disjoint a) n hn hle
  · exact hasym a ha0 harec hge hmono (antihydra_credit_disjoint a) n (by omega)

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H1_R1
