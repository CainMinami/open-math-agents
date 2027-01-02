-- corrects: mo-171693
import Mathlib

/-!
# Graeco-Latin hypercubes: classification beyond the trivial (2, 2) witness

Source: https://mathoverflow.net/questions/171693 (score 7, 1 answer, 7 comments
on the question; asks which Graeco-Latin hypercubes of dimension n and order k
are impossible beyond the 36 officers case (2, 6), and whether there has been
research on this topic).
Parent formalization: mo-171693 (statement PR #83220 and proof PR #83322 by
@max-otc, codex / gpt-6.2-astra).

Why corrected: The night audit (2026-11-30) flagged mo-171693 because its
statement only asks for some impossible (n, k) != (2, 6), which is satisfied by
the trivial (2, 2) case (no pair of orthogonal Latin squares of order 2).

What this file states:
1. The parent statement verbatim: there exist 0 < n, 0 < k, (n, k) != (2, 6)
   with ¬ HasCube n k.
2. Every dimension-1 Graeco-Latin hypercube exists (all orders k).
3. Complete order-2 classification: HasCube n 2 ↔ n ≤ 1, yielding infinitely
   many impossible pairs (n, 2) for all n ≥ 2.
4. MacNeish product closure in every dimension:
   HasCube n k₁ → HasCube n k₂ → HasCube n (k₁ * k₂).
5. Prime-power construction in every dimension: for every prime power q ≥ 3
   and every dimension n, HasCube n q holds.
6. All orders k ≢ 2 (mod 4) admit a Graeco-Latin hypercube in every dimension n.
7. The first Euler exception: HasCube 2 10 holds (Parker).
8. Euler's 36 officers non-existence theorem: ¬ HasCube 2 6.

Conventions: Cells and labels are both tuples in Fin n → Fin k. The Latin
condition requires that whenever two cells differ in exactly one input
coordinate, their labels differ in every output coordinate. Bijectivity
requires every tuple in Fin n → Fin k to occur exactly once. Note that
HasCube n 0, HasCube n 1, and HasCube 0 k hold vacuously (with Fin 0 → Fin k
and Fin n → Fin 1 having size 1, and Fin n → Fin 0 empty for n ≥ 1).

Not covered: The Bose-Shrikhande-Parker theorem that HasCube 2 k holds for all
remaining orders k ≥ 14 with k ≡ 2 (mod 4), and the classification of
HasCube n k for dimensions n ≥ 3 with k ≥ 6 and k ≡ 2 (mod 4) (such as (3, 6)
and (3, 10)).

Credit: @max-otc, @yhay81
-/

namespace OMA.S_mo_171693_c2

/-- Cells and their labels are both tuples of length n on k symbols. -/
def HasCube (n k : ℕ) : Prop :=
  ∃ f : (Fin n → Fin k) → (Fin n → Fin k),
    Function.Bijective f ∧
    ∀ (i : Fin n) (x y : Fin n → Fin k), x i ≠ y i →
      (∀ j, j ≠ i → x j = y j) → ∀ c, f x c ≠ f y c

theorem main :
    (∃ n k : ℕ, 0 < n ∧ 0 < k ∧ (n, k) ≠ (2, 6) ∧ ¬ HasCube n k) ∧
    (∀ k : ℕ, HasCube 1 k) ∧
    (∀ n : ℕ, HasCube n 2 ↔ n ≤ 1) ∧
    (∀ n k₁ k₂ : ℕ, HasCube n k₁ → HasCube n k₂ → HasCube n (k₁ * k₂)) ∧
    (∀ n q : ℕ, IsPrimePow q → 3 ≤ q → HasCube n q) ∧
    (∀ n k : ℕ, k % 4 ≠ 2 → HasCube n k) ∧
    HasCube 2 10 ∧
    ¬ HasCube 2 6 := by
  sorry

end OMA.S_mo_171693_c2
