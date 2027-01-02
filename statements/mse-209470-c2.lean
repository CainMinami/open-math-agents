-- corrects: mse-209470
import Mathlib

/-!
Asymptotic FLT implies FLT using the ABC conjecture,
https://math.stackexchange.com/questions/209470
Credit: @pankajarm
`ABCOn T` is the ABC inequality, with an unspecified constant N(ε) for each ε > 0, for the triples in the set T.
Part 1: the ABC conjecture leaves only finitely many coprime positive solutions (x, y, z, n) of x^n + y^n = z^n with
n ≥ 4, counted over all n ≥ 4 together (the page only has the bound on n for each solution).
Part 2: the inequality cannot see finitely many triples: for every set T and every finite set F, it holds on T ∪ F
exactly when it holds on T. So the ABC inequality as stated, used on its own, has the same content whether or not the
finitely many possible exceptions of Part 1 are present; an explicit N(ε) is what is missing.
This is a partial answer of the explaining kind. It does not prove that no derivation of FLT from ABC by other means
exists, and the exponent n = 3 is not covered in Part 1.
-/

namespace OMA.S_mse_209470_c2

/-- The product of the distinct primes dividing `m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The ABC inequality, with a non-explicit constant for each `ε`, on a set `T` of triples. -/
def ABCOn (T : Set (ℕ × ℕ × ℕ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 0 < N ∧ ∀ a b c : ℕ, (a, b, c) ∈ T →
    (c : ℝ) ≤ N * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- All coprime positive triples with `a + b = c`; `ABCOn abcTriples` is the ABC conjecture. -/
def abcTriples : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ 0 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 + t.2.1 = t.2.2}

/-- Coprime positive solutions `(x, y, z, n)` of the Fermat equation with `n ≥ 4`. -/
def fermatSolutions : Set (ℕ × ℕ × ℕ × ℕ) :=
  {s | 0 < s.1 ∧ 0 < s.2.1 ∧ Nat.Coprime s.1 s.2.1 ∧ 4 ≤ s.2.2.2 ∧
    s.1 ^ s.2.2.2 + s.2.1 ^ s.2.2.2 = s.2.2.1 ^ s.2.2.2}

theorem main :
    (ABCOn abcTriples → fermatSolutions.Finite) ∧
    (∀ T F : Set (ℕ × ℕ × ℕ), F.Finite → (ABCOn (T ∪ F) ↔ ABCOn T)) := by sorry

end OMA.S_mse_209470_c2
