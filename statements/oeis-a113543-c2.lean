-- corrects: oeis-a113543
import Mathlib

/-!
# A113543: Numbers both squarefree and triangle-free

Source: https://oeis.org/A113543
Credit: @Barry-Wuu, @yhay81

The OEIS comment states the cardinality identity:
  "The cardinality (count, enumeration) of these through n equals
   n - card{squarefree numbers <= n} - card{trianglefree numbers <= n}
   + card{numbers <= n which are both square and triangular}"
where "these" are the positive integers in A113543 (both squarefree and triangle-free),
squarefree numbers are A005117, triangle-free numbers are A112886 (positive integers with
no triangular divisor greater than 1), and square-triangular numbers are A001110.

The parent statement `oeis-a113543` defined `countUpTo` over `Finset.range (n + 1)`
(including `0` despite its own comment saying `1..n`) and used truncated `ℕ` subtraction,
allowing a vacuous disproof at `n = 0`. This corrected edition `oeis-a113543-c2` defines
`countUpTo` over `Finset.Icc 1 n` and states the identity in `ℤ` for all `n ≥ 1`.

`main` states the OEIS comment's claimed cardinality identity for all `n ≥ 1`.

Not covered: the complexity-theoretic conjecture in the comments about polynomial-time
recognition of A113543.
-/

namespace OMA.S_oeis_a113543_c2

noncomputable section

/-- A triangular number: `n = a * (a + 1) / 2` for some `a : ℕ`. -/
def IsTriangular (n : ℕ) : Prop := ∃ a : ℕ, n = a * (a + 1) / 2

instance : DecidablePred IsTriangular := fun n => Classical.propDecidable (IsTriangular n)

/-- A number is triangle-free if it has no triangular divisor greater than 1 (A112886). -/
def TriangleFree (n : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ n → 1 < d → ¬ IsTriangular d

instance : DecidablePred TriangleFree := fun n => Classical.propDecidable (TriangleFree n)

/-- A perfect square: `n = b ^ 2` for some `b : ℕ`. -/
def IsSquareNat (n : ℕ) : Prop := ∃ b : ℕ, n = b ^ 2

instance : DecidablePred IsSquareNat := fun n => Classical.propDecidable (IsSquareNat n)

/-- A square-triangular number is both a square and a triangular number (A001110). -/
def SquareTriangular (n : ℕ) : Prop := IsSquareNat n ∧ IsTriangular n

instance : DecidablePred SquareTriangular := fun n => Classical.propDecidable (SquareTriangular n)

/-- A113543: numbers that are both squarefree and triangle-free. -/
def IsA113543 (n : ℕ) : Prop := Squarefree n ∧ TriangleFree n

instance : DecidablePred IsA113543 := fun n => Classical.propDecidable (IsA113543 n)

/-- Count of positive integers in `1..n` satisfying `p`. -/
def countUpTo (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter p).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    (countUpTo IsA113543 n : ℤ) =
      (n : ℤ) - (countUpTo (fun m : ℕ => Squarefree m) n : ℤ)
        - (countUpTo (fun m : ℕ => TriangleFree m) n : ℤ)
        + (countUpTo SquareTriangular n : ℤ) := by
  sorry

end

end OMA.S_oeis_a113543_c2
