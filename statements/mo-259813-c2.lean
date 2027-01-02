-- corrects: mo-259813
import Mathlib

/-!
MathOverflow 259813. The weight estimate works for any center c, in particular
the mean eigenvalue of A. Pinching B along the eigenspaces of A preserves
the ratio exactly, with a Frobenius error bound for every positive lower
bound g on the gaps between distinct eigenvalues. Repeated eigenvalues
are allowed, and for scalar A every positive g works.
-/

open Matrix Unitary

namespace OMA.S_mo_259813_c2

noncomputable def frobSq {n : Type} [Fintype n] (X : Matrix n n ℝ) : ℝ :=
  ∑ i, ∑ j, (X i j) ^ 2

theorem main : ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    (A B : Matrix n n ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (_hAn : ∀ i j, 0 ≤ A i j) (_hBn : ∀ i j, 0 ≤ B i j),
    let U := hB.isHermitian.eigenvectorUnitary
    let w := fun i => (conjStarAlgAut ℝ _ (star U) A) i i / A.trace
    let a := hA.isHermitian.eigenvalues
    let b := hB.isHermitian.eigenvalues
    let r := (A * B).trace / A.trace
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ r = ∑ i, w i * b i ∧
    (∑ i, A i i * B i i) / A.trace ≤ r ∧
    (∀ c : ℝ, (∑ i, (w i - c / A.trace) ^ 2) ≤
        frobSq (A - c • 1) / A.trace ^ 2 ∧
      (r - c / A.trace * ∑ i, b i) ^ 2 ≤
        frobSq (A - c • 1) / A.trace ^ 2 * ∑ i, b i ^ 2) ∧
    ∃ B' : Matrix n n ℝ, B'.PosDef ∧ A * B' = B' * A ∧
      (A * B').trace / A.trace = r ∧
      ∀ g : ℝ, 0 < g → (∀ i j, a i ≠ a j → g ≤ |a i - a j|) →
        g ^ 2 * frobSq (B - B') ≤ frobSq (A * B - B * A) := by sorry

end OMA.S_mo_259813_c2
