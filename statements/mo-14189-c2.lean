-- corrects: mo-14189
import Mathlib

namespace OMA.S_mo_14189_c2

/-!
MathOverflow 14189, Kevin Buzzard. Can all three constants be chosen
independently without changing the theory of motivic L-functions?

A negative answer needs just one law of the theory. We test exact Artin
inductivity of the archimedean L-factor from ℂ to ℝ. Already the single
type (0,0) occurs for the unit motive over an imaginary quadratic field.
Its induction is the permutation representation on the two embeddings.
The criterion below also treats arbitrary finite Hodge data, listing each
complex Hodge line with repetition according to its multiplicity.

For a line of type (p,q), induction adds a conjugate line of type (q,p).
When p ≠ q these form one real Hodge pair. When p = q the two lines
have the same type and complex conjugation exchanges them. The real
factors with shifts 0 and 1 count the eigenspaces for (-1)^p and its
negative respectively. We use Deligne's standard Gamma factors.
-/

noncomputable def swapMultiplicity (e : ℂ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace
    (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap e)

noncomputable def complexL (c : ℂ) (s : ℂ) (h : ℤ × ℤ) : ℂ :=
  c * Complex.Gammaℂ (s - (min h.1 h.2 : ℤ))

noncomputable def inducedRealL (a b c : ℂ) (s : ℂ) (h : ℤ × ℤ) : ℂ :=
  if h.1 = h.2 then
    let z := s - h.1
    let e := if Even h.1 then (1 : ℂ) else -1
    (a * Complex.Gammaℝ z) ^ swapMultiplicity e *
      (b * Complex.Gammaℝ (z + 1)) ^ swapMultiplicity (-e)
  else
    c * Complex.Gammaℂ (s - (min h.1 h.2 : ℤ))

noncomputable def respectsInduction (a b c : ℂ) : Prop :=
  ∀ (H : List (ℤ × ℤ)) (s : ℂ),
    (H.map (inducedRealL a b c s)).prod = (H.map (complexL c s)).prod

/-- Exact induction imposes a relation on the three normalizations.
This criterion concerns induction alone, without asserting that every
compatible triple preserves all other identities of motivic L-functions. -/
theorem main :
    (∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      (respectsInduction a b c ↔ c = a * b)) ∧
    ¬ (∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 → respectsInduction a b c) := by sorry

end OMA.S_mo_14189_c2
