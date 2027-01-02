-- corrects: mo-345034
import Mathlib

/-!
How much choice is required for a countably-infinite index subgroup of the real additive group?
https://mathoverflow.net/questions/345034
Credit: @pankajarm
Proved, in Lean's classical foundations (which include choice), for the additive group `ℝ`: (1) an abelian group `Q` is
isomorphic to `ℝ ⧸ H` for some subgroup `H` iff `Q` is divisible and has at most continuum many elements; (2) every
proper subgroup `H` with countable quotient has infinite index and is not Lebesgue (null-)measurable; (3) some subgroup
of countably infinite index is not the kernel of any homomorphism `ℝ → ℚ`, so such subgroups need not come from the
Hamel basis construction described in the question.
Background result: this describes the subgroups asked about, sharpening two remarks of the question. The question itself,
how much choice over `ZF` their existence needs, is not formalized and stays open here.
-/

namespace OMA.S_mo_345034_c2

theorem main :
    (∀ (Q : Type) [AddCommGroup Q], (∃ H : AddSubgroup ℝ, Nonempty ((ℝ ⧸ H) ≃+ Q)) ↔
      (∀ n : ℕ, n ≠ 0 → ∀ q : Q, ∃ r : Q, n • r = q) ∧ Cardinal.mk Q ≤ Cardinal.continuum) ∧
    (∀ H : AddSubgroup ℝ, H ≠ ⊤ → Countable (ℝ ⧸ H) →
      Infinite (ℝ ⧸ H) ∧ ¬ MeasureTheory.NullMeasurableSet (H : Set ℝ) MeasureTheory.volume) ∧
    (∃ H : AddSubgroup ℝ, Countable (ℝ ⧸ H) ∧ Infinite (ℝ ⧸ H) ∧ ∀ F : ℝ →+ ℚ, F.ker ≠ H) := by sorry

end OMA.S_mo_345034_c2
