-- corrects: mo-286503
import Mathlib

/-!
For a chosen Laurent expansion of the valued completion, fix the expansions Bᵢ
of a rational-function basis and let X₀ be the actual expansion of x.
Membership is detected by finite linear systems over F. A single degree bound
must work on every finite set of indices, but the solutions may vary.

For X₀ = t the columns are ordinary shifts of f and the Bᵢ. For X₀ = t^e
they are shifts by multiples of e, with the same unknowns in every residue
class. Using X₀ itself also accommodates ramified expansions with a unit
factor. No monomial form is inferred from ramification alone.
-/

namespace OMA.S_mo_286503_c2
open Polynomial UniformSpace

theorem main : ∀ (F k Γ E : Type) [Field F] [Field k]
    [LinearOrderedCommGroupWithZero Γ] [v : Valued k Γ]
    [Algebra (RatFunc F) k] [FiniteDimensional (RatFunc F) k]
    [Field E] [Algebra F E] [FiniteDimensional F E]
    (ι : Type) [Fintype ι] (b : Module.Basis ι (RatFunc F) k)
    (L : Completion k ≃+* LaurentSeries E),
    let j := L.toRingHom.comp (Completion.coeRingHom : k →+* Completion k)
    let r := j.comp (algebraMap (RatFunc F) k)
    (∀ a : F, a ≠ 0 → v.v (algebraMap (RatFunc F) k (algebraMap F (RatFunc F) a)) = 1) →
    (∀ a : F, r (algebraMap F (RatFunc F) a) = algebraMap F (LaurentSeries E) a) →
    ∀ f : LaurentSeries E, (∃ z : k, j z = f) ↔
      ∃ d : ℕ, ∀ S : Finset ℤ, ∃ q : degreeLT F d, q ≠ 0 ∧
        ∃ p : ι → degreeLT F d, ∀ n ∈ S,
          (aeval (r RatFunc.X) (q : F[X]) * f -
            ∑ i, aeval (r RatFunc.X) (p i : F[X]) * j (b i)).coeff n = 0 := by sorry

end OMA.S_mo_286503_c2
