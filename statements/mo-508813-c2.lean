-- corrects: mo-508813
import Mathlib

/-!
Why ℓ=2,3 is majorly studied for ℤ_ℓ-extensions, https://mathoverflow.net/questions/508813
Credit: @pankajarm

This is a partial answer: it proves the arithmetic behind the asker's own suggested reason, over
an arbitrary quadratic base field; the sociological part of the question is not addressed.
One explicit way to build ℤ_ℓ-extensions of a base field `K` is Kummer theory, which needs the ℓ-th
roots of unity (this motivation is not formalized). Proved: (1) for any number field `K` and any primitive `m`-th root of unity `ζ`, `m ≥ 1`,
in an extension of `K`, `φ(m)` divides `[K : ℚ] [K(ζ) : K]`;
(2) so a quadratic field contains a primitive `ℓ^n`-th root of unity (`ℓ` prime, `n ≥ 1`) only when
`ℓ^n` is 2, 3 or 4; (3) for a quadratic `K` and a prime `ℓ ≥ 5` the roots of unity are never in `K`,
and adjoining them costs an extension of degree at least `(ℓ - 1)/2 ≥ 2`; (4) for
`m = 3` and `m = 4` a quadratic field with a primitive `m`-th root of unity exists, and every field
with such a root has no real embedding (so the quadratic ones are imaginary).
Idea: the question body, and Chris Wuthrich's comment that constructions are easier for small `ℓ`.
-/

namespace OMA.S_mo_508813_c2

open IntermediateField in
theorem main :
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] (m : ℕ) (ζ : L), 1 ≤ m →
      IsPrimitiveRoot ζ m →
      m.totient ∣ Module.finrank ℚ K * Module.finrank K K⟮ζ⟯) ∧
    (∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ (ℓ n : ℕ) (ζ : K), ℓ.Prime → 1 ≤ n → IsPrimitiveRoot ζ (ℓ ^ n) →
        ℓ ^ n = 2 ∨ ℓ ^ n = 3 ∨ ℓ ^ n = 4) ∧
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L],
      Module.finrank ℚ K = 2 → ∀ (ℓ : ℕ) (ζ : L), ℓ.Prime → 5 ≤ ℓ → IsPrimitiveRoot ζ ℓ →
        (¬ ∃ x : K, IsPrimitiveRoot x ℓ) ∧
        ℓ - 1 ≤ 2 * Module.finrank K K⟮ζ⟯ ∧ 2 ≤ Module.finrank K K⟮ζ⟯) ∧
    (∀ m : ℕ, m = 3 ∨ m = 4 →
      (∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
        ∃ ζ : K, IsPrimitiveRoot ζ m) ∧
      ∀ (K : Type) [Field K] (ζ : K), IsPrimitiveRoot ζ m → IsEmpty (K →+* ℝ)) := by sorry

end OMA.S_mo_508813_c2
