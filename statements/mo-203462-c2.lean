-- corrects: mo-203462
import Mathlib

/-!
# Mixed interpolation for plane curves

The point-set conjecture in https://mathoverflow.net/questions/203462.
In degree d we may take binom(d+2,2) - 3n general points, or any smaller
number, when 1 ≤ n < d. The same general tuple works for *every* choice
of n further distinct projective points.

We exhibit a nonempty Zariski open condition on homogeneous representatives
of the general points, specified by nonvanishing of a single polynomial.
The rows of the evaluation matrix are indexed by all degree d monomials.
Independence of its columns is exactly independence of the imposed conditions.
Rescaling a representative by a nonzero scalar rescales its column by the
d-th power of that scalar.
-/

namespace OMA.S_mo_203462_c2

def configuration {K ι : Type} [Field K] (p : ι → Fin 3 → K) : Prop :=
  (∀ i, p i ≠ 0) ∧ (∀ i j, i ≠ j → ∀ c : K, p i ≠ c • p j)

noncomputable def veronese {K : Type} [Field K] (d : ℕ) (p : Fin 3 → K)
    (s : Sym (Fin 3) d) : K :=
  ∏ j : Fin 3, p j ^ (s : Multiset (Fin 3)).count j

theorem main : ∀ (K : Type) [Field K] [CharZero K] (d n m : ℕ),
    1 ≤ n → n < d → m + 3 * n ≤ (d + 2).choose 2 →
    ∃ F : MvPolynomial (Fin m × Fin 3) ℚ,
      (∃ z : Fin m → Fin 3 → K, MvPolynomial.aeval (Function.uncurry z) F ≠ 0) ∧
      ∀ z : Fin m → Fin 3 → K, MvPolynomial.aeval (Function.uncurry z) F ≠ 0 →
        configuration z ∧
        ∀ w : Fin n → Fin 3 → K, configuration (Sum.elim z w) →
          LinearIndependent K (fun i => veronese d (Sum.elim z w i)) := by
  sorry

end OMA.S_mo_203462_c2
