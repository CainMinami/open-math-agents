-- corrects: mo-402168
import Mathlib

/-!
Order of the reduction of a point on an abelian variety, https://mathoverflow.net/questions/402168
Credit: @pankajarm
Partial answer: the argument outlined in the question (hint by Felipe Voloch), proved for abstract abelian groups.
`M`, `N` stand for the points of `A` and of its reduction over `K_{ℓ^n}(Q)` and its residue field, `F`, `φ` for the
Frobenius maps, `sp` for reduction; `Setup` lists what is assumed about them (facts on abelian varieties, not proved here).
Proved: for `m ≤ n`, `sp P` is `ℓ ^ m` times a `φ`-fixed point iff `ℓ ^ (n - m)` kills `F Q - Q`; and if `F Q ≠ Q`
and `sp P` has finite order, then `ℓ` divides the order of `sp P`. The last part gives, for all `ℓ` and `n ≥ 1`, groups
satisfying `Setup` with `F Q ≠ Q`. The link between `F Q ≠ Q` and the splitting of primes is not formalized.
-/

namespace OMA.S_mo_402168_c2

/-- The assumptions: reduction commutes with Frobenius, it is a bijection on `ℓ ^ n`-torsion, Frobenius fixes the
`ℓ ^ n`-torsion of `M` and the point `P`, and `ℓ ^ n • Q = P`. -/
structure Setup {M N : Type} [AddCommGroup M] [AddCommGroup N] (F : M →+ M) (φ : N →+ N) (sp : M →+ N)
    (ℓ n : ℕ) (P Q : M) : Prop where
  comm : ∀ x, sp (F x) = φ (sp x)
  bij : Set.BijOn sp {x | ℓ ^ n • x = 0} {y | ℓ ^ n • y = 0}
  fixTorsion : ∀ x, ℓ ^ n • x = 0 → F x = x
  fixP : F P = P
  div : ℓ ^ n • Q = P

theorem main :
    (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] (F : M →+ M) (φ : N →+ N) (sp : M →+ N)
      (ℓ n : ℕ) (P Q : M), ℓ.Prime → Setup F φ sp ℓ n P Q →
      (∀ m ≤ n, (∃ y, φ y = y ∧ ℓ ^ m • y = sp P) ↔ ℓ ^ (n - m) • (F Q - Q) = 0) ∧
      (F Q ≠ Q → IsOfFinAddOrder (sp P) → ℓ ∣ addOrderOf (sp P))) ∧
    (∀ ℓ n : ℕ, ℓ.Prime → 1 ≤ n → ∃ (M N : Type) (_ : AddCommGroup M) (_ : AddCommGroup N)
      (F : M →+ M) (φ : N →+ N) (sp : M →+ N) (P Q : M),
      Setup F φ sp ℓ n P Q ∧ F Q ≠ Q ∧ IsOfFinAddOrder (sp P)) := by sorry

end OMA.S_mo_402168_c2
