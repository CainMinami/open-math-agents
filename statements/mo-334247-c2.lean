-- corrects: mo-334247
import Mathlib

/-!
Concerning certain Keller maps of `k[x,y]`, https://mathoverflow.net/questions/334247
Credit: @pankajarm
Background result, the monomial case of the asker's classification of `(1,-1)`-homogeneous pairs with scalar
Jacobian, over `k[x,y]` (`X 0 = x`, `X 1 = y`): for nonzero `λ, μ ∈ k` (characteristic zero) and monomials
`U = λ x^a y^b`, `V = μ x^c y^d`, the map `(U, V)` is a Keller map (Jacobian a nonzero constant) if and only if
`(U, V) = (λx, μy)` or `(λy, μx)`. So when `p, q` themselves are monomials, only scaled identity and swap occur.
Keller maps with non-monomial `p, q` (Question 1 proper), the Laurent ring cases and
Question 3 are not covered. The parent gave two
non-identity Keller maps against the asker's guess in Question 1; it contains no classification.
-/

namespace OMA.S_mo_334247_c2

open MvPolynomial

/-- `(p, q)` is a Keller map: its Jacobian is a nonzero constant. -/
def IsKeller {k : Type} [Field k] (p q : MvPolynomial (Fin 2) k) : Prop :=
  ∃ c : k, c ≠ 0 ∧ pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q = C c

theorem main : ∀ (k : Type) [Field k] [CharZero k] (s t : Fin 2 →₀ ℕ) (a b : k), a ≠ 0 → b ≠ 0 →
    (IsKeller (monomial s a) (monomial t b) ↔
      (s = Finsupp.single 0 1 ∧ t = Finsupp.single 1 1) ∨
      (s = Finsupp.single 1 1 ∧ t = Finsupp.single 0 1)) := by sorry

end OMA.S_mo_334247_c2
