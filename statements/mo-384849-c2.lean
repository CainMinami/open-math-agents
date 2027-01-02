-- corrects: mo-384849
import Mathlib

/-!
Elkies' theorem on supersingular primes and inertness, https://mathoverflow.net/questions/384849
Credit: @pankajarm
Background result on the quadratic field side: no finite set of odd primes is an obstruction. For every finite
set S of odd primes and every bound N there is a prime q > N such that every p in S is inert in the imaginary
quadratic field Q(sqrt(-q)); inertness of an odd prime p other than q is stated as the Jacobi (here Legendre)
symbol (-q / p) = -1. So any finite set of supersingular primes of E can be made inert in one field K.
The proof combines the Chinese remainder theorem with Dirichlet's theorem on primes in progressions.
Elliptic curves do not appear; both questions (all, or infinitely many, supersingular primes inert) stay open here.
-/

namespace OMA.S_mo_384849_c2

theorem main : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2) → ∀ N : ℕ,
    ∃ q : ℕ, N < q ∧ q.Prime ∧ ∀ p ∈ S, jacobiSym (-(q : ℤ)) p = -1 := by sorry

end OMA.S_mo_384849_c2
