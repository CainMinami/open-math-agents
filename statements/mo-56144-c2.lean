-- corrects: mo-56144
import Mathlib

/-!
Can we count primes in residue classes quickly?, https://mathoverflow.net/questions/56144
Credit: @pankajarm
Background result: the reduction that lets prime-counting methods count primes in residue classes.
For q ≥ 1, a unit a mod q and N, the number of primes p ≤ N with p ≡ a (mod q) equals
φ(q)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p ≤ N prime} χ(p), the sum over the complex Dirichlet characters mod q
(standard character orthogonality). For a non-unit a there is at most one such prime p at all.
This does not give an algorithm or a running time for the character sums, which the question asks for.
-/

namespace OMA.S_mo_56144_c2

/-- The primes `p ≤ N` with `p ≡ a (mod q)`. -/
def primesIn (q : ℕ) (a : ZMod q) (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p => p.Prime ∧ (p : ZMod q) = a)

theorem main : ∀ (q : ℕ) [NeZero q] (a : ZMod q),
    (IsUnit a → ∀ N : ℕ, ((primesIn q a N).card : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ a⁻¹ * ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, χ p) ∧
    (¬ IsUnit a → ∀ N : ℕ, (primesIn q a N).card ≤ 1) := by
  sorry

end OMA.S_mo_56144_c2
