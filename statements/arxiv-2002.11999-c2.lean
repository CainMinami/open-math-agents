-- corrects: arxiv-2002.11999
import Mathlib

/-!
# The rank-two FFLV polytope has the Weyl dimension many lattice points

Source: https://arxiv.org/abs/2002.11999
Credit: @pankajarm; the crystal-structure question is from Xin Fang and Gleb Koshevoy
(Lusztig polytopes and FFLV polytopes); the FFLV polytopes are due to Feigin, Fourier, Littelmann.

For type A₂ and highest weight `m₁ ω₁ + m₂ ω₂`, the FFLV polytope in the positive-root
coordinates `(x_{α₁}, x_{α₂}, x_{α₁+α₂})` is cut out by the Dyck-path inequalities
`x_{α₁} ≤ m₁`, `x_{α₂} ≤ m₂`, `x_{α₁} + x_{α₂} + x_{α₁+α₂} ≤ m₁ + m₂`. This is background
for the question: it proves that this polytope has exactly `(m₁+1)(m₂+1)(m₁+m₂+2)/2` lattice
points, the Weyl dimension of the irreducible representation, as the FFLV basis requires.
The crystal structures on FFLV polytopes (the question itself) and ranks above two are not covered.
-/

namespace OMA.S_arxiv_2002_11999_c2

/-- Lattice points `(x_{α₁}, x_{α₂}, x_{α₁+α₂})` of the type A₂ FFLV polytope. -/
def fflv (m₁ m₂ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (m₁ + 1)) ×ˢ (Finset.range (m₂ + 1)) ×ˢ (Finset.range (m₁ + m₂ + 1))).filter
    (fun x => x.1 + x.2.1 + x.2.2 ≤ m₁ + m₂)

theorem main : ∀ m₁ m₂ : ℕ,
    2 * (fflv m₁ m₂).card = (m₁ + 1) * (m₂ + 1) * (m₁ + m₂ + 2) := by
  sorry

end OMA.S_arxiv_2002_11999_c2
