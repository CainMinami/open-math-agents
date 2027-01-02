-- corrects: arxiv-2407.08048
import Mathlib

/-!
# Weyl–Heisenberg SICs: the fiducial reduction and the discriminant `(d+1)(d-3)`, https://arxiv.org/abs/2407.08048
Credit: @pankajarm

Background result. The Kopp–Lagarias conjectures (number of geometric classes of WH SICs in dimension
`d ≥ 4` equals the size of the ideal class monoid of the order of discriminant `Δ_d = (d+1)(d-3)`;
Galois multiplets and over-orders) are not covered: no SIC is counted and class monoids are not modelled.
`main` proves two facts the conjectures rest on. (1) With displacement operators
`(D_{a,b} ψ)(j) = e(b j) ψ(j - a)` on `ℂ^(ZMod d)`, `e` the standard additive character, the `d²`
vectors `D_p ψ` have all pairwise overlaps `|⟨D_p ψ, D_q ψ⟩|² = 1/(d+1)` (`p ≠ q`) iff the fiducial
condition `|⟨ψ, D_p ψ⟩|² = 1/(d+1)` holds for all `p ≠ 0`. (2) For `d ≥ 4`, `Δ_d` is positive, not a
square and `≡ 0, 1 mod 4`, so `O_{Δ_d}` is a real quadratic order, and `(d-1)² - Δ_d = 4`.
-/

namespace OMA.S_arxiv_2407_08048_c2

/-- The displacement operator `D_{a,b}` applied to `ψ`. -/
noncomputable def D {d : ℕ} [NeZero d] (a b : ZMod d) (ψ : ZMod d → ℂ) : ZMod d → ℂ :=
  fun j => ZMod.stdAddChar (b * j) * ψ (j - a)

/-- The Hermitian inner product on `ℂ^(ZMod d)`, conjugate-linear in the first slot. -/
def ip {d : ℕ} [NeZero d] (φ ψ : ZMod d → ℂ) : ℂ := ∑ j, star (φ j) * ψ j

theorem main :
    (∀ (d : ℕ) [NeZero d] (ψ : ZMod d → ℂ),
      (∀ p q : ZMod d × ZMod d, p ≠ q →
        ‖ip (D p.1 p.2 ψ) (D q.1 q.2 ψ)‖ ^ 2 = 1 / ((d : ℝ) + 1)) ↔
      (∀ p : ZMod d × ZMod d, p ≠ 0 → ‖ip ψ (D p.1 p.2 ψ)‖ ^ 2 = 1 / ((d : ℝ) + 1))) ∧
    (∀ d : ℤ, 4 ≤ d →
      0 < (d + 1) * (d - 3) ∧ ¬ IsSquare ((d + 1) * (d - 3)) ∧
      ((d + 1) * (d - 3) % 4 = 0 ∨ (d + 1) * (d - 3) % 4 = 1) ∧
      (d - 1) ^ 2 - (d + 1) * (d - 3) = 4) := by
  sorry

end OMA.S_arxiv_2407_08048_c2
