-- corrects: arxiv-1802.08329
import Mathlib

/-!
# The weight-zero line of Sym^{2n} ⊗ det^{-n} behind the trivial zero

Source: https://arxiv.org/abs/1802.08329
Credit: @pankajarm; the setting and the conjecture are due to Xiaoyu Zhang.

The source conjectures that the L-invariant of `Sym^{2n} ⊗ det^{-n} ρ_μ` (`n ≤ 4`) at the trivial
zero `S = 0` is nonzero. The trivial zero comes from the weight-zero part of this representation
(on the ordinary filtration at `p` the characters are `(χ₁/χ₂)^j`, `-n ≤ j ≤ n`).
Background result: realize `Sym^{2n}` on homogeneous polynomials of degree `2n` in `X₀, X₁`, with
`diag(a, b)` acting by `X₀ ↦ a X₀`, `X₁ ↦ b X₁`, twisted by `det^{-n} = (ab)^{-n}`. If `a, b ≠ 0`
and `(a/b)^j ≠ 1` for `1 ≤ j ≤ n`, the fixed vectors are exactly the multiples of `X₀^n X₁^n`, a
line. The L-invariant, the Selmer groups and the conjecture itself are not covered.
-/

open MvPolynomial

namespace OMA.S_arxiv_1802_08329_c2

/-- `diag(a, b)` acting on `Sym^{2n} ⊗ det^{-n}`: substitute `X₀ ↦ a X₀`, `X₁ ↦ b X₁`, then
multiply by `(ab)^{-n}`. -/
noncomputable def torusAct {K : Type} [Field K] (n : ℕ) (a b : K) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K :=
  C ((a * b)⁻¹ ^ n) * aeval (fun i : Fin 2 => if i = 0 then C a * X 0 else C b * X 1) p

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (a b : K), a ≠ 0 → b ≠ 0 →
    (∀ j : ℕ, 1 ≤ j → j ≤ n → (a / b) ^ j ≠ 1) →
    ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K (2 * n),
      (torusAct n a b p = p ↔
        ∃ c : K, p = MvPolynomial.monomial (Finsupp.single 0 n + Finsupp.single 1 n) c) := by
  sorry

end OMA.S_arxiv_1802_08329_c2
