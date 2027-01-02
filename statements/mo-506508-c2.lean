-- corrects: mo-506508
import Mathlib

/-!
Zeros of polynomials in derivatives of L-functions, beyond automorphic case,
https://mathoverflow.net/questions/506508
Credit: @pankajarm

This is a partial answer. Let `L 1, ..., L u` be functions that for `Re s > 1` are Dirichlet series
with coefficients `O(n ^ ε)` for every `ε > 0` (as holds for every Selberg class function), and let
`F` be any polynomial in the `L i` and their derivatives of any order. Then `F` is again such a
Dirichlet series, with no use of an Euler product or a functional equation. Moreover either `F`
vanishes on `Re s > 1`, or `F` has a first nonzero coefficient `b n₀`, the normalised function
`n₀ ^ s * F s` tends to `b n₀` exponentially fast and uniformly in `Im s` as `Re s → ∞`, and `F` has
no zeros in some half-plane `Re s ≥ B`. So the coefficient bound for `F`, the step for which the
question says the Euler product is used, follows from the coefficient bound on the `L i` alone. The
asymptotic formula for the number of zeros up to height `T` is not proved here and stays open.
-/

namespace OMA.S_mo_506508_c2

/-- The coefficient bound `a n = O(n ^ ε)` for every `ε > 0` (Ramanujan hypothesis). -/
def RamanujanBound (a : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ε

/-- The polynomial `P` evaluated at the derivatives of the `L i`; the variable `(i, l)` stands for
the `l`-th derivative of `L i`. -/
noncomputable def polyInDerivs {u : ℕ} (L : Fin u → ℂ → ℂ) (P : MvPolynomial (Fin u × ℕ) ℂ)
    (s : ℂ) : ℂ :=
  MvPolynomial.eval (fun x : Fin u × ℕ => iteratedDeriv x.2 (L x.1) s) P

theorem main :
    ∀ (u : ℕ) (L : Fin u → ℂ → ℂ) (a : Fin u → ℕ → ℂ),
      (∀ i, RamanujanBound (a i)) →
      (∀ i, ∀ s : ℂ, 1 < s.re → L i s = LSeries (a i) s) →
      ∀ P : MvPolynomial (Fin u × ℕ) ℂ,
        ∃ b : ℕ → ℂ, RamanujanBound b ∧
          (∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ polyInDerivs L P s = LSeries b s) ∧
          ((∀ s : ℂ, 1 < s.re → polyInDerivs L P s = 0) ∨
            ∃ n₀ : ℕ, 1 ≤ n₀ ∧ b n₀ ≠ 0 ∧ (∀ n : ℕ, 1 ≤ n → n < n₀ → b n = 0) ∧
              (∃ K : ℝ, ∀ s : ℂ, 2 ≤ s.re →
                ‖(n₀ : ℂ) ^ s * polyInDerivs L P s - b n₀‖ ≤
                  K * ((n₀ : ℝ) / (n₀ + 1)) ^ s.re) ∧
              ∃ B : ℝ, 1 < B ∧ ∀ s : ℂ, B ≤ s.re → polyInDerivs L P s ≠ 0) := by sorry

end OMA.S_mo_506508_c2
