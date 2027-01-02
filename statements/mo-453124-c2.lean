-- corrects: mo-453124
import Mathlib

/-!
# Multivariate normal-crossing Bernstein–Sato functional equation and negative rational roots

Source: https://mathoverflow.net/questions/453124
("Proof of rationality of roots of Bernstein polynomial à la Lê")
Credit: @Kay0k1, @yhay81

MathOverflow 453124 asks about proving the rationality (and negativity) of the roots of the
Bernstein–Sato polynomial (`b`-function) of a hypersurface singularity without invoking
resolution of singularities.

The parent statement `mo-453124` restricted the monomial Bernstein–Sato functional equation to
a single variable `f(x) = x^m`.

This corrected statement generalizes the functional equation and root characterization to
arbitrary `n`-variable monomials `f(x) = ∏ i : Fin n, (x i) ^ (m i)` (normal-crossing divisors
in `ℝ^n`, the local model of a resolved hypersurface):
1. Applying the multivariate partial differential operator `∏ i : Fin n, (∂ / ∂ x_i) ^ (m i)`
   to `f(x)^(s + 1)` yields `b_m(s) * f(x)^s` for all `s : ℕ` and `x : Fin n → ℝ`, where
   `b_m(s) = ∏ i : Fin n, ∏ k ∈ Finset.range (m i), ((m i : ℝ) * (s + 1) - k)`.
2. A real number `s` is a root of `b_m(s)` if and only if `s = (k - m i) / m i` for some
   `i : Fin n` and `k < m i`; in particular, every root is a rational number in `[-1, 0)`, and
   `-1` is a root whenever `1 ≤ n`.

Not covered: Kashiwara's general rationality theorem for arbitrary (non-monomial) isolated
singularities and Lê's carrousel proof without resolution of singularities are not formalized.
-/

namespace OMA.S_mo_453124_c2

/-- Apply the partial derivative `(∂ / ∂ x_i)^k` to `F : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def partialIterDeriv {n : ℕ} (i : Fin n) (k : ℕ)
    (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  iteratedDeriv k (fun t : ℝ => F (Function.update x i t)) (x i)

/-- Apply `∏_{i < j} (∂ / ∂ x_i)^(m i)` to `F : (Fin n → ℝ) → ℝ`. -/
noncomputable def multiPartialDeriv {n : ℕ} (m : Fin n → ℕ) :
    (j : ℕ) → j ≤ n → ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ)
  | 0, _, F => F
  | j + 1, hj, F =>
      partialIterDeriv ⟨j, hj⟩ (m ⟨j, hj⟩) (multiPartialDeriv m j (Nat.le_of_succ_le hj) F)

/-- The Bernstein–Sato polynomial `b_m(s) = ∏ i, ∏ k < m i, (m i * (s + 1) - k)` for the
monomial `∏ i, x_i ^ (m i)`. -/
def monomialBS {n : ℕ} (m : Fin n → ℕ) (s : ℝ) : ℝ :=
  ∏ i : Fin n, ∏ k ∈ Finset.range (m i), ((m i : ℝ) * (s + 1) - (k : ℝ))

theorem main :
    ∀ (n : ℕ) (m : Fin n → ℕ), (∀ i, 0 < m i) →
      (∀ (s : ℕ) (x : Fin n → ℝ),
        multiPartialDeriv m n le_rfl (fun y => (∏ i : Fin n, y i ^ m i) ^ (s + 1)) x =
          monomialBS m (s : ℝ) * (∏ i : Fin n, x i ^ m i) ^ s) ∧
      (∀ s : ℝ, monomialBS m s = 0 ↔
        ∃ i : Fin n, ∃ k : ℕ, k < m i ∧ s = ((k : ℝ) - (m i : ℝ)) / (m i : ℝ)) ∧
      (∀ s : ℝ, monomialBS m s = 0 → -1 ≤ s ∧ s < 0) ∧
      (1 ≤ n → monomialBS m (-1) = 0) := by
  sorry

end OMA.S_mo_453124_c2
