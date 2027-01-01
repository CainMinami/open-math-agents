-- corrects: mo-215296
import Mathlib

/-!
# Generating correlation matrices at prescribed distance (MathOverflow 215296)

Choose any nonzero symmetric direction H with zero diagonal, for example
a pair of equal off-diagonal entries in transposed positions. Varying the
ray varies the output for positive radius. In dimensions below two there
is only one correlation matrix and no such direction.

Factor C = P Pᵀ and H = P diag(μ) Pᵀ by whitening and diagonalization.
Starting at zero, bisect up to the step where the smallest diagonal
factor equals exp(-r). The lower endpoint after k iterations specifies
an approximation C + tₖ H. The theorem guarantees an exact output on
the ray with a certified step error for every k.
-/
namespace OMA.S_mo_215296_c2
open Matrix Polynomial
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Corr {n : ℕ} (C : Mat n) : Prop := C.PosDef ∧ ∀ i, C i i = 1

def AtDistance {n : ℕ} (C M : Mat n) (r : ℝ) : Prop :=
  ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧
    (C * M⁻¹).charpoly = ∏ i, (X - Polynomial.C (lam i)) ∧
    Real.sqrt (∑ i, Real.log (lam i) ^ 2) = r

def energy {n : ℕ} (μ : Fin n → ℝ) (t : ℝ) :=
  ∑ i, Real.log (1 + t * μ i) ^ 2

def lower {n : ℕ} (μ : Fin n → ℝ) (r b : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let a := lower μ r b k
    let m := a + b / 2 ^ (k + 1)
    if energy μ m ≤ r ^ 2 then m else a

theorem main : ∀ {n : ℕ} (C H : Mat n) (r : ℝ), Corr C → 0 ≤ r →
    H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
    ∃ (P : Mat n) (μ : Fin n → ℝ) (j : Fin n),
      IsUnit P ∧ C = P * Pᴴ ∧ H = P * diagonal μ * Pᴴ ∧
      μ j < 0 ∧ (∀ i, μ j ≤ μ i) ∧
      let b := (1 - Real.exp (-r)) / (-μ j)
      ∃ t : ℝ, 0 ≤ t ∧ (0 < r → 0 < t) ∧
        Corr (C + t • H) ∧ AtDistance C (C + t • H) r ∧
        ∀ k : ℕ, lower μ r b k ≤ t ∧ t ≤ lower μ r b k + b / 2 ^ k := by sorry

end
end OMA.S_mo_215296_c2
