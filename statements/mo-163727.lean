import Mathlib

/-!
# introduction books for Dynamic systems of discrete Schrodinger operator for beginner

Source: https://mathoverflow.net/questions/163727
Credit: @Captain-Hank-Murphy

Question: the post asks for beginner references on the dynamical-systems
approach to discrete Schrödinger operators, in the spirit of Furstenberg's
papers on Lyapunov exponents.

Proved: the basic link that this approach rests on. For the discrete
Schrödinger equation `ψ(n+1) + ψ(n-1) + V(n) ψ(n) = E ψ(n)` on `ℤ`, every
solution is propagated by the transfer matrix `[[E - V(n), -1], [1, 0]]`;
each transfer matrix has determinant 1, so any finite product of them (the
cocycle whose growth rate is the Lyapunov exponent) lies in `SL(2, ℝ)`; and
for the free operator (`V = 0`) the plane waves `cos (k n)` solve the
equation with energy `E = 2 cos k`.

Not covered: Lyapunov exponents themselves, Furstenberg's theorem, spectral
theory, and the reference request itself.
-/

namespace OMA.S_mo_163727

/-- The one-step transfer matrix at energy `E` and potential value `v`. -/
def transfer (E v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![E - v, -1; 1, 0]

/-- `ψ` solves the discrete Schrödinger equation with potential `V` at energy `E`. -/
def Solves (V : ℤ → ℝ) (E : ℝ) (ψ : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + V n * ψ n = E * ψ n

theorem main :
    (∀ (V : ℤ → ℝ) (E : ℝ) (ψ : ℤ → ℝ), Solves V E ψ →
      ∀ n : ℤ, ![ψ (n + 1), ψ n] = Matrix.mulVec (transfer E (V n)) ![ψ n, ψ (n - 1)]) ∧
    (∀ E v : ℝ, (transfer E v).det = 1) ∧
    (∀ l : List (ℝ × ℝ), (l.map fun p => transfer p.1 p.2).prod.det = 1) ∧
    (∀ k : ℝ, Solves (fun _ => 0) (2 * Real.cos k) (fun n => Real.cos (k * n))) := by
  sorry

end OMA.S_mo_163727
