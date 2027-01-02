-- corrects: mo-368780
import Mathlib

/-!
https://mathoverflow.net/questions/368780

Does every well-defined run have any vanishing upper bound on global
objective error, even allowing a run-dependent rate? Comparison with every
feasible pair is equivalent to comparison with the infimum. We use squared
Frobenius norms, the printed second update (square X), and division by
the factor that projects the raw update onto the closed ball. Explicit
two-sided inverses exclude singular steps. The counterexample has symmetric
X, so transposing the last X in the second Gram matrix makes no difference.
-/
namespace OMA.S_mo_368780_c2
open Matrix Filter
noncomputable section

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def sq {m n : ℕ} (A : Mat m n) : ℝ := ∑ i, ∑ j, A i j ^ 2

def cost {m n : ℕ} (X : Mat m m) (lam : ℝ) (A B : Mat m n) :=
  sq (1 - Aᵀ * X * B) + lam * sq B

def step {m n : ℕ} (X : Mat m m) (lam rho : ℝ) (A B C : Mat m n) : Prop :=
  let G := Xᵀ * A * Aᵀ * X + lam • (1 : Mat m m)
  let H := X * B * Bᵀ * X
  ∃ U V : Mat m m, U * G = 1 ∧ G * U = 1 ∧ B = U * Xᵀ * A ∧
    V * H = 1 ∧ H * V = 1 ∧
    ∃ d : ℝ, 1 ≤ d ∧ V * X * B = d • C ∧ sq C ≤ rho ∧ (d = 1 ∨ sq C = rho)

theorem main : ∀ (m n : ℕ) (X : Mat m m) (lam rho : ℝ),
    0 < lam → 0 < rho → ∀ A B : ℕ → Mat m n, sq (A 0) ≤ rho →
    (∀ k, step X lam rho (A k) (B k) (A (k+1))) →
    ∃ r : ℕ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ k, 0 ≤ r k ∧ ∀ P Q : Mat m n, sq P ≤ rho →
        cost X lam (A k) (B k) ≤ cost X lam P Q + r k := by sorry

end
end OMA.S_mo_368780_c2
