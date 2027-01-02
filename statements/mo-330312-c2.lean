-- corrects: mo-330312
import Mathlib

/-!
MathOverflow 330312. As clarified by the author, use finite square blocks on
a fixed finite-dimensional complex Hilbert space with the Frobenius norm.
We read approximate column sums as the norm of the column sum minus identity.
Summing distances of individual entries to identity would instead force every
entry towards identity. No unitarity is imposed on the approximants.
We ask for nearest exact repairs, so even the choice of repair at each step
can be made independently of the given magic limit.
-/
namespace OMA.S_mo_330312_c2
open Filter Topology
open scoped Matrix.Norms.Frobenius

abbrev Blocks (n d : ℕ) := Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ)

def Rows {n d : ℕ} (x : Blocks n d) : Prop :=
  (∀ i j, star (x i j) = x i j ∧ x i j * x i j = x i j) ∧
  (∀ i, ∑ j, x i j = 1)

def Magic {n d : ℕ} (x : Blocks n d) : Prop :=
  Rows x ∧ (∀ j, ∑ i, x i j = 1) ∧
  x.conjTranspose * x = 1 ∧ x * x.conjTranspose = 1

theorem main : ∀ (n d : ℕ) (u : Blocks n d) (q : ℕ → Blocks n d),
    Magic u → (∀ k, Rows (q k)) →
    (∀ j, Tendsto (fun k => ‖(∑ i, q k i j) - 1‖) atTop (𝓝 0)) →
    Tendsto (fun k => ‖q k - u‖) atTop (𝓝 0) →
    ∃ v : ℕ → Blocks n d, (∀ k, Magic (v k)) ∧
      (∀ k, ∀ w : Blocks n d, Magic w → ‖q k - v k‖ ≤ ‖q k - w‖) ∧
      Tendsto (fun k => ‖q k - v k‖) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖v k - u‖) atTop (𝓝 0) := by sorry

end OMA.S_mo_330312_c2
