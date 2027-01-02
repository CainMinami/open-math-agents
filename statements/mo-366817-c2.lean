-- corrects: mo-366817
import Mathlib

/-!
MathOverflow 366817. Use the extended convex objective on the nonnegative
orthant. Zero valuations are omitted from the minimum, zero budgets contribute
zero even at zero prices, and a zero minimum with positive budget costs infinity
(excluded by Feasible). In particular unused goods may have price zero.

The criterion is static. Every closed subset of the simplex containing the
uniform point and preserved by the one-step optimization relation must contain
a self-minimizer. It involves neither iterated maps nor limits of orbits.
An equivalent finite witness test asks for just one small step per tolerance,
with no tail condition. The support formula states exactly when prices are
strictly positive. For the posted identity/swap example the uniform start is
already fixed, so nonuniform two-cycles do not refute convergence there.
-/
open Filter Topology
namespace OMA.S_mo_366817_c2
noncomputable section
variable {n m : ℕ}

def budget (E : Fin n → Fin m → ℝ) (q : Fin m → ℝ) (i : Fin n) :=
  ∑ j, E i j * q j

def ratio (V : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (i : Fin n) :=
  sInf ((fun j => p j / V i j) '' {j | 0 < V i j})

def Feasible (V E : Fin n → Fin m → ℝ) (q p : Fin m → ℝ) : Prop :=
  0 ≤ p ∧ ∀ i, 0 < budget E q i → 0 < ratio V p i

def obj (V E : Fin n → Fin m → ℝ) (q p : Fin m → ℝ) :=
  (∑ j, p j) - ∑ i, budget E q i * Real.log (ratio V p i)

def Step (V E : Fin n → Fin m → ℝ) (q p : Fin m → ℝ) : Prop :=
  Feasible V E q p ∧ ∀ r, Feasible V E q r → obj V E q p ≤ obj V E q r

def uniform (m : ℕ) : Fin m → ℝ := fun _ => 1 / (m : ℝ)

def TrappingCriterion (V E : Fin n → Fin m → ℝ) : Prop :=
  ∀ K : Set (Fin m → ℝ), IsClosed K → K ⊆ stdSimplex ℝ (Fin m) →
    uniform m ∈ K → (∀ q ∈ K, ∀ p, Step V E q p → p ∈ K) →
    ∃ x ∈ K, Step V E x x

def SmallSteps (V E : Fin n → Fin m → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (p : ℕ → Fin m → ℝ), p 0 = uniform m ∧
    (∀ t ≤ N, Step V E (p t) (p (t + 1))) ∧ dist (p N) (p (N + 1)) < ε

theorem main :
    ∀ {n m : ℕ}, 0 < n → 0 < m → ∀ V E : Fin n → Fin m → ℝ,
    (∀ i j, 0 ≤ V i j) → (∀ i, ∑ j, V i j = 1) →
    (∀ i j, 0 ≤ E i j) → (∀ j, ∑ i, E i j = 1) →
    ∃ f : (Fin m → ℝ) → (Fin m → ℝ),
      (∀ q, 0 ≤ q → ∀ p, Step V E q p ↔ p = f q) ∧
      (∀ q, 0 ≤ q → ∀ j, 0 < f q j ↔ ∃ i, 0 < budget E q i ∧ 0 < V i j) ∧
      (∀ q r, 0 ≤ q → 0 ≤ r → ∑ j, |f q j - f r j| ≤ ∑ j, |q j - r j|) ∧
      ((∃ x, f x = x ∧ Tendsto (fun t : ℕ => f^[t] (uniform m)) atTop (𝓝 x)) ↔
        TrappingCriterion V E) ∧
      (TrappingCriterion V E ↔ SmallSteps V E) := by sorry

end
end OMA.S_mo_366817_c2
