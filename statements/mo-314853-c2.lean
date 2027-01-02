-- corrects: mo-314853
import Mathlib

/-!
# Degree of the graph of multiplication
https://mathoverflow.net/questions/314853

For the stated class there is no order in terms of matrix size and group
dimension alone. Even the zero-dimensional groups give unbounded degree
at every fixed positive matrix size. The uniform lower bound one is sharp.
We use the maximal finite affine section characterization of degree
for equidimensional locally closed sets over an algebraically closed field.
-/

namespace OMA.S_mo_314853_c2

abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

variable {n : ℕ} {K : Type} [Field K]

/-- Relative Zariski closedness in GL: polynomial equations separate
every invertible point outside the subgroup from the subgroup. -/
def Algebraic (G : Subgroup (Mat n K)ˣ) : Prop :=
  ∀ a : (Mat n K)ˣ, a ∉ G →
    ∃ p : MvPolynomial (Fin n × Fin n) K,
      (∀ g : G, MvPolynomial.eval (Function.uncurry g.val.val) p = 0) ∧
      MvPolynomial.eval (Function.uncurry a.val) p ≠ 0

def graph (G : Subgroup (Mat n K)ˣ) : Set (Mat n K × Mat n K × Mat n K) :=
  Set.range fun x : G × G =>
    (x.1.val.val, x.2.val.val, x.1.val.val * x.2.val.val)

noncomputable def degree (K : Type) [Field K] {E : Type} [AddCommGroup E] [Module K E]
    (V : Set E) : ℕ∞ :=
  ⨆ L : AffineSubspace K E, ⨆ _ : (V ∩ (L : Set E)).Finite,
    ((V ∩ (L : Set E)).ncard : ℕ∞)

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ), 0 < n →
    (∀ G : Subgroup (Mat n K)ˣ, Algebraic G → 1 ≤ degree K (graph G)) ∧
    (∃ G : Subgroup (Mat n K)ˣ, Algebraic G ∧ degree K (graph G) = 1) ∧
    (∀ G : Subgroup (Mat n K)ˣ, Finite G →
      Algebraic G ∧ degree K (graph G) = (Nat.card G : ℕ∞) ^ 2) ∧
    (∀ B : ℕ, ∃ G : Subgroup (Mat n K)ˣ, Algebraic G ∧ Finite G ∧
      (B : ℕ∞) < degree K (graph G)) := by sorry

end OMA.S_mo_314853_c2
