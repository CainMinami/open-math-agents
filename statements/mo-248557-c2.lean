-- corrects: mo-248557
import Mathlib

/-!
MathOverflow 248557. A randomized constant-factor approximation in the real
arithmetic model. Trees are built by joining disjoint trees with one edge.
Labels allow coincident points. Comparing a feasible tree with every competing
tree expresses the MST guarantee without requiring a particular MST tie rule.

When a ≤ b keep the input. Otherwise take the least positive m with m a ≥ n b,
draw m independent uniform input labels with replacement, and send each point
to a nearest draw. This takes at most n draws and n² distance comparisons.
The sum over maps is the unnormalized expectation, not an enumeration step.
-/
namespace OMA.S_mo_248557_c2

abbrev Plane := EuclideanSpace ℝ (Fin 2)

inductive Tree {I : Type} [DecidableEq I] (x : I → Plane) : Finset I → ℝ → Prop
  | leaf (i : I) : Tree x {i} 0
  | join {A B : Finset I} {u v : ℝ} {i j : I} :
      Tree x A u → Tree x B v → Disjoint A B → i ∈ A → j ∈ B →
      Tree x (A ∪ B) (u + v + dist (x i) (x j))

noncomputable def cost {n : ℕ} (p x : Fin n → Plane) (a b t : ℝ) :=
  a * t + b * ∑ i, dist (x i) (p i)

noncomputable def nearest {n m : ℕ} [NeZero m] (p : Fin n → Plane)
    (s : Fin m → Fin n) (i : Fin n) : Fin m :=
  (Finset.exists_min_image Finset.univ (fun j => dist (p (s j)) (p i))
    Finset.univ_nonempty).choose

noncomputable def output {n m : ℕ} [NeZero m] (p : Fin n → Plane)
    (s : Fin m → Fin n) (i : Fin n) := p (s (nearest p s i))

theorem main : ∀ (n : ℕ) [NeZero n] (p : Fin n → Plane) (a b : ℝ), 0 < a → 0 < b →
    (a ≤ b → ∀ (x : Fin n → Plane) (t : ℝ), Tree x .univ t →
      ∃ u, Tree p .univ u ∧ cost p p a b u ≤ 12 * cost p x a b t) ∧
    (b < a → ∃ (m : ℕ) (hm : NeZero m), m ≤ n ∧ (m - 1 : ℝ) * a ≤ n * b ∧
      (n : ℝ) * b ≤ m * a ∧
      ∀ (x : Fin n → Plane) (t : ℝ), Tree x .univ t →
      ∃ u : (Fin m → Fin n) → ℝ, (∀ s, Tree (output p s) .univ (u s)) ∧
        (∑ s, cost p (output p s) a b (u s)) ≤
          ∑ _s : Fin m → Fin n, 12 * cost p x a b t) := by sorry

end OMA.S_mo_248557_c2
