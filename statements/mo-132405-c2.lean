-- corrects: mo-132405
import Mathlib

/-!
MathOverflow 132405, Royeh. Fix the order and choose either all labelled simple
cycles (order at least three) or all labelled trees. The question asks for a
minimization model. The author's comment also mentions maximization.

Use one block per graph. The minimum uses simplex weights and scaled Laplacians.
The maximum uses a common upper bound on unscaled block costs. Both programs
are finite SDPs, potentially exponential in size. Neither needs spectral data
as input. In each case a graph attaining the program value is exhibited.
-/
namespace OMA.S_mo_132405_c2
open Matrix
noncomputable section

def Family (n : ℕ) (cycles : Bool) :=
  {G : SimpleGraph (Fin n) // if cycles then
    3 ≤ n ∧ Nonempty (G ≃g SimpleGraph.cycleGraph n) else G.IsTree}

variable {n : ℕ} {c : Bool}

open Classical in
def lap (G : Family n c) : Matrix (Fin n) (Fin n) ℝ :=
  G.val.lapMatrix ℝ

open Classical in
def score (k : Fin (n+1)) (G : Family n c) : ℝ :=
  ∑ i : Fin (Fintype.card (Fin n)), if i.val < k.val then
    (G.val.isHermitian_lapMatrix ℝ).eigenvalues₀ i else 0

def block (k : Fin (n+1)) (G : Family n c) (w v : ℝ) : Prop :=
  ∃ (t : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ), Z.PosSemidef ∧
    (Z + t • (1 : Matrix (Fin n) (Fin n) ℝ) - w • lap G).PosSemidef ∧
    v = k.val * t + Z.trace

theorem main : ∀ (n : ℕ) (c : Bool) [Fintype (Family n c)],
    Nonempty (Family n c) → ∀ (k : Fin (n+1)), 0 < k.val →
    (∃ A : Family n c, (∀ G : Family n c, score k A ≤ score k G) ∧
      IsLeast {r : ℝ | ∃ w v : Family n c → ℝ,
        (∀ G, 0 ≤ w G) ∧ (∑ G, w G) = 1 ∧
        (∀ G, block k G (w G) (v G)) ∧ r = ∑ G, v G} (score k A)) ∧
    (∃ B : Family n c, (∀ G : Family n c, score k G ≤ score k B) ∧
      IsLeast {r : ℝ | ∀ G : Family n c, ∃ v ≤ r, block k G 1 v} (score k B)) := by sorry

end
end OMA.S_mo_132405_c2
