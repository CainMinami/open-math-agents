-- corrects: oeis-a227917
import Mathlib

/-!
# Semi-increasing binary plane trees (https://oeis.org/A227917)

A tree on an ordered label set is encoded using ranks, starting at zero.
The empty tree has one encoding. On n+1 labels, a nonminimum root
has rank i+1 for i : Fin n and must be unary, with Bool choosing the
side. A minimum root permits arbitrary left and right subtrees. Choose
the k remaining ranks going left as a k-subset of Fin n, with the
complement going right. Each subtree uses the induced order of its labels,
so its ranks uniquely recover its actual labels. This enforces precisely
that every branching vertex is smaller than all its descendants.
-/

namespace OMA.S_oeis_a227917_c2

def Tree : ℕ → Type
  | 0 => Unit
  | n + 1 => (Fin n × Bool × Tree n) ⊕
      (Σ k : Fin (n+1), {s : Finset (Fin n) // s.card = k.val} ×
        Tree k.val × Tree (n - k.val))
termination_by n => n
decreasing_by all_goals omega

def rising (x : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (x+(j:ℝ))

theorem main : ∀ n : ℕ, 1 ≤ n → (Nat.card (Tree n) : ℝ) =
    2^(n+1) * ∫ x in Set.Ioi (0:ℝ), rising x n / Real.exp (2*x) := by
  sorry

end OMA.S_oeis_a227917_c2
