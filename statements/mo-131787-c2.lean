-- corrects: mo-131787
import Mathlib

/-!
MathOverflow 131787, labeled version. The n+1 labels are none and some i.
Encode each vertex by the set of labels below it. These sets form a laminar
family, ordered by reverse inclusion. C i j is the cluster of the LCA of i and j.
The diagonal clusters locate the distinct labeled vertices. Taking exactly the
range of C as vertices enforces generation: in a rooted tree any iterated LCA
is already the LCA of two of its inputs (possibly equal). Conversely, the
minimality condition makes each C i j the LCA of the diagonal clusters.
The family is connected since every pair of labels lies in a common cluster.
Thus the table counts trees up to label-preserving rooted isomorphism.
-/

namespace OMA.S_mo_131787_c2

def GeneratedTree {L : Type} (C : L → L → Set L) : Prop :=
  (∀ i j, i ∈ C i j ∧ j ∈ C i j) ∧
  (∀ i j a b, i ∈ C a b → j ∈ C a b → C i j ⊆ C a b) ∧
  (∀ i j a b x, x ∈ C i j → x ∈ C a b → C i j ⊆ C a b ∨ C a b ⊆ C i j) ∧
  Function.Injective (fun i => C i i)

theorem main : ∀ n : ℕ, n.factorial * 2 ^ n ≤
    Nat.card {C : Option (Fin n) → Option (Fin n) → Set (Option (Fin n)) //
      GeneratedTree C} := by sorry

end OMA.S_mo_131787_c2
