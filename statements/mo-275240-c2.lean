-- corrects: mo-275240
import Mathlib

/-!
# Signed closed walks and the sharp uniform error
https://mathoverflow.net/questions/275240

A symmetric ±1 array restricts to a signing, with nonedge entries ignored.
The recursion partitions walks by first step, multiplying the weight of the
remaining walk by the sign of that step. Thus the closed sum counts positive
minus negative rooted closed walks, and unit weights count all of them.
Exact halving means zero signed sum at every positive length.

We answer the regular graph existence question and give the optimal uniform
absolute average error (cross-multiplied so empty lengths pose no problem).
At length two the discrepancy is exactly n times the degree. In particular
even optimizing the signing cannot give a uniform error less than one.
-/

namespace OMA.S_mo_275240_c2

variable {n : ℕ}

def Signing (s : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, s i j = s j i) ∧ ∀ i j, s i j = 1 ∨ s i j = -1

def walks (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin n → Fin n → ℤ) : ℕ → Fin n → Fin n → ℤ
  | 0, i, j => if i = j then 1 else 0
  | k + 1, i, j => ∑ v ∈ G.neighborFinset i, s i v * walks G s k v j

def closedSum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin n → Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i, walks G s k i i

def total (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℤ :=
  closedSum G (fun _ _ => 1) k

theorem main : ∀ (n d : ℕ), 0 < n → 0 < d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
    (∀ s, Signing s →
      (∀ k, |closedSum G s k| ≤ total G k) ∧
      closedSum G s 2 = (n : ℤ) * d ∧ total G 2 = (n : ℤ) * d) ∧
    ¬ (∃ s, Signing s ∧ ∀ k : ℕ, 0 < k → closedSum G s k = 0) := by sorry

end OMA.S_mo_275240_c2
