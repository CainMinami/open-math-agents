-- corrects: mo-420394
import Mathlib

/-!
# Can a separating normal be constructed numerically?

https://mathoverflow.net/questions/420394

We ask for a necessary condition for a uniform numerical construction, so a negative
answer rules one out. Give the procedure even the Euclidean nearest-point oracle of
each closed convex set at every rational point, to arbitrary precision. The projection
x of r is specified by (r - x) · (y - x) ≤ 0 for all y in the set. The empty set has
a separate answer. Different rational names for the same set may yield different normals.

To compute a real vector to any prescribed accuracy a terminating oracle procedure
can inspect only finitely many answers. Thus for every ε > 0 there must be finitely
many queries whose answers determine its output to within ε on valid inputs (run
the procedure to error less than ε/2). We ask only for this continuity on names,
without even requiring an effective modulus. The separation itself must be exact.
This interpretation concerns uniform numerical construction, not classical existence
or a procedure given additional discrete information about the pair of sets.
-/

namespace OMA.S_mo_420394_c2

abbrev Query (n : ℕ) := ℕ × (Fin n → ℚ)
abbrev Oracle (n : ℕ) := Query n → Option (Fin n → ℚ)

def Presents {n : ℕ} (u : Oracle n) (C : Set (Fin n → ℝ)) : Prop :=
  ∀ q : Query n, match u q with
    | none => C = ∅
    | some p => ∃ x ∈ C,
        (∀ y ∈ C, dotProduct ((fun i => (q.2 i : ℝ)) - x) (y - x) ≤ 0) ∧
        ∀ i, |(p i : ℝ) - x i| < 1 / ((q.1 : ℝ) + 1)

def InstanceData {n : ℕ} (u v : Oracle n) (C D : Set (Fin n → ℝ)) : Prop :=
  IsClosed C ∧ IsClosed D ∧ Convex ℝ C ∧ Convex ℝ D ∧ Disjoint C D ∧
    Presents u C ∧ Presents v D

theorem main : ∀ n : ℕ, 0 < n → ∃ F : Oracle n → Oracle n → (Fin n → ℝ),
    ∀ u v C D, InstanceData u v C D →
      (F u v ≠ 0 ∧ ∀ c ∈ C, ∀ d ∈ D, dotProduct (F u v) d ≤ dotProduct (F u v) c) ∧
      ∀ ε : ℝ, 0 < ε → ∃ S : Finset (Query n),
        ∀ u' v' C' D', InstanceData u' v' C' D' →
          (∀ q ∈ S, u' q = u q ∧ v' q = v q) →
          ∀ i, |F u' v' i - F u v i| < ε := by sorry

end OMA.S_mo_420394_c2
