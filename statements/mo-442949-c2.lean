-- corrects: mo-442949
import Mathlib

/-!
What sequence maximizes the final distance?, https://mathoverflow.net/questions/442949
Credit: @pankajarm
A path uses positive distinct lengths `len 0, ..., len n` and, between consecutive segments, positive
distinct anticlockwise turns `turn 0, ..., turn (n-1)` with sum at most `π/2`. `IsOptimal` says that no
reordering of the lengths and of the turns gives a larger distance between the endpoints.
Proved, for every optimal arrangement and every number of segments: (1) the order of the lengths decides
how neighbouring turns compare: the turn before a segment is larger than the turn after it exactly when
the previous segment is shorter than the next one; (2) the turns first decrease and then increase;
(3) for three segments the optimal arrangements are exactly the one named in the post (shortest, larger
turn, longest, smaller turn, middle) and its reversal. This is a partial answer: for four or more
segments these are necessary conditions only, and no formula for the number `a_n` is proved.
-/

namespace OMA.S_mo_442949_c2

/-- Direction of segment `i`: the sum of the turns made before it. -/
def heading {n : ℕ} (turn : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), turn j

/-- Squared distance between the two endpoints of the path. -/
noncomputable def distSq {n : ℕ} (len : Fin (n + 1) → ℝ) (turn : Fin n → ℝ) : ℝ :=
  (∑ i, len i * Real.cos (heading turn i)) ^ 2 + (∑ i, len i * Real.sin (heading turn i)) ^ 2

/-- No reordering of the lengths and of the turns gives a larger distance. -/
def IsOptimal {n : ℕ} (len : Fin (n + 1) → ℝ) (turn : Fin n → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)),
    distSq (len ∘ σ) (turn ∘ τ) ≤ distSq len turn

theorem main :
    (∀ (n : ℕ) (len : Fin (n + 1) → ℝ) (turn : Fin n → ℝ),
      (∀ i, 0 < len i) → Function.Injective len →
      (∀ j, 0 < turn j) → Function.Injective turn →
      ∑ j, turn j ≤ Real.pi / 2 → IsOptimal len turn →
        (∀ j k : Fin n, k.val = j.val + 1 →
          (turn k < turn j ↔ len j.castSucc < len k.succ)) ∧
        (∀ i j k : Fin n, i < j → j < k → turn j < max (turn i) (turn k))) ∧
    (∀ (len : Fin 3 → ℝ) (turn : Fin 2 → ℝ),
      (∀ i, 0 < len i) → Function.Injective len →
      (∀ j, 0 < turn j) → Function.Injective turn →
      ∑ j, turn j ≤ Real.pi / 2 →
        (IsOptimal len turn ↔
          (len 0 < len 2 ∧ len 2 < len 1 ∧ turn 1 < turn 0) ∨
          (len 2 < len 0 ∧ len 0 < len 1 ∧ turn 0 < turn 1))) := by sorry

end OMA.S_mo_442949_c2
