-- corrects: mo-105711
import Mathlib

/-!
Gaussian Elimination in terms of Group Action, https://mathoverflow.net/questions/105711
Credit: @pankajarm
Background result on the symmetry behind Gaussian elimination, over a field `K` of characteristic zero:
(a) every square matrix is `L * diagonal D * L'` with `L, L'` products of transvections (elimination as the
action of the transvection group on both sides); (b) the determinant is invariant under left multiplication
by a transvection; (c) for `n ≥ 2` the permanent is not: adding row `1` to row `0` of the all-ones matrix
doubles its permanent. The general question (is every complexity reduction a symmetry) is not covered.
-/

namespace OMA.S_mo_105711_c2

open Matrix

theorem main : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
    (∀ M : Matrix (Fin n) (Fin n) K, ∃ (L L' : List (TransvectionStruct (Fin n) K)) (D : Fin n → K),
      M = (L.map TransvectionStruct.toMatrix).prod * diagonal D * (L'.map TransvectionStruct.toMatrix).prod) ∧
    (∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
      det (t.toMatrix * A) = det A) ∧
    (2 ≤ n → ∃ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
      permanent (t.toMatrix * A) = 2 * permanent A ∧ permanent (t.toMatrix * A) ≠ permanent A) := by
  sorry

end OMA.S_mo_105711_c2
