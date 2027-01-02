-- corrects: mo-334431
import Mathlib

/-!
Computing coefficients of polynomials from roots in O(n log n) time, https://mathoverflow.net/questions/334431
Credit: @pankajarm
Background result: correctness of the product tree ("multiply up the tree") the asker already uses; `tree d l`
splits the root list in halves `d` times and multiplies the linear factors at the leaves. `main` proves, over any
field, for every root list `l` and depth `d`: `tree d l = ∏ (X - r)`, it is monic of degree `#l` with root multiset
`l`, its coefficients are the signed elementary symmetric functions of `l` (Vieta), the leaves concatenate to `l`,
and when `#l ≤ 2^d` every leaf has at most one root. Not covered: any running-time bound, and whether an
`O(n log n)` algorithm exists (the actual question).
-/

namespace OMA.S_mo_334431_c2

open Polynomial

/-- The leaf lists of the halving tree of depth `d`. -/
def leaves {F : Type} : ℕ → List F → List (List F)
  | 0, l => [l]
  | d + 1, l => leaves d (l.take (l.length / 2)) ++ leaves d (l.drop (l.length / 2))

/-- Product tree of depth `d`: products of linear factors at the leaves, multiplied pairwise upwards. -/
noncomputable def tree {F : Type} [Field F] : ℕ → List F → F[X]
  | 0, l => (l.map fun r => X - C r).prod
  | d + 1, l => tree d (l.take (l.length / 2)) * tree d (l.drop (l.length / 2))

theorem main : ∀ (F : Type) [Field F] (l : List F) (d : ℕ),
    tree d l = (l.map fun r => X - C r).prod ∧ (tree d l).Monic ∧
    (tree d l).natDegree = l.length ∧ (tree d l).roots = (l : Multiset F) ∧
    (∀ k ≤ l.length, (tree d l).coeff k =
      (-1) ^ (l.length - k) * (l : Multiset F).esymm (l.length - k)) ∧
    (leaves d l).flatten = l ∧ (l.length ≤ 2 ^ d → ∀ s ∈ leaves d l, s.length ≤ 1) := by sorry

end OMA.S_mo_334431_c2
