-- corrects: mo-120415
import Mathlib

/-!
Does every connected set that is not a line segment cross some dyadic square?, https://mathoverflow.net/questions/120415
Credit: @pankajarm
Dyadic squares are as in the question: `x + 2^{-n}[0,1]²` with `x ∈ 2^{-m}ℤ²` and no relation between `m` and `n`.
Proved here: (1) if a set `A` contains the graph over `[a,b]`, `a < b`, of a function `f` with Lipschitz constant 1
(as `y = f(x)` or as `x = f(y)`), then `A` crosses a dyadic square unless that graph is a segment of slope `±1`.
(2) A set containing a segment whose slope is not `±1` crosses a dyadic square (stated without proof in Günter
Rote's comment). Applied to `A` equal to the graph, (1) answers the question with yes for such graphs.
This is a partial answer: closed connected sets that contain no such graph, for instance pseudo-arcs, and
general path-connected sets (Mirko's comment announces that case) are not treated.
-/

open Set

namespace OMA.S_mo_120415_c2

/-- The dyadic square with lower left corner `(i/2^m, j/2^m)` and side `1/2^n`. -/
def square (m n : ℕ) (i j : ℤ) : Set (ℝ × ℝ) :=
  Icc ((i : ℝ) / 2 ^ m) (i / 2 ^ m + 1 / 2 ^ n) ×ˢ Icc ((j : ℝ) / 2 ^ m) (j / 2 ^ m + 1 / 2 ^ n)

/-- Some connected subset of `A ∩ S`, `S` a dyadic square, meets two opposite sides of `S`. -/
def CrossesSome (A : Set (ℝ × ℝ)) : Prop :=
  ∃ (m n : ℕ) (i j : ℤ), ∃ C ⊆ A ∩ square m n i j, IsConnected C ∧
    (((∃ u ∈ C, u.1 = i / 2 ^ m) ∧ ∃ v ∈ C, v.1 = i / 2 ^ m + 1 / 2 ^ n) ∨
     ((∃ u ∈ C, u.2 = j / 2 ^ m) ∧ ∃ v ∈ C, v.2 = j / 2 ^ m + 1 / 2 ^ n))

theorem main :
    (∀ (A : Set (ℝ × ℝ)) (f : ℝ → ℝ) (a b : ℝ), a < b →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ |x - y|) →
      ((∀ x ∈ Icc a b, (x, f x) ∈ A) ∨ (∀ x ∈ Icc a b, (f x, x) ∈ A)) →
      CrossesSome A ∨ (∀ x ∈ Icc a b, f x = f a + (x - a)) ∨ (∀ x ∈ Icc a b, f x = f a - (x - a))) ∧
    (∀ (A : Set (ℝ × ℝ)) (p q : ℝ × ℝ), segment ℝ p q ⊆ A → |p.1 - q.1| ≠ |p.2 - q.2| → CrossesSome A) := by sorry

end OMA.S_mo_120415_c2
