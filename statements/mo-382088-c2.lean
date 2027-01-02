-- corrects: mo-382088
import Mathlib.Init

/-!
Automorphisms of a putative strongly regular graph, https://mathoverflow.net/questions/382088
Credit: @pankajarm
Partial answer on support size. Vertices are listed without repetition and
N is a Boolean adjacency table. For every adjacency-preserving map, the sum
of two degrees at x and its image is bounded by twice the common-neighbour
count plus the number of moved vertices. Thus for parameters (69,48,32,36)
a nonidentity automorphism moves at least 24 vertices, or at least 32 if a
vertex maps to a neighbour. No classification of prime orders is claimed.
-/

namespace OMA.S_mo_382088_c2

def common {V : Type} (L : List V) (N : V → V → Bool) (x y : V) : Nat :=
  L.countP (fun z => N x z && N y z)

def moved {V : Type} [DecidableEq V] (L : List V) (f : V → V) : Nat :=
  L.countP (fun z => decide (f z ≠ z))

theorem main : ∀ (V : Type) [DecidableEq V] (L : List V) (N : V → V → Bool)
    (f : V → V), L.Nodup → (∀ x, x ∈ L) → (∀ x y, N (f x) (f y) = N x y) →
    (∀ x, L.countP (N x) + L.countP (N (f x)) ≤ 2 * common L N x (f x) + moved L f) ∧
    ((∀ x, L.countP (N x) = 48) →
     (∀ x y, x ≠ y → common L N x y ≤ 36) →
     (∀ x y, N x y = true → common L N x y = 32) →
      ((∃ x, f x ≠ x) → 24 ≤ moved L f) ∧
      ((∃ x, N x (f x) = true) → 32 ≤ moved L f)) := by sorry

end OMA.S_mo_382088_c2
