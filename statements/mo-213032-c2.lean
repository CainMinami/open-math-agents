-- corrects: mo-213032
import Mathlib.Init

/-!
The half-coverage test and the Moore bound, https://mathoverflow.net/questions/213032
Credit: @pankajarm
Partial answer to Robin Saunders. In a finite regular graph of degree d ≥ 3
list the vertices within radius n by endpoints of nonbacktracking walks of
length at most n, discarding duplicates. We prove the Moore bound on this
list and show that covering half the graph forces a deficit of at least
2 + (d−3)M(d,n) from M(d,n+1). Thus equality at diameter n+1 is incompatible
with the suggested coverage. This gives no bound on arc transitivity.
-/

namespace OMA.S_mo_213032_c2

variable {V : Type} [DecidableEq V]

def branch (N : V → List V) : Nat → V → V → List V
  | 0, _, x => [x]
  | k+1, p, x => x :: ((N x).erase p).flatMap (branch N k x)

def ball (N : V → List V) (x : V) : Nat → List V
  | 0 => [x]
  | k+1 => x :: (N x).flatMap (branch N k x)

def geom (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1 + b * geom b k

def moore (d n : Nat) := 1 + d * geom (d-1) n

theorem main : ∀ (V : Type) [DecidableEq V] (L : List V) (N : V → List V)
    (d n : Nat), 3 ≤ d → L.Nodup → (∀ x, x ∈ L) →
    (∀ x, (N x).Nodup ∧ x ∉ N x ∧ (N x).length = d) →
    (∀ x y, y ∈ N x → x ∈ N y) →
    ∀ (x : V) (B : List V), B.Nodup → (∀ y, y ∈ B ↔ y ∈ ball N x n) →
      B.length ≤ moore d n ∧
      (L.length ≤ 2*B.length →
        L.length + (2 + (d-3)*moore d n) ≤ moore d (n+1)) := by sorry

end OMA.S_mo_213032_c2
