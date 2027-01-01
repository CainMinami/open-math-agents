-- corrects: mo-254454
import Mathlib

/-!
MathOverflow 254454, Sequence of formulae and limit objects.
https://mathoverflow.net/questions/254454

The request for a reference presupposes the transfer implication below.
We test that implication as written. In particular S i is fixed for formula i,
even as j grows. Locality is required on the approximants. Rooted local
convergence means eventual rooted isomorphism at each finite radius.
We use closed integer balls (open balls of radius r + 1).
-/

namespace OMA.S_mo_254454_c2

open FirstOrder SimpleGraph

structure Rooted where
  V : Type
  G : SimpleGraph V
  root : V

def disk {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  G.ball x ((r : ℕ∞) + 1)

def center {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : disk G x r :=
  ⟨x, G.mem_ball_self (by simp)⟩

def agrees (A B : Rooted) (r : ℕ) : Prop :=
  ∃ e : A.G.induce (disk A.G A.root r) ≃g B.G.induce (disk B.G B.root r),
    e (center A.G A.root r) = center B.G B.root r

def converges (A : ℕ → Rooted) (L : Rooted) : Prop :=
  ∀ r, ∃ N, ∀ j ≥ N, agrees (A j) L r

def boundedBy (D : ℕ) (A : Rooted) : Prop :=
  ∀ x, (A.G.neighborSet x).encard ≤ D

abbrev Unary := Language.graph.Formula Unit

def holds (p : Unary) {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  letI := G.structure
  p.Realize (fun _ => x)

def localAt (p : Unary) (r : ℕ) (A : Rooted) : Prop :=
  ∀ y : A.V, holds p A.G y ↔
    holds p (A.G.induce (disk A.G y r)) (center A.G y r)

theorem main :
    ∀ (A : ℕ → Rooted) (L : Rooted) (P : ℕ → Unary),
      (∃ D, ∀ j, boundedBy D (A j)) →
      converges A L →
      (∃ R : ℕ → ℕ, ∀ i j, localAt (P i) (R i) (A j)) →
      (∃ S : ℕ → ℕ, ∀ i, ∀ j ≥ i, ∀ y ∈ disk (A j).G (A j).root (S i),
        holds (P i) (A j).G y) →
      ∀ y : L.V, ∀ i, holds (P i) L.G y := by sorry

end OMA.S_mo_254454_c2
