-- corrects: mo-371875
import Mathlib

/-!
Generator numbers represent the maps in the question. Supply equations in increasing
priority order, for example by shortlex, with a numerical rank encoding that order
on the finite input. Even on unsorted input only strictly lower ranks are used.
Search tries both directions at every cut, including insertions of empty sides.
The budget bounds the number of rewrites per path. Failure just keeps the equation.
-/

namespace OMA.S_mo_371875_c2

abbrev Word := List ℕ
abbrev Eqn := Word × Word

def moves (w a b : Word) : List Word :=
  (List.range (w.length + 1)).filterMap fun i =>
    if (w.drop i).take a.length = a then
      some (w.take i ++ b ++ (w.drop i).drop a.length)
    else none

def neighbors (rs : List Eqn) (w : Word) : List Word :=
  rs.flatMap fun r => moves w r.1 r.2 ++ moves w r.2 r.1

def reaches (rs : List Eqn) (goal : Word) : ℕ → Word → Bool
  | 0, w => w == goal
  | n + 1, w => w == goal || (neighbors rs w).any (reaches rs goal n)

def smaller (rank : Eqn → ℕ) (e : Eqn) (rs : List Eqn) : List Eqn :=
  rs.filter fun r => decide (rank r < rank e)

def prune (rank : Eqn → ℕ) (fuel : ℕ) (input : List Eqn) : List Eqn :=
  input.foldl (fun rs e =>
    if reaches (smaller rank e rs) e.2 fuel e.1 then rs else rs ++ [e]) []

def holds {M : Type} [Monoid M] (f : ℕ → M) (e : Eqn) : Prop :=
  (e.1.map f).prod = (e.2.map f).prod

def byLength (e : Eqn) : ℕ := e.1.length + e.2.length

theorem main :
    (∀ (rank : Eqn → ℕ) (fuel : ℕ) (input : List Eqn),
      let kept := prune rank fuel input
      kept.Sublist input ∧
      ∀ e ∈ input, e ∉ kept →
        ∀ (M : Type) [Monoid M] (f : ℕ → M),
          (∀ r ∈ smaller rank e kept, holds f r) → holds f e) ∧
    (let a := 69
     let b := 64
     let c := 175
     prune byLength 2 [([b,a],[a,b]), ([a,c],[c,a]), ([a,b,c],[b,c,a])] =
        [([b,a],[a,b]), ([a,c],[c,a])]) := by sorry

end OMA.S_mo_371875_c2
