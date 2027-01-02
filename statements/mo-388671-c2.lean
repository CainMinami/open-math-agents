-- corrects: mo-388671
import Mathlib

/-!
For each still uncovered vertex x choose a partner y. Trace the two forward
f-orbits in alternation, inserting x → y → f x → f y → ... until the path
closes or joins an earlier path. A repeated source must reuse its old arrow.
Thus cycles are interleaved or traversed with a phase shift, and incoming
branches are attached by the same rule. Each successful insertion consumes
one new vertex. The output lists graphs without multiplicities.
-/
namespace OMA.S_mo_388671_c2

variable {S : Type} [Fintype S] [LinearOrder S]

abbrev Arrows (S : Type) := Finset (S × S)

def sources (r : Arrows S) : Finset S := r.image Prod.fst

def tracePath (f : S → S) : ℕ → Arrows S → S → S → Option (Arrows S)
  | 0, _, _, _ => none
  | n+1, r, x, y =>
    if x ∈ sources r then
      if (x,y) ∈ r then some r else none
    else tracePath f n (insert (x,y) r) y (f x)

def grow (f : S → S) : List S → Arrows S → Finset (Arrows S)
  | [], r => {r}
  | x :: xs, r =>
    if x ∈ sources r then grow f xs r
    else Finset.univ.biUnion fun y =>
      match tracePath f (Fintype.card S + 1) r x y with
      | none => ∅
      | some t => grow f xs t

def roots (f : S → S) := grow f ((Finset.univ : Finset S).sort (· ≤ ·)) ∅

def graphOf (g : S → S) : Arrows S := Finset.univ.image fun x => (x,g x)

def hasRoot (f : S → S) : Bool := decide (roots f).Nonempty

theorem main :
    ∀ (S : Type) [Fintype S] [LinearOrder S] (f : S → S),
      (∀ r, r ∈ roots f ↔ ∃ g : S → S, g ∘ g = f ∧ r = graphOf g) ∧
      (hasRoot f = true ↔ ∃ g : S → S, g ∘ g = f) := by sorry

end OMA.S_mo_388671_c2
