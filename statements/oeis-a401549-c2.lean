-- corrects: oeis-a401549
import Mathlib.Init

/-!
The tetrahedral covering configuration, https://oeis.org/A401549
Credit: @pankajarm
Partial answer for n = 4 in Hugo Pfoertner's entry. We use the regular
tetrahedron scaled to squared radius three and count all distance-preserving
vertex maps, including reflections. An exhaustive list without duplicates
has length 24. We do not prove covering optimality or treat larger n.
-/

namespace OMA.S_oeis_a401549_c2

abbrev I := Fin 4
abbrev Code := I × I × I × I

def pt : I → Int × Int × Int
  | 0 => (1,1,1)
  | 1 => (1,-1,-1)
  | 2 => (-1,1,-1)
  | _ => (-1,-1,1)

def sq (i j : I) : Int :=
  let (a,b,c) := pt i
  let (d,e,f) := pt j
  (a-d)^2 + (b-e)^2 + (c-f)^2

def act (q : Code) (i : I) : I :=
  let (a,b,c,d) := q
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def tables : List Code :=
  let L := List.finRange 4
  L.flatMap fun a => L.flatMap fun b => L.flatMap fun c =>
    L.map fun d => (a,b,c,d)

def symmetries := tables.filter fun q =>
  decide (∀ i j : I, act q i = act q j → i = j)

theorem main :
    (∀ i : I, let (a,b,c) := pt i; a^2+b^2+c^2 = 3) ∧
    (∀ q, q ∈ symmetries ↔ ∀ i j, sq (act q i) (act q j) = sq i j) ∧
    symmetries.Nodup ∧ symmetries.length = 24 := by sorry

end OMA.S_oeis_a401549_c2
