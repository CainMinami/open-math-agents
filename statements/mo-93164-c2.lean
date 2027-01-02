-- corrects: mo-93164
import Mathlib.Init

/-!
A maximal tableau for a two-row hook, https://mathoverflow.net/questions/93164
Credit: @pankajarm
Partial answer to Matt Davis for shape (n−1,1), using the stated content
rule. Bits select labels 2 through n. A standard tableau is encoded by the
zero-based index of its lone lower box in this list, with the remaining
labels increasing along the first row. The recursion returns a valid index
of maximum score. The representation-theoretic content rule is not derived.
-/

namespace OMA.S_mo_93164_c2

def term (b : Bool) (c : Int) := if b then c else 0

def row (c : Int) : List Bool → Int
  | [] => 0
  | b :: t => term b c + row (c+1) t

def score (c : Int) : List Bool → Nat → Int
  | [], _ => 0
  | b :: t, 0 => term b (-1) + row c t
  | b :: t, i+1 => term b c + score (c+1) t i

def chooseBox (c : Int) : List Bool → Nat
  | [] => 0
  | b :: t =>
    if t = [] then 0 else
    let j := chooseBox (c+1) t + 1
    if score c (b :: t) 0 < score c (b :: t) j then j else 0

theorem main : ∀ w : List Bool, w ≠ [] →
    chooseBox 1 w < w.length ∧
    ∀ j : Nat, j < w.length → score 1 w j ≤ score 1 w (chooseBox 1 w) := by sorry

end OMA.S_mo_93164_c2
