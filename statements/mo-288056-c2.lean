-- corrects: mo-288056
import Mathlib
namespace OMA.S_mo_288056_c2

/-- Rows of the partition `l` to which a box can be added. -/
def addable (l : List ℕ) : List ℕ :=
  (List.range (l.length + 1)).filter (fun i => i = 0 ∨ l.getD i 0 < l.getD (i - 1) 0)

/-- Add one box to row `i` of the partition `l`. -/
def addBox (l : List ℕ) (i : ℕ) : List ℕ :=
  if i < l.length then l.set i (l.getD i 0 + 1) else l ++ [1]

/-- One step of the up-walk applied to a weighted list of partitions. -/
def step (d : List (List ℕ × ℚ)) : List (List ℕ × ℚ) :=
  d.flatMap (fun q => (addable q.1).map (fun i => (addBox q.1 i, q.2 / (addable q.1).length)))

/-- Probability that the up-walk of length `n` from the empty partition lands at `μ`. -/
def walkProb (n : ℕ) (μ : List ℕ) : ℚ :=
  (((step^[n] [([], 1)]).filter (fun q => q.1 = μ)).map (fun q => q.2)).sum

/-!
https://mathoverflow.net/questions/288056
A standard tableau is encoded by its successive shapes. The first component
records the shapes before each insertion, the second the final shape.
The box added at step k carries label k. The enumeration uses no probabilities.
-/
abbrev Chain := List (List ℕ) × List ℕ

def chains : ℕ → List ℕ → List Chain
  | 0, a => [([], a)]
  | n+1, a => (addable a).flatMap fun i =>
      (chains n (addBox a i)).map fun t => (a :: t.1, t.2)

def tableaux (n : ℕ) (μ : List ℕ) : List Chain :=
  (chains n []).filter fun t => t.2 = μ

def degreeProduct (t : Chain) : ℚ :=
  (t.1.map fun a => ((addable a).length : ℚ)).prod

theorem main : ∀ (n : ℕ) (μ : List ℕ),
    walkProb n μ = ((tableaux n μ).map fun t => 1 / degreeProduct t).sum := by
  sorry

end OMA.S_mo_288056_c2
