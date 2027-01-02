-- corrects: mo-307576
import Mathlib

/-!
MathOverflow 307576. Process the indices from right to left. Each row stores
a selection of indices for each attainable union of size strictly below b.
Equal unions have identical future costs, so retain a largest selection per
union. The number of distinct unions may still be exponential.
-/
namespace OMA.S_mo_307576_c2

variable {m : ℕ} (S : Fin m → Finset ℕ)

def keep (a : Finset (Fin m)) : List (Finset (Fin m)) → List (Finset (Fin m))
  | [] => [a]
  | x :: xs =>
    if a.biUnion S = x.biUnion S then
      (if x.card ≤ a.card then a else x) :: xs
    else x :: keep a xs

def mergeRow : List (Finset (Fin m)) → List (Finset (Fin m))
  | [] => []
  | a :: xs => keep S a (mergeRow xs)

def row (b : ℕ) : List (Fin m) → List (Finset (Fin m))
  | [] => [∅]
  | i :: is =>
    let r := row b is
    mergeRow S (r ++ (r.map (fun a => insert i a)).filter
      (fun a => decide ((a.biUnion S).card < b)))

def largest : List (Finset (Fin m)) → Finset (Fin m)
  | [] => ∅
  | a :: xs =>
    let t := largest xs
    if t.card ≤ a.card then a else t

def solve (b : ℕ) : Finset (Fin m) := largest (row S b (List.finRange m))

theorem main : ∀ (m b : ℕ) (S : Fin m → Finset ℕ), 0 < b →
    ((solve S b).biUnion S).card < b ∧
    ∀ T : Finset (Fin m), (T.biUnion S).card < b → T.card ≤ (solve S b).card := by
  sorry

end OMA.S_mo_307576_c2
