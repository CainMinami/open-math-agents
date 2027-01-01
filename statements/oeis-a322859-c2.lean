-- corrects: oeis-a322859
import Mathlib

/-!
M. Farrokhi D. G., OEIS A322859, https://oeis.org/A322859 (CC BY-SA 4.0).
Original formalization by @jatin6. The offset is 0, with initial terms
1, 1, 2, 4, 14. Both positions and values below start at 1.
We test the bounds from n = 3 (both factors positive), and irreducibility
for positive degree. A permutation lists the old indices in the new order.
-/

namespace OMA.S_oeis_a322859_c2

def labels (p : List ℕ) : List ℤ :=
  (p.zipIdx 1).map fun (v, i) => 2 * (v : ℤ) - (i : ℤ)

def a (n : ℕ) : ℕ :=
  ((List.range' 1 n).permutations'.filter fun p => (labels p).Nodup).length

noncomputable def poly {n : ℕ} (σ : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  ∑ i : Fin n, Polynomial.C (a ((σ i).val + 1) : ℤ) * Polynomial.X ^ i.val

def exceptional {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  let order := (List.finRange n).map fun i => (σ i).val + 1
  n = 7 ∧ (order = [7,2,5,6,4,1,3] ∨ order = [3,1,4,6,5,2,7])

theorem main :
    Filter.Tendsto (fun n : ℕ => Real.log ((n.factorial : ℝ) / a n) / Real.log n)
      Filter.atTop (nhds 1) ∧
    (∀ n : ℕ, 3 ≤ n →
      ((n : ℤ) - 2) * a (n-1) ≤ (a n : ℤ) ∧
      (a n : ℤ) ≤ ((n : ℤ) - 1) * a (n-1)) ∧
    (∀ n : ℕ, 2 ≤ n → Irreducible (poly (Equiv.refl (Fin n)))) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ σ : Equiv.Perm (Fin n),
      Irreducible (poly σ) ↔ ¬ exceptional σ) := by
  sorry

end OMA.S_oeis_a322859_c2
