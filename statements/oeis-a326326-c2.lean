-- corrects: oeis-a326326
import Mathlib

namespace OMA.S_oeis_a326326_c2

open Polynomial

/-!
OEIS A326326, Werner Schulte's conjecture. We use Ian Duff's visible-entry
interpretation of A132393. The permutation sends each value to its position
(counting from the viewing end). A value is visible iff every taller value
is farther away. The empty permutation has zero visible entries.
https://oeis.org/A326326
https://oeis.org/A132393
-/

noncomputable def T (n k : ℕ) : ℕ :=
  (∑ j ∈ Finset.range (n + 1), ascPochhammer ℕ j).coeff k

def visible {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j, i < j → p i < p j

noncomputable def records {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  by classical exact (Finset.univ.filter (visible p)).card

noncomputable def A132393 (n k : ℕ) : ℕ :=
  by classical exact (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => records p = k)).card

theorem main : ∀ n k : ℕ, k ≤ n → T n k = ∑ i ∈ Finset.range (n + 1), A132393 i k := by
  sorry

end OMA.S_oeis_a326326_c2
