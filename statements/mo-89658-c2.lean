-- corrects: mo-89658
import Mathlib

/-!
# Minimum nonzero weight from Tanner graph neighborhoods

Each check vertex i has variable neighbors N i. These lists describe an
arbitrary finite bipartite graph. The positive weight spectrum is exactly
the set of sizes of nonempty selections meeting every neighborhood evenly.
For the zero code both sets are empty and neither has a least element.

Source: https://mathoverflow.net/questions/89658
-/

namespace OMA.S_mo_89658_c2

def checkMatrix {m n : ℕ} (N : Fin m → Finset (Fin n)) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => if j ∈ N i then 1 else 0

def weights {m n : ℕ} (N : Fin m → Finset (Fin n)) : Set ℕ :=
  {d | ∃ x : Fin n → ZMod 2, x ≠ 0 ∧ (checkMatrix N).mulVec x = 0 ∧
    (Finset.univ.filter (fun j => x j ≠ 0)).card = d}

def sizes {m n : ℕ} (N : Fin m → Finset (Fin n)) : Set ℕ :=
  {d | ∃ S : Finset (Fin n), S.Nonempty ∧ (∀ i, Even (N i ∩ S).card) ∧ S.card = d}

theorem main : ∀ m n : ℕ, ∀ N : Fin m → Finset (Fin n),
    weights N = sizes N ∧
    ∀ d : ℕ, IsLeast (weights N) d ↔ IsLeast (sizes N) d := by sorry

end OMA.S_mo_89658_c2
