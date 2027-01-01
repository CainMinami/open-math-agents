-- corrects: mo-435151
import Mathlib

/-!
https://mathoverflow.net/questions/435151

Use closed hemispheres and count indexed observations, including boundary points.
For each subset of indices, try the two signs at each of the k+1 coordinates.
Each trial is a linear feasibility problem in the normal v. Keep a subset when
some trial succeeds, then take one of greatest cardinality. The theorem gives
the exact optimum and recovers an optimal hemisphere from every winning trial.
-/

namespace OMA.S_mo_435151_c2

variable {k n : ℕ}

def unitVector (u : Fin (k + 1) → ℝ) : Prop := (∑ j, u j ^ 2) = 1

noncomputable def covered (x : Fin n → Fin (k + 1) → ℝ)
    (u : Fin (k + 1) → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 ≤ ∑ j, u j * x i j

def trial (x : Fin n → Fin (k + 1) → ℝ) (S : Finset (Fin n))
    (v : Fin (k + 1) → ℝ) : Prop :=
  (∃ j, v j = 1 ∨ v j = -1) ∧ ∀ i ∈ S, 0 ≤ ∑ j, v j * x i j

noncomputable def feasible (x : Fin n → Fin (k + 1) → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter fun S => ∃ v, trial x S v

noncomputable def unitNormal (v : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  fun j => v j / Real.sqrt (∑ l, v l ^ 2)

theorem main :
    ∀ (k n : ℕ) (x : Fin n → Fin (k + 1) → ℝ), (∀ i, unitVector (x i)) →
      let m := (feasible x).sup Finset.card
      (∃ S ∈ feasible x, S.card = m) ∧
      IsGreatest {c : ℕ | ∃ u, unitVector u ∧ (covered x u).card = c} m ∧
      ∀ S : Finset (Fin n), S.card = m → ∀ v, trial x S v →
        unitVector (unitNormal v) ∧ covered x (unitNormal v) = S := by sorry

end OMA.S_mo_435151_c2
