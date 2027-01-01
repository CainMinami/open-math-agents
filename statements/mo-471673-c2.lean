-- corrects: mo-471673
import Mathlib

/-!
# Least number of fixed-radius closed disks covering a continuous graph
MathOverflow 471673, yhay81, https://mathoverflow.net/questions/471673

An exact limit formula. Sample the domain in any dense order. For each prefix
solve a finite feasibility problem in the coordinates of k unrestricted centres
(each sample gives a disjunction of k quadratic inequalities), minimizing k.
The supremum of these integers is the graph minimum, and the sequence is
eventually constant at that value. This gives no stopping test from a plateau.
-/

namespace OMA.S_mo_471673_c2

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def feasible {X : Type} (g : X → Plane) (r : ℝ) (s : Set X) : Set ℕ :=
  {k | ∃ c : Fin k → Plane, ∀ x ∈ s, ∃ j, dist (g x) (c j) ≤ r}

noncomputable def prefixCount {X : Type} (g : X → Plane) (r : ℝ) (u : ℕ → X)
    (m : ℕ) : ℕ := sInf (feasible g r (u '' Set.Iio m))

theorem main :
    ∀ (a b r : ℝ) (f : Set.Icc a b → ℝ), a ≤ b → Continuous f → 0 < r →
      ∀ u : ℕ → Set.Icc a b, DenseRange u →
        let g : Set.Icc a b → Plane := fun x => !₂[(x : ℝ), f x]
        let p := prefixCount g r u
        let N := sSup (Set.range p)
        IsLeast (feasible g r Set.univ) N ∧
          ∃ M : ℕ, ∀ m ≥ M, p m = N := by
  sorry

end OMA.S_mo_471673_c2
