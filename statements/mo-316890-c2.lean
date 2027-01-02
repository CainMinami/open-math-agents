-- corrects: mo-316890
import Mathlib

/-!
# Bounds on singular values of invertible zero-one matrices
Jacqueline de Beaudrap, https://mathoverflow.net/questions/316890 (CC BY-SA 4.0).
The follow-up under Robert Israel's answer asks about inverse polynomial lower bounds.

We give the best dimension-only lower and upper bounds, in variational form.
For a unit direction x, sweep the binary rows in increasing order of squared
subset sum (decreasing for the upper bound). Record the costs where the rank
increases. In the triangular case take one optimal subset sum per pivot.
These formulas use only individual binary vectors and a sphere, without a
search over invertible matrices. Both endpoints are attained. We also give
elementary numerical bounds and rule out every inverse polynomial lower
bound even with the triangular restriction.
-/

namespace OMA.S_mo_316890_c2
open Matrix
noncomputable section

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def binary {n : ℕ} (r : Row n) : Prop := ∀ j, r j = 0 ∨ r j = 1

def admissible {n : ℕ} (tri : Bool) (A : Mat n) : Prop :=
  (∀ i, binary (A i)) ∧ A.det ≠ 0 ∧
    (tri = true → ∀ i j, j < i → A i j = 0)

def sv {n : ℕ} (A : Mat n) (i : Fin n) : ℝ :=
  A.toEuclideanLin.singularValues i.val

def cost {n : ℕ} (s : ℝ) (x : E n) (r : Row n) : ℝ :=
  s * (r ⬝ᵥ (WithLp.ofLp x)) ^ 2

def threshold {n : ℕ} (w : Row n → ℝ) (k : Fin n) : ℝ :=
  sInf {t : ℝ | k.val < Module.finrank ℝ
    (Submodule.span ℝ {r : Row n | binary r ∧ w r ≤ t})}

def pivotCost {n : ℕ} (w : Row n → ℝ) (i : Fin n) : ℝ :=
  sInf {t : ℝ | ∃ r : Row n, binary r ∧ r i = 1 ∧ (∀ j, j < i → r j = 0) ∧ w r = t}

/-- The sign s = 1 gives the lower endpoint squared, s = -1 the negative
of the upper endpoint squared. -/
def edge (n : ℕ) (tri : Bool) (s : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ x : E n, ‖x‖ = 1 ∧
    (∑ i, (if tri then pivotCost (cost s x) i else threshold (cost s x) i)) = t}

def values (n : ℕ) (tri : Bool) : Set ℝ :=
  {v | ∃ A : Mat n, admissible tri A ∧ ∃ i : Fin n, sv A i = v}

theorem main :
    (∀ (n : ℕ), 0 < n → ∀ tri : Bool,
      IsLeast (values n tri) (Real.sqrt (edge n tri 1)) ∧
      IsGreatest (values n tri) (Real.sqrt (-edge n tri (-1))) ∧
      ∀ v ∈ values n tri, 1 ≤ (n : ℝ) ^ (n - 1) * v ∧ v ≤ (n : ℝ)) ∧
    (∀ (d : ℕ) (c : ℝ), 0 < c → ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ∃ A : Mat n, admissible true A ∧
        (n : ℝ) ^ d * A.toEuclideanLin.singularValues (n - 1) < c) := by
  sorry

end
end OMA.S_mo_316890_c2
