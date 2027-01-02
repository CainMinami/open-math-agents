-- corrects: mo-309419
import Mathlib

/-!
# Simultaneous congruence of two real forms

For each pair of forms record all globally valid quartic lower bounds on
their Gram matrices on arbitrary tuples of vectors (including dependent tuples).
This invariant detects the closure of the congruence orbit. To distinguish
degenerations we also record the dimension of a linear intertwiner space
from the prescribed pencil. Neither test requires solving congruence equations.

Source https://mathoverflow.net/questions/309419
-/

namespace OMA.S_mo_309419_c2

open Matrix
open scoped Matrix.Norms.Frobenius

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Coefficients of globally nonnegative quartic tests. -/
def bounds {n : ℕ} (A B : Mat n) : Set (Mat n × Mat n × ℝ) :=
  {t | ∀ X : Mat n, t.2.2 ≤ ‖Xᵀ * A * X - t.1‖ ^ 2 + ‖Xᵀ * B * X - t.2.1‖ ^ 2}

/-- Linear equations for morphisms of two-arrow representations. -/
def pencilMap {n : ℕ} (A B C E : Mat n) : (Mat n × Mat n) →ₗ[ℝ] (Mat n × Mat n) where
  toFun z := (A * z.1 - z.2 * C, B * z.1 - z.2 * E)
  map_add' := by intros; simp [mul_add, add_mul]; constructor <;> abel
  map_smul' := by intros; simp [smul_sub]

noncomputable def nullity {n : ℕ} (A B C E : Mat n) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (pencilMap A B C E))


/-- The ordered Sylvester normal form with `p` positive and `q` negative entries. -/
def D (n p q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => if i.val < p then 1 else if i.val < p + q then -1 else 0

/-- The Darboux normal form with `m` leading blocks and zero entries elsewhere. -/
def J (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  let U : Matrix (Fin n) (Fin n) ℝ := of fun i j =>
    if i.val / 2 < m ∧ i.val % 2 = 0 ∧ j.val = i.val + 1 then 1 else 0
  U - Uᵀ

open scoped Classical in
theorem main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
      Bᵀ = -B →
      ∀ (p q m : ℕ),
        p = (Finset.univ.filter fun i => 0 < hA.eigenvalues i).card →
        q = (Finset.univ.filter fun i => hA.eigenvalues i < 0).card →
        B.rank = 2 * m →
        ((∃ P : Matrix (Fin n) (Fin n) ℝ,
          IsUnit P ∧ Pᵀ * A * P = D n p q ∧ Pᵀ * B * P = J n m) ↔
        (bounds A B = bounds (D n p q) (J n m) ∧
          nullity A B (D n p q) (J n m) =
            nullity (D n p q) (J n m) (D n p q) (J n m))) := by
  sorry

end OMA.S_mo_309419_c2
