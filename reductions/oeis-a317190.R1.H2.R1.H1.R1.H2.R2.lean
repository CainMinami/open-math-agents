import OMAReductions.R_oeis_a317190_R1_H2_R1_H1_R1

/-!
Count the columns that exit through the lower edge of the square.
Every column c contains the label by row 3*c+v. Of the first t+1
columns at most one uses the main diagonal. The other columns are
accounted for by the two axial counts or by crossings of row t.

This leaves two estimates involving only positions strictly below the
diagonal. The first compares the number of crossings to half the
total count in a triangle, without reference to parity. The second
compares the odd and even antidiagonals in that triangle.
-/

namespace OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R2

open Finset Filter OMA.S_oeis_a317190

/-- Column coverage with an explicit search bound for crossings. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ v t : ℕ,
      t ≤ ((Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card +
        ((Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card +
        ((range (t+1)).filter (fun c => ∃ r ≤ 3*c+v, t < r ∧ a r c = v)).card

/-- Crossings versus all lower hits in the triangle of coordinate sum at most 2t. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
      2 * (((range (t+1)).filter (fun c => ∃ r ≤ 3*c+v, t < r ∧ a r c = v)).card : ℝ) ≤
        (((Icc 1 t).filter (fun n => ∃ k < n, a (2*n-k) k = v)).card : ℝ) +
        (((range t).filter (fun n => ∃ k ≤ n, a (2*n+1-k) k = v)).card : ℝ) + ε*t

/-- The odd lower antidiagonals have at most a sublinear excess. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ → ℕ, (∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)) →
    ∀ v : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
      (((range t).filter (fun n => ∃ k ≤ n, a (2*n+1-k) k = v)).card : ℝ) ≤
        (((Icc 1 t).filter (fun n => ∃ k < n, a (2*n-k) k = v)).card : ℝ) + ε*t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a317190_R1_H2_R1_H1_R1.H2 := by
  intro coverage crossing parity a _ ha v
  dsimp only
  intro ε he
  filter_upwards [crossing a ha v ε he, parity a ha v ε he] with t hcr hp
  have h := coverage a ha v t
  have h' : (t : ℝ) ≤
      (((Icc 1 t).filter (fun n => ∃ r < n, a r n = v)).card : ℝ) +
      (((Icc 1 t).filter (fun n => ∃ k < n, a n k = v)).card : ℝ) +
      (((range (t+1)).filter (fun c => ∃ r ≤ 3*c+v, t < r ∧ a r c = v)).card : ℝ) := by
    exact_mod_cast h
  linarith only [h', hcr, hp]

end OMA.R_oeis_a317190_R1_H2_R1_H1_R1_H2_R2
