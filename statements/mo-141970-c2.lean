-- corrects: mo-141970
import Mathlib

/-!
# An optimization problem over real symmetric matrices
MathOverflow 141970, Binzhou Xia.

An exact countable formula. Test rational matrices in a fixed box at every
precision. The upper cut of attainable thresholds gives the optimal score.
Retain approximate equality to this value, then repeat for each entry to
break ties. No selection from an unspecified set of optimizers is required.
-/
namespace OMA.S_mo_141970_c2
open Matrix
noncomputable section
variable {n s : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def feasible (T : ℝ) (A : Mat n) : Prop :=
  A.IsSymm ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧
  (∀ j, ∑ i, A i j = 1) ∧ A.trace = T

def pairs (n : ℕ) := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2

def score (P : Matrix (Fin n) (Fin s) ℝ) (A : Mat n) : ℝ :=
  let Q := A⁻¹ * P
  if h : (pairs n).Nonempty then
    (pairs n).inf' h fun p => Real.sqrt (∑ k, (Q p.1 k - Q p.2 k)^2)
  else 0

def residual (T : ℝ) (A : Mat n) : ℝ :=
  |A.trace - T| + ∑ j, (|(∑ i, A i j) - 1| +
    ∑ i, (|A i j - A j i| + if i = j then 0 else max (A i j) 0))

def eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

abbrev Test (n : ℕ) := ℕ → Mat n → Prop

def start (n : ℕ) (T : ℝ) : Test n := fun k A =>
  (∀ i j, |A i j| < T + 1) ∧ residual T A < eps k

def liftRat (B : Matrix (Fin n) (Fin n) ℚ) : Mat n := B.map Rat.cast

def cut (R : Test n) (f : Mat n → ℝ) : ℝ :=
  sSup {r : ℝ | ∀ k, ∃ B : Matrix (Fin n) (Fin n) ℚ,
    R k (liftRat B) ∧ r < f (liftRat B)}

def refineTest (R : Test n) (f : Mat n → ℝ) : Test n := fun k A =>
  R k A ∧ |f A - cut R f| < eps k

def entry (p : Fin n × Fin n) (A : Mat n) := A p.1 p.2

def select (R : Test n) (l : List (Fin n × Fin n)) : Test n :=
  l.foldl (fun S p => refineTest S (entry p)) R

def answer (P : Matrix (Fin n) (Fin s) ℝ) (T : ℝ) : Mat n :=
  let S := select (refineTest (start n T) (score P)) Finset.univ.toList
  Matrix.of fun i j => cut S (entry (i,j))

theorem main : ∀ (n s : ℕ), 2 ≤ n → ∀ (P : Matrix (Fin n) (Fin s) ℝ),
    (∀ i j, 0 < P i j) → ∀ T : ℝ, (n : ℝ) ≤ T →
    feasible T (answer P T) ∧ IsUnit (answer P T).det ∧
    ∀ A : Mat n, feasible T A → score P A ≤ score P (answer P T) := by sorry

end
end OMA.S_mo_141970_c2
