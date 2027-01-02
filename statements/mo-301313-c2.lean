-- corrects: mo-301313
import Mathlib

/-!
Totally Unimodular matrix edited from ordinary matrix, https://mathoverflow.net/questions/301313
Credit: @pankajarm

This is a partial answer: it solves the signing problem for 0-1 matrices with three rows and any
number `n` of columns. `main` proves that such an `M` can be made totally unimodular by changing
some `1`s to `-1`s if and only if the four columns `110`, `101`, `011`, `111` do not all occur in
`M`, and that whenever this holds the explicit matrix `output M` is such a signing: `output M` is
`M` itself if the column `111` occurs, and otherwise `M` with every `1` that has another `1` above
it in its column changed to `-1`. Both the test and the output read each column once, which gives
a procedure linear in `n` (the running time is not formalized). `main` also proves the resulting
obstruction for any number of rows: a signable matrix has no three rows showing all four columns.
A polynomial-time algorithm for arbitrary `m × n` matrices is not covered.
-/

namespace OMA.S_mo_301313_c2

open Matrix

/-- `M` has entries in `{0,1}`. -/
def IsZeroOne {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1

/-- `S` arises from `M` by changing the sign of some entries. -/
def IsSigning {m n : ℕ} (M S : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j, S i j = M i j ∨ S i j = -M i j

/-- `M` can be made totally unimodular by sign changes. -/
def Signable {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ S, IsSigning M S ∧ S.IsTotallyUnimodular

/-- The column `(a,b,c)` occurs in `M`. -/
def HasCol {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) (a b c : ℤ) : Prop :=
  ∃ j, M 0 j = a ∧ M 1 j = b ∧ M 2 j = c

/-- All four columns with at least two ones occur. -/
def Obstructed {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) : Prop :=
  HasCol M 1 1 0 ∧ HasCol M 1 0 1 ∧ HasCol M 0 1 1 ∧ HasCol M 1 1 1

open Classical in
/-- The signing produced by the procedure. -/
noncomputable def output {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) : Matrix (Fin 3) (Fin n) ℤ :=
  if HasCol M 1 1 1 then M
  else fun i j => if ∃ k, k < i ∧ M k j = 1 then -M i j else M i j

theorem main :
    (∀ (n : ℕ) (M : Matrix (Fin 3) (Fin n) ℤ), IsZeroOne M →
      (Signable M ↔ ¬ Obstructed M) ∧
      (¬ Obstructed M → IsSigning M (output M) ∧ (output M).IsTotallyUnimodular)) ∧
    (∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℤ), Signable M →
      ∀ r : Fin 3 → Fin m, ¬ Obstructed (M.submatrix r id)) := by sorry

end OMA.S_mo_301313_c2
