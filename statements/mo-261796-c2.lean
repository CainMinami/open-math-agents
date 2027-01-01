-- corrects: mo-261796
import Mathlib

/-!
For the ordered two-site average of a traceless Hermitian operator, the
squared normalized trace norm is at most 4/(m-1) times the normalized
Hilbert-Schmidt energy of the local operator. Only overlapping pairs
contribute to the second moment. For identity partial traces one can
apply this estimate to the centered operator A - I/d.
-/
namespace OMA.S_mo_261796_c2
open Matrix
abbrev Sites (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}
abbrev Pair (d : ℕ) := Fin d × Fin d
abbrev Word (m d : ℕ) := Fin m → Fin d

def lift {m d : ℕ} (A : Matrix (Pair d) (Pair d) ℂ) (p : Sites m) :
    Matrix (Word m d) (Word m d) ℂ := fun x y =>
  if ∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k then
    A (x p.val.1, x p.val.2) (y p.val.1, y p.val.2)
  else 0

noncomputable def average {m d : ℕ} (A : Matrix (Pair d) (Pair d) ℂ) :=
  ((m : ℝ) * (m - 1))⁻¹ • ∑ p : Sites m, lift A p

def Bound {m d : ℕ} (A : Matrix (Pair d) (Pair d) ℂ)
    (B : Matrix (Word m d) (Word m d) ℂ) : Prop :=
  ∃ h : B.IsHermitian,
    ((∑ k, |h.eigenvalues k|) / (d : ℝ)^m)^2 ≤
      4 / (m - 1 : ℝ) * ((∑ i, ∑ j, ‖A i j‖^2) / (d : ℝ)^2)

theorem main : ∀ (m d : ℕ) (A : Matrix (Pair d) (Pair d) ℂ),
    2 ≤ m → 0 < d → A.IsHermitian →
    (A.trace = 0 → Bound A (average (m := m) A)) ∧
    (((∀ i j : Fin d, (∑ k : Fin d, A (i,k) (j,k)) = if i = j then 1 else 0) ∨
      (∀ i j : Fin d, (∑ k : Fin d, A (k,i) (k,j)) = if i = j then 1 else 0)) →
      Bound (A - (d : ℝ)⁻¹ • 1) (average (m := m) A - (d : ℝ)⁻¹ • 1)) := by
  sorry
end OMA.S_mo_261796_c2
