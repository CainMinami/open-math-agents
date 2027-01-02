-- corrects: mo-121477
import Mathlib

/-!
MathOverflow 121477. Write the symmetric quadratic form as (a,b,c)
with off-diagonal entry b. Its positive definite unit sublevel ellipse
has area π / √(ac − b²), the standard semiaxis product formula.

Maximize ac − b² over the finite polynomial constraints below. They
encode positive semidefiniteness of the variable and each input minus
the variable. The closed relaxation attains its maximum and every
maximizer gives a genuine ellipse, optimal even among translated ones.
-/

namespace OMA.S_mo_121477_c2

abbrev Shape := ℝ × ℝ × ℝ

def det (h : Shape) : ℝ := h.1 * h.2.2 - h.2.1 ^ 2

def definite (h : Shape) : Prop := 0 < h.1 ∧ 0 < h.2.2 ∧ 0 < det h

def psd (h : Shape) : Prop := 0 ≤ h.1 ∧ 0 ≤ h.2.2 ∧ 0 ≤ det h

def q (h : Shape) (x y : ℝ) : ℝ :=
  h.1 * x ^ 2 + 2 * h.2.1 * x * y + h.2.2 * y ^ 2

def ellipse (h : Shape) (u v : ℝ) : Set (ℝ × ℝ) :=
  {p | q h (p.1 - u) (p.2 - v) ≤ 1}

noncomputable def area (h : Shape) : ℝ := Real.pi / Real.sqrt (det h)

def feasible {n : ℕ} (A : Fin n → Shape) : Set Shape :=
  {h | psd h ∧ ∀ i, psd (A i - h)}

theorem main :
    ∀ (n : ℕ), 2 < n → ∀ (A : Fin n → Shape), (∀ i, definite (A i)) →
      (∃ h, IsMaxOn det (feasible A) h ∧ h ∈ feasible A) ∧
      ∀ h ∈ feasible A, IsMaxOn det (feasible A) h →
        definite h ∧ (∀ i, ellipse (A i) 0 0 ⊆ ellipse h 0 0) ∧
        ∀ k, definite k → ∀ u v : ℝ, (∀ i, ellipse (A i) 0 0 ⊆ ellipse k u v) →
          area h ≤ area k := by sorry

end OMA.S_mo_121477_c2
