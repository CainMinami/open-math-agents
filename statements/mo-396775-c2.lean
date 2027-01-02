-- corrects: mo-396775
import Mathlib

/-!
For every dimension greater than one, identify the native space by all of its
closed balls. The finite quadratic tests involve only point values and the
coordinates, so membership and the exact norm need no reference to a completion.
Source: https://mathoverflow.net/questions/396775
-/

namespace OMA.S_mo_396775_c2

abbrev Point (n : ℕ) := Fin n → Set.Ioi (0 : ℝ)

noncomputable def K {n : ℕ} (x y : Point n) : ℝ :=
  (∑ i, min (x i).val (y i).val) / (∑ i, max (x i).val (y i).val)

theorem main : ∀ n : ℕ, 1 < n →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (Point n) ℝ),
      (∀ x y : Point n, RKHS.kernel H x y 1 = K x y) ∧
      ∀ (f : Point n → ℝ) (R : ℝ) (_ : 0 ≤ R),
        (∃ g : H, ‖g‖ ≤ R ∧ RKHS.coeCLM ℝ g = f) ↔
        ∀ c : Point n →₀ ℝ,
          (c.sum fun x a => a * f x) ^ 2 ≤
            R ^ 2 * c.sum (fun x a => c.sum fun y b => a * b * K x y) := by sorry

end OMA.S_mo_396775_c2
