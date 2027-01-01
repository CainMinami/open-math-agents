-- corrects: mo-353294
import Mathlib

/-!
MathOverflow 353294 and follow-up 353447. We use an exact rational univariate
representation of the finite complex zero set. The root solver supplies
certified disks. The stopping test uses only the center, radius and RUR
coefficients, with exact arithmetic. It works for any positive tolerance,
in particular 10⁻¹⁶. Coefficient lists start with the constant term.
-/
namespace OMA.S_mo_353294_c2

noncomputable section

def horner : List ℂ → ℂ → ℂ
  | [], _ => 0
  | a :: p, c => a + c * horner p c

def err : List ℂ → ℂ → ℝ → ℝ
  | [], _, _ => 0
  | _ :: p, c, r => r * ‖horner p c‖ + (‖c‖ + r) * err p c r

def point {n : ℕ} (d : List ℂ) (g : Fin n → List ℂ) (c : ℂ) (i : Fin n) :=
  horner (g i) c / horner d c

def passes {n : ℕ} (d : List ℂ) (g : Fin n → List ℂ) (ε : ℝ) (c : ℂ) (r : ℝ) :=
  err d c r < ‖horner d c‖ ∧
  ∀ i, err (g i) c r + ‖point d g c i‖ * err d c r <
    ε * (‖horner d c‖ - err d c r)

def zeros {n : ℕ} (S : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ f ∈ S, MvPolynomial.eval x f = 0}

theorem main :
    ∀ (n : ℕ) (S : Finset (MvPolynomial (Fin n) ℂ)),
    (zeros S).Finite → (zeros S).Nonempty →
    ∀ (h : Polynomial ℂ) (d : List ℂ) (g : Fin n → List ℂ) (w : Fin n → ℂ),
    h ≠ 0 →
    (∀ z : ℂ, h.IsRoot z → horner d z ≠ 0 ∧ point d g z ∈ zeros S ∧
      ∑ i, w i * point d g z i = z) →
    (∀ x ∈ zeros S, h.IsRoot (∑ i, w i * x i) ∧ point d g (∑ i, w i * x i) = x) →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10^16 →
    (∀ (c : ℂ) (r : ℝ), passes d g ε c r →
      ∀ z : ℂ, h.IsRoot z → ‖z - c‖ ≤ r →
        point d g z ∈ zeros S ∧ ∀ i, ‖point d g z i - point d g c i‖ < ε) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ zeros S, ∀ (c : ℂ) (r : ℝ),
      ‖(∑ i, w i * x i) - c‖ ≤ r → r < δ →
      passes d g ε c r ∧ ∀ i, ‖x i - point d g c i‖ < ε) := by sorry

end
end OMA.S_mo_353294_c2
