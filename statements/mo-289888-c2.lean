-- corrects: mo-289888
import Mathlib

namespace OMA.S_mo_289888_c2

/-!
https://mathoverflow.net/questions/289888

An algebraic version of Bregman geometry on a set. The coordinates u and
supporting linear forms g require no smooth structure. We characterize
the full three-point law by a potential representation. Orthogonality
uses only the two coordinate maps, independently of the divergence.
-/

def Divergence {X : Type} (D : X → X → ℝ) : Prop :=
  (∀ x, D x x = 0) ∧ ∀ x y, x ≠ y → 0 < D x y

def pairing {X E : Type} [AddCommGroup E] [Module ℝ E]
    (u : X → E) (g : X → E →ₗ[ℝ] ℝ) (p q r : X) : ℝ :=
  (g q - g r) (u p - u q)

def Geometry {X E : Type} [AddCommGroup E] [Module ℝ E]
    (u : X → E) (g : X → E →ₗ[ℝ] ℝ) (D : X → X → ℝ) : Prop :=
  Divergence D ∧ ∀ p q r, D p r = D q r + D p q + pairing u g p q r

theorem main :
    (∀ (X E : Type) [Nonempty X] [AddCommGroup E] [Module ℝ E]
      (u : X → E) (g : X → E →ₗ[ℝ] ℝ) (D : X → X → ℝ),
      (Geometry u g D ↔ ∃ F : X → ℝ,
        (∀ p q, p ≠ q → F q + g q (u p - u q) < F p) ∧
        ∀ p q, D p q = F p - F q - g q (u p - u q)) ∧
      (Geometry u g D → ∀ p q r,
        (D q r + D p q = D p r ↔ pairing u g p q r = 0))) ∧
    (∃ (g : ℝ × ℝ → (ℝ × ℝ) →ₗ[ℝ] ℝ) (D : ℝ × ℝ → ℝ × ℝ → ℝ),
      Geometry id g D ∧
      (∃ p q r, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ pairing id g p q r = 0 ∧
        D q r + D p q = D p r) ∧
      ∃ a b c, D a c ≠ D c a ∧ D a b + D b c < D a c ∧
        Real.sqrt (D a b) + Real.sqrt (D b c) < Real.sqrt (D a c)) := by sorry

end OMA.S_mo_289888_c2
