-- corrects: mo-111344
import Mathlib

/-!
MathOverflow 111344. Use the Fourier definition of periodic Sobolev spaces,
p = 2, k = 1. In a real orthonormal basis ordered as constant, cosine and
sine of frequency one, cosine and sine of frequency two, etc., n+1 is
comparable to the usual Japanese bracket of the frequency. The intersection
of all orders represents smooth functions. Operators are evaluated only on
their stated domains. Boundedness is expressed on the closed unit ball.

The final criterion applies to any bounded composition T, in particular
T = A* A between the outer Banach spaces whenever both extensions exist.
-/
namespace OMA.S_mo_111344_c2
open scoped NNReal
noncomputable section

abbrev SeqR := ℕ → ℝ
def term (s : ℕ) (x : SeqR) (n : ℕ) := (((n : ℝ) + 1) ^ s * x n) ^ 2
def H (s : ℕ) (x : SeqR) := Summable (term s x)
def Smooth (x : SeqR) := ∀ s, H s x
def pairing (x y : SeqR) := ∑' n, x n * y n

def BoundedAt (s t : ℕ) (A : SeqR → SeqR) : Prop :=
  (∀ x, H s x → H t (A x)) ∧
  (∀ x y, H s x → H s y → A (x + y) = A x + A y) ∧
  (∀ (a : ℝ) x, H s x → A (a • x) = a • A x) ∧
  ∃ C : ℝ, ∀ x, H s x → (∑' n, term s x n) ≤ 1 → (∑' n, term t (A x) n) ≤ C

def FirstOrder (A : SeqR → SeqR) := BoundedAt 2 1 A ∧ ∀ x, Smooth x → Smooth (A x)
def Adj (A B : SeqR → SeqR) := ∀ x y, Smooth x → Smooth y →
  pairing (A x) y = pairing x (B y)

theorem main :
    (∃ A, FirstOrder A ∧ ¬ ∃ B, Adj A B ∧ ∀ y, Smooth y → H 0 (B y)) ∧
    (∃ A B, FirstOrder A ∧ BoundedAt 1 0 B ∧ (∀ y, Smooth y → Smooth (B y)) ∧
      Adj A B ∧ Set.InjOn A {x | H 2 x} ∧ ¬ Set.SurjOn (B ∘ A) {x | H 2 x} {x | H 0 x}) ∧
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F),
      Function.Bijective T ↔ DenseRange T ∧ ∃ C : ℝ≥0, ∀ x, ‖x‖ ≤ (C : ℝ) * ‖T x‖) := by sorry

end
end OMA.S_mo_111344_c2
