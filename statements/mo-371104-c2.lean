-- corrects: mo-371104
import Mathlib

/-!
# Weak relaxation via finite observations in the continuous dual

MathOverflow 371104, https://mathoverflow.net/questions/371104
-/

namespace OMA.S_mo_371104_c2

/-- Lower bounds certified by finitely many open constraints on dual evaluations. -/
def levels {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → EReal) (x : X) : Set EReal :=
  {a | ∃ (D : Finset (X →L[ℝ] ℝ)) (U : (X →L[ℝ] ℝ) → Set ℝ),
    (∀ l ∈ D, IsOpen (U l) ∧ l x ∈ U l) ∧
    ∀ y : X, (∀ l ∈ D, l y ∈ U l) → a ≤ F y}

/-- The supremum of these bounds is the weak relaxation for arbitrary strongly
lower semicontinuous functionals. It recovers every such quasiconvex functional. -/
theorem main :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (F : X → EReal), LowerSemicontinuous F →
    let f : WeakSpace ℝ X → EReal := fun x => F ((toWeakSpace ℝ X).symm x)
    let g : WeakSpace ℝ X → EReal := fun x => sSup (levels F ((toWeakSpace ℝ X).symm x))
    IsGreatest {h : WeakSpace ℝ X → EReal | LowerSemicontinuous h ∧ h ≤ f} g ∧
      ((∀ a : EReal, Convex ℝ {y | F y ≤ a}) → g = f) := by
  sorry

end OMA.S_mo_371104_c2
