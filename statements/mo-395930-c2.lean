-- corrects: mo-395930
import Mathlib.Init

/-!
Strong normalization and cut elimination, https://mathoverflow.net/questions/395930
Credit: @pankajarm
Background for Trebor's question on Loader and Gentzen. For implicational
natural deduction we prove simultaneous substitution of derivations and
use it to eliminate an explicit cut rule while preserving derivability.
Ordinary implication elimination remains available. This does not establish
strong normalization or cut elimination for the classical sequent calculus.
-/

namespace OMA.S_mo_395930_c2

inductive Formula where
  | atom : Nat → Formula
  | arr : Formula → Formula → Formula

inductive ND : List Formula → Formula → Prop where
  | hyp {Γ A} : A ∈ Γ → ND Γ A
  | arrI {Γ A B} : ND (A :: Γ) B → ND Γ (.arr A B)
  | arrE {Γ A B} : ND Γ (.arr A B) → ND Γ A → ND Γ B

inductive Extended : List Formula → Formula → Prop where
  | base {Γ A} : ND Γ A → Extended Γ A
  | arrI {Γ A B} : Extended (A :: Γ) B → Extended Γ (.arr A B)
  | arrE {Γ A B} : Extended Γ (.arr A B) → Extended Γ A → Extended Γ B
  | cut {Γ A B} : Extended Γ A → Extended (A :: Γ) B → Extended Γ B

theorem main :
    (∀ Γ Δ A, ND Γ A → (∀ B ∈ Γ, ND Δ B) → ND Δ A) ∧
    (∀ Γ A, Extended Γ A ↔ ND Γ A) := by sorry

end OMA.S_mo_395930_c2
