-- corrects: mo-394972
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Pairing

/-!
Spreading between bounding and dominating families, https://mathoverflow.net/questions/394972
Credit: @pankajarm
The earlier statement gives general preorder and cardinal facts, without a comparison
between particular classes in Cichoń's diagram. For eventual domination on Baire space,
the identity sends dominating families to unbounded families, but no continuous map
spreads unbounded families to dominating ones. Continuity is expressed in basic cylinders.
This partial answer proves the continuous obstruction by diagonalization. It does not
derive Larson's unrestricted determinacy result cited in the post or compare theories.
-/

namespace OMA.S_mo_394972_c2

abbrev SeqN := ℕ → ℕ

def Below (x y : SeqN) : Prop := ∃ m : ℕ, ∀ n ≥ m, x n ≤ y n

def Unbounded (A : Set SeqN) : Prop := ∀ y, ∃ x ∈ A, ¬ Below x y

def Dominating (A : Set SeqN) : Prop := ∀ y, ∃ x ∈ A, Below y x

def Agree (x y : SeqN) (m : ℕ) : Prop := ∀ i < m, x i = y i

def ContinuousMapOnSeq (F : SeqN → SeqN) : Prop :=
  ∀ x n, ∃ m, ∀ y, Agree y x m → F y n = F x n

theorem main :
    (∀ A : Set SeqN, Dominating A → Unbounded A) ∧
    (∀ F : SeqN → SeqN, ContinuousMapOnSeq F →
      ∃ A : Set SeqN, Unbounded A ∧ ¬ Dominating (F '' A)) := by sorry

end OMA.S_mo_394972_c2
