-- corrects: mo-428001
import Mathlib

/-!
https://mathoverflow.net/questions/428001
一个充分条件是正对偶锥中的每个元素都是有限个连续格同态之和的范数极限。
例如在 c₀ 上，ℓ¹ 中的正元素可用坐标截断逼近。
-/
namespace OMA.S_mo_428001_c2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Bidual (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  WeakDual ℝ (StrongDual ℝ X)

noncomputable def J (x : E) : Bidual E :=
  (NormedSpace.inclusionInDoubleDual ℝ E x).toWeakDual

variable [Lattice E]

def positive (f : StrongDual ℝ E) : Prop := ∀ x : E, 0 ≤ x → 0 ≤ f x

def character (f : StrongDual ℝ E) : Prop := ∀ x : E, f |x| = |f x|

def positiveApprox (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] : Prop :=
  ∀ f : StrongDual ℝ X, positive f →
    f ∈ closure {g | ∃ (n : ℕ) (u : Fin n → StrongDual ℝ X),
      (∀ i, character (u i)) ∧ g = ∑ i, u i}

def sol (A : Set E) : Set E := {x | ∃ y ∈ A, |x| ≤ |y|}

/-- 按双对偶的标准锥序，z 同时支配 x 和 -x 等价于 |x| ≤ z。 -/
def upper (x z : Bidual E) : Prop :=
  ∀ f : StrongDual ℝ E, positive f → |x f| ≤ z f

/-- |x| ≤ |y| 等价于 ±y 的每个公共上界也是 ±x 的公共上界。
这里的上界遍历整个双对偶，取 z = |y| 即得通常的模不等式。 -/
def bidualSol (B : Set (Bidual E)) : Set (Bidual E) :=
  {x | ∃ y ∈ B, ∀ z : Bidual E, upper y z → upper x z}

theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
    [CompleteSpace X], positiveApprox X → ∀ A : Set X, Bornology.IsBounded A →
    closure (J '' sol A) ⊆ bidualSol (closure (J '' A)) := by sorry

end OMA.S_mo_428001_c2
