-- corrects: mo-354011
import Mathlib

/-!
# MO 354011 的局部条件及其在反例归约中的应用

原题 https://mathoverflow.net/questions/354011

删除集 X 是并集的非空真子集，单点并集单独处理。否则取空集无法使归纳前进。
极小性中的见证必须确实相差一个元素。并闭性保证每个投影纤维的并属于该纤维，
且它正是原帖的 S_X。因此 discarded 恰好收集各纤维中除最大元以外的成员。

除完整等价性外，局部条件只需在每个元素都有至少三对孪生集合的极小族上检验。
更具体地，任何反例都有一个仍为反例的投影，其中每次单点删除都有某个剩余元素
在被舍弃的成员中出现，却严格不足半数。这也排除了只有一对或两对的情形。

一个无条件应用是，只要存在一种逐点删除顺序，使得每步至多合并两对成员，
直至并集只剩一个元素，原族便满足 Frankl 猜想。Z i 表示前 i 步已删除的元素。
-/

namespace OMA.S_mo_354011_c2

variable {α : Type} [DecidableEq α]

def ground (F : Finset (Finset α)) : Finset α := F.biUnion id

def unionClosed (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def twins (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.filter fun S => x ∉ S ∧ insert x S ∈ F

def minimal (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ ground F, (twins F x).Nonempty

def project (F : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  F.image fun S => S \ X

def discarded (F : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  F.filter fun S => ∃ T ∈ F, S ⊂ T ∧ T \ X = S \ X

def freq (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter fun S => x ∈ S).card

def frankl (F : Finset (Finset α)) : Prop :=
  ∃ x ∈ ground F, F.card ≤ 2 * freq F x

def localStep (F : Finset (Finset α)) : Prop :=
  ∃ X : Finset α, X.Nonempty ∧ X ⊂ ground F ∧
    ∀ y ∈ ground F \ X, (discarded F X).card ≤ 2 * freq (discarded F X) y

def threePairs (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ ground F, 3 ≤ (twins F x).card

theorem main : ∀ (α : Type) [DecidableEq α],
    let conjecture := ∀ F : Finset (Finset α), unionClosed F → (ground F).Nonempty → frankl F
    (conjecture ↔ ∀ F : Finset (Finset α), unionClosed F → 2 ≤ (ground F).card →
      minimal F → localStep F) ∧
    (conjecture ↔ ∀ F : Finset (Finset α), unionClosed F → 2 ≤ (ground F).card →
      minimal F → threePairs F → localStep F) ∧
    (∀ F : Finset (Finset α), unionClosed F → ∀ (Z : ℕ → Finset α) (n : ℕ),
      Z 0 = ∅ → (ground (project F (Z n))).card = 1 →
      (∀ i < n, ∃ x ∈ ground (project F (Z i)), Z (i + 1) = insert x (Z i) ∧
        (twins (project F (Z i)) x).card ≤ 2) → frankl F) ∧
    (∀ F : Finset (Finset α), unionClosed F → (ground F).Nonempty → ¬ frankl F →
      ∃ Z : Finset α, Z ⊂ ground F ∧
        let G := project F Z
        unionClosed G ∧ 2 ≤ (ground G).card ∧ minimal G ∧ ¬ frankl G ∧
        ¬ localStep G ∧ threePairs G ∧
        ∀ x ∈ ground G, ∃ y ∈ (ground G).erase x,
          0 < freq (twins G x) y ∧ 2 * freq (twins G x) y < (twins G x).card) := by
  sorry

end OMA.S_mo_354011_c2
