-- corrects: mo-403541
import Mathlib

/-!
# 自由幺半群中条件 (C) 的覆盖码刻画

按照 Ralle 在 https://mathoverflow.net/questions/403541 的回答，
用最小生成集的 cover code 性质刻画所问的子幺半群。
字母表为 A，自由幺半群用有限列表及拼接表示。
-/

namespace OMA.S_mo_403541_c2

variable {A : Type}

def minimal (N : Set (List A)) (w : List A) : Prop :=
  w ∈ N ∧ w ≠ [] ∧ ∀ u v, u ∈ N → v ∈ N → w = u ++ v → u = [] ∨ v = []

def conditionC (N : Set (List A)) : Prop :=
  ∀ a n b, n ∈ N → n ≠ [] → a ++ n ++ b ∈ N → a ∈ N ∧ b ∈ N

/-- 每个覆盖都只能是该词本身组成的单项覆盖。 -/
def coverCode (W : List A → Prop) : Prop :=
  ∀ w, W w → ∀ (L : List (List A)) (a b : List A),
    L ≠ [] → (∀ u ∈ L, W u) → a ++ w ++ b = L.flatten →
    (∀ u t, L = u :: t → a.length < u.length) →
    (∀ t u, L = t ++ [u] → b.length < u.length) →
    L = [w] ∧ a = [] ∧ b = []

theorem main : ∀ (A : Type) (N : Set (List A)), [] ∈ N →
    (∀ u v, u ∈ N → v ∈ N → u ++ v ∈ N) →
    (conditionC N ↔ coverCode (minimal N)) := by sorry

end OMA.S_mo_403541_c2
