-- corrects: mo-496664
import Mathlib

namespace OMA.S_mo_496664_c2
open Finset

/-!
用带符号的骨架群胚表示组合类。每个对象给出符号和自同构群，
不同对象之间没有态射。非空纤维的种为 E₊，先提出一个 X。
在 m 个标签上，E₊/X 的模型是一个对象，自同构群为 C_(m+1)：
乘回 X 后有 m+1 种选点方式，正好抵消这个群的阶。

负一个目标点对应 X⁻¹ (E₊/X)⁻¹。后一个逆元由非空块的有序分拆给出，
即向任意长度的有序目标的满射。每剥去一个纤维就反号，附加一个循环群。
递归时选出剩余的 k 个标签，按自然顺序重新编号。空分拆给出极点。
-/
structure Family where
  Obj : Type
  finite : Fintype Obj
  sign : Obj → ℤ
  Aut : Obj → Type
  group : ∀ i, Group (Aut i)
  finAut : ∀ i, Fintype (Aut i)

instance (F : Family) : Fintype F.Obj := F.finite
instance (F : Family) (i : F.Obj) : Group (F.Aut i) := F.group i
instance (F : Family) (i : F.Obj) : Fintype (F.Aut i) := F.finAut i

def mass (F : Family) : ℚ :=
  ∑ i : F.Obj, (F.sign i : ℚ) / Fintype.card (F.Aut i)

def rest (n k : ℕ) := (range n).powersetCard k

def chains (n : ℕ) : Family :=
  if n = 0 then
    ⟨Unit, inferInstance, fun _ => 1, fun _ => Unit, inferInstance, inferInstance⟩
  else
    { Obj := Σ k : Fin n, ↥(rest n k) × (chains k).Obj
      finite := inferInstance
      sign := fun i => -(chains i.1).sign i.2.2
      Aut := fun i => Multiplicative (ZMod (n - i.1.val + 1)) × (chains i.1).Aut i.2.2
      group := fun _ => inferInstance
      finAut := fun _ => inferInstance }
termination_by n
decreasing_by all_goals exact Fin.isLt _

/-- 添加一个普通非空纤维与负目标相消，留下单点种 X。 -/
theorem main :
    (∀ n : ℕ, (∑ k ∈ range (n+1), ((n+1).choose k : ℚ) * mass (chains k)) =
      if n = 0 then 1 else 0) ∧
    mass (chains 0) = 1 ∧
    ∀ k : ℕ, mass (chains (k+1)) / (k+1 : ℚ) = bernoulli (k+1) / (k+1 : ℚ) := by sorry

end OMA.S_mo_496664_c2
