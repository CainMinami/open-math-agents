-- corrects: mo-90314
import Mathlib

/-!
盒中三维 Young 图是坐标逐项偏序的下闭集。任意固定体素顺序 e，
每个体素使用一个独立的均匀坐标。预先取所有超平面 x i = cut e h i，
其中切点为与 h 在此前体素一致的图形中包含当前体素的比例。
每个图形沿其前缀选用这些超平面的一侧，得到一个矩形区域。
全局排列可能细分该区域。切点为 1 时把端点 1 也分给占据分支。
还可把每次分支放在同一条数轴上，每次让占据分支排在前面。
offset 记录跳过的图形数。最后得到固定排列的单个小室，
切点为 j / N，其中 N 是图形总数。两种构造均需要补全计数。
-/
namespace OMA.S_mo_90314_c2
open Set MeasureTheory
noncomputable section

abbrev Box (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev PP (a b c : ℕ) := {s : Set (Box a b c) // IsLowerSet s}

variable {a b c n : ℕ} (e : Fin n ≃ Box a b c)

open Classical in
def completions (h : PP a b c) (k : ℕ) : Finset (PP a b c) :=
  Finset.univ.filter fun g => ∀ j : Fin n, j.val < k → (e j ∈ g.val ↔ e j ∈ h.val)

open Classical in
def occupied (h : PP a b c) (i : Fin n) :=
  (completions e h i.val).filter fun g => e i ∈ g.val

def cut (h : PP a b c) (i : Fin n) : ℝ :=
  (occupied e h i).card / ((completions e h i.val).card : ℝ)

open Classical in
def side (h : PP a b c) (i : Fin n) : Set ℝ :=
  if e i ∈ h.val then
    if cut e h i = 1 then Icc 0 1 else Ico 0 (cut e h i)
  else Icc (cut e h i) 1

def cell (h : PP a b c) : Set (Fin n → ℝ) := univ.pi (side e h)

open Classical in
def offset (h : PP a b c) : ℕ → ℕ
  | 0 => 0
  | k+1 => offset h k + if hk : k < n then
      (if e ⟨k,hk⟩ ∈ h.val then 0 else (occupied e h ⟨k,hk⟩).card) else 0

def chamber (N : ℕ) (j : Fin N) : Set ℝ :=
  if j.val + 1 = N then Icc (j.val / (N : ℝ)) 1
  else Ico (j.val / (N : ℝ)) ((j.val + 1 : ℝ) / N)

open Classical in
theorem main : ∀ a b c n : ℕ, ∀ e : Fin n ≃ Box a b c,
    (⋃ h : PP a b c, cell e h) = univ.pi (fun _ => Icc (0 : ℝ) 1) ∧
    Pairwise (fun h k => Disjoint (cell e h) (cell e k)) ∧
    (∀ x ∈ univ.pi (fun _ : Fin n => Icc (0 : ℝ) 1), ∀ h : PP a b c,
      x ∈ cell e h ↔ ∀ i, (e i ∈ h.val ↔ x i < cut e h i ∨ cut e h i = 1)) ∧
    (∀ h : PP a b c, MeasurableSet (cell e h) ∧
      volume (cell e h) = ENNReal.ofReal (1 / (Fintype.card (PP a b c) : ℝ))) ∧
    (∃ r : PP a b c ≃ Fin (Fintype.card (PP a b c)),
      (∀ h, (r h).val = offset e h n) ∧
      (⋃ h, chamber _ (r h)) = Icc 0 1 ∧
      Pairwise (fun h g => Disjoint (chamber _ (r h)) (chamber _ (r g))) ∧
      ∀ h, volume (chamber _ (r h)) =
        ENNReal.ofReal (1 / (Fintype.card (PP a b c) : ℝ))) := by sorry

end
end OMA.S_mo_90314_c2
