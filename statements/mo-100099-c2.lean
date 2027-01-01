-- corrects: mo-100099
import Mathlib

/-!
MathOverflow 100099. 用原帖回答中的历史截面作初始校准，研究平衡的代际合著模型。
每年每位新人写一篇双人论文。初年各层向上一层任选导师，根与第一层一人
另写一篇（允许重复合作）。此后新人和上届一一配对，可以每年随机重排。
职业期统一为两年。编号沿配对传递，因此换名后每年的导师和学生同号。
统计包括退休者，均值包括根。初始截面拟合不代表对未来数据的验证。
-/
namespace OMA.S_mo_100099_c2

def observed : Fin 14 → ℕ :=
  ![1, 504, 6593, 33605, 83642, 87760, 40014, 11591, 3146, 819, 244, 68, 23, 5]

abbrev Index (h : Fin 14 → ℕ) := Σ i, Fin (h i)
abbrev Person (h : Fin 14 → ℕ) := ℕ × Index h

variable {h : Fin 14 → ℕ}

def Valid (r : Index h) (mentor : Index h → Index h) : Prop :=
  r.1.val = 0 ∧ (∀ i : Index h, i.1.val = 0 → i = r) ∧
  (mentor r).1.val = 1 ∧
  ∀ i : Index h, i ≠ r → (mentor i).1.val + 1 = i.1.val

def partner (m : Index h → Index h) : ℕ → Index h → Person h
  | 0, i => (0, m i)
  | y+1, i => (y, i)

def Published (m : Index h → Index h) (t : ℕ) (u v : Person h) : Prop :=
  ∃ y ≤ t, ∃ i, u = (y,i) ∧ v = partner m y i

inductive Chain (r : Index h) (m : Index h → Index h) (t : ℕ) :
    Person h → ℕ → Prop
  | root : Chain r m t (0,r) 0
  | step {u v k} : Chain r m t u k →
      (Published m t u v ∨ Published m t v u) → Chain r m t v (k+1)

open Classical in
noncomputable def distance (r : Index h) (m : Index h → Index h) (t : ℕ)
    (v : Person h) : ℕ :=
  if p : ∃ k, Chain r m t v k then Nat.find p else 0

open Classical in
noncomputable def E (r : Index h) (m : Index h → Index h) (n t : ℕ) : ℕ :=
  ∑ y ∈ Finset.range (t+1), ∑ i : Index h, if distance r m t (y,i) = n then 1 else 0

noncomputable def total (r : Index h) (m : Index h → Index h) (t : ℕ) : ℕ :=
  ∑ y ∈ Finset.range (t+1), ∑ i : Index h, distance r m t (y,i)

def bin (h : Fin 14 → ℕ) (n : ℕ) : ℕ := if p : n < 14 then h ⟨n,p⟩ else 0

theorem main :
    (∃ r : Index observed, ∃ m, Valid r m) ∧
    ∀ (h : Fin 14 → ℕ) (r : Index h) (m : Index h → Index h), Valid r m →
      (∀ y i, partner m y i ≠ (y,i) ∧ (partner m y i).1 ≤ y ∧
        y < (partner m y i).1 + 2) ∧
      ∀ t : ℕ,
        (∀ y ≤ t, ∀ i, ∃ k, Chain r m t (y,i) k) ∧
        (∀ n, E r m n t = ∑ y ∈ Finset.range (t+1),
          if y ≤ n then bin h (n-y) else 0) ∧
        2 * total r m t = (t+1) * (2 * total r m 0 + t * Fintype.card (Index h)) := by
  sorry

end OMA.S_mo_100099_c2
