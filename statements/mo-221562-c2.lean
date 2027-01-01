-- corrects: mo-221562
import Mathlib

/-!
MathOverflow 221562 · The numbers of edge colorings and partitions into vertex covers
https://mathoverflow.net/questions/221562

两侧顶点分别用 Fin n 编号。G x 是左顶点 x 的右邻域，颜色和分块均有标号。
每种颜色在每个顶点恰好出现一次，因此可以用从左侧到右侧的置换表示该颜色的完美匹配。
d 个逐点互异的匹配在 d 正则图中恰好用尽所有边。

两种计数都可解释为带标号超图的有序 1-因子分解数。H 对应以右顶点为编号的邻域超图，
F 对应原图的边。编号保留了相同邻域的重数。
交换两侧后若存在覆盖分划，则有 H ≤ F。特别地，d = 2 时 H 只能是 0 或 F。

对 n > 0，把原帖的 Schrijver 下界乘以 d^d/d! 得到下文的 L。
当 d ≥ 2 时这严格改进了原帖的比较系数。B 保留每次删除匹配时 Gurvits 界的
全部有限规模因子，因此 B ≥ L。另给出 H 取等时的必要结构。
-/

namespace OMA.S_mo_221562_c2

abbrev Graph (n : ℕ) := Fin n → Finset (Fin n)

def transpose {n : ℕ} (G : Graph n) : Graph n :=
  fun y => Finset.univ.filter fun x => y ∈ G x

def Regular {n : ℕ} (G : Graph n) (d : ℕ) : Prop :=
  (∀ x, (G x).card = d) ∧ (∀ y, (Finset.univ.filter fun x => y ∈ G x).card = d)

abbrev CoverPartition {n : ℕ} (G : Graph n) (d : ℕ) :=
  {c : Fin n → Fin d //
    (∀ x a, ∃ y ∈ G x, c y = a) ∧
    (∀ a, (Finset.univ.filter fun y => c y = a).card = n / d)}

abbrev EdgeColoring {n : ℕ} (G : Graph n) (d : ℕ) :=
  {m : Fin d → Equiv.Perm (Fin n) //
    (∀ i x, m i x ∈ G x) ∧ (∀ x, Function.Injective fun i => m i x)}

noncomputable def H {n : ℕ} (G : Graph n) (d : ℕ) := Nat.card (CoverPartition G d)
noncomputable def F {n : ℕ} (G : Graph n) (d : ℕ) := Nat.card (EdgeColoring G d)

abbrev Resolution {V B : Type} (I : V → B → Prop) (d : ℕ) :=
  {c : B → Fin d // ∀ v a, ∃! b, I v b ∧ c b = a}

abbrev Edge {n : ℕ} (G : Graph n) := {p : Fin n × Fin n // p.2 ∈ G p.1}

def incident {n : ℕ} (G : Graph n) : Fin n ⊕ Fin n → Edge G → Prop
  | .inl x, e => e.val.1 = x
  | .inr y, e => e.val.2 = y

noncomputable def gurvitsFactor (k : ℕ) : ℝ :=
  if k ≤ 1 then 1 else ((k - 1 : ℝ) / (k : ℝ)) ^ (k - 1)

noncomputable def matchingBound (n k : ℕ) : ℝ :=
  (k : ℝ) ^ n * ∏ i : Fin n, gurvitsFactor (min k (n - i.val))

noncomputable def B (n d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, matchingBound n (j + 1)

noncomputable def L (n d : ℕ) : ℝ :=
  if n = 0 then 1 else
    (d.factorial : ℝ) * ((d.factorial : ℝ) ^ 2 / (d : ℝ) ^ d) ^ (n - 1)

theorem main : ∀ (n d : ℕ) (G : Graph n), 0 < d → d ∣ n → Regular G d →
    (H G d : ℝ) ≤ ((d.factorial : ℝ) ^ (n / d) / B n d) * (F G d : ℝ) ∧
    0 < L n d ∧ L n d ≤ B n d ∧ B n d ≤ (F G d : ℝ) ∧
    (0 < n → 2 ≤ d → ((d.factorial : ℝ) ^ 2 / (d : ℝ) ^ d) ^ n < L n d) ∧
    H G d ≤ d.factorial ^ (n / d) ∧
    (H G d = d.factorial ^ (n / d) →
      ∀ x z, G x = G z ∨ Disjoint (G x) (G z)) ∧
    (0 < H (transpose G) d → H G d ≤ F G d) ∧
    (d = 2 → H G d = 0 ∨ H G d = F G d) ∧
    H G d = Nat.card (Resolution (fun x y => y ∈ G x) d) ∧
    F G d = Nat.card (Resolution (incident G) d) := by sorry

end OMA.S_mo_221562_c2
