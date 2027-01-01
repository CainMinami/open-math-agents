-- corrects: mo-455676
import Mathlib

/-!
MathOverflow 455676
https://mathoverflow.net/questions/455676

原帖询问这种模型所属的研究文献。可用的关键词是 controlled multi-type
branching processes。参见 Barczy, González, Martín-Chávez 与 del Puerto,
*Diffusion approximation of critical controlled multi-type branching processes*
(2024), §2, (2.1), https://doi.org/10.1007/s13398-024-01593-0 。

这里证明原帖的两类型模型是该一般递推的特例，并直接分析其长期行为。
所引用的是模型定义，不假定论文的扩散近似适用于此控制规则。
以期望算子表示离散 Markov 核，作用于事件的示性函数即给出概率。
-/

namespace OMA.S_mo_455676_c2

noncomputable section

/-- 两个坐标依次为第一、第二类型的个体数。 -/
abbrev Observable := ℕ → ℕ → ℝ

/-- 已有 a、b 个子代，再独立产生 n 个子代，每个以概率 r 属于第一类型。 -/
def brood (r : ℝ) (f : Observable) : ℕ → Observable
  | 0 => f
  | n + 1 => fun a b =>
      r * brood r f n (a + 1) b + (1 - r) * brood r f n a (b + 1)

/-- 两类型受控分枝递推的一步。控制分布 C a b 先选出两类亲本数 i、j，
随后每个亲本独立产生一个子代，同型概率分别为 p、q。 -/
def controlled (p q : ℝ) (C : ℕ → ℕ → Observable → ℝ)
    (f : Observable) (a b : ℕ) : ℝ :=
  C a b (fun i j => brood p (brood (1 - q) f j) i 0 0)

/-- 平局时用一次公平抛币为整代选择亲本类型。 -/
def majorityControl (a b : ℕ) (g : Observable) : ℝ :=
  if b < a then g a 0 else if a < b then g 0 b else (g a 0 + g 0 b) / 2

/-- 原帖的直接转移核。第二类型亲本产生第一类型子代的概率是 1 - q。 -/
def majority (p q : ℝ) (f : Observable) (a b : ℕ) : ℝ :=
  if b < a then brood p f a 0 0
  else if a < b then brood (1 - q) f b 0 0
  else (brood p f a 0 0 + brood (1 - q) f b 0 0) / 2

/-- 从 (a,b) 出发，第 t 代已灭绝的概率。空种群是吸收态。 -/
def extinctBy (p q : ℝ) (a b t : ℕ) : ℝ :=
  (majority p q)^[t] (fun i j => if i + j = 0 then 1 else 0) a b

/-- 从非空种群出发，首次只剩一个个体的时间大于 t 的概率。
总数单调不增，且一个个体恰有一个子代。 -/
def moreThanOne (p q : ℝ) (a b t : ℕ) : ℝ :=
  (majority p q)^[t] (fun i j => if 1 < i + j then 1 else 0) a b

/-- 同一亲本类型的两个独立子代同型的最大概率。 -/
def rate (p q : ℝ) : ℝ :=
  max (p ^ 2 + (1 - p) ^ 2) (q ^ 2 + (1 - q) ^ 2)

/-- 多数规则实现受控分枝递推。任何非空初态都永不灭绝。
首次降到一个个体的时间具有下述尾界，两个参数均在开区间内时，
尾概率可求和，即该时间的期望有限。 -/
theorem main : ∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
    majority p q = controlled p q majorityControl ∧
    ∀ a b : ℕ, 0 < a + b →
      (∀ t : ℕ, extinctBy p q a b t = 0) ∧
      (∀ t : ℕ, 0 ≤ moreThanOne p q a b (t + 1) ∧
        moreThanOne p q a b (t + 1) ≤
          (↑(Nat.choose (max a b) 2) : ℝ) * rate p q ^ t) ∧
      (p ∈ Set.Ioo (0 : ℝ) 1 → q ∈ Set.Ioo (0 : ℝ) 1 →
        Summable (moreThanOne p q a b)) := by
  sorry

end

end OMA.S_mo_455676_c2
