-- corrects: mse-1795112
import Mathlib

/-!
# 无限区间分割的 Riemann 和

原题 https://math.stackexchange.com/questions/1795112

这里证明原帖第一项中关于有界函数的猜想，并处理第二、三项中的良序
分割和无序求和。还证明评论中提出的有限逼近性质，保持网格上界。
文献沿革不属于这个数学命题。

有限和按从左向右逐段拼接定义。序列分割要求严格递增，不能补零宽段。
一般分割允许任意指标，正长度区间内部两两不交，总长度为整个区间的
长度，因而允许漏掉零测集（包括极限端点）。定义对左右端对称。
良序情形要求每一段左端点为此前所有右端点与起点的上确界，这也表达
了极限序数处的连续性。此时总长度等式由定理推出。OrderedSum 中
p i 包含第 i 项。加上该项之前的值在首项取零，在后继处取前一部分和，
在极限处取此前部分和的极限。
-/

open Filter
open scoped Topology

namespace OMA.S_mse_1795112_c2

inductive FiniteSum (f : ℝ → ℝ) (δ : ℝ) : ℝ → ℝ → ℝ → Prop
  | nil (x : ℝ) : FiniteSum f δ x x 0
  | cons {x y z t s : ℝ} (h : x < y) (hd : y - x < δ) (ht : t ∈ Set.Icc x y)
      (tail : FiniteSum f δ y z s) : FiniteSum f δ x z (f t * (y - x) + s)

def RiemannValue (f : ℝ → ℝ) (l r I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s, FiniteSum f δ l r s → |s - I| ≤ ε

def SequencePartition (l r : ℝ) (a t : ℕ → ℝ) : Prop :=
  a 0 = l ∧ StrictMono a ∧ Tendsto a atTop (𝓝 r) ∧
    ∀ i, t i ∈ Set.Icc (a i) (a (i + 1))

def SequenceValue (f : ℝ → ℝ) (l r I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ a t, SequencePartition l r a t → (∀ i, a (i + 1) - a i < δ) →
      ∃ s : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, f (t i) * (a (i + 1) - a i))
        atTop (𝓝 s) ∧ |s - I| ≤ ε

def Separated (l r : ℝ) {ι : Type} (a b t : ι → ℝ) : Prop :=
  (∀ i, l ≤ a i ∧ a i < b i ∧ b i ≤ r ∧ t i ∈ Set.Icc (a i) (b i)) ∧
    Pairwise (fun i j => b i ≤ a j ∨ b j ≤ a i)

def InfiniteValue (f : ℝ → ℝ) (l r I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (ι : Type) [Infinite ι] (a b t : ι → ℝ), Separated l r a b t →
      HasSum (fun i => b i - a i) (r - l) → (∀ i, b i - a i < δ) →
      ∃ s : ℝ, HasSum (fun i => f (t i) * (b i - a i)) s ∧ |s - I| ≤ ε

def OrderedSum {ι : Type} [LinearOrder ι] (g : ι → ℝ) (s : ℝ) : Prop :=
  ∃ p : ι → ℝ, Tendsto p atTop (𝓝 s) ∧ ∀ i,
    (¬ (Set.Iio i).Nonempty → p i = g i) ∧
    ((Set.Iio i).Nonempty →
      Tendsto (fun j : Set.Iio i => p j) atTop (𝓝 (p i - g i)))

def OrderedValue (f : ℝ → ℝ) (l r I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (ι : Type) [LinearOrder ι] [WellFoundedLT ι] [Infinite ι] (a b t : ι → ℝ),
      (∀ i, a i < b i) → (∀ i, IsLUB (insert l (b '' Set.Iio i)) (a i)) →
      IsLUB (insert l (Set.range b)) r → (∀ i, t i ∈ Set.Icc (a i) (b i)) →
      (∀ i, b i - a i < δ) →
      ∃ s : ℝ, OrderedSum (fun i => f (t i) * (b i - a i)) s ∧ |s - I| ≤ ε

theorem main :
    ∀ (f : ℝ → ℝ) (l r I B : ℝ), l < r → 0 ≤ B → (∀ x ∈ Set.Icc l r, |f x| ≤ B) →
      (∀ δ : ℝ, 0 < δ → ∃ a t, SequencePartition l r a t ∧ ∀ i, a (i + 1) - a i < δ) ∧
      (∀ (ι : Type) [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (a b : ι → ℝ),
        (∀ i, a i < b i) → (∀ i, IsLUB (insert l (b '' Set.Iio i)) (a i)) →
        IsLUB (insert l (Set.range b)) r → HasSum (fun i => b i - a i) (r - l) ∧
        ∀ t : ι → ℝ, (∀ i, t i ∈ Set.Icc (a i) (b i)) → ∀ s : ℝ,
          (OrderedSum (fun i => f (t i) * (b i - a i)) s ↔
            HasSum (fun i => f (t i) * (b i - a i)) s)) ∧
      (∀ (ι : Type) (a b t : ι → ℝ), Separated l r a b t →
        HasSum (fun i => b i - a i) (r - l) →
        Summable (fun i => |f (t i) * (b i - a i)|) ∧
        ∀ δ : ℝ, 0 < δ → (∀ i, b i - a i < δ) → ∀ ε : ℝ, 0 < ε →
          ∃ s, FiniteSum f δ l r s ∧ |s - (∑' i, f (t i) * (b i - a i))| < ε) ∧
      (RiemannValue f l r I ↔ SequenceValue f l r I) ∧
      (RiemannValue f l r I ↔ OrderedValue f l r I) ∧
      (RiemannValue f l r I ↔ InfiniteValue f l r I) := by sorry

end OMA.S_mse_1795112_c2
