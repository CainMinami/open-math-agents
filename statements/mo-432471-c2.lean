-- corrects: mo-432471
import Mathlib

/-!
# 前 k 个概率与信息量的下尾均值

原题 https://mathoverflow.net/questions/432471
按原帖的 min-entropy、Shannon entropy 和 cross entropy 约定取负对数，以 nat 为单位。
概率按非增顺序排列，有限分布在末尾补零。令 α 为前 k 项的质量，Z 为自信息。

这里给出两个文献中已有的量与原帖公式的精确对应。

* Acerbi & Tasche, On the coherence of Expected Shortfall, Definition 2.6,
  (4.9)–(4.11), https://arxiv.org/pdf/cond-mat/0104295
  α-tail mean 是 Expected Shortfall 的相反数。用其变分表示，取所有实阈值
  t 上 t − E[(t − Z)₊] / α 的最大值。α = 1 时在有限支撑上也直接成立。
* Kostina, Polyanskiy & Verdú, Variable-length compression allowing errors,
  (11), (13)–(14), https://arxiv.org/pdf/1402.0608
  对自信息应用 ε-cutoff random transformation，ε = 1 − α。其期望为 α Hₖ。
  阈值处按同一比例随机保留，允许并列概率跨越第 k 位。

文献给出的是这些泛函。以累积概率选取参数并证明它们与原帖序列的对应是这里的结论，
不主张文献另有专指这一按 k 编号序列的名称。
-/

namespace OMA.S_mo_432471_c2

open Filter Finset

noncomputable def mass (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, p i

noncomputable def info (p : ℕ → ℝ) (i : ℕ) : ℝ := -Real.log (p i)

noncomputable def tailScore (p Z : ℕ → ℝ) (α t : ℝ) : ℝ :=
  t - (∑' i, p i * max (t - Z i) 0) / α

noncomputable def retained (p Z : ℕ → ℝ) (t r : ℝ) (i : ℕ) : ℝ :=
  if Z i < t then p i else if Z i = t then r * p i else 0

def IsCutoffExpectation (p Z : ℕ → ℝ) (ε y : ℝ) : Prop :=
  ∃ t r : ℝ, r ∈ Set.Ioc (0 : ℝ) 1 ∧
    HasSum (retained p Z t r) (1 - ε) ∧
    HasSum (fun i => retained p Z t r i * Z i) y

theorem main :
    ∃ H : (ℕ → ℝ) → ℕ → ℝ, ∀ p : ℕ → ℝ,
      Antitone p → (∀ i, 0 ≤ p i) → HasSum p 1 →
      (∀ k : ℕ, 0 < k →
        mass p k ∈ Set.Ioc (0 : ℝ) 1 ∧
        IsGreatest (Set.range (tailScore p (info p) (mass p k))) (H p k) ∧
        IsCutoffExpectation p (info p) (1 - mass p k) (mass p k * H p k) ∧
        H p k = (∑ i ∈ range k, p i * info p i) / mass p k ∧
        (∀ q : ℕ → ℝ, (∀ i < k, p i = q i) → H p k = H q k)) ∧
      MonotoneOn (H p) (Set.Ici 1) ∧
      H p 1 = -Real.log (p 0) ∧
      (∀ n : ℕ, (∀ i ≥ n, p i = 0) → H p n = ∑' i, p i * info p i) ∧
      (∀ h : ℝ, HasSum (fun i => p i * info p i) h → Tendsto (H p) atTop (nhds h)) ∧
      (¬ Summable (fun i => p i * info p i) → Tendsto (H p) atTop atTop) := by sorry

end OMA.S_mo_432471_c2
