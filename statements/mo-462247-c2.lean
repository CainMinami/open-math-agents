-- corrects: mo-462247
import Mathlib

/-!
# 两个空格的填法
https://mathoverflow.net/questions/462247

代数级数一栏给出充要条件。取固定二元多项式 P，以 x 为系数变量，
以 Y 为主变量。用有限段初值确定分支，之后每步只取
P(x, ∑_{j<n} cⱼ xʲ) 的一个系数。多项式乘法即有限次卷积。
偏导数的首个非零项决定固定的偏移 k 和除数，允许奇异分支。

语言一栏给出充分条件，与原表从语言到生成函数的方向一致。
正则语言可与任意有限条独立的定比例二进制轨道同步读取。
第 i 条每个字母带 aᵢ+bᵢ 个比特，全词共须有 n aᵢ 个 1。
例如单字母自由语言配两条 aᵢ=bᵢ=1 的轨道即得到原表的平方例。
普通语言计数无法涵盖任意复系数，故此处不主张逆命题。
-/

namespace OMA.S_mo_462247_c2

open PowerSeries
noncomputable section

/-- 初值检验只涉及至多前 2k+1 个系数。递推右边完全由严格前缀给出。 -/
def ConvolutionRecurrence (F : PowerSeries ℂ) : Prop :=
  ∃ (P : Polynomial (Polynomial ℂ)) (k : ℕ) (u : ℂ),
    P ≠ 0 ∧ u ≠ 0 ∧
    (∀ j < k, coeff j (Polynomial.aeval F P.derivative) = 0) ∧
    coeff k (Polynomial.aeval F P.derivative) = u ∧
    (∀ j ≤ k + k, coeff j (Polynomial.aeval F P) = 0) ∧
    ∀ n > k, coeff n F =
      -coeff (k + n) (Polynomial.aeval (F.trunc n : PowerSeries ℂ) P) / u

/-- 长度 n 的同步词按轨道表示。有限集记录值为 1 的位置与位号。
每个词唯一对应于字母表 α × (∀ i, Fin (a i + b i) → Bool) 上的一个词。 -/
def Words (α ι : Type) (L : Language α) (a b : ι → ℕ) (n : ℕ) : Type :=
  {w : Fin n → α // List.ofFn w ∈ L} ×
    (∀ i : ι, {s : Finset (Fin n × Fin (a i + b i)) // s.card = n * a i})

def lengthSeries (α ι : Type) (L : Language α) (a b : ι → ℕ) : PowerSeries ℂ :=
  mk fun n => (Nat.card (Words α ι L a b n) : ℂ)

/-- 欧拉微分算子 θ = xD。 -/
def theta (F : PowerSeries ℂ) : PowerSeries ℂ := X * derivative ℂ F

def act (p : Polynomial ℂ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  ∑ j ∈ p.support, C (p.coeff j) * theta^[j] F

/-- 多项式系数齐次线性微分方程，写成 ∑ᵢ pᵢ(θ) Dⁱ F = 0。
不同 i 对单项式降次不同，故非零的 pᵢ 保证算子非零。 -/
def DFinite (F : PowerSeries ℂ) : Prop :=
  ∃ (s : Finset ℕ) (p : ℕ → Polynomial ℂ),
    (∃ i ∈ s, p i ≠ 0) ∧
    ∑ i ∈ s, act (p i) ((derivative ℂ)^[i] F) = 0

theorem main :
    (∀ F : PowerSeries ℂ, IsAlgebraic (Polynomial ℂ) F ↔ ConvolutionRecurrence F) ∧
    (∀ (α ι : Type) [Fintype α] [Fintype ι] (L : Language α), L.IsRegular →
      ∀ a b : ι → ℕ, DFinite (lengthSeries α ι L a b)) := by sorry

end
end OMA.S_mo_462247_c2
