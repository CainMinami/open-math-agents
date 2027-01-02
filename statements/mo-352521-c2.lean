-- corrects: mo-352521
import Mathlib

/-!
# 给定度数分布的均匀随机简单图何时以高概率连通

MathOverflow 352521, When is a large graph with a given degree sequence likely to be connected?
https://mathoverflow.net/questions/352521

按原帖澄清后的问题，给定度数计数 a(d)，在所有实现指定度序列的带标号简单图上
均匀抽样。下面的生成函数判据使用完整的度数分布，计算量可能很大。

每个度数 d 分配 a(d) 个互异标号 (d,i)。给定整数 q，把这些标号任意染成 q 色。
对每种染色，把所有同色的无序异点对 {u,v} 对应的因子 (1 + xᵤ xᵥ) 相乘，
取指定多重次数的系数，再对染色求和。以 q = 0,...,K 的结果插值得到 Z，
其中 K 是 ∑_{d≥1} a(d)/(d+1) 的下取整。每个大小为 s 的分量中，各顶点
贡献至少 1/s，因而 K 足以控制插值次数。
整个计算只需度数计数和有理运算，无须测试任何图的连通性。

记 R(t) = Z(t) / (t Z(1))。若连通概率为 p，则 1 - R(1/2) 介于
(1 - p)/2 和 1 - p 之间。因此连通概率趋于 1 当且仅当 R(1/2) 趋于 1。
取 t = 1/(n+1) 时，R(t) 与 p 的差至多为 1/(n+1)，也能判断概率趋于 0
和中间极限的情形。
-/

namespace OMA.S_mo_352521_c2

open Filter Topology

/-- 各度数对应的标号块。 -/
abbrev Labels {n : ℕ} (a : Fin n → ℕ) := Σ d : Fin n, Fin (a d)

def prescribed {n : ℕ} (a : Fin n → ℕ) (v : Labels a) : ℕ := v.1.val

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- 每个满足标号度数要求的简单图恰好出现一次。 -/
noncomputable def realizations (d : V → ℕ) : Finset (SimpleGraph V) :=
  Finset.univ.filter fun G => ∀ v, G.degree v = d v

open Classical in
noncomputable def probability (d : V → ℕ) : ℝ :=
  (((realizations d).filter fun G => G.Connected).card : ℝ) / (realizations d).card

def pairs {q : ℕ} (c : V → Fin q) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ¬ e.IsDiag ∧ (e.map c).IsDiag

noncomputable def exponent (e : Sym2 V) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => if v ∈ e then 1 else 0

noncomputable def colorSum (d : V → ℕ) (q : ℕ) : ℕ :=
  ∑ c : V → Fin q, MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d)
    (∏ e ∈ pairs c, (1 + MvPolynomial.monomial (exponent e) (1 : ℕ)))

def componentCap (d : V → ℕ) : ℕ :=
  ⌊∑ v with 0 < d v, (1 : ℚ) / (d v + 1)⌋₊

noncomputable def Z (d : V → ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range (componentCap d + 1)) (fun k : ℕ => (k : ℝ))
    (fun q => (colorSum d q : ℝ))

noncomputable def ratio (d : V → ℕ) (t : ℝ) : ℝ :=
  ((Z d).eval t / t) / (Z d).eval 1

/-- 仅对充分大的 n 要求度数计数合计为 n、无孤立点且度序列可实现。 -/
theorem main :
    ∀ a : (n : ℕ) → Fin n → ℕ,
      (∀ᶠ n in atTop, (∑ d, a n d) = n ∧
        (∀ d : Fin n, d.val = 0 → a n d = 0) ∧
        (realizations (prescribed (a n))).Nonempty) →
      (∀ᶠ n in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 →
        let p := probability (prescribed (a n))
        let r := ratio (prescribed (a n)) t
        p ≤ r ∧ r ≤ p + t * (1 - p)) ∧
      (Tendsto (fun n => probability (prescribed (a n))) atTop (𝓝 1) ↔
        Tendsto (fun n => ratio (prescribed (a n)) (1/2)) atTop (𝓝 1)) ∧
      (∀ L : ℝ, Tendsto (fun n => probability (prescribed (a n))) atTop (𝓝 L) ↔
        Tendsto (fun n => ratio (prescribed (a n)) (1 / ((n : ℝ) + 1))) atTop (𝓝 L)) := by
  sorry

end OMA.S_mo_352521_c2
