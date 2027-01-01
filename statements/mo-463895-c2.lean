-- corrects: mo-463895
import Mathlib

/-!
# 有理线性群中原始关系的显式枚举

原题 https://mathoverflow.net/questions/463895 的第二个复杂度问题。
固定逆封闭的 S 和比例 ρ 时，能否把时间降到
o(L m_L + (|S| - 1)^(L/2))？这里给出否定答案。

采用显式列表输出，每写一个生成元至少用一步。即使可以任意选择输出的
代表元，甚至忽略搜索和运算开销，也存在一个固定 S 使这个界不可能成立。
ρ = 1 包括完整枚举。该结论不涉及另一个关于输出多项式时间的问题。
-/

namespace OMA.S_mo_463895_c2

open Filter Asymptotics

abbrev MatGroup (d : ℕ) := Matrix.GeneralLinearGroup (Fin d) ℚ

variable {d : ℕ}

/-- 长度至多为 L 的所有字，包括空字。 -/
noncomputable def words (S : Finset (MatGroup d)) : ℕ → Finset (List (MatGroup d))
  | 0 => {[]}
  | L + 1 => insert [] ((S ×ˢ words S L).image (fun p => p.1 :: p.2))

/-- 从单位元出发的闭路。终点以前的顶点互异，等价于没有非空真连续子积为 1。 -/
def primitive (w : List (MatGroup d)) : Prop :=
  0 < w.length ∧ ∃ p : ℕ → MatGroup d, p 0 = 1 ∧ p w.length = 1 ∧
    Set.InjOn p (Set.Iio w.length) ∧
    ∀ i (hi : i < w.length), w[i] = (p i)⁻¹ * p (i + 1)

/-- 一个字的所有循环移位和逆字的所有循环移位组成等价类。 -/
noncomputable def orbit (w : List (MatGroup d)) : Finset (List (MatGroup d)) :=
  ((Finset.range (w.length + 1)).image (fun i => w.rotate i)) ∪
  ((Finset.range (w.length + 1)).image (fun i => (w.reverse.map Inv.inv).rotate i))

open Classical in
noncomputable def relations (S : Finset (MatGroup d)) (L : ℕ) :=
  (words S L).filter primitive

noncomputable def m (S : Finset (MatGroup d)) (L : ℕ) : ℕ :=
  ((relations S L).image orbit).card

/-- 每个等价类至多列一次，列表恰含指定数目的原始关系。 -/
def valid (S : Finset (MatGroup d)) (ρ : ℝ) (L : ℕ) (out : List (List (MatGroup d))) : Prop :=
  (∀ w ∈ out, w ∈ relations S L) ∧ (out.map orbit).Nodup ∧ out.length = ⌊ρ * m S L⌋₊

def letters (out : List (List (MatGroup d))) : ℕ :=
  (out.map List.length).sum

noncomputable def benchmark (S : Finset (MatGroup d)) (L : ℕ) : ℝ :=
  (L : ℝ) * m S L + Real.sqrt (((S.card - 1 : ℕ) : ℝ) ^ L)

theorem main :
    ∃ (d : ℕ) (S : Finset (MatGroup d)), 0 < d ∧ 2 ≤ S.card ∧
      (∀ a ∈ S, a⁻¹ ∈ S) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        (∀ L, ∃ out, valid S ρ L out) ∧
        ∀ T : ℕ → ℕ, (∀ᶠ L in atTop, ∃ out, valid S ρ L out ∧ letters out ≤ T L) →
          ¬ IsLittleO atTop (fun L => (T L : ℝ)) (benchmark S) := by
  sorry

end OMA.S_mo_463895_c2
