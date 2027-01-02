-- corrects: mo-136541
import Mathlib

namespace OMA.S_mo_136541_c2

open MeasureTheory

/-!
MathOverflow 136541 问是否有文献研究保持局部调和性的映射，或研究蕴含该性质的条件。
这里回答后一问。以下两处原文给出了具体条件，书目信息和定义的对应关系可由链接核对。
Lean 验证这些条件与原题的数学联系。

* Bart Jacobs, Introduction to Coalgebra. Towards Mathematics of States and Observations,
  2005 年 4 月 22 日草稿，练习 2.2.9 (i)–(iii)。
  https://fldit-www.cs.tu-dortmund.de/~peter/JacobsCoalg.pdf
  对分布函子 D，链是 D-余代数，同态的交换条件为 D(φ) ∘ P = Q ∘ φ。
  这里用原文的 D，允许无限支撑。
* Jan Pachl 与 Pedro Sánchez Terraf, Semipullbacks of labelled Markov processes,
  Logical Methods in Computer Science 17(2), 2021, 定义 1.1。
  https://lmcs.episciences.org/7361/pdf#page=2
  将 zigzag morphism 用于单标签、离散可测空间、各行质量为一的情形。
  此时映射自动可测，仍要求满射及对每个事件的转移概率等式。
-/

/-- 已核对的文献位置。每个位置对应下方的一条具体定义。 -/
inductive Source where
  | jacobs2005_ex2_2_9
  | pachlSanchezTerraf2021_def1_1

/-- 文献中研究的映射条件，按原文分别写成分布等式和事件等式。 -/
def Source.condition (r : Source) {S T : Type} (P : S → PMF S) (Q : T → PMF T)
    (φ : S → T) : Prop :=
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSpace T := ⊤
  match r with
  | .jacobs2005_ex2_2_9 => ∀ s, (P s).map φ = Q (φ s)
  | .pachlSanchezTerraf2021_def1_1 =>
      Function.Surjective φ ∧
      ∀ (s : S) (A : Set T), (P s).toMeasure (φ ⁻¹' A) = (Q (φ s)).toMeasure A

/-- 只要求在指定状态的单步期望存在并等于该点函数值，允许无界实函数。 -/
def locallyHarmonic {T : Type} (q : PMF T) (t : T) (f : T → ℝ) : Prop :=
  letI : MeasurableSpace T := ⊤
  Integrable f q.toMeasure ∧ (∫ u, f u ∂q.toMeasure) = f t

/-- 有文献给出充分条件，使每个目标点处局部调和的函数拉回后在其原像的每一点
局部调和。另要求该条件对任意满射和任意目标链都能由某条源链实现。 -/
theorem main : ∃ r : Source,
    (∀ (S T : Type) (P : S → PMF S) (Q : T → PMF T) (φ : S → T),
      r.condition P Q φ →
      ∀ (t : T) (f : T → ℝ), locallyHarmonic (Q t) t f →
        ∀ s, φ s = t → locallyHarmonic (P s) s (f ∘ φ)) ∧
    (∀ (S T : Type) (φ : S → T), Function.Surjective φ →
      ∀ Q : T → PMF T, ∃ P : S → PMF S, r.condition P Q φ) := by sorry

end OMA.S_mo_136541_c2
