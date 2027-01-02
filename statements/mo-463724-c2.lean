-- corrects: mo-463724
import Mathlib

/-!
MathOverflow 463724  https://mathoverflow.net/questions/463724

采用提问者列出的 IHOL，给出语义相对一致性命题。固定非退化的层模型，
其站点为实赋范空间的开集，态射为光滑映射，覆盖为通常的开覆盖。
下文直接展开所需的 Kripke–Joyal 真值条件。所有空间均在同一固定宇宙中。
点可作为测试对象，也可等价地用常值映射测试。空覆盖只覆盖空集。

Dedekind 实数的截面是连续实函数（有理下切和上切由严格不等式给出的开集表示）。
在开集外任意延拓截面，开集内逐点相等即为同一截面。子域继承逐点运算和严格序，
因而环恒等式、序与运算的相容性由实数继承。严格不等式为开条件，析取按开覆盖解释。
特别地，相离表示逐点不等，逆只要求在与零相离时存在。自然数截面局部常值。

这里以模型存在表述一致性，使用层语义对 IHOL 的标准可靠性定理。
在阶段 U，指数对象的截面就是从 U 与子域的乘积到子域的自然变换。
Internal 逐项写出这种自然变换在所有测试对象上的条件。恒等换参保证
输出只依赖于输入在开集上的值。没有对函数来源、可定义性或阶数的限制。
-/

namespace OMA.S_mo_463724_c2

open Set Filter Topology
open scoped ContDiff

abbrev Sections := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  Set E → (E → ℝ) → Prop

/-- 局部判据包含粘合及对开集外取值的无关性。还要求任意光滑换参、
连续性、常数、子域封闭性及局部自然数界。 -/
def ArchField (R : Sections) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E), IsOpen U →
    (∀ f, R E U f ↔ ∀ p ∈ U, ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ g, R E V g ∧ EqOn f g V) ∧
    (∀ f, R E U f → ContinuousOn f U) ∧
    (∀ f, R E U f → ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
      (V : Set B), IsOpen V → ∀ a : B → E, MapsTo a V U → ContDiffOn ℝ ∞ a V →
        R B V (f ∘ a)) ∧
    (∀ c : ℝ, R E U (fun _ => c)) ∧
    (∀ f g, R E U f → R E U g → R E U (fun p => f p - g p) ∧
      R E U (fun p => f p * g p)) ∧
    (∀ f, R E U f → (∀ p ∈ U, f p ≠ 0) → R E U (fun p => (f p)⁻¹)) ∧
    (∀ f g, R E U f → R E U g → ∀ p ∈ U, 0 < f p →
      ∃ n : ℕ, ∀ᶠ q in 𝓝 p, g q < (n : ℝ) * f q) ∧
    (∀ f, R E U f → ∀ p ∈ U, ∃ n : ℕ, ∀ᶠ q in 𝓝 p, |f q| < (n : ℝ))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 在阶段 U 上，内部函数要对所有 V → U 及 V 上的输入截面给出输出。 -/
abbrev Family (E : Type) := ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B],
  Set B → (B → E) → (B → ℝ) → B → ℝ

/-- 切片中的自然性。对输出没有先验的可微性假设。 -/
def Internal (R : Sections) (U : Set E) (F : Family E) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (V : Set B), IsOpen V →
    ∀ (a : B → E) (x : B → ℝ), MapsTo a V U → ContDiffOn ℝ ∞ a V → R B V x →
      R B V (F B V a x) ∧
      ∀ (C : Type) [NormedAddCommGroup C] [NormedSpace ℝ C] (W : Set C), IsOpen W →
        ∀ (b : C → B), MapsTo b W V → ContDiffOn ℝ ∞ b W →
          ∀ (a' : C → E) (x' : C → ℝ), EqOn a' (a ∘ b) W → EqOn x' (x ∘ b) W →
            EqOn (F C W a' x') (F B V a x ∘ b) W

/-- 所有阶的导数由 D 给出。每阶都保持截面，逐点代入自动与换参相容。
局部常数 δ 同时适用于邻域内所有点及所有实增量，因而也适用于任意进一步
换参和变动的增量截面。绝对值仅在外部表达双边严格不等式。 -/
def Smooth (R : Sections) (U : Set E) (F : Family E) : Prop :=
  ∃ D : ℕ → E × ℝ → ℝ,
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] (V : Set B), IsOpen V →
      ∀ (a : B → E) (x : B → ℝ), MapsTo a V U → ContDiffOn ℝ ∞ a V → R B V x →
        EqOn (F B V a x) (fun p => D 0 (a p, x p)) V ∧
        ∀ n : ℕ, R B V (fun p => D n (a p, x p)) ∧
          ∀ ε, R B V ε → ∀ p ∈ V, 0 < ε p → ∃ δ : ℝ, 0 < δ ∧
            ∀ᶠ q in 𝓝 p, ∀ h : ℝ, |h| < δ →
              |D n (a q, x q + h) - D n (a q, x q)| < ε q ∧
              (h ≠ 0 → |(D n (a q, x q + h) - D n (a q, x q)) / h -
                D (n + 1) (a q, x q)| < ε q)

/-- 在每个非空阶段排除绝对值，且所有阶段的所有内部自映射均光滑。 -/
theorem main : ∃ R : Sections, ArchField R ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E), IsOpen U →
      ∀ F : Family E, Internal R U F →
        (U.Nonempty → ¬ ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
          (V : Set B), IsOpen V → ∀ (a : B → E) (x : B → ℝ),
            MapsTo a V U → ContDiffOn ℝ ∞ a V → R B V x →
              EqOn (F B V a x) (fun p => |x p|) V) ∧
        Smooth R U F := by sorry

end OMA.S_mo_463724_c2
