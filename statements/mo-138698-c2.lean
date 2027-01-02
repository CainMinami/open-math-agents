-- corrects: mo-138698
import Mathlib

/-!
MathOverflow 138698.  参照 Conant 与 Terry 的
Model theoretic properties of the Urysohn sphere，定义 2.1、2.2 和命题 2.3。
https://mathoverflow.net/questions/138698
https://arxiv.org/abs/1401.2132
以下采用公式在完全理论的大模型中的外延语义，允许任意有限元连续联结词。
固定 n 时比较原提议与完整二元类型的循环相容性。
同时处理所有长度时，原提议允许间隙依赖 n，而文献的 fully finite SOP
要求统一间隙。分别用二元类型的有限个坐标和这些坐标的统一邻域来刻画。
两种文献定义也都等价于允许正向边有统一正误差、环上必须出现更大误差的版本。
最后给出离散模型中的原子谓词，说明对同一公式，即使连续重标度也不能
一般地把逐个长度的间隙改成统一间隙。这个例子只比较公式见证。
-/

namespace OMA.S_mo_138698_c2

open Filter Topology

abbrev Row (M : Type) (k : ℕ) := Fin k → M
abbrev Env (M : Type) (k r : ℕ) := Fin r → Row M k

/-- r 个等长的 k 元组变量上的公式函数族。包含距离，且对变量代换、
连续联结词和下确界量词封闭。上确界可由补和下确界表达。 -/
structure Logic (M : Type) [MetricSpace M] where
  forms : ∀ k r : ℕ, Set (Env M k r → ℝ)
  bounded : ∀ {k r f}, f ∈ forms k r → ∀ x, f x ∈ Set.Icc (0 : ℝ) 1
  uniform : ∀ {k r f}, f ∈ forms k r → UniformContinuous f
  metric : ∀ k r (i j : Fin r × Fin k),
    (fun x => dist (x i.1 i.2) (x j.1 j.2)) ∈ forms k r
  subst : ∀ {k r f}, f ∈ forms k r → ∀ l s (σ : Fin r → Fin k → Fin s × Fin l),
    (fun x => f (fun i j => x (σ i j).1 (σ i j).2)) ∈ forms l s
  conn : ∀ {k r d} (g : (Fin d → ℝ) → ℝ), Continuous g →
    (∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → g z ∈ Set.Icc (0 : ℝ) 1) →
    ∀ f : Fin d → (Env M k r → ℝ), (∀ i, f i ∈ forms k r) →
    (fun x => g (fun i => f i x)) ∈ forms k r
  quant : ∀ {k r f}, f ∈ forms k r → ∀ (i : Fin r) (j : Fin k),
    (fun x => ⨅ z : M, f (Function.update x i (Function.update (x i) j z))) ∈ forms k r

variable {M : Type} [MetricSpace M] (L : Logic M)

abbrev Formula (k r : ℕ) := ↥(L.forms k r)

/-- 大模型假设的无参数部分。可数多元组的每个超滤极限类型均在模型中实现。
这里对任意有限投影和所有公式同时取极限。 -/
def Saturated : Prop :=
  ∀ k (u : Ultrafilter (ℕ → Row M k)), ∃ a : ℕ → Row M k,
    ∀ r (f : Formula L k r) (i : Fin r → ℕ),
      Tendsto (fun b => f.val (b ∘ i)) (u : Filter _) (𝓝 (f.val (a ∘ i)))

def Indiscernible {k : ℕ} (a : ℕ → Row M k) : Prop :=
  ∀ r (f : Formula L k r) (i j : Fin r → ℕ), StrictMono i → StrictMono j →
    f.val (a ∘ i) = f.val (a ∘ j)

def edge {L : Logic M} {k : ℕ} (f : Formula L k 2) (x y : Row M k) : ℝ :=
  f.val ![x, y]

def Chain {A : Type} (p : A → A → ℝ) (a : ℕ → A) : Prop :=
  ∀ i j, i < j → p (a i) (a j) = 0

/-- 每个 n 环上至少一条边的值达到 ε，等价于环上最大值的下确界至少为 ε。 -/
def Gap {A : Type} (p : A → A → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ x : Fin n → A, ∃ i, ε ≤ p (x i) (x (finRotate n i))

def SOPn (n : ℕ) : Prop :=
  ∃ (k : ℕ) (f : Formula L k 2) (a : ℕ → Row M k),
    Chain (edge f) a ∧ ∃ ε > 0, Gap (edge f) n ε

def Proposed : Prop :=
  ∃ (k : ℕ) (f : Formula L k 2) (a : ℕ → Row M k),
    Chain (edge f) a ∧ ∀ n : ℕ, 3 ≤ n → ∃ ε > 0, Gap (edge f) n ε

def FullyFinite : Prop :=
  ∃ (k : ℕ) (f : Formula L k 2) (a : ℕ → Row M k),
    Chain (edge f) a ∧ ∃ ε > 0, ∀ n : ℕ, 1 ≤ n → Gap (edge f) n ε

/-- 允许正向边的值达到正阈值 r，而每个指定长度的环都须有边达到 s > r。 -/
def Thresholds (N : Set ℕ) : Prop :=
  ∃ (k : ℕ) (f : Formula L k 2) (a : ℕ → Row M k) (r s : ℝ), 0 < r ∧ r < s ∧
    (∀ i j, i < j → edge f (a i) (a j) ≤ r) ∧ ∀ n ∈ N, Gap (edge f) n s

/-- 环的每条边均实现 tp(a₀,a₁) 在 S 上的限制。取全集时为完整二元类型。 -/
def Cyclic {k : ℕ} (a : ℕ → Row M k) (S : Set (Formula L k 2)) (n : ℕ) : Prop :=
  ∃ x : Fin n → Row M k, ∀ i, ∀ f ∈ S,
    edge f (x i) (x (finRotate n i)) = edge f (a 0) (a 1)

def ApproxCyclic {k : ℕ} (a : ℕ → Row M k) (s : Finset (Formula L k 2))
    (n : ℕ) (δ : ℝ) : Prop :=
  ∃ x : Fin n → Row M k, ∀ i, ∀ f ∈ s,
    |edge f (x i) (x (finRotate n i)) - edge f (a 0) (a 1)| < δ

/-- 在可数完备离散模型中，同一个二元公式满足逐个长度的要求，且任意
保零连续重标度仍无法给它提供统一正间隙。 -/
def WitnessSeparation : Prop :=
  ∃ (A : Type) (_d : MetricSpace A) (_c : CompleteSpace A) (K : Logic A)
      (f : Formula K 1 2) (a : ℕ → Row A 1),
    Countable A ∧ (∀ x y : A, x ≠ y → dist x y = 1) ∧ Chain (edge f) a ∧
    (∀ n : ℕ, 3 ≤ n → ∃ ε > 0, Gap (edge f) n ε) ∧
    ∀ g : ℝ → ℝ, Continuous g → g 0 = 0 →
      ∀ ε > 0, ∃ n : ℕ, 3 ≤ n ∧ ¬ Gap (fun x y => g (edge f x y)) n ε

theorem main :
    (∀ {M : Type} [MetricSpace M] [CompleteSpace M] [Nonempty M] (L : Logic M),
      Saturated L →
      ((∀ n : ℕ, 3 ≤ n → (SOPn L n ↔
        ∃ (k : ℕ) (a : ℕ → Row M k), Indiscernible L a ∧ ¬ Cyclic L a Set.univ n)) ∧
       (Proposed L ↔ ∃ (k : ℕ) (a : ℕ → Row M k), Indiscernible L a ∧
         ∃ s : Finset (Formula L k 2), ∀ n : ℕ, 3 ≤ n → ¬ Cyclic L a ↑s n) ∧
       (FullyFinite L ↔ ∃ (k : ℕ) (a : ℕ → Row M k), Indiscernible L a ∧
         ∃ (s : Finset (Formula L k 2)) (δ : ℝ), 0 < δ ∧
           ∀ n : ℕ, 1 ≤ n → ¬ ApproxCyclic L a s n δ) ∧
       (∀ n : ℕ, 3 ≤ n → (SOPn L n ↔ Thresholds L {n})) ∧
       (FullyFinite L ↔ Thresholds L {n | 3 ≤ n}) ∧
       (FullyFinite L → Proposed L))) ∧ WitnessSeparation := by sorry

end OMA.S_mo_138698_c2
