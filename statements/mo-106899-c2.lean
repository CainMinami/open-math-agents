-- corrects: mo-106899
import Mathlib

/-!
# Carnot 群乘法的实算术复杂度
原题 https://mathoverflow.net/questions/106899

采用原题允许的第一类指数坐标。固定群和分层基，输入为两个对数坐标向量，
输出为乘积的对数坐标向量。实常数可预存，逐个计数二元加、减、乘。

用分次导子 D 给出群的具体模型。D 在第 i 层上是乘以 i，故次数相加保证
D[X,Y] = [DX,Y] + [X,DY]。对 X 取仿射无穷小变换
A(X)(t,v) = (0,t D X + [X,v])。导子恒等式给出 [A(X),A(Y)] = A([X,Y])，
且 D 可逆，故这是忠实的严格升次表示。指数在 m 次截断。任意 Carnot
代数均有此表示，它在单连通群上积分为仿射作用（Lie 第二定理，参见
https://www.math.toronto.edu/mein/teaching/LectureNotes/lie.pdf ）。
这里采用带此作用的群作为模型，Chart 只规定指数曲线是单参数子群并给出作用在单位元处的微分。
由此推导有限指数公式和乘法算法。程序的输入中没有矩阵或作用的值。
定理还无条件地对每个分层代数给出乘积在原点的作用所确定的唯一坐标。

若 N 为总维数，B 为满足次数相加的有序基指标三元组数，则上界为
(3m+1)(3B+4N)。其中 B = ∑_{i+j≤m} dᵢ dⱼ dᵢ₊ⱼ。另给出只计非零
结构常数的更细上界。例如二步且第二层维数固定时，维数界为二次，
稀疏的标准 Heisenberg 基下为线性。这里给出算法上界，不主张最优性。
-/

namespace OMA.S_mo_106899_c2

noncomputable section

variable {m : ℕ}

abbrev Idx (d : Fin m → ℕ) := (i : Fin m) × Fin (d i)
abbrev Vec (d : Fin m → ℕ) := Idx d → ℝ
abbrev Tensor (d : Fin m → ℕ) := Idx d → Idx d → Idx d → ℝ

variable {d : Fin m → ℕ}

def wt (i : Idx d) : ℕ := i.1.val + 1

def slots (k : Idx d) : Finset (Idx d × Idx d) :=
  Finset.univ.filter fun p => wt p.1 + wt p.2 = wt k

open Classical in
def support (c : Tensor d) (k : Idx d) : Finset (Idx d × Idx d) :=
  (slots k).filter fun p => c k p.1 p.2 ≠ 0

/-- 只存次数相加的结构常数，超过末层的括号自动为零。 -/
def br (c : Tensor d) (x y : Vec d) : Vec d :=
  fun k => ∑ p ∈ support c k, c k p.1 p.2 * x p.1 * y p.2

/-- 双线性由坐标公式给出。最后一项要求第一层生成整个 Lie 代数。 -/
def Carnot (c : Tensor d) : Prop :=
  0 < m ∧ (∀ i, 0 < d i) ∧
  (∀ x, br c x x = 0) ∧
  (∀ x y z, br c x (br c y z) = br c (br c x y) z + br c y (br c x z)) ∧
  ∀ W : Submodule ℝ (Vec d),
    (∀ x : Vec d, (∀ k, wt k ≠ 1 → x k = 0) → x ∈ W) →
    (∀ x ∈ W, ∀ y ∈ W, br c x y ∈ W) → W = ⊤

/-- 按 Horner 法写出 exp A(x) 作用于 (1,v) 的末 N 个分量。
从分母 m 开始递减，最后一个分母为 1。 -/
def stage (c : Tensor d) (x v : Vec d) : ℕ → Vec d
  | 0 => v
  | n + 1 => fun k => v k + ((m - n : ℕ) : ℝ)⁻¹ *
      ((wt k : ℝ) * x k + br c x (stage c x v n) k)

def act (c : Tensor d) (x v : Vec d) : Vec d := stage c x v m

/-- 分次导子给出的仿射作用的无穷小描述。 -/
def Chart (c : Tensor d) {G : Type} [Group G] [MulAction G (Vec d)]
    (e : Vec d ≃ G) : Prop :=
  e 0 = 1 ∧
  (∀ (x : Vec d) (s t : ℝ), e ((s + t) • x) = e (s • x) * e (t • x)) ∧
  ∀ (x v : Vec d) (k : Idx d),
    HasDerivAt (fun t : ℝ => (e (t • x) • v) k) ((wt k : ℝ) * x k + br c x v k) 0

/-- 直线程序的语义。每条线是所有输入上的一个实函数。每个门只读已有的
两条线，结果可以复用。预算允许有剩余，串接时相加。 -/
inductive Run {P : Type} : Set (P → ℝ) → ℕ → Set (P → ℝ) → Prop
  | idle {S n} : Run S n S
  | add {S f g} : f ∈ S → g ∈ S → Run S 1 (insert (fun p => f p + g p) S)
  | sub {S f g} : f ∈ S → g ∈ S → Run S 1 (insert (fun p => f p - g p) S)
  | mul {S f g} : f ∈ S → g ∈ S → Run S 1 (insert (fun p => f p * g p) S)
  | seq {S T U a b n} : Run S a T → Run T b U → a + b ≤ n → Run S n U

abbrev Inputs (d : Fin m → ℕ) := Vec d × Vec d

def initial (d : Fin m → ℕ) : Set (Inputs d → ℝ) :=
  {f | (∃ r : ℝ, f = fun _ => r) ∨ (∃ i, f = fun p => p.1 i) ∨ (∃ i, f = fun p => p.2 i)}

def Computes (F : Inputs d → Vec d) (n : ℕ) : Prop :=
  ∃ T, Run (initial d) n T ∧ ∀ k, (fun p => F p k) ∈ T

def cost (s : Idx d → Finset (Idx d × Idx d)) : ℕ :=
  (3 * m + 1) * ∑ k, (3 * (s k).card + 4)

theorem main :
    ∀ (m : ℕ) (d : Fin m → ℕ) (c : Tensor d), Carnot c →
      ∃ F : Inputs d → Vec d,
        Computes F (cost (support c)) ∧ cost (support c) ≤ cost (slots (d := d)) ∧
        (∀ x y z, F (x, y) = z ↔ act c z 0 = act c x (act c y 0)) ∧
        ∀ (G : Type) [Group G] [MulAction G (Vec d)] (e : Vec d ≃ G), Chart c e →
          ∀ x y, e (F (x, y)) = e x * e y := by sorry

end

end OMA.S_mo_106899_c2
