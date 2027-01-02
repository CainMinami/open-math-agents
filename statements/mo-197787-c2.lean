-- corrects: mo-197787
import Mathlib

/-!
https://mathoverflow.net/questions/197787
是否存在仅依赖 k 和 d 的统一消失界，使得 t 达到此界后，对所有 i > 0
均有 Hⁱ(X, Symᵏ Ω¹_X ⊗ L^⊗t) = 0？

这里用齐次坐标描述一般的光滑复射影簇及其丰沛线丛。基底 Y 在
ℙ^(a-1) × ℙ^(b-1) 中，用两组非零向量表示。允许取 O(n,0) 中的
循环覆盖 X，方程为 z^m = F，F 在基底上的次数为 (nm,0)。局部
Jacobian 条件保证基底光滑纯 d 维。m > 1 时要求零点非空且横截，
从而覆盖光滑，且在分支除子的任一不可约分支的一般点可用
Eisenstein 判别法证明覆盖不可约。覆盖有限，因而仍然射影。

这个表示包括全部原题数据。给定 (X,L)，用 L^r 和 L^(r+1) 同时嵌入
两个射影空间，r 充分大。取 m=1、F=0 得到 X 本身。此时 O(-1,1)
限制到 X 就是 L，且 L^(2r+1) ≃ O(1,1)。一般地，特征标
w(r,s) = r^u s^v 指定基底上的 A = O(u,v)，L 为其拉回。
Polarized 要求 A^N ⊗ O(-1,-1) 有处处可逆的截面，因此 A 丰沛，
丰沛性沿有限映射拉回保持。

在标准仿射开集的交上，用点和切向量的多项式并允许对相应坐标
取逆来表示正则函数。切向量上 k 次齐次的函数就是对称 k 次余切张量，
须对两个标量轨道的竖直切向量不变，并按线丛的特征标变换。
在每个图上可将选中的两个坐标归一为 1，相应切向分量置为 0，
这给出上述下降的局部逆。标准开集在有限覆盖下的原像及其有限交
均仿射。用长度 i+1 的有序指标列（允许重复）计算 Čech 复形，
Vanishes 表示其在第 i 项正合，即相应层上同调群消失。
-/

namespace OMA.S_mo_197787_c2

abbrev V (a b : ℕ) := (Fin a → ℂ) × (Fin b → ℂ)
abbrev P (a b : ℕ) := V a b × ℂ
abbrev Chart (a b : ℕ) := Fin a × Fin b

variable {a b : ℕ}

/-- 基底多项式及其方向微分，由代数运算生成。 -/
inductive Jet : (V a b → ℂ) → (V a b → V a b → ℂ) → Prop
  | const (c : ℂ) : Jet (fun _ => c) (fun _ _ => 0)
  | x (i : Fin a) : Jet (fun p => p.1 i) (fun _ v => v.1 i)
  | y (j : Fin b) : Jet (fun p => p.2 j) (fun _ v => v.2 j)
  | add {f g df dg} : Jet f df → Jet g dg →
      Jet (fun p => f p + g p) (fun p v => df p v + dg p v)
  | sub {f g df dg} : Jet f df → Jet g dg →
      Jet (fun p => f p - g p) (fun p v => df p v - dg p v)
  | mul {f g df dg} : Jet f df → Jet g dg →
      Jet (fun p => f p * g p) (fun p v => df p v * g p + f p * dg p v)
  | pow {f df} (l : ℕ) : Jet f df →
      Jet (fun p => f p ^ l) (fun p v => (l : ℂ) * f p ^ (l - 1) * df p v)

def cone (p : V a b) : Prop := (∃ i, p.1 i ≠ 0) ∧ ∃ j, p.2 j ≠ 0

def act (r s : ℂ) (p : V a b) : V a b :=
  (fun i => r * p.1 i, fun j => s * p.2 j)

structure Model (a b : ℕ) where
  Y : V a b → Prop
  T : V a b → V a b → Prop
  n : ℕ
  m : ℕ
  F : V a b → ℂ
  D : V a b → V a b → ℂ
  w : ℂ → ℂ → ℂ

/-- 齐次锥在每点附近由余维个独立方程切出，T 为其切空间。 -/
def SmoothAt (M : Model a b) (d : ℕ) (p : V a b) : Prop :=
  ∃ (c : ℕ) (u : V a b → ℂ) (du : V a b → V a b → ℂ)
    (f : Fin c → V a b → ℂ) (df : Fin c → V a b → V a b → ℂ),
    c + d + 2 = a + b ∧ Jet u du ∧ u p ≠ 0 ∧ (∀ j, Jet (f j) (df j)) ∧
    (∀ q, cone q → u q ≠ 0 → (M.Y q ↔ ∀ j, f j q = 0)) ∧
    Function.Surjective (fun v : V a b => fun j => df j p v) ∧
    ∀ v, M.T p v ↔ ∀ j, df j p v = 0

/-- 交集上正则函数的坐标表达式。 -/
inductive Reg (I : List (Chart a b)) : (P a b → P a b → ℂ) → Prop
  | const (c : ℂ) : Reg I (fun _ _ => c)
  | x (i : Fin a) : Reg I (fun p _ => p.1.1 i)
  | y (j : Fin b) : Reg I (fun p _ => p.1.2 j)
  | z : Reg I (fun p _ => p.2)
  | dx (i : Fin a) : Reg I (fun _ v => v.1.1 i)
  | dy (j : Fin b) : Reg I (fun _ v => v.1.2 j)
  | dz : Reg I (fun _ v => v.2)
  | ix (i : Chart a b) : i ∈ I → Reg I (fun p _ => (p.1.1 i.1)⁻¹)
  | iy (i : Chart a b) : i ∈ I → Reg I (fun p _ => (p.1.2 i.2)⁻¹)
  | add {f g} : Reg I f → Reg I g → Reg I (fun p v => f p v + g p v)
  | sub {f g} : Reg I f → Reg I g → Reg I (fun p v => f p v - g p v)
  | mul {f g} : Reg I f → Reg I g → Reg I (fun p v => f p v * g p v)

def OnChart (i : Chart a b) (p : V a b) : Prop := p.1 i.1 ≠ 0 ∧ p.2 i.2 ≠ 0

def BaseRegular (M : Model a b) (f : V a b → ℂ) : Prop :=
  ∀ i : Chart a b, ∃ g, Reg [i] g ∧ ∀ p, M.Y p → OnChart i p → f p = g (p, 0) 0

def Polarized (M : Model a b) : Prop :=
  (∃ u v : ℤ, ∀ r s : ℂ, r ≠ 0 → s ≠ 0 → M.w r s = r ^ u * s ^ v) ∧
  ∃ (N : ℕ) (h : V a b → ℂ), 0 < N ∧ BaseRegular M h ∧
    BaseRegular M (fun p => (h p)⁻¹) ∧ (∀ p, M.Y p → h p ≠ 0) ∧
    ∀ p, M.Y p → ∀ r s : ℂ, r ≠ 0 → s ≠ 0 →
      h (act r s p) * (r * s) = M.w r s ^ N * h p

structure Valid (M : Model a b) (d : ℕ) : Prop where
  inside : ∀ p, M.Y p → cone p
  stable : ∀ p, M.Y p → ∀ r s : ℂ, r ≠ 0 → s ≠ 0 → M.Y (act r s p)
  closed : ∀ p, cone p → ¬ M.Y p → ∃ f df, Jet f df ∧ f p ≠ 0 ∧ ∀ q, M.Y q → f q = 0
  irreducible : ∀ f g df dg, Jet f df → Jet g dg →
    (∀ p, M.Y p → f p * g p = 0) → (∀ p, M.Y p → f p = 0) ∨ ∀ p, M.Y p → g p = 0
  smooth : ∀ p, M.Y p → SmoothAt M d p
  pos : 0 < M.n ∧ 0 < M.m
  equation : Jet M.F M.D
  homog : ∀ p, M.Y p → ∀ r s : ℂ, r ≠ 0 → s ≠ 0 →
    M.F (act r s p) = r ^ (M.n * M.m) * M.F p
  zero : ∃ p, M.Y p ∧ M.F p = 0
  transverse : 1 < M.m → ∀ p, M.Y p → M.F p = 0 → ∃ v, M.T p v ∧ M.D p v ≠ 0
  ample : Polarized M

def Domain (M : Model a b) (I : List (Chart a b)) (p v : P a b) : Prop :=
  M.Y p.1 ∧ p.2 ^ M.m = M.F p.1 ∧ (∀ i ∈ I, OnChart i p.1) ∧
  M.T p.1 v.1 ∧ (M.m : ℂ) * p.2 ^ (M.m - 1) * v.2 = M.D p.1 v.1

def liftAct (n : ℕ) (r s : ℂ) (p : P a b) : P a b := (act r s p.1, r ^ n * p.2)

def vertical (n : ℕ) (r s : ℂ) (p : P a b) : P a b :=
  (act r s p.1, n * r * p.2)

abbrev Cochain (a b : ℕ) := List (Chart a b) → P a b → P a b → ℂ

def Sections (M : Model a b) (k t len : ℕ) (c : Cochain a b) : Prop :=
  ∀ I, I.length = len →
    (∃ f, Reg I f ∧ ∀ p v, Domain M I p v → c I p v = f p v) ∧
    ∀ p v, Domain M I p v →
      (∀ l : ℂ, c I p (l • v) = l ^ k * c I p v) ∧
      (∀ r s : ℂ, c I p (v + vertical M.n r s p) = c I p v) ∧
      ∀ r s : ℂ, r ≠ 0 → s ≠ 0 →
        c I (liftAct M.n r s p) (liftAct M.n r s v) = M.w r s ^ t * c I p v

noncomputable def delta (c : Cochain a b) : Cochain a b :=
  fun I p v => ∑ j ∈ Finset.range I.length, (-1 : ℂ) ^ j * c (I.eraseIdx j) p v

def Vanishes (M : Model a b) (k t i : ℕ) : Prop :=
  ∀ c, Sections M k t (i + 1) c →
    (∀ I, I.length = i + 2 → ∀ p v, Domain M I p v → delta c I p v = 0) →
    ∃ bdy, Sections M k t i bdy ∧
      ∀ I, I.length = i + 1 → ∀ p v, Domain M I p v → delta bdy I p v = c I p v

/-- 对所有光滑复射影簇和丰沛线丛，是否存在仅依赖 k,d 的界？ -/
theorem main : ∃ B : ℕ → ℕ → ℕ, ∀ (k d : ℕ), 1 ≤ k →
    ∀ (a b : ℕ) (M : Model a b), Valid M d →
    ∀ t : ℕ, B k d ≤ t → ∀ i : ℕ, 0 < i → Vanishes M k t i := by sorry

end OMA.S_mo_197787_c2
