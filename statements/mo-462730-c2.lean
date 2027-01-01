-- corrects: mo-462730
import Mathlib

/-!
MathOverflow 462730. 有限维复表示与 A 型最高权晶体。
参考 Fulton–Harris, Representation Theory: A First Course
及 Bump–Schilling, Crystal Bases: Representations and Combinatorics。

sl 的作用用全空间上线性映射的限制表示，迹非零处的值任意。
每个 sl 不可约作用给定单位矩阵的标量后唯一延拓。最高权在
无迹对角代数上限制，丢失的坐标由权之和恢复。

晶体部分使用整数权。sl 权用模去常向量的代表元表示。
固定最高点的一个 gl 权提升，就能唯一提升整张图上的权，
所有 Kashiwara 算子和字符串长度保持不变。
-/
namespace OMA.S_mo_462730_c2
open Matrix
noncomputable section

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
abbrev Action (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  Mat n →ₗ[ℂ] Module.End ℂ V

def sl (X : Mat n) := trace X = 0
def gl (_ : Mat n) := True

def Irrep (D : Mat n → Prop) (f : Action n V) : Prop :=
  (∀ X Y, D X → D Y → f (X * Y - Y * X) = f X * f Y - f Y * f X) ∧
  ∀ W : Submodule ℂ V, (∀ X, D X → ∀ v ∈ W, f X v ∈ W) → W = ⊥ ∨ W = ⊤

def Highest (D : Mat n → Prop) (f : Action n V) (μ : Fin (n+1) → ℂ) (v : V) :=
  v ≠ 0 ∧ (∀ X, (∀ i j, j ≤ i → X i j = 0) → f X v = 0) ∧
  ∀ d, D (diagonal d) → f (diagonal d) v = (∑ i, μ i * d i) • v

abbrev Wt (n : ℕ) := Fin (n+1) → ℤ

def Same (x y : Wt n) := ∃ k : ℤ, ∀ j, x j = y j + k
def root (i : Fin n) : Wt n :=
  fun j => (if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0)

/-- 每条 i 边是 fᵢ，反向是 eᵢ。ε 和 φ 是到字符串两端的距离。 -/
structure Strings (n : ℕ) (B : Type) where
  top : B
  edge : Fin n → B → B → Prop
  eps : Fin n → B → ℕ
  phi : Fin n → B → ℕ
  forward : ∀ i x y z, edge i x y → edge i x z → y = z
  backward : ∀ i x y z, edge i y x → edge i z x → y = z
  start : ∀ i x, eps i x = 0 ↔ ¬ ∃ y, edge i y x
  finish : ∀ i x, phi i x = 0 ↔ ¬ ∃ y, edge i x y
  step : ∀ i x y, edge i x y → eps i y = eps i x + 1 ∧ phi i x = phi i y + 1
  highest : ∀ i, eps i top = 0
  generated : ∀ P : B → Prop, P top → (∀ i x y, edge i x y → P x → P y) → ∀ x, P x

def Crystal {B : Type} (G : Strings n B) (R : Wt n → Wt n → Prop) (w : B → Wt n) :=
  (∀ i x, (G.phi i x : ℤ) - G.eps i x = w x i.castSucc - w x i.succ) ∧
  ∀ i x y, G.edge i x y → R (w y) (w x - root i)

theorem main : ∀ n : ℕ,
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V],
      (∀ f : Action n V, Irrep gl f ↔ Irrep sl f ∧ ∃ c : ℂ, f 1 = c • 1) ∧
      (∀ f : Action n V, Irrep sl f → ∀ c : ℂ,
        ∃! g : Action n V, Irrep gl g ∧ g 1 = c • 1 ∧ ∀ X, sl X → g X = f X) ∧
      (∀ (f : Action n V) (μ : Fin (n+1) → ℂ) (v : V),
        Highest gl f μ v ↔ Highest sl f μ v ∧ f 1 v = (∑ i, μ i) • v)) ∧
    (∀ (B : Type) (G : Strings n B),
      (∀ w, Crystal G Eq w → Crystal G Same w) ∧
      (∀ w, Crystal G Same w → ∀ μ₀, Same μ₀ (w G.top) →
        ∃! u, Crystal G Eq u ∧ u G.top = μ₀ ∧ ∀ x, Same (u x) (w x)) ∧
      (∀ u v, Crystal G Eq u → Crystal G Eq v →
        (Same (u G.top) (v G.top) ↔ ∃ k : ℤ, ∀ x j, u x j = v x j + k))) := by sorry
end
end OMA.S_mo_462730_c2
