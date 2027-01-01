-- corrects: mo-266203
import Mathlib

/-!
# 两种元素的极值行列式

原题 https://mathoverflow.net/questions/266203 （Wolfgang，CC BY-SA 3.0）。
沿用 @connoranderson 在 mo-266203 中的矩阵编码和对称性问题。
true 代表 x，false 代表 1。满秩指行列式多项式非零，取绝对值允许交换行调整符号。

对每个正整数 n，D 是 n+1 阶符号矩阵的最大行列式绝对值，m 是所有达到 D 的
矩阵中所有代数余子式的最小绝对值。极值矩阵恰好对应于加边后达到 D 且左上角
代数余子式达到 m 的矩阵。因此 aₙ = D/2^n，bₙ = (D-2m)/2^n。
下界 (n+1)bₙ ≥ (n-1)aₙ 取等当且仅当 n+1 阶 Hadamard 矩阵存在。
-/

namespace OMA.S_mo_266203_c2
open Matrix
def border {n : ℕ} (u : ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (fun _ _ => u) (fun _ _ => 1) (fun _ _ => 1) N
def signCore {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if a i j then -1 else 1
def value {n : ℕ} (x : ℝ) (a : Matrix (Fin n) (Fin n) Bool) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if a i j then x else 1
def symmetrizable {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) : Prop :=
  ∃ p q : Equiv.Perm (Fin n), ∀ i j, a (p i) (q j) = a (p j) (q i)

open Filter

def fullRank {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) : Prop :=
  ∃ x : ℝ, (value x a).det ≠ 0

def dominant {n : ℕ} (a : Matrix (Fin n) (Fin n) Bool) : Prop :=
  fullRank a ∧ ∀ᶠ x : ℝ in atTop, ∀ b : Matrix (Fin n) (Fin n) Bool,
    fullRank b → |(value x b).det| ≤ |(value x a).det|

abbrev SignedSpace (n : ℕ) := Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ

def isSign {n : ℕ} (H : SignedSpace n) : Prop :=
  ∀ i j, H i j = 1 ∨ H i j = -1

/-- 将指定位置移至左上角，再以行列变号使首行首列全为 1。 -/
noncomputable def normalizedAt {n : ℕ} (H : SignedSpace n) (i j : Unit ⊕ Fin n) :
    SignedSpace n :=
  let p := Equiv.swap (Sum.inl ()) i
  let q := Equiv.swap (Sum.inl ()) j
  Matrix.of fun r c => H (p r) j * H (p r) (q c) * (H i j * H i (q c))

theorem main :
    (∀ (n : ℕ) (H : SignedSpace n), isSign H → ∀ i j,
      ∃ a : Matrix (Fin n) (Fin n) Bool,
        border 1 (signCore a) = normalizedAt H i j ∧
        |(border 1 (signCore a)).det| = |H.det| ∧ |(signCore a).det| = |H.adjugate j i|) ∧
    (∀ n : ℕ, 0 < n → ∃ D m : ℝ, 0 < D ∧ 0 ≤ m ∧
      (∀ H : SignedSpace n, isSign H → |H.det| ≤ D ∧
        (|H.det| = D → ∀ i j, m ≤ |H.adjugate j i|)) ∧
      (∃ a : Matrix (Fin n) (Fin n) Bool, dominant a) ∧
      (∀ a : Matrix (Fin n) (Fin n) Bool,
        (dominant a ↔ |(border 1 (signCore a)).det| = D ∧ |(signCore a).det| = m) ∧
        (dominant a → ∀ x : ℝ, 1 < x →
          |(value x a).det| = (x-1)^(n-1) * (D/2^n * x + (D-2*m)/2^n))) ∧
      ((n:ℝ)+1)*m ≤ D ∧
      (((n:ℝ)+1)*m = D ↔ ∃ H : SignedSpace n, isSign H ∧
        H * Hᵀ = ((n:ℝ)+1) • 1)) ∧
    (∃ a : Matrix (Fin 15) (Fin 15) Bool, dominant a ∧ ¬ symmetrizable a) := by
  sorry

end OMA.S_mo_266203_c2
