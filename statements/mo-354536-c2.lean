-- corrects: mo-354536
import Mathlib

/-!
# 两个酉矩阵的公共置换基

原题 as2457，https://mathoverflow.net/questions/354536 （CC BY-SA）。
Nick Gill 讨论了枚举置换，Denis Serre 提出了群阶与迹的检验并询问其逆命题。
这里给出从矩阵条目出发的有限算法，并单独检验该逆命题。

计算部分只要求精确的环运算和相等判定。可直接取复数（此时需要精确相等的
预言机），也可在可计算的子环内运行。输入无需给出各自的共轭矩阵或任何空间的基。
返回的每份证书都通过极分解给出一个公共酉变换。
-/

namespace OMA.S_mo_354536_c2
open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

variable {n : ℕ}

def individually (A : Mat n) : Prop :=
  ∃ (U : unitary (Mat n)) (σ : Perm n), (U : Mat n) * A * (U : Mat n)ᴴ = σ.permMatrix ℂ

def common (A B : Mat n) : Prop :=
  ∃ (U : unitary (Mat n)) (σ τ : Perm n),
    (U : Mat n) * A * (U : Mat n)ᴴ = σ.permMatrix ℂ ∧
    (U : Mat n) * B * (U : Mat n)ᴴ = τ.permMatrix ℂ

abbrev Ticket (n : ℕ) := Perm n × Perm n × (Fin (n*n) → Fin (n+1))

section Algorithm
variable {R : Type} [CommRing R] [DecidableEq R]

/-- 同时记录字在候选置换和输入矩阵上的值。置换矩阵的乘法反转次序。 -/
def step (σ : Perm n) (A : Sq n R) (p : Perm n × Sq n R) : Perm n × Sq n R :=
  (σ * p.1, p.2 * A)

def ball (A B : Sq n R) (σ τ : Perm n) : ℕ → Finset (Perm n × Sq n R)
  | 0 => {(1, 1)}
  | k+1 =>
    let s := ball A B σ τ k
    s ∪ (s.image (step σ A) ∪ s.image (step τ B))

def cell (i : Fin (n*n)) : Sq n R :=
  Matrix.single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1

/-- 枚举矩阵单位的有限群求和以及系数为 0 到 n 的线性组合。 -/
def witness (A B : Sq n R) (c : Ticket n) : Sq n R :=
  let s := ball A B c.1 c.2.1 (Nat.factorial n)
  ∑ i : Fin (n*n), (c.2.2 i : R) •
    (∑ p ∈ s, (p.1⁻¹).permMatrix R * cell i * p.2)

def solve (A B : Sq n R) : Finset (Ticket n) :=
  Finset.univ.filter fun c =>
    let X := witness A B c
    X.det ≠ 0 ∧ X * A = c.1.permMatrix R * X ∧ X * B = c.2.1.permMatrix R * X
end Algorithm

open scoped MatrixOrder Matrix.Norms.L2Operator in
noncomputable def normalize (X : Mat n) : Mat n :=
  X * (CFC.sqrt (star X * X))⁻¹

/-- D 包含单位元且在四个生成字母下封闭，因而涵盖所有群字。 -/
def serreTest (A B : Mat n) : Prop :=
  ∃ D : Finset (Mat n), 1 ∈ D ∧ D.card ≤ Nat.factorial n ∧
    ∀ M ∈ D, A * M ∈ D ∧ B * M ∈ D ∧ Aᴴ * M ∈ D ∧ Bᴴ * M ∈ D ∧
      ∃ k : ℕ, M.trace = (k : ℂ)

theorem main :
    (∀ (n : ℕ) (R : Type) [CommRing R] [DecidableEq R] (f : R →+* ℂ),
      Function.Injective f → ∀ a b : Sq n R,
      let A := a.map f
      let B := b.map f
      A ∈ unitary (Mat n) → B ∈ unitary (Mat n) → individually A → individually B →
      ((solve a b).Nonempty ↔ common A B) ∧
      (∀ c ∈ solve a b, let U := normalize ((witness a b c).map f)
        U ∈ unitary (Mat n) ∧ U * A * Uᴴ = c.1.permMatrix ℂ ∧
          U * B * Uᴴ = c.2.1.permMatrix ℂ)) ∧
    (∃ A B : Mat 4, A ∈ unitary (Mat 4) ∧ B ∈ unitary (Mat 4) ∧
      individually A ∧ individually B ∧ serreTest A B ∧ ¬ common A B) := by sorry

end OMA.S_mo_354536_c2
