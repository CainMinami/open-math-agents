-- corrects: mo-509120
import Mathlib

/-!
# Moore–Penrose 数的 Euler 形式判据
https://mathoverflow.net/questions/509120

采用列为投射模的约定。对连通无环箭图的有限维代数 KQ/I（I 可容许），
W 的第 j 列为 Pⱼ 的维数向量。取各简单模的最小投射分解，补零至共同长度 d。
B t i j 为第 t 项中 Pᵢ 的重数，即 dim Extᵗ(Sⱼ,Sᵢ)，Z t 的第 j 列为
第 t 个 syzygy 的维数向量。短正合列逐顶点给出 W Bₜ = Zₜ + Zₜ₊₁，
且 Z₀ = 1，Z_d = 0。这里 d 是所取项数，包含第零项。

定理在维数向量层面表述，对满足这些正合性等式的所有自然数矩阵均成立，
无需另限 W 的三角性或连通性。E 为上述 Ext 维数的交错和。
只用 E 解有理线性方程组即可得到唯一的权重向量 x。其总和就是原题的数，
所以可在不求广义逆的情况下检验自然数性（含零）。
-/

namespace OMA.S_mo_509120_c2
open Matrix

abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def dims {n : ℕ} (A : Mat n ℕ) : Mat n ℚ := A.map (fun a => (a : ℚ))

def euler {n : ℕ} (B : ℕ → Mat n ℕ) : ℕ → ℕ → Mat n ℚ
  | _, 0 => 0
  | t, d + 1 => dims (B t) - euler B (t + 1) d

def weights {n : ℕ} (E : Mat n ℚ) (x : Fin n → ℚ) : Prop :=
  ∃ y r : Fin n → ℚ, x = (1 - E)ᵀ *ᵥ y ∧
    (1 - E)ᵀ *ᵥ r = 0 ∧ (1 - E) *ᵥ x = E *ᵥ (1 - r)

theorem main :
    ∀ (n d : ℕ) (W : Mat n ℕ) (B Z : ℕ → Mat n ℕ),
      dims (Z 0) = 1 → dims (Z d) = 0 →
      (∀ t < d, dims W * dims (B t) = dims (Z t) + dims (Z (t + 1))) →
      ∀ M N : Mat n ℝ, M = (Rat.castHom ℝ).mapMatrix (dims W) - 1 →
      M * N * M = M → N * M * N = N → (M * N)ᵀ = M * N → (N * M)ᵀ = N * M →
      let E := euler B 0 d
      let p := ∑ i, ∑ j, N i j
      (∃! x, weights E x) ∧
      (∀ x, weights E x → p = ((∑ i, x i : ℚ) : ℝ)) ∧
      ((∃ k : ℕ, p = k) ↔
        ∃ x, weights E x ∧ 0 ≤ ∑ i, x i ∧ (∑ i, x i).den = 1) := by sorry

end OMA.S_mo_509120_c2
