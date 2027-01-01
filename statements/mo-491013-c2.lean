-- corrects: mo-491013
import Mathlib

/-!
# 对固定 n 及充分大的 r 构造 H_q(n) 到 S_q(n,r) 的保单位嵌入

原题 https://mathoverflow.net/questions/491013 ，按提问者 2025 年 9 月的澄清，
Hecke 代数的指标为 n，r 是张量次数。采用 Pierre Baumann《The q-Weyl group
of a q-Schur algebra》§§1.2–1.4 的约定，q = v²，v 的幂互异。这包括有理
函数域上的一般参数，以及复数域上非单位根的参数。

用标准基上的左正则矩阵实现 Hecke 代数。用自然模张量幂上的量子群像实现
q-Schur 代数，见原帖所引讲义《notes on q-Schur algebra》§2.6 的量子
Schur–Weyl 对偶。非单位根条件保证量子阶乘可逆，普通幂即可生成所有除幂。

给出的充分界为 n! ≤ r+1。n ≥ 2 时，取第一个简单根的最高权串，在其
前 n! 个位置上安放正则表示，在补空间上用平凡特征。n = 1 时取标量嵌入。
这个界未必最优，构造也不要求在 v = 1 处特化成字母置换作用。
-/

namespace OMA.S_mo_491013_c2

noncomputable section

open Matrix
open scoped Kronecker

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Adj (n : ℕ) := {p : Fin n × Fin n // p.1.val + 1 = p.2.val}

variable {K : Type} [Field K] {n : ℕ}

/-- 左乘 T_i 的矩阵。若行标 w 有左下降 i，则该行的非零项为 1 和 q-1。
否则只有第 s_i w 列为 q。这里 (T_i-q)(T_i+1)=0。 -/
def regularT (v : K) (i : Adj n) : Matrix (Perm n) (Perm n) K :=
  fun w u =>
    let asc := w.symm i.val.1 < w.symm i.val.2
    (if u = Equiv.swap i.val.1 i.val.2 * w then (if asc then v ^ 2 else 1) else 0) +
    (if u = w then (if asc then 0 else v ^ 2 - 1) else 0)

def Hecke (v : K) (n : ℕ) : Subalgebra K (Matrix (Perm n) (Perm n) K) :=
  Algebra.adjoin K (Set.range (regularT (n := n) v))

def T (v : K) (i : Adj n) : Hecke v n :=
  ⟨regularT v i, Algebra.subset_adjoin (Set.mem_range_self i)⟩

/-- 长为 r 的基字，递归拆出最左边的张量因子。 -/
abbrev Word (n : ℕ) (r : ℕ) : Type :=
  Nat.rec (motive := fun _ => Type) Unit (fun _ W => Fin n × W) r

instance wordFin (n : ℕ) : (r : ℕ) → Fintype (Word n r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r+1 =>
    letI := wordFin n r
    inferInstanceAs (Fintype (Fin n × Word n r))

instance wordDec (n : ℕ) : (r : ℕ) → DecidableEq (Word n r)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | r+1 =>
    letI := wordDec n r
    inferInstanceAs (DecidableEq (Fin n × Word n r))

abbrev Mat (K : Type) (n r : ℕ) := Matrix (Word n r) (Word n r) K

def count (a : Fin n) : (r : ℕ) → Word n r → ℕ
  | 0, _ => 0
  | r+1, w => (if w.1 = a then 1 else 0) + count a r w.2

/-- K_a = v^{h_a}。 -/
def torus (v : K) (a : Fin n) (r : ℕ) : Mat K n r :=
  diagonal fun w => v ^ count a r w

def localD (v : K) (i : Adj n) : Matrix (Fin n) (Fin n) K :=
  diagonal fun a => if a = i.val.1 then v else if a = i.val.2 then v⁻¹ else 1

/-- D = K_i K_{i+1}^{-1}。 -/
def D (v : K) (i : Adj n) : (r : ℕ) → Mat K n r
  | 0 => 1
  | r+1 => localD v i ⊗ₖ D v i r

/-- Δ(E) = E ⊗ D + 1 ⊗ E。 -/
def E (v : K) (i : Adj n) : (r : ℕ) → Mat K n r
  | 0 => 0
  | r+1 => (single i.val.1 i.val.2 1) ⊗ₖ (D v i r) + (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ (E v i r)

/-- Δ(F) = F ⊗ 1 + D⁻¹ ⊗ F。 -/
def F (v : K) (i : Adj n) : (r : ℕ) → Mat K n r
  | 0 => 0
  | r+1 => (single i.val.2 i.val.1 1) ⊗ₖ (1 : Mat K n r) + (localD v⁻¹ i) ⊗ₖ (F v i r)

def Schur (v : K) (n r : ℕ) : Subalgebra K (Mat K n r) :=
  Algebra.adjoin K {x | (∃ i : Adj n, x = E v i r) ∨ (∃ i : Adj n, x = F v i r) ∨
    (∃ a : Fin n, x = torus v a r) ∨ (∃ a : Fin n, x = torus v⁻¹ a r)}

/-- 在对角元上写出的 Cartan 插值多项式 ∏_{j<r} (K_a - v^j)/(v^r - v^j)。 -/
def highest (v : K) (a : Fin n) (r : ℕ) : Mat K n r :=
  diagonal fun w => ∏ j ∈ Finset.range r, (torus v a r w w - v^j) / (v^r - v^j)

/-- 量子整数乘积 [k][r-k+1]。 -/
def stepCoeff (v : K) (r k : ℕ) : K :=
  (v^k - (v^k)⁻¹) * (v^r * v / v^k - v^k / (v^r * v)) / (v - v⁻¹)^2

def normCoeff (v : K) (r k : ℕ) : K :=
  ∏ j ∈ Finset.range k, stepCoeff v r (j+1)

/-- 固定对称群的任意编号，从 0 到 n!-1。 -/
def pos (w : Perm n) : ℕ := (Fintype.equivFin (Perm n) w).val

/-- 矩阵单位 F^j P E^k / ∏_{t=1}^k [t][r-t+1]。 -/
def unitOp (v : K) (r : ℕ) (i : Adj n) (w u : Perm n) : Mat K n r :=
  (normCoeff v r (pos u))⁻¹ •
    ((F v i r) ^ pos w * highest v i.val.1 r * (E v i r) ^ pos u)

def blockOp (v : K) (r : ℕ) (i : Adj n) (A : Matrix (Perm n) (Perm n) K) : Mat K n r :=
  ∑ w, ∑ u, A w u • unitOp v r i w u

/-- T_j 的显式公式，第二项使嵌入保单位。 -/
def imageT (v : K) (r : ℕ) (i j : Adj n) : Mat K n r :=
  blockOp v r i (regularT v j) + v^2 • (1 - blockOp v r i 1)

theorem main : ∀ (K : Type) [Field K] (v : K), v ≠ 0 →
    Function.Injective (fun k : ℕ => v ^ k) →
    ∀ n r : ℕ, 0 < n → Nat.factorial n ≤ r + 1 →
      ∃ φ : Hecke v n →ₐ[K] Schur v n r, Function.Injective φ ∧
        ∀ j : Adj n, ∃ i : Adj n, i.val.1.val = 0 ∧
          (φ (T v j) : Mat K n r) = imageT v r i j := by sorry

end
end OMA.S_mo_491013_c2
