-- corrects: oeis-a227849
import Mathlib

/-!
OEIS A227849  https://oeis.org/A227849
Westbury 对多项式的定义见 https://mathoverflow.net/questions/32020 。

这里用显式特征公式定义同一族多项式。设 V 为 G₂ 的七维基本表示。
由 Schur–Weyl 对偶，(V^⊗n)^G₂ 的 Frobenius 特征中 s_p 的系数为
S_p(V) 中平凡表示的重数，故只需考虑至多七行的分拆。
对 S_p(V) 用对偶 Jacobi–Trudi 行列式求特征，再用 Weyl 特征公式
取出平凡重数。具体地，将特征乘以 ∑_w det(w) e^(wρ-ρ) 并取常数项。
最后对每个 s_p 施加 fake degree 映射，即取
s_p(1,q,q²,…) ∏_{i=1}^n (1-q^i)，再按上述整数重数求和。

按 OEIS 在 n = 1 处给出的值，将零多项式的次数记为 -1。
-/

namespace OMA.S_oeis_a227849_c2

abbrev Weight := ℤ × ℤ

/-- V 的权，以基本权为坐标，短单根在前。 -/
def weights : List Weight :=
  [(0,0), (1,0), (-1,0), (-1,1), (1,-1), (2,-1), (-2,1)]

/-- 外幂的权多重集。每个基向量至多选一次。 -/
def exterior : ℕ → List Weight → List Weight
  | 0, _ => [(0,0)]
  | _+1, [] => []
  | k+1, w :: ws => ((exterior k ws).map (w + ·)) ++ exterior (k+1) ws

/-- Weyl 交错和在权 -w 处的系数。六个旋转 (s₁s₂)^j 和
六个反射 s₂(s₁s₂)^j 分别作用于 ρ = (1,1)。 -/
def alternating (w : Weight) : ℤ :=
  let s₁ := fun v : Weight => (-v.1, v.2 + v.1)
  let s₂ := fun v : Weight => (v.1 + 3*v.2, -v.2)
  let ρ : Weight := (1,1)
  ((List.range 6).map fun j =>
    let v := (s₁ ∘ s₂)^[j] ρ
    (if w + v = ρ then (1 : ℤ) else 0) - (if w + s₂ v = ρ then 1 else 0)).sum

/-- 外幂特征乘积与 Weyl 交错和相乘后的常数项。 -/
def invariantCT : List ℤ → Weight → ℤ
  | [], w => alternating w
  | k :: ks, w =>
    if k < 0 then 0 else
      ((exterior k.toNat weights).map fun v => invariantCT ks (w + v)).sum

/-- 按行展开 det(e_{cᵢ-i+j})，下标从零开始。剩余列按原顺序排列，
故当前列在剩余列表中的位置决定余子式的符号。 -/
def expandJT : List ℕ → ℕ → List ℕ → List ℤ → ℤ
  | [], _, _, ks => invariantCT ks (0,0)
  | c :: cs, i, js, ks =>
    (js.zipIdx.map fun jr =>
      (-1 : ℤ) ^ jr.2 * expandJT cs (i+1) (js.erase jr.1)
        (((c : ℤ) - i + jr.1) :: ks)).sum

abbrev Shape := Fin 7 → ℕ

/-- 移除所有高度为七的列后，按降序列出列高。这些列对应平凡表示 Λ⁷V。 -/
def columns (p : Shape) : List ℕ :=
  List.replicate (p 5 - p 6) 6 ++ List.replicate (p 4 - p 5) 5 ++
  List.replicate (p 3 - p 4) 4 ++ List.replicate (p 2 - p 3) 3 ++
  List.replicate (p 1 - p 2) 2 ++ List.replicate (p 0 - p 1) 1

/-- 保留交错和的整数符号，直接计算平凡表示的重数。 -/
def schurCoeff (cs : List ℕ) : ℤ :=
  expandJT cs 0 (List.range cs.length) []

def g2Mult (p : Shape) : ℤ := schurCoeff (columns p)

open Polynomial Finset
noncomputable section
open Classical in
def shapes (n : ℕ) : Finset Shape :=
  (Fintype.piFinset fun _ => range (n+1)).filter fun p =>
    Antitone p ∧ ∑ i, p i = n

def fac (m : ℕ) : ℤ[X] := ∏ i ∈ range m, (X ^ (i+1) - 1)

def shift (p : Shape) (i : Fin 7) : ℕ := p i + (6 - i.val)

/-- fake degree 的 Vandermonde 乘积公式。设 lᵢ = pᵢ + 6 - i，
则每个差因子是 q^lⱼ (q^(lᵢ-lⱼ) - 1)。除去 q^(∑ j(6-j)) = q^35
后留下 q^(∑ j pⱼ)，即 q-hook 公式中的幂因子。 -/
def fake (n : ℕ) (p : Shape) : ℤ[X] :=
  (fac n * ∏ i, ∏ j ∈ Ioi i, (X ^ shift p i - X ^ shift p j)) /ₘ
    (X ^ 35 * ∏ i, fac (shift p i))

def westbury (n : ℕ) : ℤ[X] :=
  ∑ p ∈ shapes n, C (g2Mult p) * fake n p

def deg (f : ℤ[X]) : ℤ := if f = 0 then -1 else (f.natDegree : ℤ)

def a (n : ℕ) : ℤ :=
  if n % 2 = 0 then 2 * (((3 * n ^ 2) / 14 : ℕ) : ℤ)
  else 2 * (((3 * n ^ 2 + 7) / 14 : ℕ) : ℤ) - 1

theorem main : ∀ n : ℕ, deg (westbury n) = a n := by sorry

end
end OMA.S_oeis_a227849_c2
