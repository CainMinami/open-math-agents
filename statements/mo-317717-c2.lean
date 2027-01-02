-- corrects: mo-317717
import Mathlib

/-!
# 单位正方形内两组独立均匀样本的最小欧氏匹配总距离期望
https://mathoverflow.net/questions/317717

联合分布是 4n 维单位立方体上的体积测度。级数的每一项都由有理数运算给出。
先用多项式递推计算半距离，再按排列逐次取归一化费用的近似最小值。
单项式的期望由各坐标的矩相乘得到。主定理同时给出级数和与余项界。
-/

namespace OMA.S_mo_317717_c2
open MeasureTheory Set
noncomputable section

abbrev I (n : ℕ) := Bool × Fin n × Bool
abbrev Sample (n : ℕ) := I n → ℝ
abbrev Match (n : ℕ) := Equiv.Perm (Fin n)
abbrev Poly (n : ℕ) := MvPolynomial (I n) ℚ

def cube (n : ℕ) : Set (Sample n) := Set.pi univ (fun _ => Icc 0 1)

def sqDist {n : ℕ} (x : Sample n) (j i : Fin n) : ℝ :=
  (x (true,j,true) - x (false,i,true))^2 + (x (true,j,false) - x (false,i,false))^2

def cost {n : ℕ} (x : Sample n) (p : Match n) : ℝ :=
  ∑ i, Real.sqrt (sqDist x (p i) i)

def best {n : ℕ} (x : Sample n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (cost x)

open MvPolynomial in
def edgeSq {n : ℕ} (j i : Fin n) : Poly n :=
  C (1/4 : ℚ) * ((X (true,j,true) - X (false,i,true))^2 +
                 (X (true,j,false) - X (false,i,false))^2)

def rootPoly {n : ℕ} (s : Poly n) : ℕ → Poly n
  | 0 => 0
  | k+1 => let z := rootPoly s k
           z + MvPolynomial.C (1/2 : ℚ) * (s - z^2)

def meanPoly {n : ℕ} (k : ℕ) (p : Match n) : Poly n :=
  MvPolynomial.C (n : ℚ)⁻¹ * ∑ i, rootPoly (edgeSq (p i) i) k

def minPoly {n : ℕ} (a b : Poly n) : ℕ → Poly n
  | 0 => 0
  | k+1 => let z := minPoly a b k
           z + MvPolynomial.C (1/2 : ℚ) * ((a - z) * (b - z))

def tournament {n : ℕ} (k : ℕ) : List (Match n) → Poly n
  | [] => 1
  | p :: ps => minPoly (meanPoly k p) (tournament k ps) k

abbrev permOrder (n : ℕ) : LinearOrder (Match n) :=
  LinearOrder.lift' (fun p : Match n => toLex (fun i => p i)) (by
    intro p q h
    exact Equiv.ext (congrFun (congrArg ofLex h)))

def perms (n : ℕ) : List (Match n) :=
  letI := permOrder n
  Finset.univ.sort (· ≤ ·)

def moment {n : ℕ} (P : Poly n) : ℚ :=
  ∑ d ∈ P.support, P.coeff d * ∏ i : I n, ((d i : ℚ) + 1)⁻¹

def partialMean (n k : ℕ) : ℚ :=
  2 * n * moment (tournament k (perms n))

def term (n k : ℕ) : ℚ := partialMean n (k+1) - partialMean n k

theorem main : ∀ n : ℕ, 0 < n →
    HasSum (fun k => (term n k : ℝ)) (∫ x in cube n, best x) ∧
    (∀ k, 0 ≤ term n k) ∧
    ∀ k : ℕ, (∫ x in cube n, best x) - (partialMean n k : ℝ) ≤
      4 * n * ((Nat.factorial n : ℝ) + 1) / ((k : ℝ) + 2) := by sorry

end
end OMA.S_mo_317717_c2
