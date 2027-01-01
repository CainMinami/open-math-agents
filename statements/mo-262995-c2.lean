-- corrects: mo-262995
import Mathlib

/-!
原题 https://mathoverflow.net/questions/262995

讨论自然数坐标上的一致算法。两个初值均由完整的有限整数列表给出，
故支撑界和范数都可直接读出。为证明一般问题不可判定，只需考虑
下方带宽有限的 Toeplitz 矩阵。列表给出主对角线和各下对角线，
全函数程序给出第 n+1 条上对角线。每列只有有限个可能的非零元，
每一步的支撑界都可由前一步的界计算。B 右移 b+1 格，边界补零。
整数用 Encodable 编码。算法只需在合法输入上停机。
-/

open Nat.Partrec Encodable

namespace OMA.S_mo_262995_c2

abbrev Vec := ℕ → ℤ
abbrev Input := Code × List ℕ × ℕ × List ℕ × List ℕ × ℕ

def unpack (l : List ℕ) (i : ℕ) : ℤ :=
  ((l[i]?).bind (decode (α := ℤ))).getD 0

def entry (upper : Vec) (lower : List ℕ) (i j : ℕ) : ℤ :=
  if i < j then upper (j - i - 1) else unpack lower (i - j)

def shift (d : ℕ) (v : Vec) (i : ℕ) : ℤ :=
  if d ≤ i then v (i - d) else 0

noncomputable def orbit (upper : Vec) (lower : List ℕ) (b : ℕ) (u v : Vec) : ℕ → Vec
  | 0 => u
  | k + 1 => fun i =>
    (∑' j, entry upper lower i j * orbit upper lower b u v k j) +
      shift ((k + 1) * (b + 1)) v i

def HasNorm (v : Vec) (s : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∑ i ∈ Finset.range n, (v i).natAbs = s

def Decides (test : ℕ → (ℕ → Vec) → Prop) : Prop :=
  ∃ P : Input →. Bool, Partrec P ∧
    ∀ (c : Code) (l : List ℕ) (b : ℕ) (u v : List ℕ) (p : ℕ) (a : Vec),
      (∀ n, c.eval n = Part.some (encode (a n))) → p.Prime →
      ∃ r : Bool, r ∈ P (c,l,b,u,v,p) ∧
        (r = true ↔ test p (orbit a l b (unpack u) (unpack v)))

theorem main :
    (¬ Decides (fun p T => ∃ k t : ℕ, HasNorm (T k) (p ^ t))) ∧
    (¬ Decides (fun _ T => ∃ k : ℕ, HasNorm (T k) 1)) := by sorry

end OMA.S_mo_262995_c2
