-- corrects: mo-437994
import Mathlib

/-!
https://mathoverflow.net/questions/437994

原帖最后问能否用同样的方法构造无穷多个由不可约三次方程求解的七次方程参数族。
这里沿用其代数构造，即三个量的七次幂构成三次式的根，原七次式的全部根由
这三个量按权重 (1,4,2) 加权相加得到。存在量词同时选定相容的七次根。
原帖的 Rogers–Selberg 函数给出了一个例子。这里使用循环三次式构造新族，
思路参见 https://mathoverflow.net/questions/438594 。

令 A,B,C 为 x³ - n x² + (n-3)x + 1 的三个根分别加上 s，按循环次序排列。
e,f,d 是它们的基本对称式，j 是 AB² + BC² + CA²。三次预解式的根是
AB²C⁴ 及其循环置换。固定 i，以 t 为变量取 n = 9+50i，s = 2+50t。
在此无限网格上，两个多项式在 ℚ 上均不可约，且不同参数对给出不同七次式，
因而各族的这些取值两两不交。分解公式则对任意复参数都成立。
-/

namespace OMA.S_mo_437994_c2
open Polynomial

variable {R : Type} [CommRing R]

def e (n s : R) := n + 3*s
def f (n s : R) := n - 3 + 2*n*s + 3*s^2
def d (n s : R) := s^3 + n*s^2 + (n-3)*s - 1
def j (n s : R) := n^2*s + 3*n*s^2 + 3*s^3 - 3

def h (n s : R) := e n s * j n s - f n s ^ 2 + d n s * e n s
def k (n s : R) :=
  e n s * f n s ^ 2 - d n s * e n s ^ 2 - f n s * j n s - 2*d n s*f n s

noncomputable def cubic (n s : R) : R[X] :=
  X^3 - C (d n s * h n s) * X^2 + C (d n s ^ 3 * k n s) * X - C (d n s ^ 7)

noncomputable def septic (n s : R) : R[X] :=
  X^7 - (C (14*d n s) * X^4 + C (7*d n s*e n s) * X^3 +
    C (14*d n s*f n s) * X^2 + C (7*(d n s*j n s + d n s ^ 2)) * X +
    C (d n s*h n s + 7*d n s*(d n s*e n s)))

def row (i : ℕ) : ℤ := 9 + 50*(i : ℤ)
def col (t : ℕ) : ℤ := 2 + 50*(t : ℤ)

theorem main :
    (∀ n s : ℂ, ∃ a b c : ℂ,
      cubic n s = (X - C (a^7)) * (X - C (b^7)) * (X - C (c^7)) ∧
      ∀ ζ : ℂ, IsPrimitiveRoot ζ 7 →
        septic n s = ∏ i : Fin 7,
          (X - C (ζ^i.val*a + ζ^(4*i.val)*b + ζ^(2*i.val)*c))) ∧
    Function.Injective (fun it : ℕ × ℕ => septic (row it.1) (col it.2)) ∧
    ∀ i t : ℕ,
      Irreducible ((cubic (row i) (col t)).map (Int.castRingHom ℚ)) ∧
      Irreducible ((septic (row i) (col t)).map (Int.castRingHom ℚ)) := by
  sorry

end OMA.S_mo_437994_c2
