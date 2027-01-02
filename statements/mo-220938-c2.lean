-- corrects: mo-220938
import Mathlib

/-!
# 用有理函数乘积计算逐次取正部的生成函数

来源 https://mathoverflow.net/questions/220938

采用原帖的 F₁ 和逐次截断定义。按更新中 FF 的系数定义，初始贡献为 z/(1-z)，
常数项为零。这里证明 FF 的乘积公式，取 z = t 就得到原题的 F(t)。

在任意交换环中代入满足 t^(N+1) = z^(N+1) = 0 的两个元素来表达形式级数恒等式。
特别地，可以取 ℚ[T,Z]/(T^(N+1), Z^(N+1)) 中两个变量的像。N 任意，
故涵盖每个双次数。右端因子由同一个固定维数的有理递推生成，与精度 N 无关。
-/

namespace OMA.S_mo_220938_c2
open scoped Ring
noncomputable section

structure Kernel (R : Type) where
  A : R
  B : R
  q : R

variable {R : Type} [CommRing R]

/-- 原帖的 G(t,z) = A z/(1-z) + B z/(1-qz)。 -/
def original (t : R) : Kernel R where
  A := (1-t) * (1-2*t)⁻¹ʳ
  B := -(t^2 * (1-2*t^2)) * (1-3*t^2)⁻¹ʳ * (1-2*t)⁻¹ʳ
  q := 2*t

/-- G(t,z) + 1 + G(t,z⁻¹) 中 z^(i-j) 的系数。 -/
def jump (K : Kernel R) (i j : ℕ) : R :=
  if i = j then 1 else K.A + K.B * K.q ^ (Nat.dist i j - 1)

/-- layer k i 是 F_{k+1}(t,z) 的 z^(i+1) 系数除去 t^(i+1) 后的级数。
从 j+1 到 i+1 的跳跃允许负步长。代换 z ↦ zt 后，旧的 t^(j+1) 留在和内，
新添的 t^(i+1) 保证 t 次数为正。只保留 i+1 ≥ 1 就实现了每一层的正部截断。 -/
def layer (K : Kernel R) (t : R) : ℕ → ℕ → R
  | 0, _ => 1
  | k+1, i => ∑ᶠ j : ℕ, t^(j+1) * jump K i j * layer K t k j

/-- 原帖更新中按系数定义的 FF。幂零代入后，内外两重求和都只有有限项非零。 -/
def FF (t z : R) : R :=
  z * ∑ᶠ i : ℕ, z^i * (∑ᶠ k : ℕ, layer (original t) t k i)

/-- 依次消去最低高度。a,b,c 记录在基 (1,q^i) 下的对称核修正，
s,h 记录非齐次项，o,e,u,v 记录输出，x 是当前最低高度的 t 权重。 -/
structure Stage (R : Type) where
  x : R
  a : R
  b : R
  c : R
  s : R
  h : R
  o : R
  e : R
  u : R
  v : R

def start (t : R) : Stage R := ⟨t, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩

def pivot (S : Stage R) : R :=
  (1 - S.x * (1 + S.a + 2*S.b + S.c))⁻¹ʳ

def weight (S : Stage R) : R := S.e + S.x * (S.u + S.v)

def factor (S : Stage R) : R := S.o + weight S * pivot S * (S.s + S.h)

/-- 一步仅用固定次数的环运算和单位求逆，无需 Laurent 级数截断。 -/
def advance (K : Kernel R) (t z : R) (S : Stage R) : Stage R :=
  let p := K.A + S.a + S.b
  let r := K.B + K.q * (S.b + S.c)
  let d := S.x * pivot S
  let l := weight S * pivot S
  let f := (factor S)⁻¹ʳ
  { x := S.x * t
    a := S.a + d*p*p
    b := K.q*S.b + d*p*r
    c := K.q^2*S.c + d*r*r
    s := S.s + d*p*(S.s+S.h)
    h := K.q*S.h + d*r*(S.s+S.h)
    o := 1
    e := S.e*z*f
    u := (S.u+l*p)*f
    v := (K.q*S.v+l*r)*f }

/-- FF 是 z 乘以一个有理函数无穷乘积。任意精度 N+1 下，前 N+1 项即给出精确值。 -/
theorem main : ∀ (R : Type) [CommRing R] (t z : R) (N : ℕ),
    t^(N+1) = 0 → z^(N+1) = 0 →
    FF t z = z * ∏ i ∈ Finset.range (N+1),
      factor ((advance (original t) t z)^[i] (start t)) := by sorry

end
end OMA.S_mo_220938_c2
