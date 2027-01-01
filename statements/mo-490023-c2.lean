-- corrects: mo-490023
import Mathlib

/-!
MathOverflow 490023 所问的构造见 A. V. Gavrilov,
Commutation relations on the covariant derivative,
https://arxiv.org/pdf/math/0605041v2 第 3–4 页的 μ 及其换位关系。
取 A 为光滑实函数代数时，向量场即实导子。Δ 是 μ 在有序纯张量上的值，
也就是对标量函数逐次取协变导数再缩并。这里不要求联络无挠。
Ω 来自 Ricci 换位公式，除挠率项外，曲率在每个剩余位置各作用一次。
剩余位置为零个、一个、两个时分别给出原帖的 −T、−R 和扣除两项后的零。
-/
namespace OMA.S_mo_490023_c2
noncomputable section
variable (A : Type) [CommRing A] [Algebra ℝ A]
abbrev VF := Derivation ℝ A A
abbrev Family := List (VF A) → A

structure Connection where
  nab : VF A → VF A → VF A
  addLeft : ∀ u v w, nab (u+v) w = nab u w + nab v w
  addRight : ∀ u v w, nab u (v+w) = nab u v + nab u w
  smulLeft : ∀ (g : A) u v, nab (g • u) v = g • nab u v
  leib : ∀ u (g : A) v, nab u (g • v) = u g • v + g • nab u v

variable {A} (c : Connection A)
def torsion (u v : VF A) := c.nab u v - c.nab v u - ⁅u,v⁆
def curvature (u v w : VF A) := c.nab u (c.nab v w) - c.nab v (c.nab u w) - c.nab ⁅u,v⁆ w

/-- 把 L 逐个作用于各位置并求和。 -/
def slots (L : VF A → VF A) (F : Family A) : List (VF A) → A
  | [] => 0
  | v :: vs => F (L v :: vs) + slots L (fun xs => F (v :: xs)) vs

def IsDelta (f : A) (D : Family A) : Prop :=
  D [] = f ∧ ∀ u vs, D (u :: vs) = u (D vs) - slots (c.nab u) D vs

/-- 逐层使用 Hom 上的诱导联络 (∇ᵤF)(v) = ∇ᵤ(F(v)) − F(∇ᵤv)。 -/
def dualD (u : VF A) (F : Family A) : List (VF A) → A
  | [] => u (F [])
  | v :: vs => dualD u (fun xs => F (v :: xs)) vs - F (c.nab u v :: vs)

def iterD (f : A) : ℕ → Family A
  | 0 => fun _ => f
  | n+1 => fun xs => match xs with
    | [] => 0
    | u :: vs => dualD c u (iterD f n) vs

def mu (f : A) (xs : List (VF A)) := iterD c f xs.length xs

/-- F 的 n 次齐次部分对各位置均为 A 线性。 -/
def Tensorial (F : Family A) : ℕ → Prop
  | 0 => True
  | n+1 => (∀ v, Tensorial (fun xs => F (v :: xs)) n) ∧
    ∀ xs : List (VF A), xs.length = n → ∀ (v w : VF A) (g : A),
      F ((v+w) :: xs) = F (v :: xs) + F (w :: xs) ∧
      F ((g • v) :: xs) = g * F (v :: xs)

theorem main : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (c : Connection A) (f : A),
    IsDelta c f (mu c f) ∧
    (∀ D, IsDelta c f D → D = mu c f) ∧
    (∀ n, Tensorial (mu c f) n) ∧
    ∀ u v xs, mu c f (u :: v :: xs) - mu c f (v :: u :: xs) =
      mu c f (-torsion c u v :: xs) - slots (curvature c u v) (mu c f) xs := by sorry
end
end OMA.S_mo_490023_c2
