-- corrects: mo-30702
import Mathlib

/-!
# Steiner–Lehmus 的直接可证性

原题 https://mathoverflow.net/questions/30702 没有指定“直接”的推理规则。
这里区分 Conway 本人所说的 equality-chasing（原文转录见
https://fomarchive.ugent.be/2004-August/008394.html ）与允许使用欧氏次序的
正向推导。前者采用原帖 Speyer 所述的特征零域判据。后者要求给出只用
环等式、正量加乘和正因子消去的有限推导树，连分情况也不用。
关键区别在于能否使用正负号。这里不把前者的不可证性外推到任意证明系统。
有序推导采用欧氏几何的有序域坐标公设，未指定某个综合几何公理系统。

使用欧氏平面的解析表示。a = BC，b = CA，c = AB。D = t B + (1-t) C，
F = s B + (1-s) A。角平分条件通过两个方向上的单位投影相等表达。
下方的几何部分从实际平面中的角和长度连接到推导的全部前提。
-/

namespace OMA.S_mo_30702_c2

noncomputable section

abbrev Poly := MvPolynomial (Fin 5) ℤ

/-- 正量的正向推导。 -/
inductive Positive (G : List Poly) : Poly → Prop where
  | given {p} : p ∈ G → Positive G p
  | one : Positive G 1
  | add {p q} : Positive G p → Positive G q → Positive G (p + q)
  | mul {p q} : Positive G p → Positive G q → Positive G (p * q)

/-- 结点 p 表示等式 p = 0。多项式本身已按交换环恒等式取商。
乘法消去使用有序域公设中正元可逆这一性质。 -/
inductive Direct (E G : List Poly) : Poly → Prop where
  | given {p} : p ∈ E → Direct E G p
  | zero : Direct E G 0
  | add {p q} : Direct E G p → Direct E G q → Direct E G (p + q)
  | scale (r) {p} : Direct E G p → Direct E G (r * p)
  | cancel {r p} : Positive G r → Direct E G (r * p) → Direct E G p

/-- Conway 式等式追踪。保留所有正量的非零性，每一步允许从有限个已得
等式推出在任意特征零域上有效的等式后果。这甚至容许一次完成任意多步
域运算，因而不可推导性也排除了逐步应用这些运算的证明。 -/
inductive Chase (E G : List Poly) : Poly → Prop where
  | given {p} : p ∈ E → Chase E G p
  | step (L : List Poly) {p} :
      (∀ q ∈ L, Chase E G q) →
      (∀ (K : Type) [Field K] [CharZero K] (v : Poly →+* K),
        (∀ g ∈ G, v g ≠ 0) → (∀ q ∈ L, v q = 0) → v p = 0) →
      Chase E G p

/-- U、V 为从顶点出发的边向量，长度分别为 c、b，端点相距 a。
W = t U + (1-t) V。下式为 2(b⟪W,U⟫ - c⟪W,V⟫)。 -/
def bisector {R : Type} [CommRing R] (a b c t : R) : R :=
  b * (t * (2 * c^2) + (1-t) * (b^2 + c^2 - a^2)) -
  c * (t * (b^2 + c^2 - a^2) + (1-t) * (2 * b^2))

/-- 同一 W 的长度平方，尚未使用角平分条件。 -/
def cevian {R : Type} [CommRing R] (a b c t : R) : R :=
  (t*c)^2 + ((1-t)*b)^2 + t*(1-t)*(b^2 + c^2 - a^2)

def equations (a b c t s : Poly) : List Poly :=
  [bisector a b c t, bisector c b a s, cevian a b c t - cevian c b a s]

def positives (a b c t s : Poly) : List Poly :=
  [a, b, c, a+b-c, a+c-b, b+c-a, t, 1-t, s, 1-s]

def sl (D : List Poly → List Poly → Poly → Prop) : Prop :=
  let a : Poly := MvPolynomial.X 0
  let b : Poly := MvPolynomial.X 1
  let c : Poly := MvPolynomial.X 2
  let t : Poly := MvPolynomial.X 3
  let s : Poly := MvPolynomial.X 4
  D (equations a b c t s) (positives a b c t s) (c-a)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

open InnerProductGeometry

/-- 三个严格三角不等式排除共线。W 和 Z 分别是 AD 和 CF 的向量。 -/
def geometricSL : Prop :=
  ∀ (A B C : Plane) (t s : ℝ),
    let a := ‖B-C‖
    let b := ‖C-A‖
    let c := ‖B-A‖
    let W := t • (B-A) + (1-t) • (C-A)
    let Z := s • (B-C) + (1-s) • (A-C)
    c < a+b → b < a+c → a < b+c → 0 < t → t < 1 → 0 < s → s < 1 →
    angle (B-A) W = angle W (C-A) → angle (B-C) Z = angle Z (A-C) →
    ‖W‖ = ‖Z‖ → c = a

/-- Conway 的无序等式追踪确实不可能，但在有序欧氏平面中有正向推导。
同时检验这种推导对原几何命题的适用性。 -/
theorem main : (¬ sl Chase) ∧ sl Direct ∧ geometricSL := by sorry

end

end OMA.S_mo_30702_c2
