-- corrects: mo-476827
import Mathlib

/-!
https://mathoverflow.net/questions/476827

用一般 Weierstrass 方程，在固定参数 t = -x/y 下比较形式群律。
特征零时用归一化形式对数写出加法律的图像。全局映射用各扩域上的点映射
及原点附近的有理坐标表示。除允许零映射的原问题外，也区分非零提升。
-/
namespace OMA.S_mo_476827_c2

noncomputable section
open PowerSeries
variable {K : Type} [Field K]

/-- w = -1/y = t³W。将方程代回右侧一次至少多确定一阶系数。 -/
def stepW (E : WeierstrassCurve K) (W : PowerSeries K) : PowerSeries K :=
  1 + C E.a₁ * W * X + C E.a₂ * W * X^2 + C E.a₃ * W^2 * X^3 +
    C E.a₄ * W^2 * X^4 + C E.a₆ * W^3 * X^6

def approx (E : WeierstrassCurve K) : ℕ → PowerSeries K
  | 0 => 1
  | n + 1 => stepW E (approx E n)

def unitW (E : WeierstrassCurve K) : PowerSeries K :=
  mk fun n => coeff n (approx E n)

/-- 不变微分为 dt / B(t)，其中 B 是关于 w 的偏导数。 -/
def B (E : WeierstrassCurve K) : PowerSeries K :=
  1 - C E.a₁ * X - C E.a₂ * X^2 - C (2*E.a₃) * unitW E * X^3 -
    C (2*E.a₄) * unitW E * X^4 - C (3*E.a₆) * (unitW E)^2 * X^6

def logE (E : WeierstrassCurve K) : PowerSeries K :=
  mk fun
    | 0 => 0
    | n+1 => coeff n (B E)⁻¹ / (n+1 : K)

/-- 形式和 z = F_E(x,y) 的图像，可在任意多个形式变量中检验。 -/
def Law (E : WeierstrassCurve K) (σ : Type) (x y z : MvPowerSeries σ K) : Prop :=
  HasSubst x ∧ HasSubst y ∧ HasSubst z ∧
    (logE E).subst z = (logE E).subst x + (logE E).subst y

def FormalHom (E D : WeierstrassCurve K) (h : PowerSeries K) : Prop :=
  constantCoeff h = 0 ∧ ∀ (σ : Type) (x y z : MvPowerSeries σ K),
    Law E σ x y z → Law D σ (h.subst x) (h.subst y) (h.subst z)

/-- 单位元附近的坐标 u = 1/x 和 v = -(2y+a₁x+a₃)/(2x²)，v 与 t 的一次项相同。 -/
def Chart (E : WeierstrassCurve K) (P : E.toAffine.Point) (u v : K) : Prop :=
  match P with
  | .zero => u = 0 ∧ v = 0
  | .some x y _ => x*u = 1 ∧ 2*v = -(2*y + E.a₁*x + E.a₃)*u^2

open Classical in
/-- 椭圆曲线群同态的坐标描述。各扩域上的点映射保持加法，并与扩域相容。
在原点的开邻域上由同一对有理函数 (p(u)/q(u), v r(u)/s(u)) 给出。
与取负交换使第一坐标为偶、第二坐标为奇。 -/
structure Global (E D : WeierstrassCurve K) where
  points : ∀ (L : Type) [Field L] [Algebra K L],
    (E.baseChange L).toAffine.Point →+ (D.baseChange L).toAffine.Point
  natural : ∀ (L M : Type) [Field L] [Field M] [Algebra K L] [Algebra K M]
      (i : L →ₐ[K] M) (P : (E.baseChange L).toAffine.Point),
    points M (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) i P) =
      WeierstrassCurve.Affine.Point.map (W' := D.toAffine) i (points L P)
  p : Polynomial K
  q : Polynomial K
  r : Polynomial K
  s : Polynomial K
  a : K
  origin : p.eval 0 = 0
  regularQ : q.eval 0 ≠ 0
  regularS : s.eval 0 ≠ 0
  chart : ∀ (L : Type) [Field L] [Algebra K L] (P : (E.baseChange L).toAffine.Point) (u v : L),
    Chart (E.baseChange L) P u v → Polynomial.aeval u q ≠ 0 → Polynomial.aeval u s ≠ 0 →
    Chart (D.baseChange L) (points L P) (Polynomial.aeval u p / Polynomial.aeval u q)
      (v * Polynomial.aeval u r / Polynomial.aeval u s)
  tangent : r.eval 0 = a * s.eval 0

/-- 特征零下诱导映射在归一化对数坐标中是切映射。 -/
def Induces {E D : WeierstrassCurve K} (f : Global E D) (h : PowerSeries K) : Prop :=
  constantCoeff h = 0 ∧ (logE D).subst h = C f.a * logE E

/-- 特征零下，非零同源映射可用非零微分刻画。 -/
def Isogenous (E D : WeierstrassCurve K) : Prop := ∃ f : Global E D, f.a ≠ 0

/-- 诱导映射存在且唯一。给定形式同态能否由指定的全局同态诱导，
可由一次项判定。总存在非零形式同态，且至少零映射可提升。
非零提升的存在等价于两曲线同源。固定参数下群律相等时，恒等级数可提升。
最后一项说明即使在同一椭圆曲线上，任意给定的形式同态也未必能提升。 -/
theorem main :
    (∀ (K : Type) [Field K] [CharZero K] (E D : WeierstrassCurve K)
      [E.IsElliptic] [D.IsElliptic],
      (∀ f : Global E D, ∃! h, FormalHom E D h ∧ Induces f h) ∧
      (∀ h, FormalHom E D h → ∀ f : Global E D, Induces f h ↔ coeff 1 h = f.a) ∧
      (∃ h, FormalHom E D h ∧ h ≠ 0) ∧
      (∃ h, FormalHom E D h ∧ ∃ f : Global E D, Induces f h) ∧
      ((∃ h, FormalHom E D h ∧ h ≠ 0 ∧ ∃ f : Global E D, Induces f h) ↔ Isogenous E D) ∧
      (Law E = Law D → ∃ f : Global E D, Induces f X ∧ FormalHom E D X)) ∧
    (let E : WeierstrassCurve ℚ := ⟨0,0,0,-1,0⟩
     E.IsElliptic ∧ ∃ h : PowerSeries ℚ, FormalHom E E h ∧ coeff 1 h = 1/2 ∧
       h ≠ 0 ∧ ¬ ∃ f : Global E E, Induces f h) := by sorry

end
end OMA.S_mo_476827_c2
