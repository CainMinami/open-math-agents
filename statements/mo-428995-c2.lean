-- corrects: mo-428995
import Mathlib

/-!
# 超椭圆曲线沿平移倍二映射拉回后的有理点统计

采用奇次模型 y² = f(x) 的 Jacobian 有理点的标准 Mumford 约化表示，
参见 Cantor, *Computing in the Jacobian of a hyperelliptic curve* (1987)。
去掉唯一的有理无穷远点后，零次除子类可用仿射坐标环的理想类表示。
(u,v) 对应理想 (u,y-v)，加法对应理想乘法，-[P-∞] 对应将 P 的 y 坐标取负。
因此 2d + t = [P-∞] 的条件是四个理想之积为主理想。

先均匀选取 f，再在该曲线的约化表示中均匀选取 t。
有限判据在模 U 的十六个生成元的线性组合中寻找极点阶不超过 deg U 的
非零函数。若 t 的首项多项式 u 为 h² 或 h²(X-a)，则纤维积必有有理点。
由此给出的无点概率上界严格小于 1，且 n 为 1 或 3 时无点概率为 0。
-/

namespace OMA.S_mo_428995_c2
open Polynomial
noncomputable section

variable {F : Type} [Field F]

abbrev Family (F : Type) [Field F] (n : ℕ) :=
  {f : F[X] // f.Monic ∧ f.natDegree = n ∧ f.Separable}

def truncate (n : ℕ) (p : F[X]) : Fin (n + 1) → F := fun j => p.coeff j

def boundedInjection (n : ℕ) :
    {p : F[X] // p.natDegree ≤ n} ↪ (Fin (n + 1) → F) where
  toFun p := truncate n p.val
  inj' := by
    intro p q h
    apply Subtype.ext
    ext j
    by_cases hj : j < n + 1
    · exact congrFun h ⟨j,hj⟩
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.property (by omega)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q.property (by omega))]

instance (F : Type) [Field F] [Fintype F] (n : ℕ) : Fintype (Family F n) :=
  Fintype.ofInjective (fun p : Family F n =>
    boundedInjection n (F := F) ⟨p.val, p.property.2.1.le⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun p : {p : F[X] // p.natDegree ≤ n} => p.val)
      ((boundedInjection n).injective h)))

abbrev Jac (f : F[X]) :=
  {d : F[X] × F[X] // d.1.Monic ∧ d.1.natDegree ≤ f.natDegree / 2 ∧
    d.2.degree < d.1.degree ∧ d.1 ∣ f - d.2 ^ 2}

instance [Fintype F] (f : F[X]) : Fintype (Jac f) := by
  let e := boundedInjection (F := F) (f.natDegree / 2)
  refine Fintype.ofInjective (fun d : Jac f =>
    (e ⟨d.val.1, d.property.2.1⟩, e ⟨d.val.2,
      (natDegree_le_natDegree d.property.2.2.1.le).trans d.property.2.1⟩)) ?_
  intro a b h
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (e.injective (congrArg Prod.fst h)))
    (congrArg Subtype.val (e.injective (congrArg Prod.snd h))))

abbrev Point (f : F[X]) := Option {p : F × F // p.2 ^ 2 = f.eval p.1}

def negPoint {f : F[X]} : Point f → F[X] × F[X]
  | none => (1, 0)
  | some p => (X - C p.val.1, -C p.val.2)

abbrev Coord (f : F[X]) := QuadraticAlgebra F[X] f 0

def gen (f : F[X]) (d : F[X] × F[X]) : Bool → Coord f
  | false => ⟨d.1, 0⟩
  | true => ⟨-d.2, 1⟩

def rep (f : F[X]) (d : F[X] × F[X]) : Ideal (Coord f) :=
  Ideal.span (Set.range (gen f d))

def FiberPoint {f : F[X]} (t : Jac f) (p : Point f) (d : Jac f) : Prop :=
  ∃ z : Coord f, (rep f d.val * rep f d.val) * (rep f t.val * rep f (negPoint p)) =
    Ideal.span {z}

def emptyCover {f : F[X]} (t : Jac f) : Prop :=
  ¬ ∃ (p : Point f) (d : Jac f), FiberPoint t p d

abbrev Idx := (Bool × Bool) × (Bool × Bool)

def products {f : F[X]} (t : Jac f) (p : Point f) (d : Jac f) (j : Idx) : Coord f :=
  (gen f d.val j.1.1 * gen f d.val j.1.2) *
    (gen f t.val j.2.1 * gen f (negPoint p) j.2.2)

def modulus {f : F[X]} (t : Jac f) (p : Point f) (d : Jac f) : F[X] :=
  (d.val.1 * d.val.1) * (t.val.1 * (negPoint p).1)

abbrev Box (f : F[X]) (k : ℕ) :=
  {z : Coord f // z.re.natDegree ≤ k ∧ z.im.natDegree ≤ k}

instance [Fintype F] (f : F[X]) (k : ℕ) : Fintype (Box f k) := by
  let e := boundedInjection (F := F) k
  refine Fintype.ofInjective (fun z : Box f k =>
    (e ⟨z.val.re, z.property.1⟩, e ⟨z.val.im, z.property.2⟩)) ?_
  intro a b h
  exact Subtype.ext (QuadraticAlgebra.ext (congrArg Subtype.val (e.injective (congrArg Prod.fst h)))
    (congrArg Subtype.val (e.injective (congrArg Prod.snd h))))

def smallSolution {f : F[X]} (t : Jac f) (p : Point f) (d : Jac f) : Prop :=
  let U := modulus t p d
  ∃ (z : Box f U.natDegree) (c : Idx → Box f U.natDegree),
    z.val ≠ 0 ∧ (QuadraticAlgebra.norm z.val).natDegree ≤ U.natDegree ∧
    let r := z.val - ∑ j, (c j).val * products t p d j
    U ∣ r.re ∧ U ∣ r.im

def failsTest {f : F[X]} (t : Jac f) : Prop :=
  ¬ ∃ (p : Point f) (d : Jac f), smallSolution t p d

def exceptional {f : F[X]} (t : Jac f) : Prop :=
  ¬ ∃ h : F[X], h.Monic ∧
    (t.val.1 = h ^ 2 ∨ ∃ x : F, t.val.1 = h ^ 2 * (X - C x))

open Classical in
def probability [Fintype F] (n : ℕ) (E : ∀ {f : F[X]}, Jac f → Prop) : ℚ :=
  (∑ f : Family F n,
    ((Finset.univ.filter (fun t : Jac f.val => E t)).card : ℚ) / Fintype.card (Jac f.val)) /
      Fintype.card (Family F n)

theorem main : ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), (2 : F) ≠ 0 → Odd n →
    (∀ f : Family F n, ∀ (t : Jac f.val) (p : Point f.val) (d : Jac f.val),
      FiberPoint t p d ↔ smallSolution t p d) ∧
    probability (F := F) n emptyCover = probability (F := F) n failsTest ∧
    probability (F := F) n emptyCover ≤ probability (F := F) n exceptional ∧
    probability (F := F) n exceptional < 1 ∧
    (n ≤ 3 → probability (F := F) n emptyCover = 0) := by sorry

end
end OMA.S_mo_428995_c2
