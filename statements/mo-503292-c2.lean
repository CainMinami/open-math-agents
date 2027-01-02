-- corrects: mo-503292
import Mathlib

/-!
# 扭转 Whitehead 双结的 Alexander 多项式

https://mathoverflow.net/questions/503292 （Alic，回答者 Yury Belousov 与 Marco Golla）。

采用有向结图的 Alexander 模定义。伴随结用带符号的 Gauss 数据表示，沿切开的结
依次记录下穿的编号，并记录每个上穿之前有几次下穿。同一段上的上穿按编号排序。
任意经典结图都能这样读出（按上穿的先后编号即可）。计算也适用于非平面的数据。

用两股反向平行线替换伴随结，补足黑板标架与给定标架的差，再用两个交叉的 clasp
连接端点。下面先给出一般双股线路的 Wirtinger 关系表示，再给出具体的结图操作。
有关图形约定可对照 Ozsváth–Stipsicz–Szabó, Grid Homology for Knots and Links,
§2.5, Figure 2.16。正 clasp 的符号与原题回答一致。
-/

namespace OMA.S_mo_503292_c2
open LaurentPolynomial
noncomputable section

abbrev R := LaurentPolynomial ℤ
def t : R := T 1
def u : R := T (-1)

/-- `true` 为正交叉。 -/
def sign (s : Bool) : ℤ := if s then 1 else -1

structure Companion (k : ℕ) where
  under : List (Fin k)
  once : under.Perm (List.finRange k)
  overAt : Fin k → Fin (k + 1)
  positive : Fin k → Bool

variable {k : ℕ}

def writhe (K : Companion k) (l : List (Fin k)) : ℤ :=
  (l.map fun i => sign (K.positive i)).sum

/-! ## 双股有向结图及其约化 Alexander 模

沿伴随结的方向同时读两股，右股（false）正向，左股（true）逆向。
逆读一次下穿时用相反的符号。一个动作只更新下股的颜色，上股可以是远处
记录的某股，也可以是当前的另一股。每个区块由若干动作按顺序组成。
-/

abbrev Label (k : ℕ) := Fin k × Bool
inductive Move (k : ℕ) where
  | remote (strand : Bool) (positive : Bool) (above : Label k)
  | localCross (strand : Bool) (positive : Bool)

structure Port where
  atEnd : Bool
  strand : Bool

structure Crossing where
  positive : Bool
  incoming : Port
  above : Port
  outgoing : Port

structure Diagram (k : ℕ) where
  blocks : List (List (Move k))
  /-- 第 i 对上股的颜色在读完多少个区块后记录。 -/
  readAt : Fin k → ℕ
  /-- 用两个下穿方程连接四个端口。 -/
  closure : Bool → Crossing

abbrev Gen (k : ℕ) := Option (Label k)
abbrev Eqn (k : ℕ) := Label k ⊕ Bool

section
variable {M : Type} [AddCommGroup M] [Module R M]

/-- 标准 Alexander 交叉关系，x 为下股入色，a 为上股颜色。 -/
def cross (s : Bool) (x a : M) : M :=
  a + (if s then t else u) • (x - a)

def step (f : Gen k → M) (p : Bool → M) (m : Move k) (b : Bool) : M :=
  match m with
  | .remote j s a => if b = j then cross s (p j) (f (some a)) else p b
  | .localCross j s => if b = j then cross s (p j) (p (!j)) else p b

/-- 固定右股起点为零以去掉常值自由直和项，none 表示起点两股的颜色差。 -/
def start (f : Gen k → M) (b : Bool) : M := if b then -f none else 0

def run (f : Gen k → M) (l : List (List (Move k))) : Bool → M :=
  l.flatten.foldl (step f) (start f)

def portColor (D : Diagram k) (f : Gen k → M) (a : Port) : M :=
  if a.atEnd then run f D.blocks a.strand else start f a.strand

/-- 每次下穿直接代入下股的输出颜色。剩余关系要求上股读数一致，并满足闭合处的交叉关系。 -/
def defect (D : Diagram k) (f : Gen k → M) : Eqn k → M
  | .inl (i,b) => f (some (i,b)) - run f (D.blocks.take (D.readAt i)) b
  | .inr b =>
    let c := D.closure b
    let v := portColor D f
    v c.outgoing - cross c.positive (v c.incoming) (v c.above)
end

def alexander (D : Diagram k) : Module.Relations.{0,0} R where
  G := Gen k
  R := Eqn k
  relation := defect D (fun g => Finsupp.single g (1 : R))

def square {m : ℕ} (A : Matrix (Fin m) (Fin m) R) : Module.Relations.{0,0} R where
  G := Fin m
  R := Fin m
  relation i := Finsupp.equivFunOnFinite.symm (A i)

/-- Alexander 多项式取约化 Alexander 模的阶。给出方阵表示时，行列式就是一个
代表元（一般相差单位 ±t^j）。结论给出对称且在 t=1 处取值 1 的代表元。 -/
def IsAlexanderPolynomial (D : Diagram k) (p : R) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) R),
    Nonempty ((alexander D).Quotient ≃ₗ[R] (square A).Quotient) ∧ A.det = p

/-! ## 白头双结的结图构造 -/

/-- 一次下穿变为四次。正交叉先经过左上股再经过右上股，负交叉次序相反。
上股的方向相反，故同一次行进遇到的两个符号相反。 -/
def cable (K : Companion k) (i : Fin k) : List (Move k) :=
  let s := K.positive i
  [.remote false false (i,s), .remote false true (i,!s),
   .remote true false (i,s), .remote true true (i,!s)]

/-- 一次完整扭转。正扭转时右股先从上方经过左股，负扭转则相反。
左股逆读，故两种情况下有效的下穿符号都是先正后负。 -/
def twist (s : Bool) : List (Move k) :=
  [.localCross s true, .localCross (!s) false]

/-- 正 clasp 的两条回转弧都先上穿再下穿，负 clasp 则都先下穿再上穿。
末端从右股回到左股，起点从左股回到右股。 -/
def clasp (s b : Bool) : Crossing :=
  if b then ⟨s, ⟨true,false⟩, ⟨false,s⟩, ⟨true,true⟩⟩
  else ⟨s, ⟨false,true⟩, ⟨true,!s⟩, ⟨false,false⟩⟩

def whitehead (K : Companion k) (n : ℤ) (s : Bool) : Diagram k :=
  let r := n - writhe K K.under
  { blocks := K.under.map (cable K) ++ List.replicate r.natAbs (twist (decide (0 ≤ r)))
    readAt := fun i => (K.overAt i).val
    closure := clasp s }

theorem main :
    ∀ (k : ℕ) (K : Companion k) (n : ℤ) (s : Bool),
      IsAlexanderPolynomial (whitehead K n s)
        (1 + ((sign s * n : ℤ) : R) * (2 - t - u)) := by
  sorry

end
end OMA.S_mo_503292_c2
