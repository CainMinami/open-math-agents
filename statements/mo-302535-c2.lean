-- corrects: mo-302535
import Mathlib

/-!
# Gr(4, 2n+4) 的方块交数与带颜色的格路

https://mathoverflow.net/questions/302535

这里回答原题的组合解释部分。交数采用 Grassmannian 整系数上同调的
Schubert 基表示。基向量是 4 × w 矩形中的分拆，空图是单位元，满图是点类。
对偶空间的函数 f 记录每个基向量的取值，在矩形外延拓为零。
按竖条 Pieri 规则，乘列类 eᵢ 的转置把 f 送到所有加 i 格的取值之和，
每行至多加一格。行长只增，因此复合时可在最后统一截断宽度。
对偶 Giambelli 公式给出 σ_(2,2) = e₂² − e₃e₁。
下文也直接对满足 Pieri 规则的环证明点类系数公式，方块类取分拆 (2,2,0,0)，
无需假设 Giambelli 公式或 Littlewood–Richardson 乘法表。

另见 Sara Billey 的 Schubert calculus 讲义中关于竖条和行列式的公式
https://www.math.ucdavis.edu/~egorskiy/InformalAG/f20/Billey_slides.pdf
-/

namespace OMA.S_mo_302535_c2

structure Rows where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Rows.add (s : Rows) (i j k l : ℕ) : Rows :=
  ⟨s.a + i, s.b + j, s.c + k, s.d + l⟩

abbrev ordered (s : Rows) : Prop := s.b ≤ s.a ∧ s.c ≤ s.b ∧ s.d ≤ s.c

def col1 {R : Type} [AddMonoid R] (f : Rows → R) (s : Rows) : R :=
  if ordered s then
    f (s.add 1 0 0 0) + f (s.add 0 1 0 0) + f (s.add 0 0 1 0) + f (s.add 0 0 0 1)
  else 0

def col2 {R : Type} [AddMonoid R] (f : Rows → R) (s : Rows) : R :=
  if ordered s then
    f (s.add 1 1 0 0) + f (s.add 1 0 1 0) + f (s.add 1 0 0 1) +
    f (s.add 0 1 1 0) + f (s.add 0 1 0 1) + f (s.add 0 0 1 1)
  else 0

def col3 {R : Type} [AddMonoid R] (f : Rows → R) (s : Rows) : R :=
  if ordered s then
    f (s.add 1 1 1 0) + f (s.add 1 1 0 1) + f (s.add 1 0 1 1) + f (s.add 0 1 1 1)
  else 0

def sigma22 (w : ℕ) (f : Rows → ℤ) (s : Rows) : ℤ :=
  if s.a ≤ w then col2 (col2 f) s - col3 (col1 f) s else 0

def full (w : ℕ) (s : Rows) : Prop :=
  s.a = w ∧ s.b = w ∧ s.c = w ∧ s.d = w

instance (w : ℕ) (s : Rows) : Decidable (full w s) := by
  unfold full
  infer_instance

def pointCoeff (w : ℕ) (s : Rows) : ℤ := if full w s then 1 else 0

/-- Gr(4,w+4) 的 Schubert 基乘法和取次数所需的数据。
σ 在矩形外为零，积分在基上只取满矩形的系数。
列类乘法的三条等式只涉及竖条，未对方块类的乘法作假设。 -/
structure SchubertData (w : ℕ) (R : Type) [CommRing R] where
  σ : Rows → R
  integral : R →+ ℤ
  unitClass : σ ⟨0,0,0,0⟩ = 1
  outside : ∀ s, ¬ (s.a ≤ w ∧ ordered s) → σ s = 0
  point : ∀ s, integral (σ s) = pointCoeff w s
  pieri1 : ∀ s, σ ⟨1,0,0,0⟩ * σ s = col1 σ s
  pieri2 : ∀ s, σ ⟨1,1,0,0⟩ * σ s = col2 σ s
  pieri3 : ∀ s, σ ⟨1,1,1,0⟩ * σ s = col3 σ s

/-- 在单位元上取 σ_(2,2) 的 2n 次幂中点类的系数。 -/
def degree (n : ℕ) : ℤ :=
  (sigma22 (2*n))^[2*n] (pointCoeff (2*n)) ⟨0,0,0,0⟩

/-- 四个坐标同向行走。每步共前进四格，每个坐标至多前进两格。
按相邻坐标间是否有空隙开放相应颜色。相同终点的不同位置代表不同颜色，
特别是 (1,1,1,1) 在三个空隙都存在时有两种颜色。越界后无法再走。 -/
def moves (w : ℕ) (s : Rows) : List Rows :=
  if s.a ≤ w ∧ ordered s then
    [s.add 2 2 0 0, s.add 2 1 0 1] ++
    (if s.b < s.a then [s.add 1 2 1 0, s.add 1 1 2 0, s.add 0 2 2 0] else []) ++
    (if s.c < s.b then
      [s.add 2 1 1 0, s.add 1 1 1 1, s.add 2 0 2 0, s.add 1 0 2 1,
       s.add 0 1 2 1, s.add 0 1 1 2, s.add 0 0 2 2] else []) ++
    (if s.d < s.c then [s.add 2 0 1 1, s.add 2 0 0 2, s.add 1 0 1 2] else []) ++
    (if s.b < s.a ∧ s.d < s.c then
      [s.add 1 2 0 1, s.add 1 1 0 2, s.add 0 2 1 1, s.add 0 2 0 2, s.add 1 1 1 1]
     else [])
  else []

/-- 每次选择一条有颜色的边，恰好走 k 步后到达 (w,w,w,w)。 -/
def Walk (w : ℕ) : ℕ → Rows → Type
  | 0, s => Fin (if full w s then 1 else 0)
  | k+1, s => Σ i : Fin (moves w s).length, Walk w k ((moves w s).get i)

theorem main :
    (∀ (n : ℕ) (R : Type) [CommRing R] (D : SchubertData (2*n) R),
      D.integral ((D.σ ⟨2,2,0,0⟩) ^ (2*n)) = degree n) ∧
    (∀ n : ℕ, Finite (Walk (2*n) (2*n) ⟨0,0,0,0⟩) ∧
      degree n = (Nat.card (Walk (2*n) (2*n) ⟨0,0,0,0⟩) : ℤ)) ∧
    [1,2,3,4,5,6,7,8].map degree =
      [1,6,145,8806,830622,100317140,14342519633,2325250316950] := by sorry

end OMA.S_mo_302535_c2
