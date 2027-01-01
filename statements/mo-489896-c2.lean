-- corrects: mo-489896
import Mathlib

/-!
# 多项式环与截断多项式环的整数系数 Connes 同调

MathOverflow 489896，采用 Loday《Cyclic Homology》§2.1.4 的定义。
每个权重用三次有限整数矩阵对角化计算。带符号循环余不变量中的扭结完整保留。

`none` 表示 ℤ[t]，`some r` 表示 ℤ[t]/(t^r)。单项式张量的权重是各指数之和。
每个指数不超过总权重 w，因此即使没有截断，固定权重的基仍可用 Fin (w+1) 枚举。
-/

namespace OMA.S_mo_489896_c2

open scoped DirectSum
open LinearMap

abbrev Word (r : Option ℕ) (w k : ℕ) :=
  {x : Fin k → Fin (w + 1) //
    (∑ i, (x i).val) = w ∧ ∀ i, (x i).val < r.getD (w + 1)}

abbrev Chains (r : Option ℕ) (w k : ℕ) := Word r w k → ℤ

def exps {r : Option ℕ} {w k : ℕ} (x : Word r w k) : List ℕ :=
  List.ofFn fun i => (x.val i).val

/- 每列是 x - (-1)^(k-1) rot(x)。左移和右移生成相同的带符号循环关系。 -/
def relations (r : Option ℕ) (w k : ℕ) : Chains r w k →ₗ[ℤ] Chains r w k :=
  Matrix.toLin' (fun y x : Word r w k =>
    (if exps y = exps x then 1 else 0) -
      (if exps y = (exps x).rotate 1 then (-1 : ℤ) ^ (k - 1) else 0))

/- 相邻单项式相乘，最后一面将末项与首项相乘。
截断时若乘积指数达到 r，就匹配不到任何目标行，因而贡献为零。 -/
def face {r : Option ℕ} {w k : ℕ} (x : Word r w (k + 1)) (i : Fin (k + 1)) : List ℕ :=
  if hi : i.val < k then
    (exps x).take i.val ++ [(x.val i).val + (x.val ⟨i.val + 1, Nat.succ_lt_succ hi⟩).val] ++
      (exps x).drop (i.val + 2)
  else
    ((x.val i).val + (x.val 0).val) :: (exps x).tail.dropLast

/- k 是目标张量长度。零次的出边界为零。 -/
def boundary (r : Option ℕ) (w k : ℕ) : Chains r w (k + 1) →ₗ[ℤ] Chains r w k :=
  Matrix.toLin' (fun (y : Word r w k) (x : Word r w (k + 1)) =>
    if k = 0 then 0 else
    ∑ i : Fin (k + 1), if exps y = face x i then (-1 : ℤ) ^ i.val else 0)

def cycles (r : Option ℕ) (w n : ℕ) :=
  (range (relations r w n)).comap (boundary r w n)

def boundaries (r : Option ℕ) (w n : ℕ) :=
  range (relations r w (n + 1)) ⊔ range (boundary r w (n + 1))

/- 在商之前选取代表元。链的边界属于循环关系子模时，它代表一个闭链。
两个闭链代表相同的同调类，当且仅当其差是循环关系与 Hochschild 边界的和。 -/
abbrev WeightH (r : Option ℕ) (w n : ℕ) :=
  (cycles r w n) ⧸ (boundaries r w n).comap (cycles r w n).subtype

/- 在全部单项式张量的有限支撑链上先取闭链，再模掉循环关系与边界。
这里的直和只作用在链上，同调的直和分解在证明中导出。 -/
def fullCycles (r : Option ℕ) (n : ℕ) : Submodule ℤ (⨁ w : ℕ, Chains r w (n + 1)) :=
  (range (DirectSum.lmap fun w : ℕ => relations r w n)).comap
    (DirectSum.lmap fun w : ℕ => boundary r w n)

def fullBoundaries (r : Option ℕ) (n : ℕ) : Submodule ℤ (⨁ w : ℕ, Chains r w (n + 1)) :=
  range (DirectSum.lmap fun w : ℕ =>
    (relations r w (n + 1)).coprod (boundary r w (n + 1)))

abbrev LiftedQuotient {Y : Type} [AddCommGroup Y] (Z B : Submodule ℤ Y) :=
  Z ⧸ B.comap Z.subtype

abbrev ConnesH (r : Option ℕ) (n : ℕ) :=
  LiftedQuotient (fullCycles r n) (fullBoundaries r n)

/- 整数矩阵对角化数据。E 为可逆整数行变换，pos 指定非零对角元所在行。
这些等式只需在有限组基向量上检查，无需对角元按整除关系排序。
若 Smith 标准形为 E f F = D，秩为 k，则 U 取 F 的前 k 列，V 取其逆的前 k 行。
下文使用的核投影均为 I - U V。 -/
structure Diag {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (f : M →ₗ[ℤ] N) (ι : Type) where
  k : ℕ
  pos : Fin k ↪ ι
  a : Fin k → ℤ
  nz : ∀ j, a j ≠ 0
  E : N ≃ₗ[ℤ] (ι → ℤ)
  U : (Fin k → ℤ) →ₗ[ℤ] M
  V : M →ₗ[ℤ] (Fin k → ℤ)
  split : ∀ y, V (U y) = y
  onRow : ∀ x j, E (f x) (pos j) = a j * V x j
  offRow : ∀ x i, i ∉ Set.range pos → E (f x) i = 0

variable {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    {f : M →ₗ[ℤ] N} {ι : Type}

def Diag.project (d : Diag f ι) : M →ₗ[ℤ] M := LinearMap.id - d.U.comp d.V

def Diag.modulus [DecidableEq ι] (d : Diag f ι) (i : ι) : ℕ :=
  ∑ j : Fin d.k, if d.pos j = i then (d.a j).natAbs else 0

abbrev Aux (r : Option ℕ) (w n : ℕ) := Chains r w (n + 1) × Chains r w n

/- 第一步解 bx = (1-t)y，再取解的 x 坐标。 -/
def first (r : Option ℕ) (w n : ℕ) : Aux r w n →ₗ[ℤ] Chains r w n :=
  (boundary r w n).coprod (-(relations r w n))

abbrev D₁ (r : Option ℕ) (w n : ℕ) := Diag (first r w n) (Word r w n)

def generators {r : Option ℕ} {w n : ℕ} (d : D₁ r w n) :
    Aux r w n →ₗ[ℤ] Chains r w (n + 1) :=
  (LinearMap.fst ℤ _ _).comp d.project

/- 第二步解 Gz = (1-t)u + bv，其中 G 是上一步给出的闭链生成矩阵。 -/
def second {r : Option ℕ} {w n : ℕ} (d : D₁ r w n) :
    (Aux r w n × (Chains r w (n + 1) × Chains r w (n + 2))) →ₗ[ℤ] Chains r w (n + 1) :=
  (generators d).coprod (-((relations r w (n + 1)).coprod (boundary r w (n + 1))))

abbrev D₂ {r : Option ℕ} {w n : ℕ} (d : D₁ r w n) := Diag (second d) (Word r w (n + 1))

/- 第二个核投影的 z 坐标给出最终的关系矩阵，第三步将它对角化。 -/
def third {r : Option ℕ} {w n : ℕ} {d : D₁ r w n} (e : D₂ d) :
    (Aux r w n × (Chains r w (n + 1) × Chains r w (n + 2))) →ₗ[ℤ] Aux r w n :=
  (LinearMap.fst ℤ _ _).comp e.project

abbrev Rows (r : Option ℕ) (w n : ℕ) := Word r w (n + 1) ⊕ Word r w n

structure Calculation (r : Option ℕ) (w n : ℕ) where
  d : D₁ r w n
  e : D₂ d
  h : Diag (third e) (Rows r w n)

/- 模数为零的项是无限循环群，模数为一的项可略去。 -/
abbrev Factors {r : Option ℕ} {w n : ℕ} (c : Calculation r w n) :=
  (i : Rows r w n) → ZMod (c.h.modulus i)

theorem main :
    (∀ (r : Option ℕ) (n : ℕ),
      (∀ w : ℕ, Nonempty (Calculation r w n)) ∧
      (∀ w : ℕ, ∀ c : Calculation r w n, Nonempty (WeightH r w n ≃+ Factors c)) ∧
      (∀ c : ∀ w : ℕ, Calculation r w n,
        Nonempty (ConnesH r n ≃+ ⨁ w : ℕ, Factors (c w)))) ∧
    (∀ r n w : ℕ, (n + 1) * (r - 1) < w → Subsingleton (WeightH (some r) w n)) := by
  sorry

end OMA.S_mo_489896_c2
