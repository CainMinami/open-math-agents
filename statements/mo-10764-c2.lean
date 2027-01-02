-- corrects: mo-10764
import Mathlib

/-!
# 离散动力系统的周期过滤同调与 Lefschetz 公式

Qiaochu Yuan, https://mathoverflow.net/questions/10764 （含相对图的补充问题）。

给出一种具体答案。对任意集合自映射，令 Fₚ 为最小正周期至多 p 的点集，
F₀ 为空。取离散对 (Fₚ,Fₚ₋₁) 的整系数相对 H₀，按权 p-1 放在次数 2(p-1)。
离散对的相对零链自由生成于差集，正维链取零（规范化链），故可直接使用
下述自由模。偶数重分次使每个周期层对 Lefschetz 数贡献正号。等变映射
使周期变小或不变，下降到较低过滤层的生成元在相对群里消失。

有限性分两问。每个正迭代的不动点有限时，各次有限自由，非零次数有界
当且仅当不动点数一致有界。即使次数无界，每个正迭代的交错迹也只有有限
项非零。下文同时给出逐次迹公式与有理系数形式幂级数中的 zeta 恒等式。
一个顶点带两个自环的例子说明
这种同调一般没有有限的总秩，不能据此断言存在有限的同调行列式乘积。

图的边有独立标识，允许重边与环。带起点的本原闭游走由其无限周期展开
唯一表示（取最小正周期读回），因此同一游走的幂不会成为新的点。
子图用保留的边表示，删掉的顶点补为孤立点，这不影响任何正长度闭游走
或正次幂的迹。
-/

namespace OMA.S_mo_10764_c2
open Function
noncomputable section

variable {X Y Z : Type}

def degree (f : X → X) (x : X) : ℕ := 2 * (minimalPeriod f x - 1)

abbrev Layer (f : X → X) (d : ℕ) :=
  {x : X // 0 < minimalPeriod f x ∧ degree f x = d}

abbrev H (f : X → X) (d : ℕ) := Layer f d →₀ ℤ

open Classical in
def push (f : X → X) (g : Y → Y) (u : X → Y) (_hu : Semiconj u f g) (d : ℕ) :
    H f d →ₗ[ℤ] H g d :=
  Finsupp.linearCombination ℤ fun x : Layer f d =>
    if h : 0 < minimalPeriod g (u x.val) ∧ degree g (u x.val) = d then
      Finsupp.single (⟨u x.val, h⟩ : Layer g d) (1 : ℤ)
    else 0

/-- 截至次数 d 的周期过滤层，允许空层。 -/
abbrev Stage (f : X → X) (d : ℕ) :=
  {x : X // 0 < minimalPeriod f x ∧ degree f x ≤ d}

def inclusion (f : X → X) (d : ℕ) : Layer f d ↪ Stage f d :=
  ⟨fun x => ⟨x.val, x.property.1, x.property.2.le⟩,
    fun _ _ h => Subtype.ext (congrArg (fun y : Stage f d => y.val) h)⟩

def project (f : X → X) (d : ℕ) : (Stage f d →₀ ℤ) →ₗ[ℤ] H f d :=
  Finsupp.lcomapDomain (inclusion f d) (inclusion f d).injective

/-- 相对零链的商表示。投影满射，核为严格低于 d 的链，且等变映射
在过滤层上的通常零链映射下降到相对群后就是 push。 -/
def RelativeH0 : Prop :=
  (∀ (X : Type) (f : X → X) d, Surjective (project f d) ∧
    ∀ z, project f d z = 0 ↔ ∀ x ∈ z.support, degree f x.val < d) ∧
  (∀ (X Y : Type) (f : X → X) (g : Y → Y) (u : X → Y) (hu : Semiconj u f g) d,
    ∃ v : Stage f d → Stage g d, (∀ x, (v x).val = u x.val) ∧
      (project g d).comp (Finsupp.lmapDomain ℤ ℤ v) = (push f g u hu d).comp (project f d))

def Functorial : Prop :=
  (∀ (X : Type) (f : X → X) d, push f f id (fun _ => rfl) d = LinearMap.id) ∧
  (∀ (X Y Z : Type) (f : X → X) (g : Y → Y) (h : Z → Z)
    (u : X → Y) (v : Y → Z) (hu : Semiconj u f g) (hv : Semiconj v g h) d,
    push f h (v ∘ u) (fun x => (congrArg v (hu x)).trans (hv (u x))) d =
      (push g h v hv d).comp (push f g u hu d))

def term (f : X → X) (n d : ℕ) : ℤ :=
  (-1 : ℤ)^d * LinearMap.trace ℤ (H f d) ((push f f f (fun _ => rfl) d)^n)

def finiteFix (f : X → X) : Prop := ∀ n : ℕ, 0 < n → Finite (ptsOfPeriod f n)

def boundedH (f : X → X) : Prop := ∃ D, ∀ d ≥ D, Subsingleton (H f d)

def counts (f : X → X) (n : ℕ) : ℤ := Nat.card (ptsOfPeriod f n)

def boundedCounts (a : ℕ → ℤ) : Prop := ∃ C : ℤ, ∀ n : ℕ, 0 < n → a n ≤ C

def Lefschetz (f : X → X) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → counts f n = a n ∧
    (∀ d ≥ 2*n, term f n d = 0) ∧ HasSum (term f n) (a n)

structure Graph (V E : Type) where
  src : E → V
  dst : E → V

variable {V E : Type}

def Graph.adj (G : Graph V E) (P : E → Prop) : Matrix V V ℤ :=
  Matrix.of fun i j => (Nat.card {e // P e ∧ G.src e = i ∧ G.dst e = j} : ℤ)

def Graph.full (G : Graph V E) := G.adj (fun _ => True)

def rot (w : ℕ → E) : ℕ → E := fun i => w (i+1)

abbrev Walks (G : Graph V E) (Q : E → Prop) :=
  {w : ℕ → E // w ∈ periodicPts rot ∧
    (∀ i, G.dst (w i) = G.src (w (i+1))) ∧ ¬ ∀ i, Q (w i)}

def shift (G : Graph V E) (Q : E → Prop) (w : Walks G Q) : Walks G Q :=
  ⟨rot w.val, by
    obtain ⟨n, hn, hw⟩ := w.property.1
    refine ⟨mk_mem_periodicPts hn hw.apply, fun i => w.property.2.1 (i+1), ?_⟩
    intro h
    apply w.property.2.2
    intro i
    rw [← show rot^[n] w.val = w.val from hw]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [iterate_succ_apply]
    have aux : ∀ k (v : ℕ → E), (∀ j, Q (v j)) → ∀ j, Q ((rot^[k] v) j) := by
      intro k
      induction k with
      | zero => exact fun _ a => a
      | succ k ih => exact fun v a => ih (rot v) (fun j => a (j+1))
    exact aux m _ h i⟩

def graphConclusion (f : X → X) (a : ℕ → ℤ) : Prop :=
  finiteFix f ∧ (boundedH f ↔ boundedCounts a) ∧ Lefschetz f a

def logSeries (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ) / n

def zeta (f : X → X) : PowerSeries ℚ :=
  PowerSeries.subst (logSeries (counts f)) (PowerSeries.exp ℚ)

def pencil [DecidableEq V] (A : Matrix V V ℤ) : Matrix V V (PowerSeries ℚ) :=
  1 - (PowerSeries.X : PowerSeries ℚ) • A.map (fun a => PowerSeries.C (a : ℚ))

def twoLoops : Graph Unit Bool := ⟨fun _ => (), fun _ => ()⟩

theorem main :
    RelativeH0 ∧ Functorial ∧
    (∀ (X : Type) (f : X → X), finiteFix f →
      (∀ d, Module.Finite ℤ (H f d)) ∧
      (boundedH f ↔ boundedCounts (counts f)) ∧ Lefschetz f (counts f)) ∧
    (∀ (V E : Type) [Fintype V] [DecidableEq V] [Finite E] (G : Graph V E),
      graphConclusion (shift G (fun _ => False)) (fun n => (G.full ^ n).trace) ∧
      zeta (shift G (fun _ => False)) * (pencil G.full).det = 1 ∧
      ∀ Q : E → Prop, graphConclusion (shift G Q)
        (fun n => (G.full ^ n).trace - (G.adj Q ^ n).trace) ∧
        zeta (shift G Q) * (pencil G.full).det = (pencil (G.adj Q)).det) ∧
    (¬ boundedH (shift twoLoops (fun _ => False))) ∧
    (¬ boundedH (shift twoLoops (fun e => e = false))) := by sorry

end
end OMA.S_mo_10764_c2
