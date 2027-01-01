-- corrects: mo-14489
import Mathlib

/-!
# 奇点序列的极限与极大 Cohen–Macaulay 模的特化

原题 https://mathoverflow.net/questions/14489/limit-of-a-series-of-singularities
Schrauwen 在 *Topological series of isolated plane curve singularities* (1990)
中研究了拓扑定义。这里给出代数定义，并沿用原帖中 Vivek Shende 建议的缩放参数。

令 S = k⟦t⟧。用图方程 t = y + x² + q 表示形式平面曲线 (x² + q)yᵈ = 0。
d = 0 时取 q = y^(n+1) 得 Aₙ (n ≥ 1)，d = 1 时取 q = y^(n-2) 得 Dₙ (n ≥ 4)。
起始下标之前重复首项。q = 0 给出两个极限。这里的商环就是完备局部曲线环。
事实上 yᵈ(t-y) = 0，再用 x 的首一二次关系可知商环有限自由于 S，模 t 后 x,y 均幂零。
因此它已经 (x,y) 进完备，在形式幂级数环中消去 t 即得通常的方程。

用 S 代数表示给出曲线模。一维局部环上有限生成模的 MCM 条件就是
极大理想 (x,y) 的零化子为零，约定包括零模。这里没有预设模在 S 上自由。
对每个极限 MCM 模，结论给出同一有限自由 S 模上的一族 MCM 表示。
在阶段 A_{2h+1} 和 D_{2h+4} 把 q = y^(2h+2) 缩放为 a²q，
x 的作用按 a 线性变化，y 的作用固定。a = 1 给出有限阶段模，
a = 0 精确恢复原模。对任意 m，h ≥ m 时这些作用在 M/tᵐM 上相同。
这同时给出了特化和模的进拓扑收敛。截面的选择无需满足唯一性。
-/

noncomputable section
namespace OMA.S_mo_14489_c2

abbrev Plane (k : Type) [Field k] := MvPolynomial (Fin 2) (PowerSeries k)

def x (k : Type) [Field k] : Plane k := MvPolynomial.X 0
def y (k : Type) [Field k] : Plane k := MvPolynomial.X 1

variable {k : Type} [Field k]

def equations (d : ℕ) (q : Plane k) : Ideal (Plane k) :=
  Ideal.span { (x k ^ 2 + q) * y k ^ d,
    y k + (x k ^ 2 + q) - algebraMap (PowerSeries k) (Plane k) PowerSeries.X }

abbrev Curve (d : ℕ) (q : Plane k) := Plane k ⧸ equations d q

def cx (d : ℕ) (q : Plane k) : Curve d q := Ideal.Quotient.mk _ (x k)
def cy (d : ℕ) (q : Plane k) : Curve d q := Ideal.Quotient.mk _ (y k)

/-- 嵌入曲线序列在每阶截断上一致。 -/
def Converges (d : ℕ) (q : ℕ → Plane k) (limit : Plane k) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    let J := (Ideal.span ({x k, y k} : Set (Plane k))) ^ m
    equations d (q n) ⊔ J = equations d limit ⊔ J

def MCM {d : ℕ} {q : Plane k} {M : Type} [AddCommGroup M] [Module (PowerSeries k) M]
    (ρ : Curve d q →ₐ[PowerSeries k] Module.End (PowerSeries k) M) : Prop :=
  letI := Module.compHom M ρ.toRingHom
  Module.Finite (Curve d q) M ∧
    ∀ v : M, ρ (cx d q) v = 0 → ρ (cy d q) v = 0 → v = 0

def scale (a : PowerSeries k) (q : Plane k) : Plane k :=
  algebraMap (PowerSeries k) (Plane k) (a ^ 2) * q

/-- 任意极限 MCM 模都能从指定子序列上的每个有限阶段特化得到。 -/
def Specializes (d : ℕ) (q : ℕ → Plane k) (stage : ℕ → ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module (PowerSeries k) M]
    (ρ : Curve d (0 : Plane k) →ₐ[PowerSeries k] Module.End (PowerSeries k) M),
    MCM ρ →
    Module.Finite (PowerSeries k) M ∧ Module.Free (PowerSeries k) M ∧
    ∃ B : Module.End (PowerSeries k) M, ∀ (h : ℕ) (a : PowerSeries k),
      let r := scale a (q (stage h))
      ∃ σ : Curve d r →ₐ[PowerSeries k] Module.End (PowerSeries k) M,
        MCM σ ∧ σ (cy d r) = ρ (cy d 0) ∧
        σ (cx d r) = ρ (cx d 0) + (a * PowerSeries.X ^ h) • B

theorem main :
    ∀ (k : Type) [Field k],
      let A : ℕ → Plane k := fun n => y k ^ (max n 1 + 1)
      let D : ℕ → Plane k := fun n => y k ^ (max n 4 - 2)
      Converges 0 A 0 ∧ Converges 1 D 0 ∧
      (IsAlgClosed k →
        Specializes 0 A (fun h => 2 * h + 1) ∧
        Specializes 1 D (fun h => 2 * h + 4)) := by sorry

end OMA.S_mo_14489_c2
