-- corrects: mo-207633
import Mathlib

/-!
# 自由群方程的有限逼近

原题 https://mathoverflow.net/questions/207633

要求新方程与每个已知方程在某个有限群上的恒等性不同。
这里让系数生成元和变量都任意取值。增加未使用的字母、重命名、
取逆、共轭和自由基变换都不改变恒等性，因此不能靠这些操作得到新例子。
-/

namespace OMA.S_mo_207633_c2

/-- Evaluate a word `W` in `k` variables and `m` constants along `φ : FreeGroup (Fin m) →* G`
at the variable assignment `v : Fin k → G`. -/
def eval {k m : ℕ} {G : Type*} [Group G] (W : FreeGroup (Fin k ⊕ Fin m))
    (φ : FreeGroup (Fin m) →* G) (v : Fin k → G) : G :=
  FreeGroup.lift (Sum.elim v (fun i => φ (FreeGroup.of i))) W

/-- `W = 1` has a solution in `G` along `φ : FreeGroup (Fin m) →* G`. -/
def HasSolutionIn {k m : ℕ} {G : Type*} [Group G] (W : FreeGroup (Fin k ⊕ Fin m))
    (φ : FreeGroup (Fin m) →* G) : Prop :=
  ∃ v : Fin k → G, eval W φ v = 1

/-- `W = 1` has a solution in the free group `FreeGroup (Fin m)` itself. -/
def HasSolution {k m : ℕ} (W : FreeGroup (Fin k ⊕ Fin m)) : Prop :=
  HasSolutionIn W (MonoidHom.id (FreeGroup (Fin m)))

/-- `W = 1` has a solution in every finite quotient of `FreeGroup (Fin m)`. -/
def HasSolutionInAllFiniteQuotients {k m : ℕ} (W : FreeGroup (Fin k ⊕ Fin m)) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (φ : FreeGroup (Fin m) →* Q),
    Function.Surjective φ → HasSolutionIn W φ

/-- A counterexample to Sabbagh's question: solvable in every finite quotient of `F`,
but not solvable in `F`. -/
def IsCounterexample {k m : ℕ} (W : FreeGroup (Fin k ⊕ Fin m)) : Prop :=
  HasSolutionInAllFiniteQuotients W ∧ ¬ HasSolution W

/-- The word `[x^p a, y⁻¹ z^p b y] * (t^q)⁻¹` in `FreeGroup (Fin 4 ⊕ Fin 2)`, corresponding to
the equation `[x^p a, y⁻¹ z^p b y] = t^q` where `x, y, z, t` are variables and `a, b` are
free generators. -/
def sabbaghWord (p q : ℕ) : FreeGroup (Fin 4 ⊕ Fin 2) :=
  let x : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inl 0)
  let y : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inl 1)
  let z : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inl 2)
  let t : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inl 3)
  let a : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inr 0)
  let b : FreeGroup (Fin 4 ⊕ Fin 2) := FreeGroup.of (Sum.inr 1)
  let u := x ^ p * a
  let v := y⁻¹ * z ^ p * b * y
  u * v * u⁻¹ * v⁻¹ * (t ^ q)⁻¹

/-- 所有字母的任意赋值都让方程成立。 -/
def IsLaw {k m : ℕ} (W : FreeGroup (Fin k ⊕ Fin m)) (G : Type) [Group G] : Prop :=
  ∀ f : Fin k ⊕ Fin m → G, FreeGroup.lift f W = 1

/-- 是否存在一个反例，能通过有限群上的恒等性与给出的整个族区分？ -/
theorem main :
    ∃ (k m : ℕ) (W : FreeGroup (Fin k ⊕ Fin m)),
      IsCounterexample W ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
        ∃ (G : Type) (_ : Group G) (_ : Finite G),
          IsLaw W G ∧ ¬ IsLaw (sabbaghWord p q) G := by
  sorry

end OMA.S_mo_207633_c2
