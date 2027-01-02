-- corrects: mo-206211
import Mathlib

/-!
[原题](https://mathoverflow.net/questions/206211) 要求所有子空间同时非零。
这里给出任意域、任意阶数的系数公式，并明确说明一般算法的界限。
在每个候选维数下，所需的判定只有一个有限多项式方程组在基域上是否有解。
有限域可直接枚举。对一般域，单凭域运算和相等测试无法统一计算，
即便允许查询可数无限域的完整运算表也如此。
-/

namespace OMA.S_mo_206211_c2

open Module

variable {n d : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- 取自然数中的上确界，空集的值为零。 -/
noncomputable def bunnity (f : MultilinearMap K (fun _ : Fin n => V) K) : ℕ :=
  sSup {m : ℕ | ∃ U : Fin n → Submodule K V,
    (∀ i, U i ≠ ⊥) ∧ (∀ v : Fin n → V, (∀ i, v i ∈ U i) → f v = 0) ∧
    m = ∑ i, finrank K (U i)}

noncomputable def coefficients (b : Basis (Fin d) K V)
    (f : MultilinearMap K (fun _ : Fin n => V) K) (a : Fin n → Fin d) : K :=
  f (fun i => b (a i))

/-- x 的每组行向量有对偶见证 y。第二组方程只涉及张量系数和 x。 -/
def equations (c : (Fin n → Fin d) → K) (r : Fin n → Fin (d+1)) : Prop :=
  ∃ x y : (i : Fin n) → Fin (r i).val → Fin d → K,
    (∀ i j l, (∑ k, x i l k * y i j k) = if l = j then 1 else 0) ∧
    (∀ t : (i : Fin n) → Fin (r i).val,
      (∑ a : Fin n → Fin d, (∏ i, x i (t i) (a i)) * c a) = 0)

/-- 给定方程组判定函数后的有限搜索。 -/
def search (test : (Fin n → Fin (d+1)) → Bool) : ℕ :=
  Finset.univ.sup fun r => if (∀ i, 0 < (r i).val) ∧ test r = true
    then ∑ i, (r i).val else 0

open scoped Classical in
noncomputable def formula (c : (Fin n → Fin d) → K) : ℕ :=
  search (fun r => decide (equations c r))

/-- 有限域上可以直接从系数表计算，无需另给方程组判定函数。 -/
def finiteSearch [Fintype K] [DecidableEq K] (c : (Fin n → Fin d) → K) : ℕ :=
  search fun r => @decide (equations c r) (by unfold equations; infer_instance)

/-- 元素用自然数双射编号，相等性可直接比较编号。 -/
inductive Query where
  | zero | one | neg (a : ℕ) | inv (a : ℕ) | add (a b : ℕ) | mul (a b : ℕ)

def table (e : K ≃ ℕ) : Query → ℕ
  | .zero => e 0
  | .one => e 1
  | .neg a => e (-e.symm a)
  | .inv a => e ((e.symm a)⁻¹)
  | .add a b => e (e.symm a + e.symm b)
  | .mul a b => e (e.symm a * e.symm b)

/-- 任何停机的算法只会读取有限多项。这里甚至不限制算法在查询之间的计算。
输入包括维数、全部系数编号和域运算表。只要求在真实输入上有有限查询保证，
其余表上的输出可以任意指定。 -/
def uniformSolver (n : ℕ) : Prop :=
  ∃ A : (d : ℕ) → ((Fin n → Fin d) → ℕ) → (Query → ℕ) → ℕ,
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (d : ℕ) (e : K ≃ ℕ) (b : Basis (Fin d) K V)
      (f : MultilinearMap K (fun _ : Fin n => V) K),
      ∃ s : Finset Query, ∀ T : Query → ℕ, (∀ q ∈ s, T q = table e q) →
        A d (e ∘ coefficients b f) T = bunnity f

theorem main :
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (n d : ℕ) (b : Basis (Fin d) K V) (f : MultilinearMap K (fun _ : Fin n => V) K),
      bunnity f = formula (coefficients b f)) ∧
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (n d : ℕ) (c : (Fin n → Fin d) → K), finiteSearch c = formula c) ∧
    (∀ n : ℕ, 3 ≤ n → ¬ uniformSolver n) := by sorry

end OMA.S_mo_206211_c2
