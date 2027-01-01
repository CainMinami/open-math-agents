-- corrects: mo-24537
import Mathlib

/-!
# E₆、E₇、E₈ 的 Cartan 子代数多重直和上的极小齐次不变量生成系

原题 https://mathoverflow.net/questions/24537

每个副本以简单根为线性坐标。第 i 个简单反射同时把所有副本中的
αⱼ 变成 αⱼ − Aᵢⱼ αᵢ。W 由这些对合生成，以下用复合幺半群表示。
取总次数从 1 到 |W| 的单项式，求各自的群和并丢弃零。
按任意次序考察这些多项式。若当前项在其余项的同次乘积的复线性张成中，
便删除它。该检验只涉及有限个乘积。最后留下的多项式构成极小齐次生成系。
-/

namespace OMA.S_mo_24537_c2

open MvPolynomial

abbrev Index (m r : ℕ) := Fin m × Fin r
abbrev R (m r : ℕ) := MvPolynomial (Index m r) ℂ
abbrev Cartan (r : ℕ) := Matrix (Fin r) (Fin r) ℤ

variable {r : ℕ}

noncomputable def reflection (m : ℕ) (A : Cartan r) (i : Fin r) : R m r →ₐ[ℂ] R m r :=
  aeval fun j => X j - C (A i j.2 : ℂ) * X (j.1, i)

noncomputable def weyl (m : ℕ) (A : Cartan r) : Submonoid (R m r →ₐ[ℂ] R m r) :=
  Submonoid.closure (Set.range (reflection m A))

noncomputable def orbitSum (m : ℕ) (A : Cartan r) [Fintype (weyl m A)]
    (d : Index m r →₀ ℕ) : R m r :=
  ∑ w : weyl m A, w.val (monomial d 1)

open Classical in
noncomputable def candidates (m : ℕ) (A : Cartan r) [Fintype (weyl m A)] :
    Finset (R m r) :=
  let exps := (Finsupp.finite_of_degree_le (σ := Index m r) (Fintype.card (weyl m A))).toFinset
  ((exps.filter fun d => 0 < d.degree).image (orbitSum m A)).filter fun p => p ≠ 0

variable {m : ℕ}

/-- 列出 S 中元素组成的 d 次乘积，每个指数至多为 d。 -/
noncomputable def products (S : Finset (R m r)) (d : ℕ) : Set (R m r) :=
  {q | ∃ e : ↥S → Fin (d + 1), (∑ i : ↥S, i.val.totalDegree * (e i).val) = d ∧
    q = ∏ i : ↥S, i.val ^ (e i).val}

open Classical in
noncomputable def prune : List (R m r) → Finset (R m r) → Finset (R m r)
  | [], S => S
  | p :: ps, S =>
    let T := S.erase p
    if p ∈ Submodule.span ℂ (products T p.totalDegree) then prune ps T else prune ps S

open Classical in
/-- 任取遍历候选集的顺序，例如 candidates 的 toList。 -/
def generatorFormula (m : ℕ) (A : Cartan r) : Prop :=
  Finite (weyl m A) ∧ ∀ [Fintype (weyl m A)] (order : List (R m r)),
    order.toFinset = candidates m A →
    let S := prune order (candidates m A)
    (∀ p : R m r, (∀ i, reflection m A i p = p) ↔ p ∈ Algebra.adjoin ℂ (S : Set (R m r))) ∧
    (∀ p ∈ S, 0 < p.totalDegree ∧ p.totalDegree ≤ Fintype.card (weyl m A) ∧
      p.IsHomogeneous p.totalDegree ∧
      p ∉ Algebra.adjoin ℂ (↑(S.erase p) : Set (R m r)))

/-- 副本数写成 k + 2，恰好覆盖所有 m > 1。 -/
theorem main : ∀ k : ℕ, generatorFormula (k + 2) CartanMatrix.E₆ ∧
    generatorFormula (k + 2) CartanMatrix.E₇ ∧
    generatorFormula (k + 2) CartanMatrix.E₈ := by sorry

end OMA.S_mo_24537_c2
