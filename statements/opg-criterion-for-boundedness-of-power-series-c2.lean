-- corrects: opg-criterion-for-boundedness-of-power-series
import Mathlib

/-!
# Rüdinger 的幂级数有界性问题

https://openproblemgarden.org/op/criterion_for_boundedness_of_power_series/

原题要求找出实系数列的充要条件。这里要求构造一个对所有序列通用的整系数
二元二次型 Q。对前 2n 个系数按整数 R 的幂加权，补上首项 X^(2n)，
用同一常数 B 平移正负两个方向。检验这两个多项式能否由 Q 表示。

每次检验只需求解有限个二次方程。未知量是两个次数至多 n 的多项式的系数，
方程由比较各次系数得到。Q 在系数列之前量化，B 与 R、n 均无关。
-/

namespace OMA.S_opg_criterion_for_boundedness_of_power_series_c2

open Polynomial Filter

noncomputable def sectionPoly (a : ℕ → ℝ) (R n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (2 * n), C (a k * (R : ℝ) ^ k) * X ^ k

def represents (Q : MvPolynomial (Fin 2) ℤ) (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ u v : ℝ[X], u.natDegree ≤ n ∧ v.natDegree ≤ n ∧
    MvPolynomial.aeval ![u, v] Q = p

theorem main :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q.IsHomogeneous 2 ∧
      ∀ a : ℕ → ℝ, (∀ x : ℝ, Summable (fun k => a k * x ^ k)) →
        ((∃ M : ℝ, ∀ x : ℝ, |∑' k, a k * x ^ k| ≤ M) ↔
          ∃ B : ℕ, ∀ R : ℕ, ∀ᶠ n : ℕ in atTop,
            represents Q n (X ^ (2 * n) + C (B : ℝ) + sectionPoly a R n) ∧
            represents Q n (X ^ (2 * n) + C (B : ℝ) - sectionPoly a R n)) := by
  sorry

end OMA.S_opg_criterion_for_boundedness_of_power_series_c2
