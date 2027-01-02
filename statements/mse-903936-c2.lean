-- corrects: mse-903936
import Mathlib

/-!
原题 https://math.stackexchange.com/questions/903936
按 https://i.sstatic.net/fZQTS.png 的箭线图建模。开工时刻从维修开始计，
汇合点之后的活动须等待所有入边活动完成。延迟相对最早开工时刻计算，
允许其余活动重新排程。
-/
namespace OMA.S_mse_903936_c2

inductive Task where
  | A | B | C | D | E | F | G | H | I | J | K

open Task

def feasible (t : ℝ) (s : Task → ℝ) : Prop :=
  0 ≤ s A ∧ 0 ≤ s B ∧
  s A + 3 ≤ s C ∧ s C + 15 ≤ s F ∧
  s B + 10 ≤ s D ∧ s B + 10 ≤ s E ∧
  s E + 15 ≤ s G ∧ s E + 15 ≤ s I ∧
  s F + 40 ≤ s H ∧ s D + 20 ≤ s H ∧ s G + 25 ≤ s H ∧
  s I + 20 ≤ s J ∧ s H + 60 ≤ s K ∧ s J + 65 ≤ s K ∧
  s K + 15 ≤ t

def slack : Task → ℝ
  | D => 28
  | B | E | G | I | J => 8
  | _ => 0

theorem main :
    IsLeast {t : ℝ | ∃ s, feasible t s} 133 ∧
    (∃ est : Task → ℝ, feasible 133 est ∧
      (∀ t s, feasible t s → ∀ v, est v ≤ s v) ∧
      ∀ v (d : ℝ), (∃ s, feasible 133 s ∧ s v = est v + d) ↔
        0 ≤ d ∧ d ≤ slack v) ∧
    ∀ v, v ≠ D → slack v < slack D := by sorry

end OMA.S_mse_903936_c2
