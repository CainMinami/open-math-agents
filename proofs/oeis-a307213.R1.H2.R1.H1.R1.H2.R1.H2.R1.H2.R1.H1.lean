import OMAReductions.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Idea: `1200 < a ≤ 2400` and `2411` is prime, so `a < 2411`.  If `b > 2411` then `2411` is a
prime strictly between `a` and `b`, contradicting the gap hypothesis.  Hence `b ≤ 2411` and
`b - a ≤ 2411 - 1201 = 1210 < 1854`.
-/

theorem OMA.solution :
    OMA.R_oeis_a307213_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b ha1 ha2 hpa hpb hab hbig hgap
  have h2411 : Nat.Prime 2411 := by norm_num
  by_cases hb : b ≤ 2411
  · omega
  · exfalso
    exact hgap 2411 (by omega) (by omega) h2411
