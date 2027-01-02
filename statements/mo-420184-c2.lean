-- corrects: mo-420184
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Families of sets with parity conditions

Source: https://mathoverflow.net/questions/420184
Credit: @Sinity

The question: F_n is the set of all families S of subsets of [n] such that every member X of S
is contained in an odd number of members of S, X itself included. The update to the question
notes 1/2 <= log_2 |F_n| / 2^n <= 1 and asks whether log_2 |F_n| ~ c 2^n for a constant c,
and whether c can be bounded or obtained precisely.

What changed: the former edition stated only the asker's table entries |F_n| = 2, 3, 7, 43 for
n = 0, 1, 2, 3. This edition states that the limit of log_2 |F_n| / 2^n exists and gives its
value, log_2 (3/2). The definition of F, by @zarnab222-dev, is unchanged.

The ground set is Fin n. The empty family belongs to F n, so the logarithm is defined for
every n. An exact formula for |F_n| and lower order terms are not asked for in the update and
are not stated.
-/

namespace OMA.S_mo_420184_c2

/-- The families S of subsets of Fin n in which every member lies in an odd number of members. -/
def F (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun S => ∀ X ∈ S, Odd ((S.filter (fun Y => X ⊆ Y)).card))

theorem main :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 ((F n).card : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds (Real.logb 2 (3 / 2))) := by
  sorry

end OMA.S_mo_420184_c2
