import OMAReductions.R_Erdos1052_erdos_1052_R50
import Mathlib

-- Credit: @Qwert-ly

/-!
# Unitary perfect numbers with 2-adic valuation at least three

The two bounded ranges are separated from the finiteness question above ten.
The common lemmas below derive both product identities from the proper divisors
in the definition. A block is indexed by its base prime, so an allowance for
one prime can be used at most once, regardless of its exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R50_H2_R1

/-- The valuations three through five do not occur. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 2 →
    n.factorization 2 ≤ 5 → False

/-- The only possible number in the next five strata is 87360. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.factorization 2 →
    n.factorization 2 ≤ 10 → n = 87360

/-- Finiteness in the remaining strata. -/
def H3 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 11 ≤ n.factorization 2}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R50.H2 := by
  intro h1 h2 h3
  have hfin : ({87360} : Set ℕ).Finite := Set.finite_singleton _
  refine (hfin.union h3).subset ?_
  rintro n ⟨hn, ha⟩
  by_cases hlo : n.factorization 2 ≤ 5
  · exact (h1 n hn ha hlo).elim
  by_cases hmid : n.factorization 2 ≤ 10
  · left
    exact h2 n hn (by omega) hmid
  · right
    exact ⟨hn, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R50_H2_R1
