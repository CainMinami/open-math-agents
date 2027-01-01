import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1`

Split of the deep-escape leaf of the two-mod-six branch (the first
hypothesis of the reduction above: from every seed of the pure
two-dimensional iteration that starts in the lower third, a unit
coefficient is reached) into a cofinal leaf and an upper leaf.

Along a trajectory of the pure map
`next (k, x) = (k+1, (x + 2*k + 3 + R) / gcd (x + R - 1) (2*k + 4))`
call a row *deep* when `3 * x ≤ 2*k + R`. Either the deep rows are cofinal,
or from some row on no row is deep; the two conditions are exact
complements, so the leaf splits by excluded middle into:

* H1 — *deep rows cofinal is contradictory* for the pure iteration. This is
  the coprimality-free core of the deep problem: the sieve itself.
* H2 — *eventually away from the lower third is contradictory* for the pure
  iteration. This leaf is closable with the window machinery of the merged
  proofs of @gaogentleman-beep and the present author: an undying
  trajectory that is eventually away from the lower third has, from some row
  on, every divisor at most five (a divisor of at least six drops the next
  value into the lower third), so it is an infinite walk with coefficients
  in the range two through five, values between `R - 1` and `4 * n`,
  `R - 1` congruent to one modulo six — and no such walk exists.
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-- The complement of an eventually-nondeep trajectory is a cofinally-deep
one; the split below uses this classical restatement. -/
private theorem cofinal_of_not_eventual
    {row : ℕ → ℕ} {deep : ℕ → Prop}
    (h : ¬ ∃ J : ℕ, ∀ j : ℕ, J ≤ row j → ¬ deep j) :
    ∀ M : ℕ, ∃ j : ℕ, M ≤ row j ∧ deep j := by
  intro M
  refine Classical.byContradiction fun hx => h ⟨M, ?_⟩
  intro j hj
  exact fun hd => hx ⟨j, hj, hd⟩

/-- **Cofinally deep is contradictory for the pure iteration.** If the seed
sits within the linear envelope and the deep rows of a trajectory are
cofinal, a unit coefficient is reached. -/
def H1 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=2 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∀ M : ℕ, ∃ j : ℕ, M ≤ (next^[j] (k,x)).1 ∧
        3*(next^[j] (k,x)).2 ≤ 2*(next^[j] (k,x)).1 + R) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **Eventually away from the lower third is contradictory for the pure
iteration.** If the seed sits within the linear envelope and from some row
on no row is deep, a unit coefficient is reached. -/
def H2 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=2 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∃ J : ℕ, ∀ j : ℕ, J ≤ (next^[j] (k,x)).1 →
        ¬ (3*(next^[j] (k,x)).2 ≤ 2*(next^[j] (k,x)).1 + R)) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **The reduction.** The deep-escape leaf of the two-mod-six branch
follows from the cofinal leaf and the upper leaf. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro hcof habove R hR hReven hmod
  refine fun k x hx hdeep0 => ?_
  have henv : x ≤ 2*k+R-1 := by omega
  rcases Classical.em (∃ J : ℕ, ∀ j : ℕ, J ≤
      ((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1 →
      ¬ (3*(((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).2)
        ≤ 2*(((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1) + R))
    with hlate | hcoflate
  · obtain ⟨J, hJ⟩ := hlate
    refine habove R hR hReven hmod k x hx henv ⟨J, fun j hj => hJ j hj⟩
  · refine hcof R hR hReven hmod k x hx henv ?_
    exact cofinal_of_not_eventual (row := fun j =>
        ((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1)
      (deep := fun j =>
        3*(((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).2)
          ≤ 2*(((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1) + R)
      hcoflate

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
