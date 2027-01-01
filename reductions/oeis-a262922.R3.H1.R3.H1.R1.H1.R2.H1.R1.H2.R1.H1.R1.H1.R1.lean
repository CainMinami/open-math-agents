import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H1.R1.H2.R1.H1.R1.H1.R1`

Split of the cofinal leaf of the four-mod-six branch of the
reduction above (a trajectory of the pure
two-dimensional iteration that starts inside the linear envelope and
returns to the lower third cofinally dies) into a small-coefficient leaf
and a large-pump leaf.

Call the coefficient of a row of the pure map
`next (k, x) = (k+1, (x + 2*k + 3 + R) / gcd (x + R - 1) (2*k + 4))`
the divisor `gcd (x + R - 1) (2*k + 4)` of that row. Either no coefficient
of at least six occurs from some row on, or coefficients of at least six
occur cofinally; the two conditions are exact complements, so the leaf
splits by excluded middle into:

* H1 — *eventually small coefficients is deadly*. From a seed inside the
  envelope, if no coefficient of at least six occurs from some row on
  (every coefficient is then at most five, an undying trajectory having
  no unit coefficient), a unit coefficient is reached. An undying such
  trajectory is an infinite walk with coefficients in the range two
  through five and values inside the envelope of slope two — the regime
  of the window machinery of the merged proof of @gaogentleman-beep. On
  the two-mod-six branch this closes the leaf; on this four-mod-six
  branch, however, `R - 1` is congruent to three modulo six, so the
  machinery does not apply and the leaf remains open.
* H2 — *cofinal large pumps is deadly*. From a seed inside the envelope,
  if coefficients of at least six occur cofinally, a unit coefficient is
  reached. A coefficient of at least six is a pump: inside the envelope it
  drives the next value into the lower third, so the hypothesis subsumes
  the cofinal depth of the leaf being reduced, and what remains is the
  sieve core itself — the analogue of the no-walk theorem for unbounded
  coefficients in the lower third.
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-- The complement of a trajectory with no large coefficient from some row
on is one with cofinally many large coefficients; the split below uses
this classical restatement. -/
private theorem cofinal_of_not_eventual
    {row : ℕ → ℕ} {deep : ℕ → Prop}
    (h : ¬ ∃ J : ℕ, ∀ j : ℕ, J ≤ row j → ¬ deep j) :
    ∀ M : ℕ, ∃ j : ℕ, M ≤ row j ∧ deep j := by
  intro M
  refine Classical.byContradiction fun hx => h ⟨M, ?_⟩
  intro j hj
  exact fun hd => hx ⟨j, hj, hd⟩

/-- **Eventually small coefficients is deadly.** If the seed sits inside
the linear envelope and no coefficient of the pure iteration is at least
six from some row on, a unit coefficient is reached. -/
def H1 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=4 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∃ J : ℕ, ∀ j : ℕ, J ≤ (next^[j] (k,x)).1 →
        ¬ (6 ≤ coeff (next^[j] (k,x)))) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **Cofinal large pumps is deadly.** If the seed sits inside the linear
envelope and coefficients of at least six occur cofinally along the pure
iteration, a unit coefficient is reached. -/
def H2 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=4 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∀ M : ℕ, ∃ j : ℕ, M ≤ (next^[j] (k,x)).1 ∧
        6 ≤ coeff (next^[j] (k,x))) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **The reduction.** The cofinal leaf of the reduction above follows
from the small-coefficient leaf and the large-pump leaf. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro hsmall hbig R hR hReven hmod
  refine fun k x hx henv _hdeep => ?_
  rcases Classical.em (∃ J : ℕ, ∀ j : ℕ, J ≤
      ((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1 →
      ¬ (6 ≤ Nat.gcd (((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).2+R-1)
        (2*((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1+4)))
    with hlate | hcoflate
  · obtain ⟨J, hJ⟩ := hlate
    exact hsmall R hR hReven hmod k x hx henv ⟨J, fun j hj => hJ j hj⟩
  · refine hbig R hR hReven hmod k x hx henv ?_
    refine cofinal_of_not_eventual (row := fun j =>
        ((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1)
      (deep := fun j =>
        6 ≤ Nat.gcd (((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).2+R-1)
          (2*((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,x)).1+4))
      hcoflate

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1
