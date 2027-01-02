import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1`

Split of the eventually-small-coefficient walk leaf of the zero-mod-six
branch of the reduction above (a trajectory of the pure two-dimensional
iteration whose seed sits inside the linear envelope and whose coefficients
are, from some row on, all at most five must reach a unit coefficient) by
the size of the parameter.

The window machinery of @gaogentleman-beep's merged proof, reproduced in
the step proofs of this subtree, needs the offset `H = R - 1` to be at
least seven: the offset band `22 - 2^t ≤ 4β ≤ 12H + 2^t` absorbs a scan of
coefficient two only for `H ≥ 7`. On this zero-mod-six branch the residue
automaton of the machinery survives the parameter change `H ≡ 5 (mod 6)`
with the block budget raised from two thirds to ninety-three hundredths,
so the walk closes for every `R ≥ 12` of the branch. The minimal case
`R = 6`, where `H = 5` falls below the band requirement, is left open as
the second leaf.

* H1 — *the walk at a large parameter is deadly*. For `R ≥ 12` (so
  `H = R - 1 ≥ 11`), from a seed inside the envelope, if no coefficient of
  the pure iteration is at least six from some row on, a unit coefficient
  is reached.
* H2 — *the walk at the minimal parameter is deadly*. The same statement
  at the minimal parameter `R = 6` of the branch (there `H = 5`, below the
  band requirement of the machinery).
-/

-- Credit: @wla2211

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- **Eventually small coefficients at a large parameter is deadly.** If
the seed sits inside the linear envelope and no coefficient of the pure
iteration is at least six from some row on, a unit coefficient is
reached. -/
def H1 : Prop :=
  ∀ R : ℕ, 12≤R → Even R → R%6=0 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∃ J : ℕ, ∀ j : ℕ, J ≤ (next^[j] (k,x)).1 →
        ¬ (6 ≤ coeff (next^[j] (k,x)))) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **Eventually small coefficients at the minimal parameter is deadly.**
The same statement at the minimal parameter `R = 6` of the branch. -/
def H2 : Prop :=
  ∀ R : ℕ, 4≤R → Even R → R%6=0 → R=6 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ k x : ℕ, 0<x → x≤2*k+R-1 →
      (∃ J : ℕ, ∀ j : ℕ, J ≤ (next^[j] (k,x)).1 →
        ¬ (6 ≤ coeff (next^[j] (k,x)))) →
      ∃ j, coeff (next^[j] (k,x))=1

/-- **The reduction.** The walk leaf of the reduction above follows from
the large-parameter leaf and the minimal-parameter leaf. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hlarge hsmall R hR hReven hmod
  by_cases hR12 : 12 ≤ R
  · exact hlarge R hR12 hReven hmod
  · have hR6 : R = 6 := by omega
    exact hsmall R hR hReven hmod hR6

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
