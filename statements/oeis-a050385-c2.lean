-- corrects: oeis-a050385
import Mathlib

/-!
# OEIS A050385: Reversion of the Möbius series and partitions of $\mathbb{Z}$ into residue classes

OEIS sequence A050385 is the series reversion $A(x) = \sum_{n \ge 1} a(n) x^n$ of the
Möbius generating series $M(x) = \sum_{k \ge 1} \mu(k) x^k$, uniquely characterized by
$A(0) = 0$ and $M(A(x)) = x$, i.e., for every $n \ge 1$,
$$\sum_{k=1}^{n} \mu(k)\,[x^n]\bigl(A(x)^k\bigr) = \begin{cases} 1 & n = 1, \\ 0 & n \ge 2. \end{cases}$$

David W. Wilson conjectured on OEIS A050385 that $a(n)$ equals the number of ways to
partition $\mathbb{Z}$ into $n$ residue classes (exact covering systems of $\mathbb{Z}$
of cardinality $n$). As Jeffrey Shallit noted in November 2017, this conjecture is false
and fails at $n = 13$ (while $a(n)$ actually counts *natural* exact covering systems).

This statement formalizes Wilson's conjecture verbatim (so a disproof refutes it).

Source: https://oeis.org/A050385
-/

namespace OMA.S_oeis_a050385_c2

/-- A canonical residue class $r \pmod m$ in $\mathbb{Z}$ with $m > 0$ and $0 \le r < m$. -/
structure ResidueClass where
  m : ℕ
  r : ℕ
  hm : 0 < m
  hr : r < m
  deriving DecidableEq

/-- Membership of an integer $x \in \mathbb{Z}$ in the residue class $r \pmod m$. -/
def ResidueClass.mem (c : ResidueClass) (x : ℤ) : Prop :=
  x % (c.m : ℤ) = (c.r : ℤ)

/-- A finite set of residue classes is an exact covering system (partition of $\mathbb{Z}$)
    if every integer belongs to a unique residue class in the set. -/
def IsExactCovering (S : Finset ResidueClass) : Prop :=
  ∀ x : ℤ, ∃! c ∈ S, c.mem x

/-- The type of exact covering systems of $\mathbb{Z}$ of cardinality $n$. -/
def ExactCoveringSystem (n : ℕ) : Type :=
  { S : Finset ResidueClass // S.card = n ∧ IsExactCovering S }

/-- The ordinary generating series $E(x) = \sum_{n \ge 1} e(n) x^n$ where $e(n)$ is the
    number of ways to partition $\mathbb{Z}$ into $n$ residue classes. -/
noncomputable def exactCoveringSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (Nat.card (ExactCoveringSystem n) : ℤ)

/-- Wilson's conjecture on OEIS A050385: the generating series $E(x)$ of exact covering
    systems of $\mathbb{Z}$ is the compositional inverse (reversion) of the Möbius series
    $M(x) = \sum_{k \ge 1} \mu(k) x^k$. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n,
        (ArithmeticFunction.moebius k : ℤ) * PowerSeries.coeff n (exactCoveringSeries ^ k) =
      if n = 1 then 1 else 0 := by
  sorry

end OMA.S_oeis_a050385_c2
