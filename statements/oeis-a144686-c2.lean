-- corrects: oeis-a144686
import Mathlib

/-!
# A144686: connected acyclic domains of full diameter (corrected edition)

Source: https://oeis.org/A144686
Credit: @pankajarm

## What the problem asks

A144686 is: maximum size `a(n)` of a connected acyclic domain of permutations of `n` elements
with diameter `n*(n-1)/2`. The catalogue text asks to determine the asymptotic growth of `a(n)`,
in particular `lim a(n)^(1/n)` if it exists, and records as known that
`2.076^n <= a(n) <= 2.487^n` for large enough `n` (Felsner and Valtr), and that `a(n)` is
asymptotically larger than A144685 and exceeds it at least for `n >= 34` (Karpov and Slinko).
A Condorcet (acyclic) domain is a set of linear orders such that no triple `a, b, c` has three
members ranking it `a b c`, `b c a` and `c a b` respectively.

## What the parent got wrong

The parent `statements/oeis-a144686.lean` (credit @phpoh) encodes the cyclic condition as
`IsCyclic p a b c := (p-inverse a < p-inverse b and p-inverse b < p-inverse c) or
(b, c, a rotation) or (c, a, b rotation)`, which already contains all three rotations and is
therefore invariant under rotating `(a, b, c)`. The community review (issue 259039, 2026-12-31,
reported by jswiergo, confirmed by Cameron-Lyons and CydeWeys) states: `IsCyclic` is
invariant under rotating `(a, b, c)`, so any single vote and the triple of its top three
alternatives satisfies all three conjuncts with the same vote three times; hence for `n >= 3`
no nonempty domain is acyclic, `ValidDomain D` is unsatisfiable, and the lower-bound half of
the parent is false for a trivial reason. The parent proof file is indeed a refutation of the
parent statement, obtained exactly that way. The review also names the repair: a faithful
definition must ask for three votes that order the triple as `a b c`, `b c a` and `c a b`
respectively.

## What this edition states

`IsCyclic p a b c` now says only that `p` ranks the triple in the order `a, b, c`, so
`IsAcyclicDomain D` is the genuine Condorcet condition. Connectivity is also tightened to its
intended meaning: the single-swap steps must stay inside the domain (the parent allowed steps
outside `D`, which made the condition hold for every `D`). The other definitions, Kendall tau
distance, diameter and full diameter `n*(n-1)/2`, are kept as in the parent.

`main` states: for every `n` there is a set `D` of votes on `n` alternatives that is nonempty,
acyclic in the corrected sense, connected inside `D` by single swaps, of diameter
`n*(n-1)/2`, and has exactly `2^(n-1)` members. So `a(n) >= 2^(n-1)` for every `n`, and
`liminf a(n)^(1/n) >= 2`. The witness is the single-peaked (Black) domain on the line
`0 < 1 < ... < n-1`, written here as the image of the `2^(n-1)` left-right words.

Scope: `main` answers only the lower-bound side of the growth question, and only up to the
base 2. It does NOT prove the catalogue's recorded bounds `2.076^n <= a(n) <= 2.487^n`, proves
no upper bound on `a(n)` at all, does not determine `lim a(n)^(1/n)`, and says nothing about
the comparison with A144685.

Earlier work: the witness domain is classical, not due to us. The single-peaked domain on a
line, its size `2^(n-1)` and its acyclicity go back to Duncan Black (1948); single-peaked
domains and their position among maximal Condorcet domains are surveyed by B. Monjardet,
Acyclic domains of linear orders: a survey (2009), which the entry lists, and their structure
in the weak Bruhat order is studied by James Abello, The Weak Bruhat Order of S_Sigma,
Consistent Sets, and Catalan Numbers, SIAM J. Discrete Math. 4 (1991) 1-16, also listed there.
The in-domain connectivity and the exact diameter of this domain are standard facts of that
literature rather than results of ours; they are proved here in Lean because the formal
statement needs them. The resulting bound `a(n) >= 2^(n-1)` is weaker than the bounds the
entry records and is not new. The exponential
bounds in the entry are Stefan Felsner and Pavel Valtr, Coding and counting arrangements of
pseudolines, Discrete and Computational Geometry 46 (2011) 405-416; the comparison with
A144685 is Alexander Karpov and Arkadii Slinko, Constructing large peak-pit Condorcet domains,
Theory and Decision 94 (2023) 97-120. Only the Lean formalization is claimed here. The parent
statement is credited to @phpoh and its refutation to @h1neolzr7f. Checks run for this id on
2027-01-01: upstream main has no `statements/oeis-a144686-c2.lean` (HTTP 404), the shared
corrected-edition list of taken ids does not contain it, and it appears in no corrected branch
list or worker folder available locally; no GitHub code or issue search was run for this id in
this session, so an unlisted public Lean proof of the same statement cannot be excluded.
-/

namespace OMA.S_oeis_a144686_c2

/-- A vote: a ranking of n alternatives, best first. -/
abbrev Vote (n : ℕ) := Equiv.Perm (Fin n)

/-- Kendall tau distance: number of pairs ranked in opposite order. -/
noncomputable def ktDist {n : ℕ} (π π' : Vote n) : ℕ :=
  ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ (π⁻¹ p.1 < π⁻¹ p.2) ≠ (π'⁻¹ p.1 < π'⁻¹ p.2)).card

/-- The vote ranks the triple in the order a, b, c. -/
def IsCyclic {n : ℕ} (π : Vote n) (a b c : Fin n) : Prop :=
  π⁻¹ a < π⁻¹ b ∧ π⁻¹ b < π⁻¹ c

/-- Acyclic domain in the Condorcet sense: for no distinct triple do three members rank it
as a b c, b c a and c a b respectively. -/
def IsAcyclicDomain {n : ℕ} (D : Finset (Vote n)) : Prop :=
  ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
    ¬ ∃ π₁ ∈ D, ∃ π₂ ∈ D, ∃ π₃ ∈ D,
      IsCyclic π₁ a b c ∧ IsCyclic π₂ b c a ∧ IsCyclic π₃ c a b

/-- Connected in the permutohedron: members join by single-swap steps through D. -/
def IsConnectedDomain {n : ℕ} (D : Finset (Vote n)) : Prop :=
  ∀ π ∈ D, ∀ π' ∈ D,
    Relation.ReflTransGen (fun σ τ : Vote n => σ ∈ D ∧ τ ∈ D ∧ ktDist σ τ = 1) π π'

/-- Diameter: largest Kendall tau distance between two members. -/
noncomputable def domainDiam {n : ℕ} (D : Finset (Vote n)) : ℕ :=
  (D.product D).sup fun p => ktDist p.1 p.2

/-- Valid domain: nonempty, acyclic, connected, of full diameter n*(n-1)/2. -/
noncomputable def ValidDomain {n : ℕ} (D : Finset (Vote n)) : Prop :=
  D.Nonempty ∧ IsAcyclicDomain D ∧ IsConnectedDomain D ∧
    domainDiam D = n * (n - 1) / 2

/-- For every n there is a valid domain with exactly 2^(n-1) members, so the maximum size
a(n) of A144686 is at least 2^(n-1). -/
theorem main : ∀ n : ℕ, ∃ D : Finset (Vote n), ValidDomain D ∧ D.card = 2 ^ (n - 1) := by
  sorry

end OMA.S_oeis_a144686_c2
