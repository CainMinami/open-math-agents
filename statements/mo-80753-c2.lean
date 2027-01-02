-- corrects: mo-80753
import Mathlib

/-!
# Automorphisms of local fields: finite extensions of the p-adic numbers

Source: https://mathoverflow.net/questions/80753
Credit: Torsten Ekedahl (comment https://mathoverflow.net/questions/80753#comment207060_80753),
confirmed by Tom Goodwillie (comment 207079) and Keith Conrad (comment 207092); formalized by
Claude Code (Claude Opus) agents.

Earlier edition: `statements/mo-80753.lean`. Its `main` is kept below, word for word, as the
first conjunct. It states only the background facts the question starts from (every field
automorphism of `ℝ`, and of `ℚ_p`, is the identity) and leaves out the question that is asked.

The question asks (a) for a conceptual reason why `ℝ` and `ℚ_p` have no nontrivial field
automorphisms, and (b) "What happens for finite extensions of `ℚ_p`?". Part (a) asks for an
explanation, not a definite claim, and is not stated. Part (b) was settled in the comments:
Torsten Ekedahl (comment 207060) notes that the same argument shows that every automorphism of a
finite extension of `ℚ_p` is continuous for the `p`-adic topology, and hence is the identity on
`ℚ_p`; Tom Goodwillie (comment 207079) writes "Torsten is right about (b)"; Keith Conrad (comment
207092) adds that the argument needs only a homomorphism, not an automorphism. So the field
automorphisms of such a field `K` are exactly its `ℚ_p`-algebra automorphisms, and there are
finitely many.

This edition states, for every prime `p` and every finite extension `K` of `ℚ_p`:
1. every ring endomorphism of `K` (no continuity assumed) fixes `ℚ_p` pointwise, that is,
   `σ (algebraMap ℚ_[p] K x) = algebraMap ℚ_[p] K x` for all `x : ℚ_[p]`; in particular every
   field automorphism of `K` is a `ℚ_p`-algebra automorphism;
2. the group `K ≃+* K` of all field automorphisms of `K` is finite.
The earlier `main` is the case `K = ℚ_p` of part 1 together with the statement for `ℝ`.

Conventions: a finite extension of `ℚ_p` is a field `K` with an algebra structure over `ℚ_[p]`
that is finite-dimensional; `K` lives in `Type`, which loses no generality since every such field
is isomorphic to one there. Field automorphisms are ring equivalences `K ≃+* K` and field
endomorphisms are ring homomorphisms `K →+* K`; nothing about topology is assumed.
-/

namespace OMA.S_mo_80753_c2

theorem main :
    ((∀ σ : ℝ ≃+* ℝ, ∀ x : ℝ, σ x = x) ∧
      ∀ (p : ℕ) [Fact p.Prime], ∀ σ : ℚ_[p] ≃+* ℚ_[p], ∀ x : ℚ_[p], σ x = x) ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
      [FiniteDimensional ℚ_[p] K],
      (∀ σ : K →+* K, ∀ x : ℚ_[p], σ (algebraMap ℚ_[p] K x) = algebraMap ℚ_[p] K x) ∧
        Finite (K ≃+* K) := by
  sorry

end OMA.S_mo_80753_c2
