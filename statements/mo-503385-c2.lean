-- corrects: mo-503385
import Mathlib

/-!
# Which norms are nice: the pre-Hilbert case and uniformly convex norms

Source: https://mathoverflow.net/questions/503385
Credit: @pankajarm

## What the site asks

The site text for mo-503385 (content/rewrites shard s0689.json.gz, entry mo-503385, field s) reads
in full:

  Call a norm on a normed space X nice if every sequence (x_n) converging weakly to x with the norm
  of x_n tending to the norm of x converges in norm to x. Which properties of a norm imply that it
  is nice?

  Known (from the source)
  - The norm of a pre-Hilbert space is nice (expand the square of the norm of x_n minus x using the
    inner product).
  - The sup norm on c_0 is not nice.
  - Every infinite-dimensional pre-Hilbert space admits an equivalent norm that is not nice.

  What counts as a solution: sufficient conditions (with proof) for a norm to be nice.

## The parent states only part of this, and which clause is omitted

statements/mo-503385.lean (by @bry789123-star, proved on upstream main in proofs/mo-503385.lean)
states exactly the first Known bullet: that the norm of a pre-Hilbert space is nice. Its own
docstring says so: the post's wider question (which properties of a norm imply that it is nice) and
its two negative examples are not stated here. The community review (issue 197892) records the same.

The clause of the site text that the parent omits is the What-counts-as-a-solution line:
sufficient conditions (with proof) for a norm to be nice. The parent supplies no sufficient
condition at all; it restates one of the entries listed on the site as already known.

The conjunct of main that supplies the omitted clause is the SECOND conjunct below: uniform
convexity is a sufficient condition for a norm to be nice, with proof.

## What main states

NiceNorm E is the site's definition of a nice norm, for a real normed space: whenever f (x n) tends
to f l for every continuous linear functional f and the norms of x n tend to the norm of l, then the
norm of x n minus l tends to 0.

main is the conjunction of two statements.

1. The parent's own statement, word for word as statements/mo-503385.lean writes it: for every
   RCLike field and every inner product space over it (completeness not assumed), a weakly
   convergent sequence whose norms converge to the norm of the limit converges in norm. This
   conjunct is restored here because the parent is a correct, unflagged entry and this is a
   completing edition; it is proved in proofs/mo-503385-c2.lean, not assumed, and nothing about it
   is claimed as new by this worker. It is credited to @bry789123-star below, it is listed on the
   site itself as known from the source, and it is already in public Lean.
2. New content: every uniformly convex real normed space has a nice norm. This is the sufficient
   condition named in the first comment on the question and is the classical Radon-Riesz, also
   called Kadec-Klee, property of uniformly convex spaces. It covers conjunct 1 in the real case,
   since an inner product space is uniformly convex (Mathlib InnerProductSpace.toUniformConvexSpace)
   and is a strictly weaker hypothesis.

## Scope

Scope: main answers the site's What-counts-as-a-solution line by naming and proving one sufficient
condition for a norm to be nice, uniform convexity, in the exact sense the site defines, for real
scalars; that is conjunct 2, and it is the new content of this edition. Conjunct 1 is the parent's
statement word for word, kept as required of a completing edition, proved here and credited to the
parent and to the earlier public Lean; it is not new content and nothing in it is claimed as new.
main does NOT characterise nice norms: conjunct 2 is a sufficient condition only, and niceness does
not imply it (the same comment notes that the norm of the space of absolutely summable sequences is
nice by the Schur property although it is not even strictly convex). main also does not prove any
norm fails to be nice, so the site's second and third Known bullets, the sup norm on c_0 and the
renorming of an infinite-dimensional pre-Hilbert space, are not formalized; it does not treat nets
or filters rather than sequences; and conjunct 2 is stated for real scalars only (a complex normed
space is uniformly convex exactly when it is as a real space and every real-linear functional is
the real part of a complex-linear one, so the complex case reduces to it, but that reduction is not
formalized here).

## Earlier work

- Question: M. Gonzalez, MathOverflow 503385, 2 November 2025,
  https://mathoverflow.net/questions/503385
- The answer used for conjunct 2 is the comment by Teri, 2 November 2025 11:15 UTC, on that page:
  Uniformly convex norms are nice in your sense. Also the space of absolutely summable sequences
  with a norm equivalent to its usual one is nice because it has the Schur property. The latter fact
  shows that being nice does not imply the norm is strictly convex. This worker claims no part of
  the mathematics.
- Comments by ResearchMath (2 November 2025 11:33 UTC) and Dirk (2 November 2025 12:55 UTC) on the
  same page identify the property as the Radon-Riesz property and the Kadec-Klee property. The
  implication proved in conjunct 2, that uniform convexity gives it, is classical and standard in
  Banach space theory; there are no answers on the page.
- Conjunct 1 is due to the source itself (the site lists it as known, with its one-line proof idea)
  and, in Lean, to @bry789123-star, who wrote statements/mo-503385.lean, and to the author of
  proofs/mo-503385.lean on upstream main, whose argument is the same inner product expansion used
  here. The upstream pull request number of the parent was not looked up: per-id GitHub searches are
  barred for this wave, and a raw file fetch does not give it.
- Public Lean found: l-oksanen/autoip proves conjunct 1 in
  AutoIp/_part_1_funcanal/_ch_05_weak_convergence/_thm_radon_riesz/Spec.lean as
  TendstoWeakly.tendsto_of_tendsto_norm, by Tapio Helin and Lauri Oksanen. No public Lean proof of
  conjunct 2 was found by GitHub code searches, restricted to Lean, for UniformConvexSpace weak,
  RadonRiesz, radon_riesz, KadetsKlee and tendsto_of_tendsto_norm, run at 12:09 to 12:21 UTC on
  2027-01-01, nor in google-deepmind/formal-papers PaperLib, TauCetiProject/TauCeti,
  GurdjieffTrader/lean-aportes, primaryhosting/brockian-mathematics, NOELOO6/lean-conjecture-proofs,
  mhogrefe/azurite or cslib-community/cslib-frontier; the pinned Mathlib has no occurrence of
  Radon-Riesz or Kadec-Klee.
- This edition is a Lean formalization of published mathematics; nothing here is new mathematics.
-/

namespace OMA.S_mo_503385_c2

/-- The site's property: a norm is nice when every weakly convergent sequence whose norms converge
to the norm of the limit converges in norm. -/
def NiceNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (x : ℕ → E) (l : E),
    (∀ f : E →L[ℝ] ℝ, Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f l))) →
    Filter.Tendsto (fun n => ‖x n‖) Filter.atTop (nhds ‖l‖) →
    Filter.Tendsto (fun n => ‖x n - l‖) Filter.atTop (nhds 0)

theorem main :
    (∀ (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
      [InnerProductSpace 𝕜 E] (x : ℕ → E) (l : E),
      (∀ f : E →L[𝕜] 𝕜, Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f l))) →
      Filter.Tendsto (fun n => ‖x n‖) Filter.atTop (nhds ‖l‖) →
      Filter.Tendsto (fun n => ‖x n - l‖) Filter.atTop (nhds 0))
    ∧ (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E],
      NiceNorm E) := by
  sorry

end OMA.S_mo_503385_c2
