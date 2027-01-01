-- corrects: arxiv-2609.32065
import Mathlib

/-!
# The algebraic identities behind Voloch's Lemma 3.3 (isogenous Pryms in Mestre's family)

Source: https://arxiv.org/abs/2609.32065 (José Felipe Voloch, Recovering curves from isogeny
classes of Prym varieties, 2026)
Credit: @pankajarm

The site asks for the source's conjecture (Conjecture 2.1: curves are recovered, up to
isomorphism, from the isogeny classes of the Jacobians of their finite étale covers, compatibly
with the Galois action) to be stated and proved. Motivated by it, the source builds pairs of curves
with isogenous Jacobians and many isogenous Pryms from Mestre's pairs
`C : y² = (x - v)(vx - 1) ∏ (x² - a_i)` and `C' : y² = (x - v)(vx - (-1)^g) ∏ (x² - T(a_i))`, with
`T(a) = (v²a - 1)/(a - v²)` and `R(a) = 1/a`. The double cover of `C` (of `C'`) attached to a set
`S` of the `a_i` is `z² = k_S(x)` with `k_S = ∏_{a ∈ S} (x² - a)` (with `k'_S = ∏_{a ∈ S} (x² - T(a))`).
This edition proves, over every field `K` and for every `v` with `v⁴ ≠ 1`, the algebraic part of
the source's Lemma 3.3:

1. `T` is an involution off `v²`: for `a ≠ v²`, `T(a) ≠ v²` and `T(T(a)) = a`.
2. `R` and `T` commute: `R(T(a)) = T(R(a))` for `a ≠ 0`.
3. If `S` is a finite set of elements `≠ v²` with `T(S) = S`, then `k'_S = k_S`.
4. If `S` is a finite set of elements `≠ 0, v²` with `R(T(S)) = S`, then
   `x^(2|S|) k_S(1/x) = (∏_{a ∈ S} (-a)) k'_S(x)` (the polynomial `reflect (2|S|) k_S`), so the curves
   `y² = k_S(x)` and `y² = k'_S(x)` correspond under `x ↦ 1/x` and a rescaling of `y`.

This is a background result, not the conjecture: Conjecture 2.1 is not covered, and no curve,
cover, Jacobian, Prym variety or isogeny is formalized. Mestre's theorem (the Jacobians in his
pairs are isogenous), which the source's Lemma 3.3 also uses, is not proved here.

Earlier edition. The merged statement arxiv-2609.32065 on upstream main states the
inclusion-exclusion count `2·4^r - 2^r - 1` behind the source's Corollary 3.4; its merged proof is
by Jacob Gadikian (upstream pull request 186941, a batch of 3 December 2026). The review of
13 December 2026 flagged it as a finite count, not the recovery conjecture. This edition does not
restate it.

Earlier work. Lemma 3.3 and its proof sketch (which says these identities are immediate checks)
are Voloch's; Mestre's pairs are from J.-F. Mestre, A generalization of a construction of
Richelot, J. Algebraic Geom. 22 (2013). I found no Lean formalization of these identities in the
upstream statements, chalu72's branches or the PythonProgrammer77 research list (1 January 2027);
GitHub code search was not run (rationed by project rule).
-/

namespace OMA.S_arxiv_2609_32065_c2

open Polynomial

/-- `T(a) = (v²a - 1)/(a - v²)`. -/
noncomputable def T {K : Type} [Field K] (v a : K) : K := (v ^ 2 * a - 1) / (a - v ^ 2)

/-- `R(a) = 1/a`. -/
noncomputable def R {K : Type} [Field K] (a : K) : K := a⁻¹

/-- `k_S(x) = ∏_{a ∈ S} (x² - a)`. -/
noncomputable def kS {K : Type} [Field K] (S : Finset K) : K[X] := ∏ a ∈ S, (X ^ 2 - C a)

/-- `k'_S(x) = ∏_{a ∈ S} (x² - T(a))`. -/
noncomputable def kS' {K : Type} [Field K] (v : K) (S : Finset K) : K[X] :=
  ∏ a ∈ S, (X ^ 2 - C (T v a))

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] (v : K), v ^ 4 ≠ 1 →
    (∀ a : K, a ≠ v ^ 2 → T v a ≠ v ^ 2 ∧ T v (T v a) = a) ∧
    (∀ a : K, a ≠ 0 → R (T v a) = T v (R a)) ∧
    (∀ S : Finset K, (∀ a ∈ S, a ≠ v ^ 2) → S.image (T v) = S → kS' v S = kS S) ∧
    (∀ S : Finset K, (∀ a ∈ S, a ≠ 0 ∧ a ≠ v ^ 2) → S.image (fun a => R (T v a)) = S →
      reflect (2 * S.card) (kS S) = C (∏ a ∈ S, (-a)) * kS' v S) := by sorry

end OMA.S_arxiv_2609_32065_c2
