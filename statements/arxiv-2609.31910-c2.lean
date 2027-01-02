-- corrects: arxiv-2609.31910
import Mathlib

/-!
Valuations of rational expressions at every place, after Lemmas 2.5 and 2.6 of https://arxiv.org/abs/2609.31910
Credit: @pankajarm
Background result: auxiliary valuation facts for D. K. Angdinata, M. Melistas, Tamagawa numbers and torsion of elliptic curves over
function fields. No elliptic curve occurs in the statement. The divisibility theorems on Tamagawa numbers are not covered, and the
paper's Conjecture 1.5 on the leading coefficient of the L-function is not addressed.
Let `v` be a valuation on a field `F` that is trivial on a subfield `k`, and let `f ∈ F`. Valuations are written multiplicatively,
so the paper's `v(f) < 0` is `1 < v f`, and `v(f) > 0` is `v f < 1`.
1. If `1 < v f`, then `v (G(f) / H(f)) = (v f) ^ (deg G - deg H)` for nonzero `G, H ∈ k[X]` (Lemma 2.5 over `k`).
2. If `v f ≤ 1`, then either `v (G(f)) = 1` for every nonzero `G ∈ k[X]`, or there is exactly one monic irreducible `P ∈ k[X]` with
`v (P(f)) < 1`, and then `v (G(f)) = v (P(f)) ^ (multiplicity of P in G)` for every nonzero `G`.
3. Lemma 2.6, both assertions.
Part 2 is not part of those two lemmas; it treats the places that are not poles.
-/

namespace OMA.S_arxiv_2609_31910_c2

open Polynomial

theorem main : ∀ (k F Γ : Type) [Field k] [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) (_ : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (f : F),
    -- the place is a pole of `f`
    (1 < v f → ∀ G H : k[X], G ≠ 0 → H ≠ 0 →
      v (aeval f G / aeval f H) = v f ^ ((G.natDegree : ℤ) - H.natDegree)) ∧
    -- the place is not a pole of `f`
    (v f ≤ 1 →
      (∀ G : k[X], G ≠ 0 → v (aeval f G) = 1) ∨
      (∃! P : k[X], P.Monic ∧ Irreducible P ∧ v (aeval f P) < 1) ∧
        ∀ P : k[X], P.Monic → Irreducible P → v (aeval f P) < 1 →
          ∀ G : k[X], G ≠ 0 → v (aeval f G) = v (aeval f P) ^ multiplicity P G) ∧
    -- Lemma 2.6
    (∀ G : k[X], 0 < G.natDegree → v (aeval f G) < 1 →
      (∀ (ι : Type) [Fintype ι] (H : ι → k[X]) (Q R : k[X]),
        ∏ i, H i = Q * G + R → v (aeval f R) = 1 → ∀ i, v (aeval f (H i)) = 1) ∧
      (∀ n : k, G.eval n ≠ 0 → v (f - algebraMap k F n) = 1)) := by sorry

end OMA.S_arxiv_2609_31910_c2
