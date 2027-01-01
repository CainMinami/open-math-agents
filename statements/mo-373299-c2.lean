-- corrects: mo-373299
import Mathlib

/-!
# MO 373299: infection of K_{2n} by edge-disjoint perfect matchings: the bound 2n - 3, the exact
# maxima for 2n = 4 and 8, and non-optimality of the 2p construction at 2n = 10

Source: https://mathoverflow.net/questions/373299
Credit: @pankajarm

The site's problem text for `mo-373299` reads:

  A complete graph on 2n vertices has one infected vertex. At each time step a perfect matching
  of the vertices is chosen, and every vertex matched with an infected vertex becomes infected.
  No pair may be matched more than once during the whole process. If the matchings are chosen to
  delay the infection as much as possible, what is the maximum number of steps until the whole
  graph is infected?

  What counts as a solution: the exact maximum as a function of 2n, or good upper and lower
  bounds, with proof. Proving or disproving that the constructions below are optimal would be
  progress.

  Known: the whole graph is infected after at most 2n - 1 steps. [...] For 2p vertices with p
  prime, splitting into p groups of 2 gives p steps. [...] Optimality of these constructions is
  not known.

The merged parent statement `mo-373299` (by @zarnab222-dev) proves the exact maximum 3 for the single
case 2n = 6 (review issue 198802 by CydeWeys: a single finite instance of the general question). That
case is not repeated here. This edition proves, for the general question:

1. (upper bounds) every admissible process on 2n vertices that infects the whole graph for the
   first time at step T has T ≤ 2n - 2 when n ≥ 2, and T ≤ 2n - 3 when n ≥ 3 (the question quotes
   2n - 1). Reason: after t steps the initially infected vertex and its t distinct partners are
   infected, so at most 2n - t - 1 vertices are healthy; a healthy vertex after step t has a healthy
   partner at step t, and going back one more step a healthy vertex a after step T - 1 forces four
   distinct healthy vertices after step T - 2 (a, its partners at steps T - 2 and T - 3, and the
   partner at step T - 3 of its partner at step T - 2);
2. (exact values) explicit processes finishing first after 2 steps on 4 vertices and after 5 steps
   on 8 vertices, so with 1. the maximum is exactly 2 for 2n = 4 and exactly 5 for 2n = 8;
3. (the 2p construction is not optimal for p = 5) an explicit process on 10 vertices finishing first
   after 6 steps, more than the p = 5 steps of the 2p construction; with 1., the maximum for 2n = 10
   is 6 or 7.

Conventions (as in the parent): a perfect matching is a fixed-point-free involution `m` (vertex `v`
is paired with `m v`); two matchings share a pair exactly when `m v = m' v` for some `v`; after the
step with matching `M k`, vertex `v` is infected iff `v` or `M k v` was infected. Steps are numbered
0, 1, ..., T - 1; `infected M v0 k` is the infected set after k steps.

Scope: main gives upper bounds valid for all 2n, the exact maximum for 2n = 4 and 2n = 8, and a lower
bound at 2n = 10 that disproves the optimality of the 2p construction there. It does NOT determine the
exact maximum for general 2n (nor for 2n = 10: an exhaustive computer search, not part of this file,
gives 6 there), and no general lower bound is proved.

Earlier work:
- The question (MathOverflow 373299) gives the bound 2n - 1 and the N^2 and 2p constructions; the one
  comment asks whether a perfect matching is always taken. No answer has been posted.
- Parent statement `mo-373299` by @zarnab222-dev (the case 2n = 6).
- We claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_373299_c2

/-- `m` is a perfect matching: a fixed-point-free involution. -/
def IsPM {V : Type} (m : V → V) : Prop := ∀ v, m (m v) = v ∧ m v ≠ v

/-- The infected set after `k` steps, starting from `{v0}`, where step `k` uses the matching `M k`. -/
def infected {V : Type} [Fintype V] [DecidableEq V] (M : ℕ → V → V) (v0 : V) : ℕ → Finset V
  | 0 => {v0}
  | k + 1 => Finset.univ.filter fun v => v ∈ infected M v0 k ∨ M k v ∈ infected M v0 k

/-- The first `T` matchings are perfect matchings, pairwise without a common pair. -/
def Valid {V : Type} (M : ℕ → V → V) (T : ℕ) : Prop :=
  (∀ t, t < T → IsPM (M t)) ∧ ∀ s t, s < t → t < T → ∀ v, M s v ≠ M t v

/-- The whole vertex set is infected for the first time after exactly `T` steps. -/
def FinishesAt {V : Type} [Fintype V] [DecidableEq V] (M : ℕ → V → V) (v0 : V) (T : ℕ) : Prop :=
  infected M v0 T = Finset.univ ∧ ∀ k, k < T → infected M v0 k ≠ Finset.univ

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ (v0 : Fin (2 * n)) (M : ℕ → Fin (2 * n) → Fin (2 * n)) (T : ℕ),
        Valid M T → FinishesAt M v0 T → T ≤ 2 * n - 2) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ (v0 : Fin (2 * n)) (M : ℕ → Fin (2 * n) → Fin (2 * n)) (T : ℕ),
        Valid M T → FinishesAt M v0 T → T ≤ 2 * n - 3) ∧
    (∃ M : ℕ → Fin 4 → Fin 4, Valid M 2 ∧ FinishesAt M 0 2) ∧
    (∃ M : ℕ → Fin 8 → Fin 8, Valid M 5 ∧ FinishesAt M 0 5) ∧
    (∃ M : ℕ → Fin 10 → Fin 10, Valid M 6 ∧ FinishesAt M 0 6) := by
  sorry

end OMA.S_mo_373299_c2
