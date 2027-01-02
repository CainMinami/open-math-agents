-- corrects: arxiv-2101.00507
import Mathlib

/-!
# A K_s-saturated graph with few stars (the upper construction)

Source: https://arxiv.org/abs/2101.00507
Credit: @pankajarm; problem and paper by Beka Ergemlidze, Abhishek Methuku, Michael Tait, Craig Timmons.

This is a partial answer (an upper-bound construction): for `3 ≤ s ≤ n` the graph `satGraph n s`
on `Fin n`, the join of a clique on the first `s - 2` vertices with an independent set on the
other `n - s + 2`, is `K_s`-saturated, and for every `t` the sum over vertices `v` of
`choose (deg v) t` (the number of copies of the star `K_{1,t}` when `t ≥ 2`) equals
`(s - 2) * choose (n - 1) t + (n - s + 2) * choose (s - 2) t`. For `t = 2` this is the extremal
value of the paper's Theorem 1.2(ii). Lower bounds and the asymptotics for general `K_{a,b}` are
not covered.
-/

namespace OMA.S_arxiv_2101_00507_c2

open SimpleGraph

/-- `K_{s-2}` joined with an independent set: vertices `u ≠ v` are adjacent when one of them
is among the first `s - 2`. -/
def satGraph (n s : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (u.val < s - 2 ∨ v.val < s - 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n s : ℕ) : DecidableRel (satGraph n s).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val < s - 2 ∨ v.val < s - 2)))

/-- `G` is `K_s`-saturated: no `s`-clique, but adding any missing edge creates one. -/
def KSaturated {V : Type} (G : SimpleGraph V) (s : ℕ) : Prop :=
  G.CliqueFree s ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G ⊔ edge u v).CliqueFree s

theorem main : ∀ n s : ℕ, 3 ≤ s → s ≤ n →
    KSaturated (satGraph n s) s ∧
    ∀ t : ℕ, ∑ v, ((satGraph n s).degree v).choose t =
      (s - 2) * (n - 1).choose t + (n - s + 2) * (s - 2).choose t := by
  sorry

end OMA.S_arxiv_2101_00507_c2
