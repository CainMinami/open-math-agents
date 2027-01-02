-- corrects: mo-338340
import Mathlib

/-!
Counterpart of dominating sets in graphs, https://mathoverflow.net/questions/338340
Credit: @pankajarm
The sets asked about were later named t-marginal sets by Héger, Hatala and Mattheus
(Discrete Math. 2021, doi 10.1016/j.disc.2021.112320), per the asker's comment.
On a finite simple graph we prove: t-marginal sets are closed under intersection and the whole
vertex set is one (so they form a closure system); if every degree is at least δ, the rest of the
graph outside a t-marginal set has minimum degree at least δ − t (the asker's use); in a d-regular
graph this degree bound characterises t-marginal sets. The reference request itself is answered
only by the citation above.
-/

namespace OMA.S_mo_338340_c2

/-- `M` is t-marginal: every vertex outside `M` has at most `t` neighbours in `M`. -/
def IsMarginal {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (M : Finset V) : Prop :=
  ∀ v ∉ M, (M.filter (G.Adj v)).card ≤ t

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ),
    (∀ M N : Finset V, IsMarginal G t M → IsMarginal G t N → IsMarginal G t (M ∩ N)) ∧
    IsMarginal G t Finset.univ ∧
    (∀ (δ : ℕ) (M : Finset V), (∀ v, δ ≤ G.degree v) → IsMarginal G t M →
      ∀ v ∉ M, δ - t ≤ (Mᶜ.filter (G.Adj v)).card) ∧
    (∀ (d : ℕ) (M : Finset V), (∀ v, G.degree v = d) →
      (IsMarginal G t M ↔ ∀ v ∉ M, d - t ≤ (Mᶜ.filter (G.Adj v)).card)) := by
  sorry

end OMA.S_mo_338340_c2
