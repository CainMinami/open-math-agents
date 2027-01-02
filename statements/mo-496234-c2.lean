-- corrects: mo-496234
import Mathlib

/-!
Spaces of Lipschitz functions, https://mathoverflow.net/questions/496234
Credit: @pankajarm
This concerns the first question only: topologies on spaces of Lipschitz maps with Baire closed subspaces and continuous
composition. Proved, with `C(X, Y)` carrying the supremum metric: (1) for compact metric `X, Y` and a fixed constant `K`,
the space of `K`-Lipschitz maps is compact and each of its closed subsets is a Baire space; (2) composition of a
`K`-Lipschitz and an `L`-Lipschitz map is jointly continuous into the `L K`-Lipschitz maps; (3) without a bound on the
constant this fails: the space of all Lipschitz maps of `[0,1]` to itself is not Baire in the supremum metric; (4) for the
Lipschitz norm, composition on `[0,1]` is not continuous: for some Lipschitz `f, g` there are Lipschitz `h` with `h - g`
a constant as small as we like while `f ∘ h - f ∘ g` has Lipschitz constant at least `1`.
This is a partial answer: it examines these two natural topologies and does not decide whether another useful one exists
(the discrete topology satisfies the stated demands trivially). The Banach manifold question and Rademacher's theorem on
manifolds are not treated. The failure in (4) is the one predicted by the asker, Philip Boyland, in a comment.
-/

namespace OMA.S_mo_496234_c2

/-- The maps with Lipschitz constant `K`, inside `C(X, Y)`. -/
def LipK (K : NNReal) (X Y : Type) [MetricSpace X] [MetricSpace Y] : Set C(X, Y) :=
  {f | LipschitzWith K f}

/-- All Lipschitz maps, inside `C(X, Y)`. -/
def Lip (X Y : Type) [MetricSpace X] [MetricSpace Y] : Set C(X, Y) :=
  {f | ∃ K : NNReal, LipschitzWith K f}

theorem main :
    (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] (K : NNReal),
      IsCompact (LipK K X Y) ∧ ∀ F : Set (LipK K X Y), IsClosed F → BaireSpace F) ∧
    (∀ (X Y Z : Type) [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [CompactSpace X] [CompactSpace Y]
      [CompactSpace Z] (K L : NNReal), ∃ c : LipK L Y Z × LipK K X Y → LipK (L * K) X Z,
        Continuous c ∧ ∀ p x, (c p : C(X, Z)) x = (p.1 : C(Y, Z)) ((p.2 : C(X, Y)) x)) ∧
    ¬ BaireSpace (Lip unitInterval unitInterval) ∧
    (∃ f ∈ Lip unitInterval unitInterval, ∃ g ∈ Lip unitInterval unitInterval, ∀ ε : ℝ, 0 < ε →
      ∃ h ∈ Lip unitInterval unitInterval, (∃ t : ℝ, |t| < ε ∧ ∀ x, (h x : ℝ) - g x = t) ∧
        ∀ K : NNReal, LipschitzWith K (fun x => (f (h x) : ℝ) - f (g x)) → 1 ≤ K) := by sorry

end OMA.S_mo_496234_c2
