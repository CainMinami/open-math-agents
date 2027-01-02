-- corrects: arxiv-2212.00534
import Mathlib

/-!
On the geometry of uniform meandric systems, https://arxiv.org/abs/2212.00534
Credit: @Harry-Jing

What the source asks. J. Borga, E. Gwynne and M. Park conjecture that the uniform meandric system, seen as a
random planar map decorated by a path and by a collection of loops, converges to an independent triple formed by a
sqrt(2)-LQG sphere, an SLE_8 and a CLE_6 (the conjecture of Section 1.2), and likewise for the infinite-volume and half-plane
versions (the half-plane limit being a wedge with SLE_8 and a CLE_6). These scaling limit conjectures are open.

What this edition states: a PARTIAL answer (not the conjecture itself). It is the theorem of the same paper,
announced in its abstract among the rigorous results which are consistent with the conjecture: almost surely, the
uniform infinite half-plane meandric system (UIHPMS) has no infinite path, so that the decoration consists of loops
only, as it must if the limit is a CLE_6. The paper says: the answer should be no if the scaling limit conjecture is
true, and unlike in the whole-plane setting, we are able to prove this in the half-plane setting. The result is due
to Borga, Gwynne and Park (Theorem `thm-infinite-path-half`, Section 1.5, proved in Section 6).

What the earlier statement got wrong: it was Lemma 6.4 of the paper, a binomial estimate for the crossings of 1/2 by
a random walk bridge, which says nothing about meandric systems.

NOT covered: the convergence to LQG, SLE_8 and CLE_6 in any of the three settings; the absence of an infinite path in
the whole-plane system UIMS (a conjecture in the paper); the unique infinite path of the boundary-modified (pointed)
variant; the macroscopic loops in finite meandric systems; the size of the largest loop.

Conventions. The UIHPMS is defined by the first of the two equivalent definitions of the paper (the cutting
definition). The two independent two-sided simple random walks `L` and `R`, with `L_0 = R_0 = 0`, are built from
independent fair coins indexed by `ℤ × Bool`: the coin `(x, false)` is the step `L_x - L_{x-1}` and the coin
`(x, true)` is the step `R_x - R_{x-1}` (`true` = `+1`, `false` = `-1`). The vertex set is `ℤ`. The arcs above the
real line are those of `L`. The arcs below are those of `R`, except that the arcs which cross the vertical ray under
`1/2` (those joining some `x ≤ 0` to some `y ≥ 1`) are cut, and the unmatched ends, enumerated from left to right as
`(e_j)` with `e_0 ≤ 0 < e_1`, are rewired by joining `e_{2j-1}` to `e_{2j}` for every integer `j`. Such an
enumeration is unique, and it exists almost surely because `R` is recurrent (there are infinitely many ends on both
sides); on the null event where it does not exist no arc is added. An infinite path
is a sequence of pairwise distinct integers indexed by `ℕ` in which consecutive terms are joined by an arc; this
covers the bi-infinite paths of the paper, each of which contains such a sequence.
-/

namespace OMA.S_arxiv_2212_00534_c2

open MeasureTheory

/-- The law of a fair coin. -/
noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The probability measure: independent fair coins indexed by `ℤ × Bool`. -/
noncomputable def P : Measure (ℤ × Bool → Bool) := Measure.infinitePi (fun _ : ℤ × Bool => coin)

/-- The step attached to the outcome of a coin: `true` is `+1` and `false` is `-1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The two-sided walk started from `0` at time `0` whose step from time `x - 1` to time `x` is `sgn (s x)`. -/
noncomputable def walk (s : ℤ → Bool) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.Ioc 0 x, sgn (s i) - ∑ i ∈ Finset.Ioc x 0, sgn (s i)

/-- The walk `L`, which encodes the arcs above the real line. -/
noncomputable def L (ω : ℤ × Bool → Bool) : ℤ → ℤ := walk (fun x => ω (x, false))

/-- The walk `R`, which encodes the arcs below the real line. -/
noncomputable def R (ω : ℤ × Bool → Bool) : ℤ → ℤ := walk (fun x => ω (x, true))

/-- The arc diagram encoded by a walk `W`: for `x < y` there is an arc joining `x` and `y` if and only if
`W_{x-1} = W_y < min_{z ∈ [x, y-1]} W_z`. -/
def Arc (W : ℤ → ℤ) (x y : ℤ) : Prop :=
  x < y ∧ W (x - 1) = W y ∧ ∀ z, x ≤ z → z < y → W y < W z

/-- The unmatched ends: endpoints of the arcs of `W` which cross the vertical ray at `1/2`. -/
def cutEnds (W : ℤ → ℤ) : Set ℤ :=
  {z | ∃ x y, Arc W x y ∧ x ≤ 0 ∧ 0 < y ∧ (z = x ∨ z = y)}

/-- The new arcs: the unmatched ends are enumerated from left to right as `(e_j)`, with positive indices for the ends
on the right of `1/2` and non-positive indices for the ends on the left, and `e_{2j-1}` is joined to `e_{2j}`. -/
def Rewired (W : ℤ → ℤ) (x y : ℤ) : Prop :=
  ∃ e : ℤ → ℤ, StrictMono e ∧ Set.range e = cutEnds W ∧ e 0 ≤ 0 ∧ 0 < e 1 ∧
    ∃ j : ℤ, x = e (2 * j - 1) ∧ y = e (2 * j)

/-- The arcs of the uniform infinite half-plane meandric system: the arcs of `L` above the real line, and below the
real line the arcs of `R` which do not cross the ray at `1/2` together with the rewired arcs. -/
def HalfPlaneArc (ω : ℤ × Bool → Bool) (x y : ℤ) : Prop :=
  Arc (L ω) x y ∨ (Arc (R ω) x y ∧ ¬ (x ≤ 0 ∧ 0 < y)) ∨ Rewired (R ω) x y

/-- The uniform infinite half-plane meandric system, as a graph on `ℤ` whose edges are the arcs. -/
def UIHPMS (ω : ℤ × Bool → Bool) : SimpleGraph ℤ := SimpleGraph.fromRel (HalfPlaneArc ω)

/-- Almost surely, the uniform infinite half-plane meandric system has no infinite path. -/
theorem main : ∀ᵐ ω ∂P, ¬ ∃ γ : ℕ → ℤ, Function.Injective γ ∧ ∀ n, (UIHPMS ω).Adj (γ n) (γ (n + 1)) := by sorry

end OMA.S_arxiv_2212_00534_c2
