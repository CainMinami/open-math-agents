-- corrects: mo-322484-c2
import Mathlib

/-!
# Switching oriented paths in a graph

Source: https://mathoverflow.net/questions/322484

This statement builds on `mo-322484-c2` and removes an unnecessary restriction on
the path-selection rule. In `mo-322484-c2`, `IsPathRule` required the rule to
assign positive probability to the one-edge path `[u, v]` whenever `u → v` is an
edge, which excluded valid rules that always select a longer simple directed path
when one is available (such as longest-path rules or detour-preferring rules).
This correction drops that hypothesis so the theorem holds for every Markovian
path-selection rule supported on simple directed paths, and also asserts the
uniqueness and exact matrix formula for the stationary distribution.

Start with any orientation of a finite nonempty simple graph, for example a finite
part of the square grid. At each step draw an ordered pair uniformly from all
vertex pairs, independently of the past. If there is a directed path from the
first vertex to the second, record a success and reverse every edge on the
chosen path. Otherwise record a failure and leave the orientation unchanged.

A path is a nonempty list of distinct vertices, with each consecutive edge
directed forward. Diagonal pairs are included: their singleton paths count as
successes and reverse no edges. The same path-selection rule is used at every
step, conditional only on the current orientation and the drawn pair; it returns
`none` if and only if no directed path exists, and otherwise chooses a directed
simple path according to an arbitrary probability distribution.

For the static experiment, inclusion-exclusion on arc sets of simple paths gives
the exact probability that a uniformly random pair has a directed path in a
uniformly random orientation, with a compatible union of `k` arcs having weight
`2^(-k)`. For the dynamic experiment, for every valid path-selection rule, the
matrix `I - P + J` (with `P` the orientation transition matrix and `J` the
all-ones matrix) is invertible, there is a unique stationary distribution `π`
given by `(π e).toReal = ∑ d, (I - P + J)⁻¹ d e`, and from every initial
orientation both the step-`n` success probability and the almost-sure empirical
success frequency converge to `∑ d, ((I - P + J)⁻¹ r) d`, where `r` is the vector
of reachable-pair fractions.
-/

namespace OMA.S_mo_322484_c3

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

variable {V : Type}

abbrev Orientation (G : SimpleGraph V) :=
  {d : Digraph V // ∀ u v,
    (G.Adj u v ↔ d.Adj u v ∨ d.Adj v u) ∧ ¬ (d.Adj u v ∧ d.Adj v u)}

def IsDirectedPath {G : SimpleGraph V} (d : Orientation G)
    (ab : V × V) (p : List V) : Prop :=
  p.head? = some ab.1 ∧ p.getLast? = some ab.2 ∧ p.Nodup ∧ p.IsChain d.val.Adj

abbrev PathRule (G : SimpleGraph V) :=
  Orientation G → V × V → PMF (Option (List V))

def IsPathRule {G : SimpleGraph V} (q : PathRule G) : Prop :=
  ∀ d ab p, q d ab p ≠ 0 →
    match p with
    | none => ¬ ∃ l, IsDirectedPath d ab l
    | some l => IsDirectedPath d ab l

noncomputable def reversePath {G : SimpleGraph V} (d : Orientation G)
    (p : List V) : Orientation G := by
  classical
  let uses : V → V → Prop := fun u v =>
    (u, v) ∈ p.zip p.tail ∨ (v, u) ∈ p.zip p.tail
  refine ⟨{ Adj := fun u v => if uses u v then d.val.Adj v u else d.val.Adj u v }, ?_⟩
  intro u v
  by_cases h : uses u v
  · have hr : uses v u := Or.elim h Or.inr Or.inl
    simpa only [if_pos h, if_pos hr, or_comm, and_comm] using d.property u v
  · have hr : ¬ uses v u := fun hv => h (Or.elim hv Or.inr Or.inl)
    simpa only [if_neg h, if_neg hr] using d.property u v

noncomputable def step [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (q : PathRule G) (d : Orientation G) : PMF (Orientation G × Bool) :=
  (PMF.uniformOfFintype (V × V)).bind fun ab =>
    (q d ab).map fun
      | none => (d, false)
      | some p => (reversePath d p, true)

noncomputable def transition [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (q : PathRule G) : Matrix (Orientation G) (Orientation G) ℝ≥0∞ :=
  fun d e => step q d (e, false) + step q d (e, true)

def Stationary [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (q : PathRule G) (π : PMF (Orientation G)) : Prop :=
  ∀ e, (∑' d : Orientation G, π d * transition q d e) = π e

noncomputable def reachRate [Fintype V] {G : SimpleGraph V} (d : Orientation G) : ℝ :=
  (({ab : V × V | ∃ p, IsDirectedPath d ab p}).ncard : ℝ) /
    (Fintype.card (V × V) : ℝ)

abbrev Tape (G : SimpleGraph V) :=
  (ℕ × Orientation G) → Orientation G × Bool

abbrev tapeSpace (G : SimpleGraph V) : MeasurableSpace (Tape G) :=
  @MeasurableSpace.pi (ℕ × Orientation G) (fun _ => Orientation G × Bool)
    (fun _ => ⊤)

noncomputable def tapeLaw [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (q : PathRule G) : @Measure (Tape G) (tapeSpace G) := by
  letI : MeasurableSpace (Orientation G × Bool) := ⊤
  exact Measure.infinitePi (fun i : ℕ × Orientation G => (step q i.2).toMeasure)

def state {G : SimpleGraph V} (d : Orientation G) (ω : Tape G) : ℕ → Orientation G
  | 0 => d
  | n + 1 => (ω (n, state d ω n)).1

def success {G : SimpleGraph V} (d : Orientation G) (ω : Tape G) (n : ℕ) : Bool :=
  (ω (n, state d ω n)).2

noncomputable section
open Classical

def pathSets [Fintype V] (ab : V × V) : List (Finset (V × V)) :=
  (Finset.univ.filter fun s : Finset (V × V) =>
    ∃ p : List V, p.head? = some ab.1 ∧ p.getLast? = some ab.2 ∧
      p.Nodup ∧ (p.zip p.tail).toFinset = s).toList

def weight (G : SimpleGraph V) (s : Finset (V × V)) : ℝ :=
  if ∀ z ∈ s, G.Adj z.1 z.2 ∧ z.swap ∉ s then (1/2 : ℝ)^s.card else 0

def unionProb (G : SimpleGraph V) (s : Finset (V × V)) :
    List (Finset (V × V)) → ℝ
  | [] => 0
  | t :: ts => weight G (s ∪ t) + unionProb G s ts - unionProb G (s ∪ t) ts

def system [Fintype V] [Nonempty V] {G : SimpleGraph V} (q : PathRule G) :
    Matrix (Orientation G) (Orientation G) ℝ :=
  fun d e => (if d = e then 1 else 0) - (transition q d e).toReal + 1

def limitRate [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [Fintype (Orientation G)] (q : PathRule G) : ℝ :=
  ∑ d, (((system q)⁻¹).mulVec reachRate) d

theorem main :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    letI : MeasurableSpace (Tape G) := tapeSpace G
    ((({x : Orientation G × (V × V) | ∃ p, IsDirectedPath x.1 x.2 p}).ncard : ℝ) /
        (Nat.card (Orientation G × (V × V)) : ℝ) =
      (∑ ab : V × V, unionProb G ∅ (pathSets ab)) / (Fintype.card (V × V) : ℝ)) ∧
    (∀ [Fintype (Orientation G)] (q : PathRule G), IsPathRule q →
      IsUnit (system q).det ∧
      (∃! π : PMF (Orientation G), Stationary q π) ∧
      (∀ π : PMF (Orientation G), Stationary q π →
        ∀ e : Orientation G, (π e).toReal = ∑ d : Orientation G, (system q)⁻¹ d e) ∧
      ∀ d : Orientation G,
        Tendsto (fun n : ℕ => ((tapeLaw q) {ω | success d ω n = true}).toReal)
          atTop (𝓝 (limitRate q)) ∧
        (∀ᵐ ω ∂(tapeLaw q),
          Tendsto (fun n : ℕ =>
            (∑ i ∈ Finset.range n, if success d ω i = true then (1 : ℝ) else 0) /
              (n : ℝ)) atTop (𝓝 (limitRate q)))) := by sorry
end
end OMA.S_mo_322484_c3
