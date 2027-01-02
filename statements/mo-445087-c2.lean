-- corrects: mo-445087
import Mathlib

namespace OMA.S_mo_445087_c2

open Manifold Bundle
open scoped ContDiff unitInterval

noncomputable section

/-!
MathOverflow 445087, Johnson, Spin structures and quadratic forms on surfaces,
Theorem 1A, move (c), Case 2, Figure 4.

We state the local chain identity, so the exterior parts of the curves can be
arbitrary. Cut at the four ends of the band. The exterior arcs occur identically
on both sides and cancel mod 2. This treats both a merge and a split.

Use normalized singular cubical chains over F₂. We work modulo boundaries
before restricting to cycles, since an individual cut arc has endpoints.
Indexing formal generators by all functions avoids attaching continuity
proofs to every face. Only continuous squares and degenerate edges generate
relations, so this does not add relations between continuous paths.
-/

abbrev Chains (X : Type) := (I → X) →₀ ZMod 2

def gen {X : Type} (a : I → X) : Chains X := Finsupp.single a 1

def boundaries (X : Type) [TopologicalSpace X] : Submodule (ZMod 2) (Chains X) :=
  Submodule.span (ZMod 2)
    (Set.range (fun p : X => gen (fun _ => p)) ∪
      {c | ∃ H : I × I → X, Continuous H ∧
        c = (gen (fun t => H (0,t)) + gen (fun t => H (1,t))) -
            (gen (fun s => H (s,0)) + gen (fun s => H (s,1)))})

abbrev ModB (X : Type) [TopologicalSpace X] := Chains X ⧸ boundaries X

def edge {X : Type} [TopologicalSpace X] (a : I → X) : ModB X :=
  Submodule.Quotient.mk (gen a)

abbrev Plane := ℝ × ℝ

section Surface

variable (M : Type) [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]

abbrev UM := {v : TangentBundle 𝓘(ℝ, Plane) M // ‖v.2‖ = 1}


/-- A parametrized band neighborhood with its continuous normalized differential.
The value at a zero vector is immaterial. In these coordinates the core joins
the midpoints of the two horizontal edges. -/
structure BandChart where
  φ : Plane → M
  smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ
  embedding : Topology.IsOpenEmbedding φ
  regular : ∀ p, Function.Bijective (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ p)
  push : Plane → Plane → UM M
  continuous : ContinuousOn (fun z : Plane × Plane => push z.1 z.2) {z | z.2 ≠ 0}
  forward : ∀ p v, v ≠ 0 → ∃ r : ℝ, 0 < r ∧
    (push p v).val = ⟨φ p, r • mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) φ p v⟩

end Surface

/-- A regular embedded replacement arc across the strip.
The endpoint velocities match the two old edges. No monotonicity or
turning number is prescribed. -/
structure Bridge (p : Plane) (d : ℝ) where
  γ : ℝ → Plane
  smooth : ContDiff ℝ ∞ γ
  simple : Set.InjOn γ I
  regular : ∀ t : I, deriv γ t ≠ 0
  start : γ 0 = p
  finish : γ 1 = p + (0,d)
  initial : deriv γ 0 = (d,0)
  terminal : deriv γ 1 = (-d,0)
  strip : ∀ t : I, 0 ≤ d * ((γ t).2 - p.2) ∧ 0 ≤ d * (p.2 + d - (γ t).2)

variable {X : Type} [TopologicalSpace X]

/-- Lift of the straight arc p + t(d,0), with its constant coordinate velocity. -/
def old (L : Plane → Plane → X) (p : Plane) (d : ℝ) : ModB X :=
  edge (fun t => L (p + ((t : ℝ) * d, 0)) (d,0))

def lifted (L : Plane → Plane → X) {p : Plane} {d : ℝ} (a : Bridge p d) : ModB X :=
  edge (fun t => L (a.γ t) (deriv a.γ t))

def segmentVec (u v : Plane) (t : I) : Plane :=
  (1 - (t : ℝ)) • u + (t : ℝ) • v

/-- Two adjacent edges of the diamond of directions, radially projected
by the normalized differential at the origin. -/
def halfFiber (L : Plane → Plane → X) (d : ℝ) : ModB X :=
  edge (fun t => L 0 (segmentVec (d,0) (0,d) t)) +
  edge (fun t => L 0 (segmentVec (0,d) (-d,0) t))

/-- The full fiber over the first corner, traversed once. -/
def fiberZ (L : Plane → Plane → X) : ModB X := halfFiber L 1 + halfFiber L (-1)

/-- The two old antiparallel arcs are (0,0) → (1,0) and (1,1) → (0,1).
The new arcs connect (0,0) → (0,1) and (1,1) → (1,0). Thus for two
circles merged into one the formula reads [ũ] + [ṽ] = [t̃] + z.
Orientation of the ambient surface is unnecessary for this local identity. -/
theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M]
      [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
        (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)]
      (B : BandChart M) (x : Bridge (0,0) 1) (y : Bridge (1,1) (-1)),
      Disjoint (x.γ '' I) (y.γ '' I) →
      old B.push (0,0) 1 + old B.push (1,1) (-1) =
        lifted B.push x + lifted B.push y + fiberZ B.push := by sorry

end
end OMA.S_mo_445087_c2
