-- corrects: mo-334579-c2
import Mathlib

/-!
# Time of contact between a unit sphere and a triangle with moving vertices

Source: https://mathoverflow.net/questions/334579

The source question asks how to determine, or approximate by a non-analytical
method (avoiding the degree 4 edge and degree 6 face polynomials), the time of
first contact in `ℝ³` between the fixed unit sphere `{x : ‖x‖ = 1}` centered at
the origin and a triangle whose three vertices follow independent linear motion
for `t ∈ [0, 1]`, touching on a vertex, an edge, or the face of the triangle.
It also asks whether an analytical method exists and whether further
constraining the triangle's motion simplifies the solution.

What was missing in `mo-334579-c2`:
* `mo-334579-c2` defined contact against the closed unit ball (`‖x‖ ≤ 1`),
  which agrees with unit-sphere surface contact (`‖x‖ = 1`) only when the
  triangle starts outside the ball, and reports immediate contact at `t = 0`
  when the triangle starts strictly inside the open unit ball.
* `mo-334579-c2` did not address the further-constraints question (how
  constraining the triangle's motion simplifies the problem analytically).

This edition reuses and extends the conservative-advancement framework of
`mo-334579-c2` to answer the full question in three parts:

1. **Non-analytical conservative advancement for exact unit-sphere contact in
   full generality** (arbitrary independent linear vertex motion, starting
   outside, inside, or already intersecting the unit sphere). Because the
   triangle `T(t)` is compact and convex, its exact Euclidean distance to the
   unit sphere `S² = {x : ‖x‖ = 1}` is
   `sphereDist(t) = max 0 (max (centerDist(t) - 1) (1 - maxVertexNorm(t)))`,
   where `centerDist(t)` is the static distance from the origin to `T(t)` and
   `maxVertexNorm(t)` is the maximum norm of the three vertices. Using the
   sharper vertex-speed bound `L ≥ max(‖a1 - a0‖, ‖b1 - b0‖, ‖c1 - c0‖)`, the
   conservative advancement iterates `t₀ = 0`,
   `t_{n+1} = min 1 (t_n + sphereDist(t_n) / L)` require only static distance
   evaluations (no polynomials), are nondecreasing and conservative (no missed
   surface contact), converge to the exact first surface contact time `T`
   whenever contact occurs (agreeing with closed-ball first contact when
   starting outside and touching from inside when starting inside), and certify
   non-contact in finitely many steps (`t_n = 1` with `0 < sphereDist(1)`).

2. **Exact analytical vertex reduction when starting strictly inside the open
   unit ball** (`maxVertexNorm(0) < 1`): even for arbitrary independent linear
   vertex motion, the first surface contact must occur at a vertex, so contact
   on `[0, 1]` and the exact first contact time are determined by at most 3
   closed-form quadratic vertex roots (`innerCandidates`).

3. **Exact analytical simplification under constrained motion (pure
   translation)**: when all three vertices share a constant velocity vector `v`
   (`a1 = a0 + v`, `b1 = b0 + v`, `c1 = c0 + v`), the edge and face normal
   directions are time-independent, so the degree 4 edge equations reduce to
   degree 2 (quadratic) and the degree 6 face equation reduces to degree 1
   (linear). When starting outside the unit ball (`1 < centerDist(0)`), exact
   contact on `[0, 1]` and the exact first contact time are given by the
   minimum of at most 7 closed-form candidates (`transCandidates`: 3 quadratic
   vertex roots, 3 quadratic edge roots, and 1 linear face root). Together with
   Part 2 (starting inside) and `t = 0` (starting on the sphere), pure
   translation admits a complete closed-form analytical solution of degree at
   most 2 for every initial configuration.
-/

namespace OMA.S_mo_334579_c3

open Filter Topology
open scoped Classical

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point moving linearly from `a` (time `0`) to `b` (time `1`). -/
def move (a b : E) (t : ℝ) : E := a + t • (b - a)

/-- The point of the moving triangle with barycentric weights `(1 - u - v, u, v)`. -/
def triangle (a0 a1 b0 b1 c0 c1 : E) (t u v : ℝ) : E :=
  (1 - u - v) • move a0 a1 t + u • move b0 b1 t + v • move c0 c1 t

/-- Barycentric parameter domain `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`. -/
def simplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The full (closed, filled) triangle at time `t` (vertices, edges, and face). -/
def triSet (a0 a1 b0 b1 c0 c1 : E) (t : ℝ) : Set E :=
  (fun p : ℝ × ℝ => triangle a0 a1 b0 b1 c0 c1 t p.1 p.2) '' simplex

/-- Maximum vertex speed; it bounds the speed of every point of the triangle. -/
noncomputable def maxSpeed (a0 a1 b0 b1 c0 c1 : E) : ℝ :=
  max ‖a1 - a0‖ (max ‖b1 - b0‖ ‖c1 - c0‖)

/-- Distance from the origin to the static triangle at time `t`. -/
noncomputable def centerDist (a0 a1 b0 b1 c0 c1 : E) (t : ℝ) : ℝ :=
  Metric.infDist (0 : E) (triSet a0 a1 b0 b1 c0 c1 t)

/-- Maximum distance from the origin to a vertex (hence to any point) of the triangle at time `t`. -/
noncomputable def maxVertexNorm (a0 a1 b0 b1 c0 c1 : E) (t : ℝ) : ℝ :=
  max ‖move a0 a1 t‖ (max ‖move b0 b1 t‖ ‖move c0 c1 t‖)

/-- Exact distance from the static triangle at time `t` to the unit sphere `{x : E | ‖x‖ = 1}`. -/
noncomputable def sphereDist (a0 a1 b0 b1 c0 c1 : E) (t : ℝ) : ℝ :=
  max 0 (max (centerDist a0 a1 b0 b1 c0 c1 t - 1) (1 - maxVertexNorm a0 a1 b0 b1 c0 c1 t))

/-- Contact with the unit sphere surface `{x : E | ‖x‖ = 1}` at time `t`. -/
def SphereContact (a0 a1 b0 b1 c0 c1 : E) (t : ℝ) : Prop :=
  ∃ x ∈ triSet a0 a1 b0 b1 c0 c1 t, ‖x‖ = 1

/-- Conservative advancement iterates for unit-sphere contact with speed bound `L`. -/
noncomputable def advance (a0 a1 b0 b1 c0 c1 : E) (L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => min 1 (advance a0 a1 b0 b1 c0 c1 L n +
      sphereDist a0 a1 b0 b1 c0 c1 (advance a0 a1 b0 b1 c0 c1 L n) / L)

/-- Standard 3D cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (x y : E) : E :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp y))

/-- Closed-form quadratic root for a linearly moving vertex `p0 + t • (p1 - p0)`
    reaching the unit sphere from inside the open unit ball. -/
noncomputable def innerVertexCandidate (p0 p1 : E) : Finset ℝ :=
  let w := p1 - p0
  let a := ‖w‖ ^ 2
  let b := inner ℝ p0 w
  let c := ‖p0‖ ^ 2 - 1
  let disc := b ^ 2 - a * c
  if a > 0 ∧ 0 ≤ disc then
    let t := (-b + Real.sqrt disc) / a
    if 0 ≤ t ∧ t ≤ 1 then {t} else ∅
  else ∅

/-- At most 3 closed-form quadratic vertex candidates when starting strictly inside the unit ball. -/
noncomputable def innerCandidates (a0 a1 b0 b1 c0 c1 : E) : Finset ℝ :=
  innerVertexCandidate a0 a1 ∪ innerVertexCandidate b0 b1 ∪ innerVertexCandidate c0 c1

/-- Closed-form quadratic root for a translating vertex `p + t • v` reaching the unit sphere
    from outside the closed unit ball. -/
noncomputable def outerVertexCandidate (p v : E) : Finset ℝ :=
  let a := ‖v‖ ^ 2
  let b := inner ℝ p v
  let c := ‖p‖ ^ 2 - 1
  let disc := b ^ 2 - a * c
  if a > 0 ∧ 0 ≤ disc then
    let t := (-b - Real.sqrt disc) / a
    if 0 ≤ t ∧ t ≤ 1 then {t} else ∅
  else ∅

/-- Closed-form quadratic root (degree 2 instead of degree 4) for a rigidly translating edge
    `[p, q] + t • v` touching the unit sphere. -/
noncomputable def edgeCandidate (p q v : E) : Finset ℝ :=
  let e := q - p
  let ee := ‖e‖ ^ 2
  if ee > 0 then
    let pPerp := p - (inner ℝ p e / ee) • e
    let vPerp := v - (inner ℝ v e / ee) • e
    let a := ‖vPerp‖ ^ 2
    let b := inner ℝ pPerp vPerp
    let c := ‖pPerp‖ ^ 2 - 1
    let disc := b ^ 2 - a * c
    if a > 0 ∧ 0 ≤ disc then
      let t := (-b - Real.sqrt disc) / a
      let s := -(inner ℝ (p + t • v) e) / ee
      if 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 then {t} else ∅
    else ∅
  else ∅

/-- Closed-form linear root (degree 1 instead of degree 6) for the plane of a rigidly translating
    triangle `(a0, b0, c0) + t • v` touching the unit sphere on its face. -/
noncomputable def faceCandidate (a0 b0 c0 v : E) : Finset ℝ :=
  let e1 := b0 - a0
  let e2 := c0 - a0
  let n := cross3 e1 e2
  let nn := ‖n‖ ^ 2
  let vn := inner ℝ v n
  if nn > 0 ∧ vn ≠ 0 then
    let t := min ((‖n‖ - inner ℝ a0 n) / vn) ((-‖n‖ - inner ℝ a0 n) / vn)
    let h := inner ℝ (a0 + t • v) n
    let xPlane := (h / nn) • n
    let d := xPlane - t • v - a0
    let u := inner ℝ (cross3 d e2) n / nn
    let w := inner ℝ (cross3 e1 d) n / nn
    if 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ 0 ≤ w ∧ u + w ≤ 1 then {t} else ∅
  else ∅

/-- At most 7 closed-form candidates (3 quadratic vertex, 3 quadratic edge, 1 linear face)
    for a rigidly translating triangle starting outside the closed unit ball. -/
noncomputable def transCandidates (a0 b0 c0 v : E) : Finset ℝ :=
  outerVertexCandidate a0 v ∪ outerVertexCandidate b0 v ∪ outerVertexCandidate c0 v ∪
  edgeCandidate a0 b0 v ∪ edgeCandidate b0 c0 v ∪ edgeCandidate c0 a0 v ∪
  faceCandidate a0 b0 c0 v

theorem main :
    (∀ (a0 a1 b0 b1 c0 c1 : E) (L : ℝ), 0 < L → maxSpeed a0 a1 b0 b1 c0 c1 ≤ L →
      (∀ t : ℝ,
        (∀ x ∈ triSet a0 a1 b0 b1 c0 c1 t, sphereDist a0 a1 b0 b1 c0 c1 t ≤ |‖x‖ - 1|) ∧
        (∃ x ∈ triSet a0 a1 b0 b1 c0 c1 t, sphereDist a0 a1 b0 b1 c0 c1 t = |‖x‖ - 1|)) ∧
      (∀ n : ℕ, 0 ≤ advance a0 a1 b0 b1 c0 c1 L n ∧
          advance a0 a1 b0 b1 c0 c1 L n ≤ advance a0 a1 b0 b1 c0 c1 L (n + 1) ∧
          advance a0 a1 b0 b1 c0 c1 L (n + 1) ≤ 1) ∧
      (∀ (n : ℕ) (s : ℝ), 0 ≤ s → s < advance a0 a1 b0 b1 c0 c1 L n →
          ¬ SphereContact a0 a1 b0 b1 c0 c1 s) ∧
      ((∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 s) →
        ∃ T : ℝ, 0 ≤ T ∧ T ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 T ∧
          (∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 a1 b0 b1 c0 c1 s) ∧
          Tendsto (advance a0 a1 b0 b1 c0 c1 L) atTop (𝓝 T) ∧
          (1 < centerDist a0 a1 b0 b1 c0 c1 0 →
            (∀ s : ℝ, 0 ≤ s → s < T → ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 s, 1 < ‖y‖) ∧
            ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 T, 1 ≤ ‖y‖) ∧
          (maxVertexNorm a0 a1 b0 b1 c0 c1 0 < 1 →
            (∀ s : ℝ, 0 ≤ s → s < T → ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 s, ‖y‖ < 1) ∧
            ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 T, ‖y‖ ≤ 1)) ∧
      ((¬ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 s) ↔
        ∃ n : ℕ, advance a0 a1 b0 b1 c0 c1 L n = 1 ∧
          0 < sphereDist a0 a1 b0 b1 c0 c1 1)) ∧
    (∀ (a0 a1 b0 b1 c0 c1 : E), maxVertexNorm a0 a1 b0 b1 c0 c1 0 < 1 →
      (innerCandidates a0 a1 b0 b1 c0 c1).card ≤ 3 ∧
      (∀ t ∈ innerCandidates a0 a1 b0 b1 c0 c1,
        0 ≤ t ∧ t ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 t) ∧
      ((∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 a1 b0 b1 c0 c1 s) ↔
        (innerCandidates a0 a1 b0 b1 c0 c1).Nonempty) ∧
      (∀ T : ℝ, 0 ≤ T → T ≤ 1 → SphereContact a0 a1 b0 b1 c0 c1 T →
        (∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 a1 b0 b1 c0 c1 s) →
        T ∈ innerCandidates a0 a1 b0 b1 c0 c1 ∧
        ∀ t ∈ innerCandidates a0 a1 b0 b1 c0 c1, T ≤ t)) ∧
    (∀ (a0 b0 c0 v : E), 1 < centerDist a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) 0 →
      (transCandidates a0 b0 c0 v).card ≤ 7 ∧
      (∀ t ∈ transCandidates a0 b0 c0 v,
        0 ≤ t ∧ t ≤ 1 ∧ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) t) ∧
      ((∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) s) ↔
        (transCandidates a0 b0 c0 v).Nonempty) ∧
      (∀ T : ℝ, 0 ≤ T → T ≤ 1 → SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) T →
        (∀ s : ℝ, 0 ≤ s → s < T → ¬ SphereContact a0 (a0 + v) b0 (b0 + v) c0 (c0 + v) s) →
        T ∈ transCandidates a0 b0 c0 v ∧
        ∀ t ∈ transCandidates a0 b0 c0 v, T ≤ t)) := by
  sorry

end OMA.S_mo_334579_c3
