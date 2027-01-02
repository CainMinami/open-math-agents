-- corrects: mo-331760-c2
import Mathlib

/-!
MathOverflow 331760 (https://mathoverflow.net/questions/331760):
Proving coincidence in Euclidean geometry by using finitely many constellations.

The earlier edition `mo-331760-c2` only refuted the arbitrary-test-set polynomial
analogy for a two-program order-based circle-line intersection rule, leaving open
general bounded-step straightedge-and-compass constructions, purely algebraic
(branch-free) constructions, structured finite test sets such as 2D grids or a
single generic constellation, and specially designed finite test sets for
arbitrary bounded-step constructions.

Here we formalize general `k`-step Euclidean straightedge-and-compass programs
starting from three noncollinear points `A, B, C` in `ℝ²`, supporting lines,
circles, line-line intersections, branch-free other-intersections of a line and
circle or two circles through a known common point, and branched (order- or
orientation-selected) line-circle and circle-circle intersections. Every
construction step is equivariant under all Euclidean similarities (including
reflections). The main theorem gives the complete answer across all regimes:
1. Arbitrary pairwise nonsimilar test sets fail even for branch-free (purely
   algebraic, rational) constructions of length `≥ 3`, because arbitrarily many
   pairwise nonsimilar triangles can lie on the 1-dimensional isosceles curve.
2. For branch-free constructions of lengths `k` and `l`, any sufficiently large
   `d × d` grid of normalized noncollinear triangles suffices to test global
   coincidence wherever both constructions are defined.
3. Moreover, a single generic triangle suffices simultaneously for all
   branch-free constructions of arbitrary step counts.
4. Once branched circle-line intersections are allowed, not even arbitrary
   `d × d` grids of pairwise nonsimilar triangles suffice (generalizing the
   order-based circle-line counterexample of `mo-331760-c2`).
5. Nevertheless, for all step bounds `k` and `l`, there exists a specially
   designed finite set of pairwise nonsimilar triangles that tests both exact
   and partial coincidence for all straightedge-and-compass constructions of
   lengths at most `k` and `l`, even with branching.
-/

namespace OMA.S_mo_331760_c3

abbrev Point := ℝ × ℝ

structure Triangle where
  a : Point
  b : Point
  c : Point
  noncollinear : (b.1 - a.1) * (c.2 - a.2) ≠ (b.2 - a.2) * (c.1 - a.1)

def sqDist (p q : Point) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def Similar (T U : Triangle) : Prop :=
  ∃ s : ℝ, 0 < s ∧ sqDist T.a T.b = s * sqDist U.a U.b ∧
    sqDist T.a T.c = s * sqDist U.a U.c ∧ sqDist T.b T.c = s * sqDist U.b U.c

def normTri (x y : ℝ) (hy : y ≠ 0) : Triangle :=
  ⟨(0, 0), (1, 0), (x, y), by simp [hy]⟩

def onLine (p : Point) (l : Point × Point) : Prop :=
  (p.1 - l.1.1) * (l.2.2 - l.1.2) = (p.2 - l.1.2) * (l.2.1 - l.1.1)

def onCircle (p : Point) (c : Point × Point) : Prop :=
  sqDist p c.1 = sqDist c.2 c.1

noncomputable def orient (T : Triangle) : ℝ :=
  open Classical in
  if 0 < (T.b.1 - T.a.1) * (T.c.2 - T.a.2) - (T.b.2 - T.a.2) * (T.c.1 - T.a.1)
  then 1 else -1

inductive Step (n : ℕ) where
  | addLine (i j : Fin (n + 3))
  | addCircle (center through : Fin (n + 3))
  | interLL (l1 l2 : Fin n)
  | interLCOther (l c : Fin n) (known : Fin (n + 3))
  | interCCOther (c1 c2 : Fin n) (known : Fin (n + 3))
  | interLC (l c : Fin n) (branch : Bool)
  | interCC (c1 c2 : Fin n) (branch : Bool)
deriving DecidableEq

def Step.isBranchFree {n : ℕ} : Step n → Prop
  | .addLine _ _ => True
  | .addCircle _ _ => True
  | .interLL _ _ => True
  | .interLCOther _ _ _ => True
  | .interCCOther _ _ _ => True
  | .interLC _ _ _ => False
  | .interCC _ _ _ => False

structure Program (k : ℕ) where
  steps : Fin k → Step k
  out : Fin (k + 3)

def Program.isBranchFree {k : ℕ} (P : Program k) : Prop :=
  ∀ i : Fin k, (P.steps i).isBranchFree

structure State where
  pts : List Point
  lines : List (Point × Point)
  circles : List (Point × Point)

def initState (T : Triangle) : State :=
  ⟨[T.a, T.b, T.c], [], []⟩

noncomputable def evalStep {n : ℕ} (T : Triangle) (st : State) (s : Step n) : Option State :=
  open Classical in
  match s with
  | .addLine i j =>
    match st.pts[i.val]?, st.pts[j.val]? with
    | some p, some q =>
      if p ≠ q then some { st with lines := st.lines ++ [(p, q)] }
      else none
    | _, _ => none
  | .addCircle i j =>
    match st.pts[i.val]?, st.pts[j.val]? with
    | some o, some r =>
      if o ≠ r then some { st with circles := st.circles ++ [(o, r)] }
      else none
    | _, _ => none
  | .interLL l1 l2 =>
    match st.lines[l1.val]?, st.lines[l2.val]? with
    | some (p1, p2), some (p3, p4) =>
      let u1 := p2.1 - p1.1
      let u2 := p2.2 - p1.2
      let v1 := p4.1 - p3.1
      let v2 := p4.2 - p3.2
      let det := u1 * v2 - u2 * v1
      if det = 0 then none
      else
        let t := ((p3.1 - p1.1) * v2 - (p3.2 - p1.2) * v1) / det
        some { st with pts := st.pts ++ [(p1.1 + t * u1, p1.2 + t * u2)] }
    | _, _ => none
  | .interLCOther l c idx =>
    match st.lines[l.val]?, st.circles[c.val]?, st.pts[idx.val]? with
    | some (p1, p2), some (o, r), some p =>
      let v1 := p2.1 - p1.1
      let v2 := p2.2 - p1.2
      let denom := v1 ^ 2 + v2 ^ 2
      if denom ≠ 0 ∧ onLine p (p1, p2) ∧ onCircle p (o, r) then
        let t := -2 * ((p.1 - o.1) * v1 + (p.2 - o.2) * v2) / denom
        some { st with pts := st.pts ++ [(p.1 + t * v1, p.2 + t * v2)] }
      else none
    | _, _, _ => none
  | .interCCOther c1 c2 idx =>
    match st.circles[c1.val]?, st.circles[c2.val]?, st.pts[idx.val]? with
    | some (o1, r1), some (o2, r2), some p =>
      let v1 := o2.1 - o1.1
      let v2 := o2.2 - o1.2
      let denom := v1 ^ 2 + v2 ^ 2
      if denom ≠ 0 ∧ onCircle p (o1, r1) ∧ onCircle p (o2, r2) then
        let t := 2 * ((p.1 - o1.1) * v1 + (p.2 - o1.2) * v2) / denom
        some { st with pts := st.pts ++ [(2 * o1.1 - p.1 + t * v1, 2 * o1.2 - p.2 + t * v2)] }
      else none
    | _, _, _ => none
  | .interLC l c branch =>
    match st.lines[l.val]?, st.circles[c.val]? with
    | some (p1, p2), some (o, r) =>
      let v1 := p2.1 - p1.1
      let v2 := p2.2 - p1.2
      let a := v1 ^ 2 + v2 ^ 2
      let b := (p1.1 - o.1) * v1 + (p1.2 - o.2) * v2
      let cc := sqDist p1 o - sqDist r o
      let disc := b ^ 2 - a * cc
      if a ≠ 0 ∧ 0 ≤ disc then
        let t := if branch then (-b + Real.sqrt disc) / a else (-b - Real.sqrt disc) / a
        some { st with pts := st.pts ++ [(p1.1 + t * v1, p1.2 + t * v2)] }
      else none
    | _, _ => none
  | .interCC c1 c2 branch =>
    match st.circles[c1.val]?, st.circles[c2.val]? with
    | some (o1, r1), some (o2, r2) =>
      let u1 := o2.1 - o1.1
      let u2 := o2.2 - o1.2
      let d2 := u1 ^ 2 + u2 ^ 2
      let r1sq := sqDist r1 o1
      let r2sq := sqDist r2 o2
      let num := d2 + r1sq - r2sq
      let disc := 4 * d2 * r1sq - num ^ 2
      if d2 ≠ 0 ∧ 0 ≤ disc then
        let sgn : ℝ := if branch then orient T else -orient T
        let α := num / (2 * d2)
        let β := sgn * Real.sqrt disc / (2 * d2)
        some { st with pts := st.pts ++ [(o1.1 + α * u1 - β * u2, o1.2 + α * u2 + β * u1)] }
      else none
    | _, _ => none

noncomputable def evalSteps {n : ℕ} (T : Triangle) : State → List (Step n) → Option State
  | st, [] => some st
  | st, s :: ss => (evalStep T st s).bind (fun st' => evalSteps T st' ss)

noncomputable def eval {k : ℕ} (P : Program k) (T : Triangle) : Option Point :=
  (evalSteps T (initState T) (List.ofFn P.steps)).bind (fun st => st.pts[P.out.val]?)

def AgreesOn {k l : ℕ} (P : Program k) (Q : Program l) (T : Triangle) : Prop :=
  ∀ p q : Point, eval P T = some p → eval Q T = some q → p = q

def DefinedAndEqualOn {k l : ℕ} (P : Program k) (Q : Program l) (T : Triangle) : Prop :=
  ∃ p : Point, eval P T = some p ∧ eval Q T = some p

theorem main :
    (∀ k l : ℕ, 3 ≤ k →
      ¬ ∃ m : ℕ, ∀ (P : Program k) (Q : Program l), P.isBranchFree → Q.isBranchFree →
        ∀ F : Fin m → Triangle,
          (∀ i j, i ≠ j → ¬ Similar (F i) (F j)) →
          (∀ i, DefinedAndEqualOn P Q (F i)) →
          ∀ T : Triangle, AgreesOn P Q T) ∧
    (∀ k l : ℕ, ∃ d : ℕ, ∀ (X Y : Finset ℝ),
      d ≤ X.card → d ≤ Y.card → (0 : ℝ) ∉ Y →
      ∀ (P : Program k) (Q : Program l), P.isBranchFree → Q.isBranchFree →
        (∀ x ∈ X, ∀ y ∈ Y, ∀ hy : y ≠ 0, DefinedAndEqualOn P Q (normTri x y hy)) →
        ∀ T : Triangle, AgreesOn P Q T) ∧
    (∃ T₀ : Triangle, ∀ (k l : ℕ) (P : Program k) (Q : Program l),
      P.isBranchFree → Q.isBranchFree →
      DefinedAndEqualOn P Q T₀ → ∀ T : Triangle, AgreesOn P Q T) ∧
    (∀ k l : ℕ, 3 ≤ k → 3 ≤ l →
      ¬ ∃ d : ℕ, ∀ (X Y : Finset ℝ),
        d ≤ X.card → d ≤ Y.card → (∀ y ∈ Y, 0 < y) →
        ∀ (P : Program k) (Q : Program l),
          (∀ x ∈ X, ∀ y ∈ Y, ∀ hy : y ≠ 0, DefinedAndEqualOn P Q (normTri x y hy)) →
          ∀ T : Triangle, AgreesOn P Q T) ∧
    (∀ k l : ℕ, ∃ (m : ℕ) (F : Fin m → Triangle),
      (∀ i j, i ≠ j → ¬ Similar (F i) (F j)) ∧
      ∀ k' ≤ k, ∀ l' ≤ l, ∀ (P : Program k') (Q : Program l'),
        ((∀ i, eval P (F i) = eval Q (F i)) → ∀ T : Triangle, eval P T = eval Q T) ∧
        ((∀ i, AgreesOn P Q (F i)) → ∀ T : Triangle, AgreesOn P Q T)) := by
  sorry

end OMA.S_mo_331760_c3
