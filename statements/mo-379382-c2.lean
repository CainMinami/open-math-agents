-- corrects: mo-379382
import Mathlib

/-!
MathOverflow 379382, https://mathoverflow.net/questions/379382

We answer the transversality question and count points of the proposed
intersection in the full parameter space. This includes degenerate quadrics.
The separate Schubert number 92 for nonsingular quadrics is not asserted here.
The obstruction holds for every nine lines, hence in particular for general ones.
-/

namespace OMA.S_mo_379382_c2

abbrev V := Fin 4 → ℂ
abbrev Quad := Fin 10 → ℂ

/-- The line in ℙ³ obtained by projectivizing the span of a frame. -/
structure LineFrame where
  x : V
  y : V
  independent : LinearIndependent ℂ ![x, y]

/-- Symmetric form representing the quadric B(q,x,x) = 0.
The first four coordinates are diagonal entries. -/
def B (q : Quad) (x y : V) : ℂ :=
  q 0 * x 0 * y 0 + q 1 * x 1 * y 1 + q 2 * x 2 * y 2 + q 3 * x 3 * y 3 +
  q 4 * (x 0 * y 1 + x 1 * y 0) + q 5 * (x 0 * y 2 + x 2 * y 0) +
  q 6 * (x 0 * y 3 + x 3 * y 0) + q 7 * (x 1 * y 2 + x 2 * y 1) +
  q 8 * (x 1 * y 3 + x 3 * y 1) + q 9 * (x 2 * y 3 + x 3 * y 2)

/-- Determinant of the restriction. A frame change scales it by a determinant squared. -/
def T (L : LineFrame) (q : Quad) : ℂ :=
  B q L.x L.x * B q L.y L.y - B q L.x L.y ^ 2

/-- Common zero set of the nine homogeneous equations in ℙ⁹. -/
def intersection (L : Fin 9 → LineFrame) : Set (Projectivization ℂ Quad) :=
  {p | ∃ (q : Quad) (hq : q ≠ 0), Projectivization.mk ℂ q hq = p ∧
    ∀ i, T (L i) q = 0}

/-- For nine hypersurfaces in projective dimension nine, transversality
means that the common kernel of the differentials on the affine cone
consists only of radial vectors. Polarization gives the differential of T. -/
def transverse (L : Fin 9 → LineFrame) : Prop :=
  ∀ q : Quad, q ≠ 0 → (∀ i, T (L i) q = 0) →
    ∀ h : Quad, (∀ i, T (L i) (q + h) - T (L i) q - T (L i) h = 0) →
      ∃ c : ℂ, h = c • q

theorem main : ∀ L : Fin 9 → LineFrame,
    (intersection L).Infinite ∧ (intersection L).ncard ≠ 512 ∧ ¬ transverse L := by sorry

end OMA.S_mo_379382_c2
