-- corrects: mo-102080
import Mathlib

/-!
# Affine endomaps and isometries of convex bodies
Source: https://mathoverflow.net/questions/102080, asked by David Feldman.

Let `B` be a compact convex set in a Hilbert space `H` and let a group `G` act on `B` by affine
maps. The asker observes that for a finite group `G = {g₁, …, gₙ}` the map
`b ↦ (g₁ b, …, gₙ b)` carries `B` affinely and homeomorphically onto a compact convex `B' ⊆ Hⁿ`
on which `G` acts by isometries, notes that the group of all affine symmetries of the Hilbert cube
shows that some hypothesis on `G` is needed, and suspects the same for compact groups via Haar
measure. The question asks how weak a hypothesis on `G` (or on `B`, when `G` is the full affine
symmetry group of `B`) suffices for such an affine conjugacy to an action by isometries. The
closing request for literature is a reference request, not a mathematical question.

The earlier statement mo-102080 assumed that `G` is a compact group acting continuously and asserted
only that this hypothesis suffices; it left open how weak the hypothesis can be.

How `main` answers the question. It gives a necessary and sufficient condition, so the weakest
hypothesis that suffices: the action can be conjugated to an action by isometries exactly when the
maps `x ↦ g • x`, `g ∈ G`, form an equicontinuous family on `B`.
* `AffineOnSet B f` says that `f` preserves convex combinations of two points of `B`, the usual
  meaning of an affine map on a convex set. No continuity of the action is assumed; both sides of
  the equivalence imply it.
* `AffinelyIsometrizable B F` is the conclusion of the asker's construction: a real Hilbert space
  `H'` and a map `φ : B → H'` that is affine and a homeomorphism onto its image `B' = φ(B)`, with
  `B'` compact and convex, such that every conjugate `φ ∘ F i ∘ φ⁻¹` is an isometry of `B'`, i.e.
  `dist (φ (F i x)) (φ (F i y)) = dist (φ x) (φ y)`. The conjugacy is required to be a
  homeomorphism, as the asker's map `b ↦ (g₁ b, …, gₙ b)` is.
* Part 1: for every real Hilbert space `H`, compact convex `B ⊆ H` and every group `G` acting on
  `B` by affine maps, the action is affinely isometrizable iff it is equicontinuous. (A complex
  Hilbert space is in particular a real one.) The finite case of the source, and the case of a
  compact group acting continuously, are special cases, since such actions are equicontinuous.
* Parts 2 and 3: the parenthetical case where `G` is the full affine symmetry group of `B`, for
  both usual meanings of that group: all affine bijections of `B` onto itself (part 2), or all
  affine homeomorphisms of `B` onto itself (part 3). They can be made isometries by one affine
  conjugacy iff they form an equicontinuous family, a condition on `B` alone.
Prior work: the finite case and the suggestion of Haar averaging for compact groups are the
asker's. The sufficiency proof uses Haar measure on the closure of `G` in `C(B, B)`, which is
compact by the Arzelà–Ascoli theorem. No public answer to the question was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_102080_c2

/-- `f : B → E` is affine on the convex set `B`: it preserves every convex combination
`z = a • x + b • y` (`a, b ≥ 0`, `a + b = 1`) of two points `x, y` of `B`. -/
def AffineOnSet {H E : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]
    (B : Set H) (f : B → E) : Prop :=
  ∀ (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    (z : H) = a • (x : H) + b • (y : H) → f z = a • f x + b • f y

/-- The family `F` of self-maps of `B` is affinely conjugate to a family of isometries of a compact
convex set in a real Hilbert space: there are a real Hilbert space `H'` and an affine map
`φ : B → H'` that is a homeomorphism onto its image `φ(B)`, the image is compact and convex, and
each `φ ∘ F i ∘ φ⁻¹` preserves distances on `φ(B)`. -/
def AffinelyIsometrizable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : Set H) {ι : Type} (F : ι → B → B) : Prop :=
  ∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℝ H') (_ : CompleteSpace H')
    (φ : B → H'), Topology.IsEmbedding φ ∧ AffineOnSet B φ ∧
      IsCompact (Set.range φ) ∧ Convex ℝ (Set.range φ) ∧
      ∀ i x y, dist (φ (F i x)) (φ (F i y)) = dist (φ x) (φ y)

/-- (1) An action of a group `G` by affine maps on a compact convex subset `B` of a real Hilbert
space is affinely conjugate to an action by isometries of a compact convex set in a real Hilbert
space if and only if the maps `x ↦ g • x` form an equicontinuous family.
(2) In particular, the family of all affine bijections of `B` onto itself can be made isometric by
one affine conjugacy if and only if it is equicontinuous.
(3) The same holds for the family of all affine homeomorphisms of `B` onto itself. -/
theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (B : Set H), Convex ℝ B → IsCompact B →
      ∀ (G : Type) [Group G] [MulAction G B],
        (∀ g : G, AffineOnSet B (fun x => ((g • x : B) : H))) →
        (AffinelyIsometrizable B (fun (g : G) (x : B) => g • x) ↔
          Equicontinuous (fun (g : G) (x : B) => g • x))) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (B : Set H), Convex ℝ B → IsCompact B →
      (AffinelyIsometrizable B
          (fun (e : {e : B ≃ B // AffineOnSet B (fun x => (e x : H))}) (x : B) => e.1 x) ↔
        Equicontinuous
          (fun (e : {e : B ≃ B // AffineOnSet B (fun x => (e x : H))}) (x : B) => e.1 x))) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (B : Set H), Convex ℝ B → IsCompact B →
      (AffinelyIsometrizable B
          (fun (e : {e : B ≃ₜ B // AffineOnSet B (fun x => (e x : H))}) (x : B) => e.1 x) ↔
        Equicontinuous
          (fun (e : {e : B ≃ₜ B // AffineOnSet B (fun x => (e x : H))}) (x : B) => e.1 x))) := by
  sorry

end OMA.S_mo_102080_c2
