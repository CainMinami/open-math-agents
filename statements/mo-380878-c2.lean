-- corrects: mo-380878
import Mathlib

/-!
Infinitesimal rigidity vs local rigidity of isometrically immersed Riemannian manifolds,
https://mathoverflow.net/questions/380878
Credit: @Harry-Jing

What the source asks: is an isometric immersion of a Riemannian manifold in Euclidean space locally
flexible (there is a path of isometric immersions through it which does not come from a path of
isometries of the ambient space) if and only if it is infinitesimally flexible (the first order
version of the same condition)?

What this edition states: the question itself, for smooth manifolds and maps, with the answer NO.
There are a smooth Riemannian metric `g` on `ℝ³` and a smooth isometric immersion `f` of `(ℝ³, g)`
into `ℝ⁴`, which is moreover a closed embedding (so that `(ℝ³, g)` is complete), such that `f` is
infinitesimally flexible, by a smooth field, but is not locally flexible; indeed every isometric
immersion of class `C³` of `(ℝ³, g)` into `ℝ⁴` is the composition of `f` with an isometry of `ℝ⁴`.
Hence, for every regularity `C^k` with `3 ≤ k ≤ ∞`, infinitesimal flexibility of an isometric
immersion does not imply its local flexibility.

Whose result: the thread has no answer, and a comment calls the question wide open; what is settled
here is only the equivalence as literally asked, in the smooth class, by a counterexample. The
example, a convex graph over `ℝ³` which is flat exactly over the unit ball, and its proof were
written for this edition; the two ingredients are classical (a hypersurface with a flat piece has
infinitesimal flexes supported in that piece; the Beez-Killing rigidity of hypersurfaces whose
second fundamental form has rank at least three).

What the earlier statement got wrong: it was about three collinear points in the plane (a finite
bar framework), not about isometric immersions of Riemannian manifolds.

Not covered: isometric immersions of low regularity (`C^{1,α}` with small `α`, and everything below
`C³`), in which the author of the question is especially interested; the opposite implication, from
local to infinitesimal flexibility; surfaces in `ℝ³`; conditions (genericity) under which the
equivalence could hold.

Conventions: `E n` is Euclidean `n`-space. The Riemannian manifolds are `ℝⁿ` with a smooth Riemannian
metric, which is enough for a counterexample. A path is indexed by `t : ℝ`, starts at `f` for `t = 0`
and only has to be continuous in `t` pointwise, the weakest requirement. Trivial infinitesimal
motions are the restrictions to `f` of the Killing fields `y ↦ S y + b`, `S` skew-symmetric, of the
ambient space.
-/

namespace OMA.S_mo_380878_c2

open scoped ContDiff

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A smooth Riemannian metric on the manifold `ℝⁿ`: a symmetric positive definite bilinear form
`g x` on the tangent space `ℝⁿ` at each point `x`, depending smoothly on `x`. -/
structure Metric (n : ℕ) where
  /-- the bilinear form at a point -/
  form : E n → E n →L[ℝ] E n →L[ℝ] ℝ
  /-- smooth dependence on the point -/
  smooth : ContDiff ℝ ∞ form
  /-- symmetry -/
  symm : ∀ x u v, form x u v = form x v u
  /-- positive definiteness -/
  pos : ∀ x u, u ≠ 0 → 0 < form x u u

/-- `f` is an isometric immersion of class `C^k` of the Riemannian manifold `(ℝⁿ, g)` into `ℝᴺ`:
the metric induced by `f` is `g`. (As `g` is positive definite, all differentials of `f` are
injective.) -/
def IsIsometricImmersion {n N : ℕ} (k : ℕ∞) (g : Metric n) (f : E n → E N) : Prop :=
  ContDiff ℝ k f ∧
    ∀ x u v, inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) = g.form x u v

/-- `f` is locally flexible in the class `C^k`: there is a path `c` of isometric immersions of class
`C^k` of `(ℝⁿ, g)` with `c 0 = f`, which does not come from a path `A` of isometries of the ambient
space `ℝᴺ`. -/
def LocallyFlexible {n N : ℕ} (k : ℕ∞) (g : Metric n) (f : E n → E N) : Prop :=
  ∃ c : ℝ → E n → E N,
    c 0 = f ∧ (∀ t, IsIsometricImmersion k g (c t)) ∧ (∀ x, Continuous fun t => c t x) ∧
    ¬ ∃ A : ℝ → (E N ≃ᵢ E N), (∀ y, Continuous fun t => A t y) ∧ ∀ t x, c t x = A t (f x)

/-- `f` is infinitesimally flexible in the class `C^k`: there is a vector field `v` of class `C^k`
along `f` which preserves the induced metric to first order, that is
`⟪df u, dv w⟫ + ⟪dv u, df w⟫ = 0`, and which is not the restriction of an infinitesimal isometry
`y ↦ S y + b` (`S` skew-symmetric) of the ambient space `ℝᴺ`. -/
def InfinitesimallyFlexible {n N : ℕ} (k : ℕ∞) (f : E n → E N) : Prop :=
  ∃ v : E n → E N, ContDiff ℝ k v ∧
    (∀ x u w, inner ℝ (fderiv ℝ f x u) (fderiv ℝ v x w)
      + inner ℝ (fderiv ℝ v x u) (fderiv ℝ f x w) = 0) ∧
    ¬ ∃ (S : E N →L[ℝ] E N) (b : E N),
      (∀ y z, inner ℝ (S y) z + inner ℝ y (S z) = 0) ∧ ∀ x, v x = S (f x) + b

/-- Infinitesimal flexibility of an isometric immersion does not imply local flexibility: a complete
smooth hypersurface `f : (ℝ³, g) → ℝ⁴` which is infinitesimally flexible, but rigid among all
isometric immersions of class `C³`. -/
theorem main :
    ∃ (g : Metric 3) (f : E 3 → E 4),
      IsIsometricImmersion ⊤ g f ∧ Topology.IsClosedEmbedding f ∧
      (∀ k : ℕ∞, 3 ≤ k → InfinitesimallyFlexible k f ∧ ¬ LocallyFlexible k g f) ∧
      (∀ G : E 3 → E 4, IsIsometricImmersion 3 g G →
        ∃ A : E 4 ≃ᵢ E 4, ∀ x, G x = A (f x)) := by sorry

end OMA.S_mo_380878_c2
