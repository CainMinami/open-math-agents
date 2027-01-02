-- corrects: arxiv-2609.34307
import Mathlib

/-!
On representations of GL_n(D) admitting a generalized linear period (P. Dagar, H. Sharma),
https://arxiv.org/abs/2609.34307

Question: for every n > 2, classify the irreducible smooth representations π of G_n = GL_n(D), D a quaternion division
algebra over a non-Archimedean local field of characteristic zero, with Hom_H(π, χ_s) ≠ 0, where H = H_{1,n-1} is the
block diagonal subgroup and χ_s(diag(g₁, g₂)) = ν(g₁)^{2s} ν(g₂)^{-2s}.

Background result, already in the paper (its Lemma 2.6 (1), stated there for characters of G_n without a written-out
proof): the one-dimensional representations, for all n > 2 and all real s. `main` says that a one-dimensional
complex representation of G_n has a period for (H_{1,n-1}, χ_s) if and only if it is trivial and s = 0.
Representations of dimension greater than one, in particular all infinite-dimensional ones, are not covered; they are the
main part of the question. So the case proved here is known; what is added is a formal
proof, valid for every division ring D and every ν as described below.

Model: n = m + 1 with m ≥ 2. G_n is the group of D-linear automorphisms of the left vector space D × D^m (isomorphic to
GL_n(D)), and H consists of the automorphisms (a, w) ↦ (g₁ a, g₂ w). Of ν (the absolute value of the reduced norm) we
only use that it is a homomorphism to the positive reals on G_1 and on G_{n-1}, that ν(diag(d, 1, ..., 1)) = ν(d), and
that it is not identically 1 on G_1; D may be any division ring. Smoothness is not needed, so it is not assumed.
The parent only passed a period of an arbitrary group to a Jordan-Hölder constituent (Lemma 2.5 of the paper).
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2609_34307_c2

/-- `GL_m(D)` as the automorphism group of the left vector space `D^m`. -/
abbrev GLn (D : Type) [DivisionRing D] (m : ℕ) := (Fin m → D) ≃ₗ[D] (Fin m → D)

/-- `GL_{m+1}(D)` as the automorphism group of the left vector space `D × D^m`. -/
abbrev G (D : Type) [DivisionRing D] (m : ℕ) := (D × (Fin m → D)) ≃ₗ[D] (D × (Fin m → D))

/-- The element `diag(d, 1, ..., 1)` of `GL_m(D)`. -/
def firstCoord {D : Type} [DivisionRing D] {m : ℕ} (d : D ≃ₗ[D] D) : GLn D m :=
  LinearEquiv.piCongrRight fun i => if i.val = 0 then d else LinearEquiv.refl D D

/-- `π` has a nonzero linear form `f` with `f (π(h) v) = χ_s(h) f(v)` for all `h = diag(g₁, g₂)` in `H_{1,m}`. -/
def HasPeriod {D : Type} [DivisionRing D] {m : ℕ} (ν₁ : (D ≃ₗ[D] D) →* {x : ℝ // 0 < x})
    (ν' : GLn D m →* {x : ℝ // 0 < x}) (s : ℝ) {E : Type} [AddCommGroup E] [Module ℂ E]
    (π : Representation ℂ (G D m) E) : Prop :=
  ∃ f : E →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ (g₁ : D ≃ₗ[D] D) (g₂ : GLn D m) (v : E),
    f (π (g₁.prodCongr g₂) v) = (((ν₁ g₁ : ℝ) ^ (2 * s) * (ν' g₂ : ℝ) ^ (-(2 * s)) : ℝ) : ℂ) * f v

theorem main : ∀ (D : Type) [DivisionRing D] (m : ℕ), 2 ≤ m →
    ∀ (ν₁ : (D ≃ₗ[D] D) →* {x : ℝ // 0 < x}) (ν' : GLn D m →* {x : ℝ // 0 < x}),
      (∀ d, ν' (firstCoord d) = ν₁ d) → (∃ d, ν₁ d ≠ 1) →
      ∀ (E : Type) [AddCommGroup E] [Module ℂ E], Module.finrank ℂ E = 1 →
        ∀ (π : Representation ℂ (G D m) E) (s : ℝ), HasPeriod ν₁ ν' s π ↔ (∀ g, π g = 1) ∧ s = 0 := by sorry

end OMA.S_arxiv_2609_34307_c2
