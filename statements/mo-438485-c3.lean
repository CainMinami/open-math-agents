-- corrects: mo-438485-c2
import Mathlib

/-!
# Transformation of Morse functions on complex projective space by symplectomorphisms

Source: https://mathoverflow.net/questions/438485

Given a nonnegative integer `n`, equip complex projective `n`-space `CP n` with the standard
Fubini-Study symplectic form. A function `h : CP n → ℝ` is height-like if there exists a function
`g : (Fin (n + 1) → ℝ) → ℝ` such that `h([z₀ : … : zₙ]) = g(‖z₀‖, …, ‖zₙ‖)` for every nonzero
homogeneous coordinate vector `z`.

The question asks whether, for every `n` and every smooth Morse function `f : CP n → ℝ` with
exactly `n + 1` critical points, there exists a symplectomorphism `Φ : CP n ≃ CP n` such that
`f ∘ Φ` is height-like. The theorem `main` states this conjectured affirmative answer in full
generality across all dimensions `n`.

How this edition fixes earlier editions:
- `mo-438485` required `g` in `HeightLike` to be globally differentiable on `ℝ^(n+1)` with critical
  point only at the origin while still satisfying `h([z]) = g(‖z₀‖, …, ‖zₙ‖)` on all unnormalized
  nonzero representatives `z`, forcing `g` to be constant on rays and making `HeightLike` empty.
- `mo-438485-c2` used the unencumbered `HeightLike` predicate on `CP 2`, which avoids that
  contradiction, but stated only a local quadratic-jet obstruction at `[0 : 0 : 1]` without
  producing a global smooth Morse function with exactly `n + 1` critical points or settling the
  global question.
- This edition restores the full global manifold, Fubini-Study symplectic form, Morse, and
  critical-point-count definitions from `mo-438485` for all `n`, paired with the corrected
  `HeightLike` predicate from `mo-438485-c2` generalized to all `n`. Every height-like example in
  the source satisfies this predicate, and for any smooth function `h` on `CP n`, this condition
  is equivalent to admitting a differentiable `G : (Fin (n + 1) → ℝ) → ℝ` whose only critical point
  is the origin and which agrees with `h([z])` on unit-norm representatives `∑ ‖zⱼ‖² = 1` (via
  `G(r) = ‖r‖² (h([r]) + C) - C` for `C > -inf h`).
-/

namespace OMA.S_mo_438485_c3

open scoped ContDiff

abbrev CP (n : ℕ) := Projectivization ℂ (Fin (n + 1) → ℂ)

abbrev Affine {n : ℕ} (i : Fin (n + 1)) :=
  EuclideanSpace ℂ {j : Fin (n + 1) // j ≠ i}

noncomputable def affinePoint {n : ℕ} (i : Fin (n + 1)) (x : Affine i) : CP n := by
  let z : Fin (n + 1) → ℂ := fun j => if h : j = i then 1 else x.ofLp ⟨j, h⟩
  refine Projectivization.mk ℂ z ?_
  intro hz
  have hi := congrFun hz i
  change z i = (0 : ℂ) at hi
  simpa [z] using hi

noncomputable def fubiniStudy {n : ℕ} (i : Fin (n + 1)) (x u v : Affine i) : ℝ :=
  let a : ℂ := 1 + inner ℂ x x
  Complex.im ((a * inner ℂ u v - inner ℂ u x * inner ℂ x v) / (a * a))

def SmoothLocalExpression {n : ℕ} (φ : CP n → CP n) {i j : Fin (n + 1)}
    (x : Affine i) (F : Affine i → Affine j) : Prop :=
  ∃ U : Set (Affine i),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ y ∈ U, φ (affinePoint i y) = affinePoint j (F y)

def IsSymplectomorphism {n : ℕ} (Φ : CP n ≃ CP n) : Prop :=
  (∀ (i : Fin (n + 1)) (x : Affine i),
    ∃ (j : Fin (n + 1)) (F : Affine i → Affine j),
      SmoothLocalExpression (fun p => Φ p) x F ∧
        ∀ u v : Affine i,
          fubiniStudy j (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) =
            fubiniStudy i x u v) ∧
  (∀ (i : Fin (n + 1)) (x : Affine i),
    ∃ (j : Fin (n + 1)) (F : Affine i → Affine j),
      SmoothLocalExpression (fun p => Φ.symm p) x F)

def criticalPoints {n : ℕ} (f : CP n → ℝ) : Set (CP n) :=
  {p | ∃ (i : Fin (n + 1)) (x : Affine i),
    affinePoint i x = p ∧ fderiv ℝ (f ∘ affinePoint i) x = 0}

def IsMorse {n : ℕ} (f : CP n → ℝ) : Prop :=
  ∀ i : Fin (n + 1),
    ContDiff ℝ ∞ (f ∘ affinePoint i) ∧
      ∀ x : Affine i, fderiv ℝ (f ∘ affinePoint i) x = 0 →
        Function.Injective
          (fun v : Affine i => fderiv ℝ (fderiv ℝ (f ∘ affinePoint i)) x v)

def HeightLike {n : ℕ} (h : CP n → ℝ) : Prop :=
  ∃ g : (Fin (n + 1) → ℝ) → ℝ,
    ∀ (z : Fin (n + 1) → ℂ) (hz : z ≠ 0),
      h (Projectivization.mk ℂ z hz) = g (fun j => ‖z j‖)

theorem main :
    ∀ (n : ℕ) (f : CP n → ℝ), IsMorse f →
      Nat.card ↥(criticalPoints f) = n + 1 →
      ∃ Φ : CP n ≃ CP n, IsSymplectomorphism Φ ∧ HeightLike (fun p => f (Φ p)) := by
  sorry

end OMA.S_mo_438485_c3
