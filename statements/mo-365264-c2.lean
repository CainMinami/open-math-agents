-- corrects: mo-365264
import Mathlib

/-!
Compactly induced representations and the Whittaker model, https://mathoverflow.net/questions/365264
Credit: @pankajarm
The question: does c-ind_N^G 1 embed in Ind_U^G θ_ψ for G = GL_n(F), N the normalizer of the diagonal torus?
`main` settles the analogue over a finite field F, for every n and every nontrivial additive character ψ of F:
a G-equivariant injective linear map exists if and only if n ≤ 1. Over any field (finite or not) it also shows
that for n ≥ 2 the space Ind_U^G θ_ψ has no nonzero G-fixed function, which is the obstruction used.
The reviewed parent only checked that θ_ψ is a character; here the embedding question itself is stated.
This is a partial answer: the non-archimedean local field of the question, where for n ≥ 2 c-ind_N^G 1 has no nonzero constant
functions, is not covered. Functions are plain functions on G, and G acts by right translation.
-/

namespace OMA.S_mo_365264_c2

open Matrix

variable (n : ℕ) (F : Type) [Field F]

/-- The diagonal torus of `GL_n(F)`. -/
def torus : Subgroup (GL (Fin n) F) where
  carrier := {g | ∃ d : Fin n → Fˣ, (g : Matrix (Fin n) (Fin n) F) = diagonal fun i => (d i : F)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨d, hd⟩ ⟨e, he⟩
    exact ⟨d * e, by simp [hd, he]⟩
  inv_mem' := by
    rintro a ⟨d, hd⟩
    refine ⟨d⁻¹, ?_⟩
    rw [← mul_one (diagonal _), ← Units.mul_inv a, ← mul_assoc, hd, diagonal_mul_diagonal]
    simp

/-- Upper triangular with ones on the diagonal. -/
def IsUnip (u : GL (Fin n) F) : Prop :=
  (∀ i, (u : Matrix (Fin n) (Fin n) F) i i = 1) ∧
    ∀ i j, j < i → (u : Matrix (Fin n) (Fin n) F) i j = 0

/-- `θ_ψ(u) = ψ(∑ u_{i,i+1})`. -/
noncomputable def theta (ψ : AddChar F ℂ) (u : GL (Fin n) F) : ℂ :=
  ψ (∑ i : Fin n, ∑ j : Fin n, if (j : ℕ) = i + 1 then (u : Matrix (Fin n) (Fin n) F) i j else 0)

/-- Functions on `G` invariant on the left under the normalizer `N` of the torus: `Ind_N^G 1`,
which for finite `F` is also the compact induction. -/
def indN : Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {f | ∀ m ∈ Subgroup.normalizer (torus n F : Set (GL (Fin n) F)), ∀ g, f (m * g) = f g}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb m hm g
    simp [ha m hm g, hb m hm g]
  smul_mem' := by
    intro c a ha m hm g
    simp [ha m hm g]

/-- The Whittaker space `Ind_U^G θ_ψ`. -/
def indU (ψ : AddChar F ℂ) : Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {f | ∀ u, IsUnip n F u → ∀ g, f (u * g) = theta n F ψ u * f g}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb m hm g
    simp [ha m hm g, hb m hm g, mul_add]
  smul_mem' := by
    intro c a ha m hm g
    simp [ha m hm g, mul_left_comm]

theorem main :
    (∀ (n : ℕ) (F : Type) [Field F] [Finite F] (ψ : AddChar F ℂ), ψ ≠ 1 →
      ((∃ T : indN n F →ₗ[ℂ] indU n F ψ, Function.Injective T ∧
          ∀ (a b : indN n F) (x : GL (Fin n) F), (∀ g, b.1 g = a.1 (g * x)) →
            ∀ g, (T b).1 g = (T a).1 (g * x)) ↔ n ≤ 1)) ∧
    (∀ (n : ℕ) (F : Type) [Field F] (ψ : AddChar F ℂ), ψ ≠ 1 → 2 ≤ n →
      ∀ f ∈ indU n F ψ, (∀ g x, f (g * x) = f g) → f = 0) := by
  sorry

end OMA.S_mo_365264_c2
