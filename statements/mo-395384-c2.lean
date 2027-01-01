-- corrects: mo-395384
import Mathlib

/-!
# The algebraic join of complementary projective spaces
https://mathoverflow.net/questions/395384

We give a homogeneous-coordinate construction over ℂ, including the finite-factor
case requested in the last sentence. For r factors the ambient space has dimension
∑ᵢ (d i + 1) − 1. The modified product is the incidence variety of pairs (a,z)
with z in the projectivized sum of the lines a i. Its equations below are
bihomogeneous minors. The two maps are the coordinate projections.

The first assertion describes the projection to z on arbitrary representatives.
It is onto, with regular inverse z ↦ ([zᵢ]ᵢ,z) where every block is nonzero.
Precisely the factors indexed by zero blocks are forgotten at the boundary.
The second assertion gives algebraic product charts over the base. On the
standard opens xᵢⱼᵢ ≠ 0 use representatives normalized to xᵢⱼᵢ = 1.
The forward formula is polynomial in these affine coordinates and homogeneous
of degree one in t. The inverse just selects coordinates of z. Thus for two
factors it is a twisted projective line with parameter [s:t], retaining the
relative complex phase. Regularity is expressed by explicit coordinate formulas,
without using a scheme API.
-/

namespace OMA.S_mo_395384_c2

abbrev V (d : ℕ) := Fin (d + 1) → ℂ
abbrev Blocks {r : ℕ} (d : Fin r → ℕ) := (i : Fin r) → V (d i)
abbrev Base {r : ℕ} (d : Fin r → ℕ) := (i : Fin r) → Projectivization ℂ (V (d i))
abbrev Ambient {r : ℕ} (d : Fin r → ℕ) := Projectivization ℂ (Blocks d)

variable {r : ℕ} {d : Fin r → ℕ}

def incidence (a : Base d) (z : Ambient d) : Prop :=
  ∀ i j k, z.rep i j * (a i).rep k = z.rep i k * (a i).rep j

def scaleBlocks (x : Blocks d) (t : Fin r → ℂ) : Blocks d :=
  fun i => t i • x i

def selectCoords (j : (i : Fin r) → Fin (d i + 1)) (v : Blocks d) : Fin r → ℂ :=
  fun i => v i (j i)

theorem main : ∀ (r : ℕ) (d : Fin r → ℕ),
    (∀ (v : Blocks d) (hv : v ≠ 0),
      (∃ a : Base d, incidence a (Projectivization.mk ℂ v hv)) ∧
      (∀ a : Base d, incidence a (Projectivization.mk ℂ v hv) ↔
        ∀ i (hi : v i ≠ 0), a i = Projectivization.mk ℂ (v i) hi)) ∧
    (∀ a : Base d, ∃ (j : (i : Fin r) → Fin (d i + 1)) (x : Blocks d),
      (∀ i, x i (j i) = 1) ∧
      (∀ i, ∃ h : x i ≠ 0, a i = Projectivization.mk ℂ (x i) h)) ∧
    (∀ (j : (i : Fin r) → Fin (d i + 1)) (x : Blocks d)
        (hx : ∀ i, x i (j i) = 1) (a : Base d)
        (ha : ∀ i, ∃ h : x i ≠ 0, a i = Projectivization.mk ℂ (x i) h),
      ∃ F : Projectivization ℂ (Fin r → ℂ) → Ambient d,
        Function.Injective F ∧ Set.range F = {z | incidence a z} ∧
        (∀ (t : Fin r → ℂ) (ht : t ≠ 0), ∃ h : scaleBlocks x t ≠ 0,
          F (Projectivization.mk ℂ t ht) = Projectivization.mk ℂ (scaleBlocks x t) h) ∧
        (∀ (v : Blocks d) (hv : v ≠ 0), incidence a (Projectivization.mk ℂ v hv) →
          ∃ h : selectCoords j v ≠ 0,
            F (Projectivization.mk ℂ (selectCoords j v) h) = Projectivization.mk ℂ v hv)) := by
  sorry

end OMA.S_mo_395384_c2
