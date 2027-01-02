-- corrects: mo-228920
import Mathlib

/-!
# The real Lang fibres and their cohomological representations

MathOverflow 228920, https://mathoverflow.net/questions/228920

The question leaves the cohomology theory open. We take ordinary singular cohomology
over ℂ, in its field-coefficient model dual to singular homology. For every Weyl
element and degree the entire representation splits into trivial and determinant-sign
parts. In particular passing to torus character spaces cannot yield any further
irreducibles of the real group. Both characters actually occur for w = 1, already
in degree zero, where we use the model by functions constant on path components.
We give their simultaneous torus characters for the action x ↦ g x t.
This concerns ordinary cohomology, with no claim about holomorphic sections.
-/

namespace OMA.S_mo_228920_c2
open CategoryTheory AlgebraicTopology Matrix
noncomputable section

abbrev G (n : ℕ) := GeneralLinearGroup (Fin n) ℝ
abbrev GC (n : ℕ) := GeneralLinearGroup (Fin n) ℂ
abbrev Weyl (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

def inclusion : G n →* GC n := GeneralLinearGroup.map Complex.ofRealHom

def lang (x : GC n) : GC n := x⁻¹ * GeneralLinearGroup.map (starRingEnd ℂ) x

def fibre (w : Weyl n) : Set (GC n) :=
  {x | ∃ u : Matrix (Fin n) (Fin n) ℂ, u.IsUpperTriangular ∧
    (∀ i, u i i = 1) ∧ (lang x).val = w.permMatrix ℂ * u}

def space (w : Weyl n) : TopCat.{0} := TopCat.of (fibre w)

def left (w : Weyl n) (g : G n) : space w ⟶ space w := by
  refine TopCat.ofHom (X := fibre w) (Y := fibre w)
    ⟨fun x => ⟨inclusion g * x.val, by
      have h : GeneralLinearGroup.map (starRingEnd ℂ) (inclusion g) = inclusion g := by
        apply GeneralLinearGroup.ext
        intro i j
        simp [inclusion]
      have e : lang (inclusion g * x.val) = lang x.val := by
        simp only [lang, map_mul, h, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      show ∃ u : Matrix (Fin n) (Fin n) ℂ, u.IsUpperTriangular ∧
        (∀ i, u i i = 1) ∧ (lang (inclusion g * x.val)).val = w.permMatrix ℂ * u
      rw [e]
      exact x.property⟩, ?_⟩
  exact (continuous_const.mul continuous_subtype_val).subtype_mk _

def homology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℂ :=
  (singularHomologyFunctor (ModuleCat.{0} ℂ) k).obj (ModuleCat.of ℂ ℂ)

abbrev Cohom (w : Weyl n) (k : ℕ) :=
  Module.Dual ℂ ((homology k).obj (space w))

def detSign (g : G n) : ℂ := if 0 < (g.det : ℝ) then 1 else -1

/-- Simultaneous eigenclass in H⁰ of the untwisted fibre, with the restricted
character on the diagonal real torus. -/
def occursZero (χ : G n → ℂ) : Prop :=
  ∃ f : fibre (1 : Weyl n) → ℂ, f ≠ 0 ∧
    (∀ x y, Joined x y → f x = f y) ∧
    ∀ (g t : G n), (∀ i j, i ≠ j → t.val i j = 0) →
      ∀ x : fibre (1 : Weyl n), ∃ y : fibre (1 : Weyl n), y.val = inclusion g * x.val * inclusion t ∧
        f y = χ g * χ t * f x

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∀ (w : Weyl n) (k : ℕ),
      ∃ ρ : Representation ℂ (G n) (Cohom w k),
        (∀ g φ c, ρ g φ c = φ (((homology k).map (left w g⁻¹)).hom c)) ∧
        ∀ v, ∃ p m : Cohom w k, v = p + m ∧
          ∀ g : G n, ρ g p = p ∧ ρ g m = detSign g • m) ∧
    occursZero (fun _ : G n => 1) ∧ occursZero (detSign (n := n)) := by sorry

end
end OMA.S_mo_228920_c2
