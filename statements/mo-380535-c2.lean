-- corrects: mo-380535
import Mathlib

/-!
# A naturality obstruction in degree zero
https://mathoverflow.net/questions/380535

Take the trivial holomorphic line on standard flat Kähler ℂ^(n+1).
Its endomorphisms are canonically scalars. We use all smooth sections,
as in Ω⁰, without any compact support or growth condition. The question
does not assume compactness of the base.

Translations are holomorphic Kähler isometries with canonical lifts to
the trivial bundle. A natural symplectic form, even a nonconstant one,
must therefore give at the zero section a translation-invariant alternating
nondegenerate pairing on the section space itself. We rule out even this
necessary condition, so a natural extension to all degrees is impossible
in the stated generality. K can be ℂ (as for the trace pairing) or ℝ.
-/

namespace OMA.S_mo_380535_c2

open scoped ContDiff

abbrev Base (n : ℕ) := Fin (n + 1) → ℂ

variable (K : Type) [NontriviallyNormedField K] [NormedAlgebra K ℂ] (n : ℕ)

def sections : Submodule K (Base n → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Base n => (0 : ℂ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (fun x => c • f x)
    simp only [Algebra.smul_def]
    exact contDiff_const.mul hf

variable {K n}

/-- Pullback under a translation of the base. -/
def translate (a : Base n) (f : sections K n) : sections K n :=
  ⟨fun x => f.val (x + a), (show ContDiff ℝ ∞ f.val from f.property).comp
    (contDiff_id.add contDiff_const)⟩

theorem main : ∀ (K : Type) [NontriviallyNormedField K] [NormedAlgebra K ℂ] (n : ℕ),
    ¬ ∃ B : LinearMap.BilinForm K (sections K n),
      B.IsAlt ∧ B.Nondegenerate ∧
        ∀ (a : Base n) (f g : sections K n), B (translate a f) (translate a g) = B f g := by sorry

end OMA.S_mo_380535_c2
