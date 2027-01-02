-- corrects: mo-231953
import Mathlib

/-!
MathOverflow 231953, including the clarification about the trivial real line
bundle. Does the displayed module pullback give the jet sheaf even for
ℝ × ℝ → ℝ, for every order? This is a test case of the proposed universal
identification. We use the smooth product over a point.

On U, write A = C∞(U × U), B = C∞(U), I = ker(A → B).
Extension of scalars B ⊗_A (A/I^(k+1)) has the quotient presentation below.
This computes the sheaf pullback directly here: the image ideal is zero on
every open since I maps to zero, and the same calculation holds on stalks.
Thus sheafification makes no change. This argument would not apply to
Safronov's inverse image Δ⁻¹, which retains the transverse coefficients.

In the global coordinate and constant frame, the jet of f at x has entries
f(x), f'(x), ..., f^(k)(x). Every tuple occurs by Taylor polynomials.
Smooth sections have arbitrary smooth entries (they need not be holonomic).
The trivial line factor in tensoring with E is identified using its unit frame.
-/

namespace OMA.S_mo_231953_c2

open TopologicalSpace
open scoped ContDiff

def smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (U : Set D) :
    Subring (U → ℝ) where
  carrier := {f | ∃ g : D → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ x : U, f x = g x}
  zero_mem' := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩
  add_mem' := by
    rintro f h ⟨g,hg,e⟩ ⟨l,hl,d⟩
    exact ⟨g+l, hg.add hl, fun x => congrArg₂ (· + ·) (e x) (d x)⟩
  mul_mem' := by
    rintro f h ⟨g,hg,e⟩ ⟨l,hl,d⟩
    exact ⟨g*l, hg.mul hl, fun x => congrArg₂ (· * ·) (e x) (d x)⟩
  neg_mem' := by
    rintro f ⟨g,hg,e⟩
    exact ⟨-g, hg.neg, fun x => congrArg Neg.neg (e x)⟩

abbrev B (U : Opens ℝ) := ↥(smooth (U : Set ℝ))

def diag (U : Opens ℝ) :
    ↥(smooth ((U : Set ℝ) ×ˢ (U : Set ℝ))) →+* B U where
  toFun f := ⟨fun x => f.val ⟨(x.val,x.val), x.property,x.property⟩, by
    obtain ⟨g,hg,e⟩ := f.property
    exact ⟨fun x => g (x,x), hg.comp (contDiffOn_id.prodMk contDiffOn_id)
      (fun _ hx => ⟨hx,hx⟩), fun x => e ⟨(x.val,x.val), x.property,x.property⟩⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable abbrev imageIdeal (k : ℕ) (U : Opens ℝ) :=
  (RingHom.ker (diag U) ^ (k+1)).map (diag U)

abbrev Pull (k : ℕ) (U : Opens ℝ) := B U ⧸ imageIdeal k U
abbrev Jets (k : ℕ) (U : Opens ℝ) := Fin (k+1) → B U

def res {V U : Opens ℝ} (h : V ≤ U) (f : B U) : B V :=
  ⟨fun x => f.val ⟨x.val,h x.property⟩, by
    obtain ⟨g,hg,e⟩ := f.property
    exact ⟨g,hg.mono h,fun x => e ⟨x.val,h x.property⟩⟩⟩

/-- Naturality is tested on all quotient representatives. -/
theorem main : ∀ k : ℕ, ∃ e : ∀ U : Opens ℝ, Pull k U ≃ₗ[B U] Jets k U,
    ∀ (V U : Opens ℝ) (h : V ≤ U) (f : B U) (i : Fin (k+1)),
      e V (Ideal.Quotient.mk _ (res h f)) i =
        res h (e U (Ideal.Quotient.mk _ f) i) := by sorry

end OMA.S_mo_231953_c2
