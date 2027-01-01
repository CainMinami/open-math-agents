-- corrects: mo-319642
import Mathlib

namespace OMA.S_mo_319642_c2

noncomputable section

/-- Restrictions to the circle of functions holomorphic on an open neighborhood. -/
def hol : Subalgebra ℂ (Circle → ℂ) where
  carrier := {f | ∃ (F : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧
    (∀ z : Circle, (z : ℂ) ∈ U) ∧ DifferentiableOn ℂ F U ∧ ∀ z : Circle, F z = f z}
  algebraMap_mem' c := ⟨fun _ => c, Set.univ, isOpen_univ, fun _ => trivial,
    differentiableOn_const _, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨F,U,hU,u,d,e⟩ ⟨G,W,hW,w,b,a⟩
    exact ⟨fun x => F x + G x, U ∩ W, hU.inter hW, fun z => ⟨u z,w z⟩,
      (d.mono Set.inter_subset_left).add (b.mono Set.inter_subset_right),
      fun z => congrArg₂ (· + ·) (e z) (a z)⟩
  mul_mem' := by
    rintro f g ⟨F,U,hU,u,d,e⟩ ⟨G,W,hW,w,b,a⟩
    exact ⟨fun x => F x * G x, U ∩ W, hU.inter hW, fun z => ⟨u z,w z⟩,
      (d.mono Set.inter_subset_left).mul (b.mono Set.inter_subset_right),
      fun z => congrArg₂ (· * ·) (e z) (a z)⟩
  zero_mem' := ⟨fun _ => 0, Set.univ, isOpen_univ, fun _ => trivial,
    differentiableOn_const _, fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, Set.univ, isOpen_univ, fun _ => trivial,
    differentiableOn_const _, fun _ => rfl⟩

abbrev H := ↥hol

def coord : H := ⟨fun z => z, id, Set.univ, isOpen_univ, fun _ => trivial,
  differentiableOn_id, fun _ => rfl⟩

def mult (f : H) : Module.End ℂ H := LinearMap.mul ℂ H f

def algSpectrum {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) :
    Set ℂ := {a | ¬ Function.Bijective (fun v => T v - a • v)}

/-- A product representation uses no infinite sums. For the circle the entire
commutant has a simultaneous multiplication model with exact spectral mapping.
The eigenfunctionals are taken in the unrestricted algebraic dual. -/
theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V),
      (∀ v : V, v ≠ 0 → ∃ (a : ℂ) (φ : Module.Dual ℂ V),
        φ v ≠ 0 ∧ ∀ w, φ (T w) = a * φ w) ↔
      ∃ (I : Type) (d : I → ℂ) (J : V →ₗ[ℂ] (I → ℂ)),
        Function.Injective J ∧ ∀ v i, J (T v) i = d i * J v i) ∧
    (∀ a : ℂ, Function.Injective (fun f : H => mult coord f - a • f)) ∧
    (∀ (a : ℂ) (φ : Module.Dual ℂ H), φ ≠ 0 →
      ((∀ f, φ (mult coord f) = a * φ f) ↔
        ∃ z : Circle, (z : ℂ) = a ∧ ∀ f : H, φ f = φ 1 * f.val z)) ∧
    (∀ T : Module.End ℂ H, Commute T (mult coord) ↔ ∃! g : H, T = mult g) ∧
    (∀ g : H, algSpectrum (mult g) = Set.range g.val) := by
  sorry

end
end OMA.S_mo_319642_c2
