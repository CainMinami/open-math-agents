import OMAStatements.S_mo_270904_c2
import Mathlib

open CategoryTheory

namespace X3_270904

abbrev M := FreeMonoid Type

def Fn : SingleObj M ⥤ Type where
  obj _ := ℕ
  map f := TypeCat.ofHom (fun n : ℕ => n + FreeMonoid.length (f : M))
  map_id _ := by
    ext n
    simp [SingleObj.id_as_one]
  map_comp f g := by
    ext n
    have := FreeMonoid.length_mul (α := Type) g f
    simp [SingleObj.comp_as_mul]
    omega

theorem notSmall : ¬ LocallySmall.{0} (SingleObj M) := by
  intro h
  have : Small.{0} M := h.hom_small (SingleObj.star M) (SingleObj.star M)
  have : Small.{0} Type := small_of_injective (f := fun t : Type => (FreeMonoid.of t : M))
    FreeMonoid.of_injective
  exact not_small_type.{0, 0} this

theorem reflects : Fn.ReflectsIsomorphisms := by
  constructor
  intro A B f hf
  rw [isIso_iff_bijective] at hf
  obtain ⟨k, hk⟩ := hf.2 (0 : ℕ)
  have key : ∀ k : ℕ, k + FreeMonoid.length (show M from f) = 0 →
      FreeMonoid.length (show M from f) = 0 := by intro k h; omega
  have h1 : (show M from f) = 1 := FreeMonoid.length_eq_zero.mp (key k hk)
  refine ⟨⟨show B ⟶ A from (1 : M), ?_, ?_⟩⟩
  · rw [SingleObj.comp_as_mul, SingleObj.id_as_one]
    change (1 : M) * (show M from f) = 1
    rw [h1, one_mul]
  · rw [SingleObj.comp_as_mul, SingleObj.id_as_one]
    change (show M from f) * (1 : M) = 1
    rw [h1, one_mul]

end X3_270904

theorem OMA.solution : type_of% @OMA.S_mo_270904_c2.main := by
  refine ⟨⟨SingleObj X3_270904.M, inferInstance, X3_270904.notSmall, X3_270904.Fn,
    X3_270904.reflects⟩, ?_⟩
  intro C _ F hF _
  exact ⟨fun X Y => small_of_injective (f := fun g : X ⟶ Y => F.map g) F.map_injective⟩
