import OMAStatements.S_mo_470825_c2
import Mathlib

namespace PA470825
open TensorProduct OMA.S_mo_470825_c2

variable {k A H : Type} [Field k] [CommRing A] [Algebra k A] [CommRing H] [Algebra k H]

/-- An element of `B ⊗ H` killed by all slices `id ⊗ φ` is zero. -/
lemma slice_zero {B : Type} [CommRing B] [Algebra k B] (z : B ⊗[k] H)
    (h : ∀ φ : H →ₗ[k] k, TensorProduct.rid k B (φ.lTensor B z) = 0) : z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k H
  have key : ∀ z : B ⊗[k] H, ∀ i, (TensorProduct.equivFinsuppOfBasisRight b z) i =
      TensorProduct.rid k B ((b.coord i).lTensor B z) := by
    intro z i
    induction z with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
    | tmul u v => simp
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [key, h]; simp

lemma slice_map {B : Type} [CommRing B] [Algebra k B] (x : A →ₐ[k] B) (φ : H →ₗ[k] k) (z : A ⊗[k] H) :
    TensorProduct.rid k B (φ.lTensor B (Algebra.TensorProduct.map x (AlgHom.id k H) z)) =
      x (TensorProduct.rid k A (φ.lTensor A z)) := by
  induction z with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp

lemma act_eq {B B' : Type} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (ρ : A →ₐ[k] A ⊗[k] H)
    (x : A →ₐ[k] B) (f : B →ₐ[k] B') (g : H →ₐ[k] B') (a : A) :
    act ρ g (f.comp x) a = Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
      (Algebra.TensorProduct.map x (AlgHom.id k H) (ρ a)) := by
  have : Algebra.TensorProduct.lift (f.comp x) g (fun _ _ => Commute.all _ _) =
      (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)).comp
        (Algebra.TensorProduct.map x (AlgHom.id k H)) := by
    ext <;> simp
  exact congrArg (fun F : A ⊗[k] H →ₐ[k] B' => F (ρ a)) this

/-- The three forms of being fixed. -/
lemma kills_of_univ {B : Type} [CommRing B] [Algebra k B] (ρ : A →ₐ[k] A ⊗[k] H) (x : A →ₐ[k] B)
    (h : act ρ (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H)
          ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H).comp x) =
        (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H).comp x) :
    fixedIdeal ρ ≤ RingHom.ker x := by
  rw [fixedIdeal, Ideal.span_le]
  rintro _ ⟨a, φ, rfl⟩
  have h1 := congrArg (fun F : A →ₐ[k] B ⊗[k] H => F a) h
  simp only [act_eq] at h1
  have h2 : Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H)
      (Algebra.TensorProduct.includeRight : H →ₐ[k] B ⊗[k] H) (fun _ _ => Commute.all _ _) =
      AlgHom.id k (B ⊗[k] H) := by ext <;> simp
  rw [h2] at h1
  have h3 : Algebra.TensorProduct.map x (AlgHom.id k H) (ρ a - a ⊗ₜ[k] 1) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa using h1
  change x _ = 0
  rw [← slice_map, h3]; simp

lemma fixed_of_kills {B : Type} [CommRing B] [Algebra k B] (ρ : A →ₐ[k] A ⊗[k] H) (x : A →ₐ[k] B)
    (h : fixedIdeal ρ ≤ RingHom.ker x) : IsFixed ρ x := by
  intro B' _ _ f g
  ext a
  have h3 : Algebra.TensorProduct.map x (AlgHom.id k H) (ρ a - a ⊗ₜ[k] 1) = 0 := by
    apply slice_zero
    intro φ
    rw [slice_map]
    exact h (Ideal.subset_span ⟨a, φ, rfl⟩)
  rw [map_sub, sub_eq_zero] at h3
  rw [act_eq, h3]
  simp

end PA470825

open TensorProduct OMA.S_mo_470825_c2 PA470825 in
theorem OMA.solution : type_of% @OMA.S_mo_470825_c2.main := by
  intro k A H _ _ _ _ _ ρ
  refine ⟨fun B _ _ x => ⟨fun h => h _ _ _, fun h => fixed_of_kills ρ x (kills_of_univ ρ x h)⟩, ?_, ?_⟩
  · intro B C _ _ _ _ x f h B' _ _ f' g
    exact h B' (f'.comp f) g
  · intro B _ _
    refine ⟨?_, ?_, ?_⟩
    · intro y _
      refine fixed_of_kills ρ _ fun a ha => ?_
      change y (Ideal.Quotient.mk _ a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
    · intro y _ z _ h
      exact Ideal.Quotient.algHom_ext _ h
    · intro x hx
      have hk := kills_of_univ ρ x (hx _ _ _)
      refine ⟨Ideal.Quotient.liftₐ _ x fun a ha => hk ha, trivial, ?_⟩
      ext a; rfl
