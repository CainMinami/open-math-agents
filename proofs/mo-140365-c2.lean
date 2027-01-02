import OMAStatements.S_mo_140365_c2

open TensorProduct Coalgebra
namespace OMA.S_mo_140365_c2

variable {K A : Type} [Field K] [Ring A] [Bialgebra K A]

private theorem test (f g : TensorAlgebra K A →ₐ[K] A)
    (m : A ⊗[K] A →ₗ[K] A)
    (hm : ∀ a b, m (a ⊗ₜ[K] b) = f (TensorAlgebra.ι K a) * g (TensorAlgebra.ι K b)) :
    triangle K A f g ↔ m ∘ₗ comul = Algebra.linearMap K A ∘ₗ counit := by
  constructor
  · rintro ⟨c, hp, hd⟩
    have hc : c.toLinearMap.comp (TensorAlgebra.ι K) = m := by
      apply TensorProduct.ext'
      intro a b
      have h := DFunLike.congr_fun hp (FreeAlgebra.ι K (a,b))
      simp [purePairs, copair, words] at h
      rw [hm]
      exact h
    rw [← hc]
    apply LinearMap.ext
    intro a
    have h := DFunLike.congr_fun hd (FreeAlgebra.ι K a)
    simp [delta, evaluate] at h
    exact h
  · intro h
    refine ⟨TensorAlgebra.lift K m, ?_, ?_⟩
    · apply FreeAlgebra.hom_ext
      funext p
      simp [purePairs, words, copair, hm]
    · apply FreeAlgebra.hom_ext
      funext a
      simp [delta, evaluate]
      exact DFunLike.congr_fun h a

private theorem both (i s : TensorAlgebra K A →ₐ[K] A)
    (hi : i.comp FreeAlgebra.toTensor = evaluate K A)
    (t : A →ₗ[K] A) (hs : ∀ a, s (TensorAlgebra.ι K a) = t a) :
    (triangle K A s i ∧ triangle K A i s) ↔
    (LinearMap.mul' K A ∘ₗ t.rTensor A ∘ₗ comul = Algebra.linearMap K A ∘ₗ counit ∧
     LinearMap.mul' K A ∘ₗ t.lTensor A ∘ₗ comul = Algebra.linearMap K A ∘ₗ counit) := by
  have hid (a : A) : i (TensorAlgebra.ι K a) = a := by
    simpa [evaluate] using DFunLike.congr_fun hi (FreeAlgebra.ι K a)
  exact and_congr
    (test s i (LinearMap.mul' K A ∘ₗ t.rTensor A) (by intro a b; simp [hs, hid]))
    (test i s (LinearMap.mul' K A ∘ₗ t.lTensor A) (by intro a b; simp [hs, hid]))

end OMA.S_mo_140365_c2

open OMA.S_mo_140365_c2

theorem OMA.solution : type_of% @OMA.S_mo_140365_c2.main := by
  intro K A _ _ b
  constructor
  · rintro ⟨i, s, hi, h⟩
    let t := s.toLinearMap.comp (TensorAlgebra.ι K)
    obtain ⟨hl, hr⟩ := (both i s hi t (fun _ => rfl)).mp h
    exact ⟨{ toBialgebra := b, antipode := t, mul_antipode_rTensor_comul := hl,
             mul_antipode_lTensor_comul := hr }, rfl⟩
  · rintro ⟨H, rfl⟩
    let i := TensorAlgebra.lift K (LinearMap.id : A →ₗ[K] A)
    have hi : i.comp FreeAlgebra.toTensor = evaluate K A := by
      apply FreeAlgebra.hom_ext
      funext a
      simp [i, evaluate]
    let t := HopfAlgebra.antipode K (A := A)
    refine ⟨i, TensorAlgebra.lift K t, hi, (both _ _ hi t (TensorAlgebra.lift_ι_apply t)).mpr ?_⟩
    exact ⟨H.mul_antipode_rTensor_comul, H.mul_antipode_lTensor_comul⟩
