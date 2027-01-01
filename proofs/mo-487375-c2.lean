import OMAStatements.S_mo_487375_c2
import Mathlib

namespace W487375
open OMA.S_mo_487375_c2 PiTensorProduct

noncomputable abbrev B (K : Type) [CommRing K] (n r : ℕ) :
    Module.Basis (Fin r → Fin n) K (PiTensorProduct K (fun _ : Fin r => Fin n → K)) :=
  Basis.piTensorProduct (fun _ => Pi.basisFun K (Fin n))

lemma reindex_B (K : Type) [CommRing K] (n r : ℕ) (σ : Equiv.Perm (Fin r)) (p : Fin r → Fin n) :
    reindex K (fun _ : Fin r => Fin n → K) σ (B K n r p) = B K n r (p ∘ σ.symm) := by
  simp only [B, Basis.piTensorProduct_apply, reindex_tprod]
  rfl

lemma faithful (K : Type) [CommRing K] (n r : ℕ) (h : r ≤ n) (c : Equiv.Perm (Fin r) → K)
    (hc : ∀ x, act K n r c x = 0) : c = 0 := by
  let ι : Fin r → Fin n := Fin.castLE h
  have hι : Function.Injective ι := Fin.castLE_injective h
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin r) => ι ∘ σ.symm) := by
    intro σ τ hστ
    have : (σ.symm : Fin r → Fin r) = τ.symm := by
      funext i
      exact hι (congrFun hστ i)
    have h2 : σ.symm = τ.symm := Equiv.ext (congrFun this)
    simpa using congrArg Equiv.symm h2
  have hli := (B K n r).linearIndependent.comp _ hinj
  have h0 := hc (B K n r ι)
  simp only [act, reindex_B] at h0
  funext σ
  exact Fintype.linearIndependent_iff.1 hli c h0 σ

lemma antisym (K : Type) [CommRing K] (n r : ℕ) (h : n < r) (x) :
    act K n r (fun σ => ((Equiv.Perm.sign σ : ℤ) : K)) x = 0 := by
  classical
  have key : ∀ p : Fin r → Fin n, act K n r (fun σ => ((Equiv.Perm.sign σ : ℤ) : K)) (B K n r p) = 0 := by
    intro p
    obtain ⟨a, b, hab, hp⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simpa using h)
    let τ := Equiv.swap a b
    have hτ : p ∘ τ.symm = p := by
      funext i
      simp only [Function.comp_apply, τ, Equiv.symm_swap]
      rcases eq_or_ne i a with rfl | hia
      · simp [hp]
      rcases eq_or_ne i b with rfl | hib
      · simp [hp]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
    unfold act
    refine Finset.sum_involution (fun σ _ => σ * τ) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro σ _
      rw [reindex_B, reindex_B]
      have e1 : p ∘ ⇑(σ * τ).symm = p ∘ ⇑σ.symm := by
        funext i
        simp only [Function.comp_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
        exact congrFun hτ _
      have e2 : Equiv.Perm.sign (σ * τ) = - Equiv.Perm.sign σ := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, mul_neg, mul_one]
      simp only [e1, e2]
      simp only [Units.val_neg, Int.cast_neg]
      rw [← add_smul, add_neg_cancel, zero_smul]
    · intro σ _ _ hσ
      have : τ = 1 := by simpa using hσ
      exact hab (by simpa [τ, eq_comm] using congrArg (fun f : Equiv.Perm (Fin r) => f a) this)
    · intro σ _
      simp [τ, mul_assoc]
  have : act K n r (fun σ => ((Equiv.Perm.sign σ : ℤ) : K)) =
      fun x => (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : K) •
        (reindex K (fun _ : Fin r => Fin n → K) σ).toLinearMap) x := by
    funext x
    simp [act]
  rw [this]
  have h2 : (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : K) •
        (reindex K (fun _ : Fin r => Fin n → K) σ).toLinearMap) = 0 := by
    refine (B K n r).ext fun p => ?_
    have := key p
    simpa [act] using this
  rw [h2]
  rfl

end W487375

open W487375 in
theorem OMA.solution : type_of% @OMA.S_mo_487375_c2.main := by
  intro K _ n r
  refine ⟨fun h c hc => faithful K n r h c hc, fun h hK => ⟨?_, fun x => antisym K n r h x⟩⟩
  intro h0
  have := congrFun h0 1
  simp at this
