import OMAStatements.S_mo_476989_c2
import Mathlib

open Filter Topology

namespace GNSImpl

open OMA.S_mo_476989_c2

variable {A H : Type} [Ring A] [StarRing A] [Algebra ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

/-- The orbit map of a vector. -/
noncomputable def orb (ξ : H) : A →ₗ[ℂ] H where
  toFun a := π a ξ
  map_add' a b := by simp
  map_smul' c a := by simp

theorem orb_apply (ξ : H) (a : A) : orb π ξ a = π a ξ := rfl

/-- Norms on an orbit are given by the vector functional. -/
theorem inner_orb (ξ : H) (a : A) : inner ℂ (π a ξ) (π a ξ) = inner ℂ ξ (π (star a * a) ξ) := by
  rw [map_mul, map_star, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- Uniqueness of the GNS construction, applied to `π ∘ α` and `π`. -/
theorem build (Ω ξ : H) (α : A ≃⋆ₐ[ℂ] A) (hΩ : DenseRange fun a => π a Ω) (hξ : DenseRange fun a => π a ξ)
    (h : ∀ a, inner ℂ Ω (π (α a) Ω) = inner ℂ ξ (π a ξ)) :
    ∃ U : H ≃ₗᵢ[ℂ] H, Implements π α U ∧ U ξ = Ω := by
  let f : A ≃ₗ[ℂ] A :=
    { toFun := α
      invFun := α.symm
      map_add' := map_add α
      map_smul' := map_smul α
      left_inv := α.symm_apply_apply
      right_inv := α.apply_symm_apply }
  have hf : ∀ a, f a = α a := fun _ => rfl
  have hnorm : ∀ a, ‖orb π Ω (f a)‖ = ‖orb π ξ a‖ := by
    intro a
    have h1 : inner ℂ (orb π Ω (f a)) (orb π Ω (f a)) = inner ℂ (orb π ξ a) (orb π ξ a) := by
      rw [orb_apply, orb_apply, inner_orb, inner_orb, hf, ← map_star, ← map_mul, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖orb π Ω (f a)‖ ^ 2 = ‖orb π ξ a‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  let U : H ≃ₗᵢ[ℂ] H := f.extendOfIsometry (orb π ξ) (orb π Ω) hξ hΩ hnorm
  have hU : ∀ a, U (π a ξ) = π (α a) Ω := fun a =>
    f.extendOfIsometry_eq (orb π ξ) (orb π Ω) hξ hΩ hnorm a
  refine ⟨U, fun a x => ?_, ?_⟩
  · refine hξ.induction_on (p := fun x => U (π a x) = π (α a) (U x)) x ?_ fun b => ?_
    · exact isClosed_eq (U.continuous.comp (π a).continuous) ((π (α a)).continuous.comp U.continuous)
    · have h1 : π a (π b ξ) = π (a * b) ξ := by rw [map_mul]; rfl
      rw [h1, hU, hU, map_mul, map_mul]; rfl
  · have := hU 1
    simpa using this

/-- In an irreducible representation every non-zero vector is cyclic. -/
theorem cyclic_of_irreducible (hπ : Irreducible π) {ξ : H} (hξ : ξ ≠ 0) : DenseRange fun a => π a ξ := by
  let K : Submodule ℂ H := (LinearMap.range (orb π ξ)).topologicalClosure
  have hinv : ∀ a, ∀ x ∈ K, π a x ∈ K := by
    intro a x hx
    have hx' : x ∈ closure (LinearMap.range (orb π ξ) : Set H) := hx
    refine map_mem_closure (π a).continuous hx' ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨a * b, ?_⟩
    rw [orb_apply, orb_apply, map_mul]; rfl
  have hmem : ξ ∈ K := Submodule.le_topologicalClosure _ ⟨1, by rw [orb_apply, map_one]; rfl⟩
  rcases hπ K (Submodule.isClosed_topologicalClosure _) hinv with h | h
  · rw [h] at hmem
    exact absurd ((Submodule.mem_bot ℂ).1 hmem) hξ
  · intro x
    have : x ∈ K := by rw [h]; trivial
    exact this

end GNSImpl

open GNSImpl OMA.S_mo_476989_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_476989_c2.main := by
  intro A H _ _ _ _ _ _ π Ω α hΩ1 hΩ
  refine ⟨fun hπ => ⟨?_, ?_⟩, fun h => build π Ω Ω α hΩ hΩ h, ?_⟩
  · rintro ⟨U, hU⟩
    refine ⟨U.symm Ω, fun a => ?_⟩
    have h1 : U (π a (U.symm Ω)) = π (α a) Ω := by rw [hU, U.apply_symm_apply]
    rw [← h1, ← U.inner_map_map (U.symm Ω), U.apply_symm_apply]
  · rintro ⟨ξ, h⟩
    have hξ : ξ ≠ 0 := by
      rintro rfl
      have h1 := h 1
      rw [map_one, map_one] at h1
      have h2 : inner ℂ Ω Ω = (0 : ℂ) := by simpa using h1
      rw [inner_self_eq_zero] at h2
      rw [h2, norm_zero] at hΩ1
      exact zero_ne_one hΩ1
    obtain ⟨U, hU, -⟩ := build π Ω ξ α hΩ (cyclic_of_irreducible π hπ hξ) h
    exact ⟨U, hU⟩
  · intro U hU ι l a T hT x y
    have h1 : ∀ S : H →L[ℂ] H, inner ℂ x (U (S (U.symm y))) = inner ℂ (U.symm x) (S (U.symm y)) := fun S => by
      rw [← U.inner_map_map (U.symm x), U.apply_symm_apply]
    rw [h1]
    refine (hT (U.symm x) (U.symm y)).congr fun i => ?_
    rw [← h1, hU, U.apply_symm_apply]
