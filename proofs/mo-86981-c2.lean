import OMAStatements.S_mo_86981_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_86981_c2

noncomputable def poly {n : ℕ} {ι : Type} [Fintype ι] (b : ι → Ambient n) (P : Plane n) :
    MvPolynomial ι ℝ :=
  ∑ k, (∑ i, MvPolynomial.C ((P.val.starProjection (b i)) k) * MvPolynomial.X i) ^ 2

lemma eval_poly {n : ℕ} {ι : Type} [Fintype ι] (b : ι → Ambient n) (P : Plane n) (c : ι → ℝ) :
    MvPolynomial.eval c (poly b P) = reading P (∑ i, c i • b i) := by
  unfold poly reading
  rw [EuclideanSpace.norm_sq_eq]
  simp [map_sum, mul_comm]

lemma plane_le {n : ℕ} (P Q : Plane n) (h : ∀ x, reading P x = reading Q x) :
    P.val ≤ Q.val := by
  intro x hx
  rw [Submodule.mem_iff_norm_starProjection] at hx ⊢
  have := h x
  unfold reading at this
  rw [← hx]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this).symm

lemma plane_eq {n : ℕ} (P Q : Plane n) (h : ∀ x, reading P x = reading Q x) : P = Q :=
  Subtype.ext (le_antisymm (plane_le P Q h) (plane_le Q P fun x => (h x).symm))

end OMA_Helpers

open OMA.S_mo_86981_c2 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_86981_c2.main := by
  intro n Γ _ _ P Q
  constructor
  swap
  · rintro ⟨σ, h⟩ x _
    exact ⟨σ, fun i => by rw [h i]⟩
  intro h
  classical
  haveI : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  haveI : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  let b₀ := Module.finBasis ℤ Γ
  let b := b₀.ofZLatticeBasis ℝ Γ
  let F : Equiv.Perm (Fin n) → MvPolynomial (Fin (Module.finrank ℤ Γ)) ℝ := fun σ =>
    ∑ i, (poly b (P i) - poly b (Q (σ i))) ^ 2
  have hF : ∏ σ, F σ = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℝ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro c hc
    have hc' : ∀ i, ∃ z : ℤ, (z : ℝ) = c i := fun i => hc i (Set.mem_univ i)
    choose z hz using hc'
    have hx : ∑ i, c i • b i ∈ Γ := by
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← hz i, Int.cast_smul_eq_zsmul]
      refine Γ.smul_mem _ ?_
      simp only [b, Module.Basis.ofZLatticeBasis_apply]
      exact (b₀ i).2
    obtain ⟨σ, hσ⟩ := h _ hx
    rw [map_prod, map_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ σ)
    simp only [F, map_sum, map_pow, map_sub, eval_poly]
    exact Finset.sum_eq_zero fun i _ => by rw [hσ i]; simp
  obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.1 hF
  refine ⟨σ, fun i => plane_eq _ _ fun x => ?_⟩
  have h1 := congrArg (MvPolynomial.eval (b.repr x)) hσ
  simp only [F, map_sum, map_pow, map_sub, eval_poly, map_zero, b.sum_repr] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
