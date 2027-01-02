import OMAStatements.S_mo_155506_c2
import Mathlib

namespace MO155506C2
open OMA.S_mo_155506_c2 Equiv

variable {n : ℕ}

/-- The Jucys-Murphy element acting on the regular representation. -/
def Jm (i : Fin n) : Module.End ℂ (M n) := ∑ j ∈ Finset.Iio i, P (swap j i)

theorem P_apply (σ : Perm (Fin n)) (f : M n) (τ : Perm (Fin n)) : P σ f τ = f (σ⁻¹ * τ) := rfl

theorem Y_apply (Λ : Fin n → ℂ) (i : Fin n) (f : M n) (τ : Perm (Fin n)) : Y Λ i f τ = Λ (τ⁻¹ i) * f τ := rfl

theorem J_apply (i : Fin n) (f : M n) (τ : Perm (Fin n)) :
    Jm i f τ = ∑ j ∈ Finset.Iio i, f (swap j i * τ) := by
  simp [Jm, LinearMap.sum_apply, Finset.sum_apply, P_apply, swap_inv]

theorem X_eq (Λ : Fin n → ℂ) (i : Fin n) : X Λ i = Y Λ i + Jm i := rfl

theorem J_comm_lt (i k : Fin n) (h : i < k) : Jm i * Jm k = Jm k * Jm i := by
  refine LinearMap.ext fun f => ?_; funext τ
  rw [Module.End.mul_apply, Module.End.mul_apply, J_apply, J_apply]
  simp only [J_apply]
  rw [Finset.sum_comm (s := Finset.Iio k)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j < i := Finset.mem_Iio.1 hj
  refine Finset.sum_bij (fun l _ => swap j i l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Iio] at hl ⊢
    rw [swap_apply_def]
    split_ifs
    · exact h
    · exact hji.trans h
    · exact hl
  · intro a _ b _ hab; exact (swap j i).injective hab
  · intro b hb
    refine ⟨swap j i b, ?_, by simp⟩
    rw [Finset.mem_Iio] at hb ⊢
    rw [swap_apply_def]
    split_ifs
    · exact h
    · exact hji.trans h
    · exact hb
  · intro l _
    congr 1
    have hk : swap j i k = k := swap_apply_of_ne_of_ne (hji.trans h).ne' h.ne'
    have : swap (swap j i l) k = swap j i * swap l k * swap j i := by
      have := Equiv.swap_apply_apply (swap j i) l k
      rw [hk] at this
      rw [this, swap_inv]
    rw [this]
    simp only [← mul_assoc, swap_mul_self, one_mul]

theorem J_comm (i k : Fin n) : Jm i * Jm k = Jm k * Jm i := by
  rcases lt_trichotomy i k with h | rfl | h
  · exact J_comm_lt i k h
  · rfl
  · exact (J_comm_lt k i h).symm

theorem JY_comm (Λ : Fin n → ℂ) (i k : Fin n) (h : i < k) : Jm i * Y Λ k = Y Λ k * Jm i := by
  refine LinearMap.ext fun f => ?_; funext τ
  rw [Module.End.mul_apply, Module.End.mul_apply, J_apply, Y_apply, J_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j < i := Finset.mem_Iio.1 hj
  have hk : swap j i k = k := swap_apply_of_ne_of_ne (hji.trans h).ne' h.ne'
  rw [Y_apply, mul_inv_rev, swap_inv, Perm.mul_apply, hk]

theorem YY_comm (Λ : Fin n → ℂ) (i k : Fin n) : Y Λ i * Y Λ k = Y Λ k * Y Λ i := by
  refine LinearMap.ext fun f => ?_; funext τ
  simp only [Module.End.mul_apply, Y_apply]; ring

/-- If all `xᵢ` commute on `M_Λ` then `Λ` is constant. -/
theorem const_of_comm (Λ : Fin n → ℂ) (h : ∀ i k, X Λ i * X Λ k = X Λ k * X Λ i) (i k : Fin n)
    (hik : i < k) : Λ i = Λ k := by
  have h1 : Y Λ i * Jm k = Jm k * Y Λ i := by
    have := h i k
    rw [X_eq, X_eq, add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, YY_comm Λ i k, J_comm i k,
      JY_comm Λ i k hik] at this
    have e : Y Λ i * Jm k - Jm k * Y Λ i = 0 := by
      have := sub_eq_zero.2 this
      rw [← this]; abel
    exact sub_eq_zero.1 e
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single (swap i k) 1)) 1
  rw [Module.End.mul_apply, Module.End.mul_apply, Y_apply, J_apply, J_apply] at h2
  have inj : ∀ j, swap j k * 1 = swap i k → j = i := fun j hj => by
    have := congrArg (fun s : Perm (Fin n) => s k) hj
    simpa using this
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at h2
  · rw [Y_apply] at h2
    simpa using h2
  · intro j _ hj
    rw [Y_apply, Pi.single_eq_of_ne (fun e => hj (inj j e)), mul_zero]
  · intro hn; exact absurd (Finset.mem_Iio.2 hik) hn
  · intro j _ hj
    rw [Pi.single_eq_of_ne (fun e => hj (inj j e))]
  · intro hn; exact absurd (Finset.mem_Iio.2 hik) hn

/-- The Jucys-Murphy elements have a common eigenbasis in the regular representation. -/
theorem J_basis (n : ℕ) : ∃ v : Module.Basis (Perm (Fin n)) ℂ (M n), ∀ i σ, ∃ c : ℂ, Jm i (v σ) = c • v σ := by
  classical
  let e : EuclideanSpace ℂ (Perm (Fin n)) ≃ₗ[ℂ] M n := WithLp.linearEquiv 2 ℂ (M n)
  let T : Fin n → Module.End ℂ (EuclideanSpace ℂ (Perm (Fin n))) := fun i =>
    (e.symm : M n →ₗ[ℂ] _) ∘ₗ Jm i ∘ₗ (e : _ →ₗ[ℂ] M n)
  have hT : ∀ i f τ, (T i f) τ = ∑ j ∈ Finset.Iio i, f (swap j i * τ) := fun i f τ => J_apply i (e f) τ
  have hs : ∀ i, (T i).IsSymmetric := by
    intro i f g
    simp only [PiLp.inner_apply, hT]
    simp only [RCLike.inner_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft (swap j i)) _ _ fun τ => ?_
    simp
  have hc : Pairwise (Function.onFun Commute T) := by
    intro i k _
    show T i * T k = T k * T i
    have := J_comm i k
    refine LinearMap.ext fun f => ?_
    have h2 := LinearMap.congr_fun this (e f)
    simp only [Module.End.mul_apply] at h2
    simp only [T, Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, h2]
  have hI := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs hc
  let b := hI.collectedBasis fun χ => Module.Free.chooseBasis ℂ _
  let b' := b.map e
  let ι := b'.indexEquiv (Pi.basisFun ℂ (Perm (Fin n)))
  refine ⟨b'.reindex ι, fun i σ => ⟨(ι.symm σ).1 i, ?_⟩⟩
  have hm := hI.collectedBasis_mem (fun χ => Module.Free.chooseBasis ℂ _) (ι.symm σ)
  have hm2 := Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hm i)
  have hm3 := congrArg e hm2
  rw [map_smul] at hm3
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
  exact hm3

end MO155506C2

open OMA.S_mo_155506_c2 MO155506C2 Equiv in
theorem OMA.solution : type_of% @OMA.S_mo_155506_c2.main := by
  intro n Λ
  refine ⟨⟨?_, YY_comm Λ, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro σ τ
    refine LinearMap.ext fun f => ?_; funext ρ
    simp [Module.End.mul_apply, P_apply, mul_assoc]
  · intro σ i
    refine LinearMap.ext fun f => ?_; funext ρ
    simp [Module.End.mul_apply, P_apply, Y_apply]
  · intro i
    funext ρ
    rw [Y_apply]
    by_cases h : ρ = 1
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · intro σ
    funext ρ
    rw [P_apply]
    by_cases h : ρ = σ
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
      intro h'; exact h (inv_mul_eq_one.1 h').symm
  · rintro ⟨v, hv⟩
    have hcomm : ∀ i k, X Λ i * X Λ k = X Λ k * X Λ i := fun i k => by
      refine v.ext fun σ => ?_
      obtain ⟨a, ha⟩ := hv i σ
      obtain ⟨b, hb⟩ := hv k σ
      rw [Module.End.mul_apply, Module.End.mul_apply, ha, hb, map_smul, map_smul, ha, hb, smul_comm]
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact const_of_comm Λ hcomm i j h
    · rfl
    · exact (const_of_comm Λ hcomm j i h).symm
  · intro h
    obtain ⟨v, hv⟩ := J_basis n
    refine ⟨v, fun i σ => ?_⟩
    obtain ⟨c, hc⟩ := hv i σ
    refine ⟨Λ i + c, ?_⟩
    have hY : Y Λ i (v σ) = Λ i • v σ := by
      funext ρ
      rw [Y_apply, h (ρ⁻¹ i) i]; rfl
    rw [X_eq, LinearMap.add_apply, hY, hc, add_smul]
