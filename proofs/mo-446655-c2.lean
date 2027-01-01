import OMAStatements.S_mo_446655_c2
import Mathlib

/-! Kadison-Schwarz for completely positive maps, equality case, and a 2-norm computation. -/

namespace TauUcpPf

open OMA.S_mo_446655_c2 Filter
open scoped ComplexOrder CStarAlgebra

variable {M N : Type} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]

lemma quad_nonneg (A : CStarMatrix (Fin 2) (Fin 2) N) (hA : 0 ≤ A) (v w : N) :
    0 ≤ star v * A 0 0 * v + star v * A 0 1 * w + star w * A 1 0 * v + star w * A 1 1 * w := by
  rw [StarOrderedRing.nonneg_iff] at hA
  induction hA using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    have h := add_nonneg (star_mul_self_nonneg (s 0 0 * v + s 0 1 * w))
      (star_mul_self_nonneg (s 1 0 * v + s 1 1 * w))
    convert h using 1
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two, star_add, star_mul]
    noncomm_ring
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_nonneg hx hy using 1
    simp only [CStarMatrix.add_apply]
    noncomm_ring

lemma gram_nonneg (x : M) :
    0 ≤ (CStarMatrix.ofMatrix !![1, x; star x, star x * x] : CStarMatrix (Fin 2) (Fin 2) M) := by
  have h := star_mul_self_nonneg
    (CStarMatrix.ofMatrix !![1, x; 0, 0] : CStarMatrix (Fin 2) (Fin 2) M)
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]

lemma schwarz {ψ : M →CP N} (h1 : ψ 1 = 1) (x : M) :
    ψ (star x) = star (ψ x) ∧ star (ψ x) * ψ x ≤ ψ (star x * x) := by
  have hs : ψ (star x) = star (ψ x) := map_star ψ x
  refine ⟨hs, ?_⟩
  have h := quad_nonneg _ (ψ.map_cstarMatrix_nonneg _ (gram_nonneg x)) (-(ψ x)) 1
  simp [CStarMatrix.map_apply, h1, hs] at h
  exact h

lemma isHom_of_eq {φ : M →ₗ[ℂ] N} (h1 : φ 1 = 1) (hst : ∀ x, φ (star x) = star (φ x))
    (h : ∀ x, φ (star x * x) = star (φ x) * φ x) : IsStarHom φ := by
  have key : ∀ x y, φ (star x * y) = star (φ x) * φ y := by
    intro x y
    have e1 := h (x + y)
    have e2 := h (x + Complex.I • y)
    have hx := h x
    have hy := h y
    simp only [star_add, add_mul, mul_add, map_add, hx, hy, star_smul, smul_mul_assoc,
      mul_smul_comm, map_smul, smul_smul, Complex.star_def, Complex.conj_I] at e1 e2
    have f1 : (φ (star x * y) - star (φ x) * φ y) + (φ (star y * x) - star (φ y) * φ x) = 0 := by
      rw [← sub_eq_zero.2 e1]; abel
    have f2 : Complex.I • ((φ (star x * y) - star (φ x) * φ y)
        - (φ (star y * x) - star (φ y) * φ x)) = 0 := by
      rw [smul_sub, smul_sub, smul_sub]
      rw [← sub_eq_zero.2 e2]; module
    have f3 := (smul_eq_zero.1 f2).resolve_left Complex.I_ne_zero
    have f4 : (2 : ℂ) • (φ (star x * y) - star (φ x) * φ y) = 0 := by
      have f5 := congrArg₂ (· + ·) f1 f3
      simp only [add_zero] at f5
      rw [← f5]; module
    exact sub_eq_zero.1 ((smul_eq_zero.1 f4).resolve_left two_ne_zero)
  have hm : ∀ x y, φ (x * y) = φ x * φ y := by
    intro x y
    have := key (star x) y
    rwa [star_star, hst, star_star] at this
  exact ⟨{ AlgHom.ofLinearMap φ h1 hm with map_star' := hst }, fun x => rfl⟩

lemma hom_facts {φ : M →ₗ[ℂ] N} (h : IsStarHom φ) :
    φ 1 = 1 ∧ (∀ x, φ (star x) = star (φ x)) ∧ ∀ x y, φ (x * y) = φ x * φ y := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨?_, fun x => ?_, fun x y => ?_⟩ <;> simp [← hπ, map_star]

lemma tau_facts {τM : M →ₗ[ℂ] ℂ} {τN : N →ₗ[ℂ] ℂ} {φ : M →ₗ[ℂ] N} (h : φ ∈ TauUCP τM τN) :
    (∀ x, φ (star x) = star (φ x)) ∧ ∀ x, star (φ x) * φ x ≤ φ (star x * x) := by
  obtain ⟨⟨ψ, rfl⟩, h1, -⟩ := h
  exact ⟨fun x => (schwarz (ψ := ψ) h1 x).1, fun x => (schwarz (ψ := ψ) h1 x).2⟩

lemma hom_mem {τM : M →ₗ[ℂ] ℂ} {τN : N →ₗ[ℂ] ℂ} {φ : M →ₗ[ℂ] N} (h : IsStarHom φ)
    (ht : ∀ x, τN (φ x) = τM x) : φ ∈ TauUCP τM τN := by
  refine ⟨?_, (hom_facts h).1, ht⟩
  obtain ⟨π, hπ⟩ := h
  refine ⟨CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π, ?_⟩
  ext x
  exact hπ x

lemma iso_iff {τM : M →ₗ[ℂ] ℂ} {τN : N →ₗ[ℂ] ℂ} (hN : IsFaithfulTrace τN) {φ : M →ₗ[ℂ] N}
    (h : φ ∈ TauUCP τM τN) :
    IsStarHom φ ↔ ∀ x, τN (star (φ x) * φ x) = τM (star x * x) := by
  obtain ⟨hst, hsc⟩ := tau_facts h
  constructor
  · intro hh x
    obtain ⟨-, a, b⟩ := hom_facts hh
    rw [← a, ← b, h.2.2]
  · intro hx
    refine isHom_of_eq h.2.1 hst fun x => ?_
    have := hN.faithful _ (sub_nonneg.2 (hsc x)) (by rw [map_sub, h.2.2, hx, sub_self])
    exact sub_eq_zero.1 this

lemma extreme {τM : M →ₗ[ℂ] ℂ} {τN : N →ₗ[ℂ] ℂ} {φ : M →ₗ[ℂ] N} (h : IsStarHom φ)
    (ht : ∀ x, τN (φ x) = τM x) : φ ∈ (TauUCP τM τN).extremePoints ℝ := by
  refine ⟨hom_mem h ht, ?_⟩
  rintro φ₁ h₁ φ₂ h₂ ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨-, hs, hm⟩ := hom_facts h
  have key : ∀ x, φ₁ x = φ₂ x := by
    intro x
    have e := hm (star x) x
    rw [hs] at e
    have s1 := smul_le_smul_of_nonneg_left ((tau_facts h₁).2 x) ha.le
    have s2 := smul_le_smul_of_nonneg_left ((tau_facts h₂).2 x) hb.le
    have s3 := add_le_add s1 s2
    have e' : a • φ₁ (star x * x) + b • φ₂ (star x * x)
      = star (a • φ₁ x + b • φ₂ x) * (a • φ₁ x + b • φ₂ x) := by simpa using e
    rw [e'] at s3
    have hb' : b = 1 - a := by linarith
    have s4 : (a * b) • (star (φ₁ x - φ₂ x) * (φ₁ x - φ₂ x)) ≤ 0 := by
      have := sub_nonpos.2 s3
      convert this using 1
      subst hb'
      simp only [star_add, star_sub, star_smul, star_trivial, add_mul, mul_add, sub_mul, mul_sub,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    have s5 : star (φ₁ x - φ₂ x) * (φ₁ x - φ₂ x) ≤ 0 := by
      have := smul_le_smul_of_nonneg_left s4 (inv_nonneg.2 (mul_pos ha hb).le)
      rwa [smul_smul, inv_mul_cancel₀ (mul_pos ha hb).ne', one_smul, smul_zero] at this
    have s6 := le_antisymm s5 (star_mul_self_nonneg _)
    exact sub_eq_zero.1 (CStarRing.star_mul_self_eq_zero_iff _ |>.1 s6)
  ext x
  have : (a • φ₁ + b • φ₂) x = a • φ₁ x + b • φ₂ x := rfl
  rw [this, ← key x, ← add_smul, hab, one_smul]

lemma limit {τM : M →ₗ[ℂ] ℂ} {τN : N →ₗ[ℂ] ℂ} (hN : IsFaithfulTrace τN) {φ : M →ₗ[ℂ] N}
    (h : φ ∈ TauUCP τM τN) {ι : Type} {l : Filter ι} [l.NeBot] {π : ι → M →ₗ[ℂ] N}
    (hπ : ∀ i, IsStarHom (π i) ∧ ∀ x, τN (π i x) = τM x)
    (hl : ∀ x y, Tendsto (fun i => τN (y * π i x)) l (nhds (τN (y * φ x)))) :
    IsStarHom φ ↔ ∀ x, Tendsto
        (fun i => τN (star (π i x - φ x) * (π i x - φ x))) l (nhds 0) := by
  have lim : ∀ x, Tendsto (fun i => τN (star (π i x - φ x) * (π i x - φ x))) l
      (nhds (τM (star x * x) - τN (star (φ x) * φ x))) := by
    intro x
    have a1 := hl x (star (φ x))
    have a2 := hl (star x) (φ x)
    have := ((tendsto_const_nhds (x := τM (star x * x))).sub a1).sub a2
      |>.add (tendsto_const_nhds (x := τN (star (φ x) * φ x)))
    have e : τM (star x * x) - τN (star (φ x) * φ x) =
        τM (star x * x) - τN (star (φ x) * φ x) - τN (φ x * φ (star x))
          + τN (star (φ x) * φ x) := by
      rw [(tau_facts h).1 x, hN.comm (φ x)]; ring
    rw [e]
    refine this.congr fun i => ?_
    obtain ⟨-, hs, hm⟩ := hom_facts (hπ i).1
    rw [star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub, ← hs, ← hm, (hπ i).2,
      hN.comm (φ x) (π i (star x))]
    ring
  rw [iso_iff hN h]
  constructor
  · intro hx x
    have := lim x
    rwa [hx x, sub_self] at this
  · intro hx x
    exact (sub_eq_zero.1 (tendsto_nhds_unique (lim x) (hx x))).symm

end TauUcpPf

theorem OMA.solution : type_of% @OMA.S_mo_446655_c2.main := by
  intro M N _ _ _ _ _ _ τM τN hM hN
  exact ⟨fun φ h ht => TauUcpPf.extreme h ht, fun φ h => TauUcpPf.iso_iff hN h,
    fun φ h ι l _ π hπ hl => TauUcpPf.limit hN h hπ hl⟩
