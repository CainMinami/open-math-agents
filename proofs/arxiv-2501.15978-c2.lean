import OMAStatements.S_arxiv_2501_15978_c2
import Mathlib

namespace W2ST
open Equiv OMA.S_arxiv_2501_15978_c2

lemma shift_comm {n : ℕ} (r : Perm (Fin n)) (T : Finset (Fin n)) (h : ∀ x, r x ∈ T ↔ x ∈ T) :
    Commute (rowShift r T h) r := by
  ext x
  simp only [Perm.mul_apply, rowShift]
  by_cases hx : x ∈ T
  · have hrx : r x ∈ T := (h x).2 hx
    rw [Perm.ofSubtype_apply_of_mem _ hrx, Perm.ofSubtype_apply_of_mem _ hx]
    simp [Perm.subtypePerm]
  · have hrx : r x ∉ T := fun H => hx ((h x).1 H)
    rw [Perm.ofSubtype_apply_of_not_mem _ hrx, Perm.ofSubtype_apply_of_not_mem _ hx]

lemma step {n : ℕ} (s t : Perm (Fin n) × Perm (Fin n)) (hm : Move s t) :
    (comm2 t).cycleType = (comm2 s).cycleType := by
  rcases hm with ⟨T, h, k, rfl⟩ | ⟨T, h, k, rfl⟩
  · set ρ := rowShift s.1 T h ^ k
    have hc : Commute ρ s.1 := (shift_comm s.1 T h).zpow_left k
    have e : comm2 (s.1, s.2 * ρ) = ρ⁻¹ * comm2 s * ρ⁻¹⁻¹ := by
      simp only [comm2, mul_inv_rev, inv_inv]
      have h1 : s.1⁻¹ * ρ⁻¹ = ρ⁻¹ * s.1⁻¹ := (hc.inv_inv).eq.symm
      calc s.1⁻¹ * (ρ⁻¹ * s.2⁻¹) * s.1 * (s.2 * ρ)
          = (s.1⁻¹ * ρ⁻¹) * s.2⁻¹ * s.1 * s.2 * ρ := by group
        _ = ρ⁻¹ * (s.1⁻¹ * s.2⁻¹ * s.1 * s.2) * ρ := by rw [h1]; group
    rw [e, Perm.cycleType_conj]
  · set σ := rowShift s.2 T h ^ k
    have hc : Commute σ s.2 := (shift_comm s.2 T h).zpow_left k
    have e : comm2 (s.1 * σ, s.2) = σ⁻¹ * comm2 s * σ⁻¹⁻¹ := by
      simp only [comm2, mul_inv_rev, inv_inv]
      have h1 : σ * s.2 = s.2 * σ := hc.eq
      calc σ⁻¹ * s.1⁻¹ * s.2⁻¹ * (s.1 * σ) * s.2
          = σ⁻¹ * s.1⁻¹ * s.2⁻¹ * s.1 * (σ * s.2) := by group
        _ = σ⁻¹ * (s.1⁻¹ * s.2⁻¹ * s.1 * s.2) * σ := by rw [h1]; group
    rw [e, Perm.cycleType_conj]

end W2ST

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15978_c2.main := by
  intro n s t h
  induction h with
  | refl => rfl
  | tail _ hm ih => exact (W2ST.step _ _ hm).trans ih
