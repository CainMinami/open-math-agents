import OMAStatements.S_mo_230406
import Mathlib

namespace OMA.P_mo_230406

open OMA.S_mo_230406 Matrix
open scoped commutatorElement MatrixGroups

/-- a commutator is `c` once `c g₂ g₁ = g₁ g₂` up to a scalar equal to one -/
lemma comm_val {R : Type*} [CommRing R] (g₁ g₂ : GL (Fin 2) R)
    (c : Matrix (Fin 2) (Fin 2) R) (d : R)
    (h : c * g₂.val * g₁.val = d • (g₁.val * g₂.val)) (hd : d = 1) : ⁅g₁, g₂⁆.val = c := by
  rw [hd, one_smul] at h
  simp only [commutatorElement_def, Units.val_mul, Units.mul_inv_eq_iff_eq_mul, h]

end OMA.P_mo_230406

open OMA.S_mo_230406 OMA.P_mo_230406 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_230406.main := by
  intro p n hp ε g
  have : NeZero p := ⟨hp.ne_zero⟩
  have hS : ∀ g ∈ H ε, ∃ a b, g.val = !![a, b * ε; b, a] ∨ g.val = !![a, b * ε; -b, -a] := by
    intro g hg
    rw [H, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at hg
    induction hg using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, 0, .inl (by simp [one_fin_two])⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨a, b, h1 | h1⟩ := ihx <;> obtain ⟨c, d, h2 | h2⟩ := ihy
      on_goal 1 => refine ⟨a * c + ε * b * d, a * d + b * c, .inl ?_⟩
      on_goal 2 => refine ⟨a * c - ε * b * d, a * d - b * c, .inr ?_⟩
      on_goal 3 => refine ⟨a * c + ε * b * d, a * d + b * c, .inr ?_⟩
      on_goal 4 => refine ⟨a * c - ε * b * d, a * d - b * c, .inl ?_⟩
      all_goals
        simp [h1, h2]
        ring_nf
        simp
  refine ⟨fun hg => ?_, fun ⟨a, b, u, hu, hg⟩ => ?_⟩
  · rw [Subgroup.commutator_def, ← Subgroup.mem_toSubmonoid,
      Subgroup.closure_toSubmonoid_of_finite] at hg
    induction hg using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hz
      obtain ⟨a, b, h1 | h1⟩ := hS g₁ hg₁ <;> obtain ⟨x, y, h2 | h2⟩ := hS g₂ hg₂
      · refine ⟨1, 0, 1, by ring, comm_val g₁ g₂ _ 1 ?_ rfl⟩
        simp [h1, h2]
        ring_nf
        simp
      · obtain ⟨u, hu⟩ := g₁.det.isUnit.exists_right_inv
        simp [h1] at hu
        refine ⟨a, b, u, by linear_combination hu, comm_val g₁ g₂ _ _ ?_ hu⟩
        simp [h1, h2]
        ring_nf
        simp
      · obtain ⟨u, hu⟩ := g₂.det.isUnit.exists_right_inv
        simp [h2] at hu
        refine ⟨x, -y, u, by linear_combination hu, comm_val g₁ g₂ _ _ ?_ hu⟩
        simp [h1, h2]
        ring_nf
        simp
      · obtain ⟨u, hu⟩ := (g₁ * g₂).det.isUnit.exists_right_inv
        simp [h1, h2] at hu
        refine ⟨a * x - ε * b * y, a * y - b * x, u, by linear_combination hu,
          comm_val g₁ g₂ _ _ ?_ hu⟩
        simp [h1, h2]
        ring_nf
        simp
    | one => exact ⟨1, 0, 1, by ring, by simp [one_fin_two]⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨a, b, u, hu, h1⟩ := ihx
      obtain ⟨c, d, v, hv, h2⟩ := ihy
      refine ⟨a * c + ε * b * d, a * d + b * c, u * v, ?_, ?_⟩
      · linear_combination ((c ^ 2 - ε * d ^ 2) * v) * hu + hv
      · simp [h1, h2]
        ring_nf
        simp
  · let t := GeneralLinearGroup.mk'' !![a, b * ε; b, a]
      (IsUnit.of_mul_eq_one u (by simp; linear_combination hu))
    let s := GeneralLinearGroup.mk'' !![1, 0 * ε; -0, -1] (by simp)
    refine Units.ext (comm_val t s g.val _ ?_ hu) ▸ Subgroup.commutator_mem_commutator
      (Subgroup.subset_closure ⟨a, b, .inl rfl⟩) (Subgroup.subset_closure ⟨1, 0, .inr rfl⟩)
    simp [hg, t, s]
    ring_nf
    simp
