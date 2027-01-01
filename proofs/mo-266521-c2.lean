import OMAStatements.S_mo_266521_c2
import Mathlib

namespace W4_266521

open OMA.S_mo_266521_c2

lemma iso_refl {α : Type} (L : α → α → α) : Isotopic L L :=
  ⟨1, 1, 1, fun i j => by simp⟩

lemma iso_symm {α : Type} {L M : α → α → α} (h : Isotopic L M) : Isotopic M L := by
  obtain ⟨r, c, s, h⟩ := h
  refine ⟨r⁻¹, c⁻¹, s⁻¹, fun i j => ?_⟩
  have := h (r⁻¹ i) (c⁻¹ j)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
  rw [← this]
  simp [Equiv.Perm.inv_def]

lemma iso_trans {α : Type} {L M N : α → α → α} (h1 : Isotopic L M) (h2 : Isotopic M N) :
    Isotopic L N := by
  obtain ⟨r, c, s, h1⟩ := h1
  obtain ⟨r', c', s', h2⟩ := h2
  refine ⟨r.trans r', c.trans c', s.trans s', fun i j => ?_⟩
  simp only [Equiv.trans_apply]
  rw [h1, h2]

lemma iso_tr {α : Type} {L M : α → α → α} (h : Isotopic L M) : Isotopic (tr L) (tr M) := by
  obtain ⟨r, c, s, h⟩ := h
  exact ⟨c, r, s, fun i j => h j i⟩

lemma iso_invariant {α : Type} {L M : α → α → α} (h : Isotopic L M) (hL : Isotopic L (tr L)) :
    Isotopic M (tr M) :=
  iso_trans (iso_symm h) (iso_trans hL (iso_tr h))

lemma group_table {α : Type} (G : Type) [Group G] (e : G ≃ α) :
    Isotopic (fun i j => e (e.symm i * e.symm j)) (tr (fun i j => e (e.symm i * e.symm j))) := by
  let ρ : Equiv.Perm α := e.symm.trans ((Equiv.inv G).trans e)
  refine ⟨ρ, ρ, ρ, fun i j => ?_⟩
  simp only [tr, ρ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.inv_apply, mul_inv_rev]

end W4_266521

theorem OMA.solution : type_of% @OMA.S_mo_266521_c2.main := by
  intro α L M N
  refine ⟨W4_266521.iso_refl L, W4_266521.iso_symm, W4_266521.iso_trans,
    W4_266521.iso_invariant, ?_⟩
  intro G _ e h
  exact W4_266521.iso_invariant (W4_266521.iso_symm h) (W4_266521.group_table G e)
