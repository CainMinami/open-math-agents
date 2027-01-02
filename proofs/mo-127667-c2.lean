import OMAStatements.S_mo_127667_c2
import Mathlib

open OMA.S_mo_127667_c2
open scoped Classical

namespace OMA.P_mo_127667_c2

private lemma hasRank_iff (m d r : ℕ) (hrd : r ≤ d) (hdm : d < m) (a : ℤ) :
    HasRank m d r a ↔
      ∃ k : ℤ, (r : ℤ) ≤ a + (m : ℤ) * k ∧ a + (m : ℤ) * k ≤ (d : ℤ) - r := by
  constructor
  · intro h
    obtain ⟨k0, h0l, h0u⟩ := h 0 (Nat.zero_le r)
    obtain ⟨kr, hrl, hru⟩ := h r le_rfl
    simp only [Nat.cast_zero, Nat.sub_zero, Nat.sub_self, sub_zero] at h0l h0u hrl hru
    have hdiff : (m : ℤ) * (kr - k0) = (a + (m : ℤ) * kr) - (a + (m : ℤ) * k0) := by ring
    have hlt1 : (m : ℤ) * (kr - k0) < (m : ℤ) := by omega
    have hlt2 : -(m : ℤ) < (m : ℤ) * (kr - k0) := by omega
    have hk : kr = k0 := by nlinarith
    subst hk
    exact ⟨kr, hrl, h0u⟩
  · rintro ⟨k, hkl, hku⟩ p hp
    refine ⟨k, ?_, ?_⟩ <;> omega

private lemma clifford (m d r : ℕ) (hdm : d < m) (h2r : d < 2 * r) (a : ℤ) :
    ¬ HasRank m d r a := by
  intro h
  rcases le_or_gt r d with hrd | hdr
  · obtain ⟨k, hkl, hku⟩ := (hasRank_iff m d r hrd hdm a).mp h
    omega
  · obtain ⟨k, hkl, hku⟩ := h r le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, sub_zero] at hku
    omega

private lemma card_classes (m d r : ℕ) (h2r : 2 * r ≤ d) (hdm : d < m) :
    ((Finset.univ : Finset (Fin m)).filter fun a =>
      ∃ k : ℤ, (r : ℤ) ≤ (a.val : ℤ) + (m : ℤ) * k ∧
        (a.val : ℤ) + (m : ℤ) * k ≤ (d : ℤ) - r).card = d - 2 * r + 1 := by
  have hfilt : ((Finset.univ : Finset (Fin m)).filter fun a =>
      ∃ k : ℤ, (r : ℤ) ≤ (a.val : ℤ) + (m : ℤ) * k ∧
        (a.val : ℤ) + (m : ℤ) * k ≤ (d : ℤ) - r) =
      ((Finset.univ : Finset (Fin m)).filter fun a => r ≤ a.val ∧ a.val ≤ d - r) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hkl, hku⟩
      have hm0 : (0 : ℤ) < m := by omega
      have ha : (0 : ℤ) ≤ a.val ∧ (a.val : ℤ) < m := ⟨by omega, by exact_mod_cast a.isLt⟩
      have hk0 : k = 0 := by nlinarith
      subst hk0
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨0, by omega, by omega⟩
  rw [hfilt]
  let f : Fin (d - 2 * r + 1) → Fin m := fun x => ⟨r + x.val, by omega⟩
  have himg : ((Finset.univ : Finset (Fin m)).filter fun a => r ≤ a.val ∧ a.val ≤ d - r) =
      Finset.univ.image f := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨a.val - r, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨x, rfl⟩
      dsimp
      omega
  have hinj : Function.Injective f := fun x y h => by
    have := congrArg (fun z : Fin m => z.val) h
    dsimp [f] at this
    exact Fin.ext (by omega)
  rw [himg, Finset.card_image_of_injective Finset.univ hinj]
  simp

end OMA.P_mo_127667_c2

open OMA.P_mo_127667_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_127667_c2.main :=
  ⟨hasRank_iff, clifford, card_classes⟩
