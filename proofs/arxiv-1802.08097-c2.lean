import OMAStatements.S_arxiv_1802_08097_c2
import Mathlib

open OMA.S_arxiv_1802_08097_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08097_c2.main := by
  intro n k _
  have key : ∀ (S : Finset (ZMod n)) (r : ZMod n), S.image (· + r) = S →
      (S.card : ZMod n) * r = 0 := by
    intro S r h
    have hs : ∑ x ∈ S.image (· + r), x = ∑ x ∈ S, (x + r) :=
      Finset.sum_image (fun a _ b _ hab => add_right_cancel hab)
    rw [h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have := congrArg (fun z => z - ∑ x ∈ S, x) hs
    simp only [sub_self, add_sub_cancel_left] at this
    exact this.symm
  refine ⟨key, fun hc => ?_⟩
  have hno : ∀ S : Finset (ZMod n), S.card = k → ¬ IsShortOrbit S := by
    rintro S hk ⟨r, hr, h⟩
    have h1 := key S r h
    rw [hk] at h1
    have hu : IsUnit (k : ZMod n) := (ZMod.unitOfCoprime k hc).isUnit
    exact hr ((hu.mul_right_eq_zero).mp h1)
  refine ⟨hno, ?_⟩
  have e : Nat.card {S : Finset (ZMod n) // S.card = k ∧ ¬ IsShortOrbit S} =
      Nat.card {S : Finset (ZMod n) // S ∈ Finset.powersetCard k Finset.univ} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun S => by
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hno S h⟩⟩)
  rw [e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, ZMod.card]
