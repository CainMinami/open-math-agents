import OMAReductions.R_arxiv_2107_05744_R4
import Mathlib
open Finset OMA.S_arxiv_2107_05744

theorem OMA.solution : OMA.R_arxiv_2107_05744_R4.H1 := by
  classical
  intro p hp S size sid
  have inj : Set.InjOn (fun w : GroupPoints p × GroupPoints p => w.1 - w.2) S.offDiag := by
    rintro ⟨x,y⟩ h ⟨a,b⟩ h' e
    simp only [mem_coe, mem_offDiag] at h h'
    rcases sid x h.1 b h'.2.1 a h'.1 y h.2.1 (sub_eq_sub_iff_add_eq_add.1 e) with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd rfl h.2.2
  refine ⟨(S.offDiag.image fun w => w.1 - w.2)ᶜ, ?_, ?_, fun F => ?_⟩
  · ext t
    simp only [coe_compl, coe_image, Set.mem_compl_iff, Set.mem_image, mem_coe, mem_offDiag,
      missingDifferences, Set.mem_setOf_eq]
    refine ⟨fun h => or_iff_not_imp_left.2 fun t0 ⟨x, hx, y, hy, e⟩ => h
      ⟨(x, y), ⟨hx, hy, fun c => t0 (e.trans (sub_eq_zero.2 c))⟩, e.symm⟩, ?_⟩
    rintro (rfl | h) ⟨⟨x, y⟩, ⟨hx, hy, ne⟩, e⟩
    · exact ne (sub_eq_zero.1 e)
    · exact h ⟨x, hx, y, hy, e.symm⟩
  · rw [card_compl, card_image_of_injOn inj, offDiag_card, size]
    simp only [Fintype.card_prod, ZMod.card]
    have := Nat.le_mul_self p
    omega
  · have d : ∑ w ∈ S.diag, F (w.1 - w.2) = 0 := by
      rw [sum_congr rfl (g := fun _ => F 0) fun w hw => by rw [(mem_diag.1 hw).2, sub_self],
        sum_const, diag_card, size, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag S), d, zero_add,
      ← sum_image inj, sum_compl_add_sum]
