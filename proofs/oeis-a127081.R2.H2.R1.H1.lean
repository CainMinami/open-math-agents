import OMAReductions.R_oeis_a127081_R2_H2_R1
import Mathlib

open scoped RealInnerProductSpace
open Finset Submodule

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_oeis_a127081_R2_H2_R1.H1 := by
  classical
  intro n k nk v h
  let Z (u : EuclideanSpace ℝ (Fin (n+1))) := univ.filter fun i => ⟪u,v i⟫ = 0
  have mem (u : EuclideanSpace ℝ (Fin (n+1))) (i : Fin k) : i ∈ Z u ↔ ⟪u,v i⟫ = 0 := by
    simp [Z]
  have aux (r : ℕ) (hr : r ≤ n) : ∃ u, u ≠ 0 ∧ (∀ i, 0 ≤ ⟪u,v i⟫) ∧ r ≤ (Z u).card := by
    induction r with
    | zero =>
      obtain ⟨u,hu,hp⟩ := h
      exact ⟨u,hu,hp,Nat.zero_le _⟩
    | succ r ih =>
      obtain ⟨u,hu,hp,hc⟩ := ih (by omega)
      by_cases done : r+1 ≤ (Z u).card
      · exact ⟨u,hu,hp,done⟩
      let S := insert u ((Z u).image v)
      let K := span ℝ (S : Set (EuclideanSpace ℝ (Fin (n+1))))
      have dim : Module.finrank ℝ K ≤ n := by
        calc
          _ ≤ S.card := finrank_span_finset_le_card S
          _ ≤ ((Z u).image v).card + 1 := card_insert_le _ _
          _ ≤ (Z u).card + 1 := Nat.succ_le_succ card_image_le
          _ ≤ n := by omega
      have pos : 0 < Module.finrank ℝ Kᗮ := by
        have z := K.finrank_add_finrank_orthogonal
        rw [finrank_euclideanSpace_fin] at z
        omega
      obtain ⟨w,hw,wn⟩ := Kᗮ.ne_bot_iff.mp (nontrivial_iff_ne_bot.mp
        (Module.finrank_pos_iff.mp pos))
      have ortho (x) (hx : x ∈ S) : ⟪w,x⟫ = 0 := by
        rw [real_inner_comm]
        exact (mem_orthogonal K w).mp hw x (subset_span hx)
      have nonempty : (Z u)ᶜ.Nonempty := by
        rw [← card_pos,card_compl,Fintype.card_fin]
        omega
      have strict (i : Fin k) (hi : i ∈ (Z u)ᶜ) : 0 < ⟪u,v i⟫ :=
        lt_of_le_of_ne (hp i) (fun a => (mem_compl.mp hi) ((mem u i).mpr a.symm))
      let g (i : Fin k) := ⟪w,v i⟫ / ⟪u,v i⟫
      obtain ⟨j,hj,mx⟩ := exists_max_image (Z u)ᶜ g nonempty
      let z := g j • u - w
      have zn : z ≠ 0 := by
        intro b
        have d := congrArg (fun x => ⟪w,x⟫) (sub_eq_zero.mp b)
        change ⟪w,g j • u⟫ = ⟪w,w⟫ at d
        rw [real_inner_smul_right,ortho u (by simp [S]),mul_zero] at d
        exact wn (inner_self_eq_zero.mp d.symm)
      have zi (i) : ⟪z,v i⟫ = g j * ⟪u,v i⟫ - ⟪w,v i⟫ := by
        rw [show z=g j • u-w by rfl,inner_sub_left,real_inner_smul_left]
      have sub : Z u ⊆ Z z := by
        intro i hi
        rw [mem,zi,(mem u i).mp hi,ortho (v i) (mem_insert_of_mem (mem_image_of_mem v hi))]
        simp
      refine ⟨z,zn,?_,?_⟩
      · intro i
        by_cases hi : i ∈ Z u
        · exact le_of_eq ((mem z i).mp (sub hi)).symm
        · have h' := mem_compl.mpr hi
          rw [zi]
          exact sub_nonneg.mpr ((div_le_iff₀ (strict i h')).mp (mx i h'))
      · have jz : j ∈ Z z := by
          rw [mem,zi,show g j = ⟪w,v j⟫/⟪u,v j⟫ from rfl,
            div_mul_cancel₀ _ (strict j hj).ne',sub_self]
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hc
          (card_lt_card ⟨sub,fun b => mem_compl.mp hj (b jz)⟩))
  obtain ⟨u,hu,hp,hc⟩ := aux n le_rfl
  refine ⟨‖u‖⁻¹ • u,?_,?_,hc.trans (card_le_card ?_)⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · intro i
    rw [real_inner_smul_left]
    exact mul_nonneg (by positivity) (hp i)
  · intro i hi
    rw [mem_filter,real_inner_smul_left,(mem u i).mp hi,mul_zero]
    simp

