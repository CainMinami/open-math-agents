import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48
import Mathlib

-- Step H3 of reduction R48 of Erdős 142, lower-bound variant (reduction by @zangetsu787).

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48.H3 := by
  have h (N : ℕ) : Erdos142.r 2 N ≤ 1 := by
    apply csSup_le'
    rintro _ ⟨S, -, hS, rfl⟩
    refine Finset.card_le_one.mpr fun a ha b hb => by_contra fun hab => ?_
    wlog lt : a < b generalizing a b
    · exact this b hb a ha (Ne.symm hab) (by omega)
    have := hS {a, b} (by simp [Set.insert_subset_iff, ha, hb]) (Nat.isAPOfLength_pair lt)
    norm_num at this
  have h1 : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun x => x / Real.log x :=
    (Real.isLittleO_log_id_atTop.mul_isBigO (isBigO_refl (fun x => (Real.log x)⁻¹) atTop)).congr'
      (by filter_upwards [eventually_gt_atTop 1] with x hx using mul_inv_cancel₀ (Real.log_pos hx).ne')
      EventuallyEq.rfl
  refine (IsBigO.of_bound 1 <| Eventually.of_forall fun N => ?_).trans_isLittleO
    (h1.comp_tendsto tendsto_natCast_atTop_atTop)
  simpa using h N
