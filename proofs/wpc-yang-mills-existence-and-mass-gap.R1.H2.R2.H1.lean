import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
import Mathlib
-- Credit: @JingyuanZhao
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Metric

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H1 := by
  intro g _ _
  have : CompactSpace (UnitaryRepresentation g.n) := isCompact_iff_compactSpace.1 <|
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_unitary (R := Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) fun _ h i _ j _ =>
      mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j)
  have : CompactSpace g.image := isCompact_iff_compactSpace.1 g.imageClosed.isCompact
  refine ⟨{
    period := fun p => ⟨p + 1, p.succ_pos⟩
    denominator := fun N => ⟨N + 2, Nat.succ_pos _⟩
    periodStrict := fun _ _ h => Nat.succ_lt_succ h
    denominatorStrict := fun _ _ h => Nat.add_lt_add_right h 2
    beta := fun N _ => Real.log (N + 2)
    haar := Measure.haarMeasure ⊤
    probability := ⟨Measure.haarMeasure_self⟩
    invariantHaar := inferInstance
    Token := Empty
    insertion := fun _ _ v => v.elim },
    ⟨1, one_pos, fun ε hε => .of_forall fun N _ => ?_⟩,
    fun _ _ v => v.elim, fun _ _ v => v.elim, fun v => v.elim⟩
  have : Real.log (N + 2) ≠ 0 := (Real.log_pos (by norm_cast; omega)).ne'
  simpa [WilsonFamily.mesh, this]
