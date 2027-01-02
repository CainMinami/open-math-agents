import OMAReductions.R_Erdos86_erdos_86_R3_H2_R1_H2_R2
import Mathlib

/-! Missing-pair certificate for maximal cube subgraphs. -/

open SimpleGraph Finset Filter
open OMA.R_Erdos86_erdos_86_R3_H2_R1 (rows_total degree_dirs deletion)
open scoped Classical

open OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R3_H2_R1_H2_R2.H1 := by
  unfold H1
  intro P n B test G hG hf
  let s : Set (SimpleGraph (Fin n → Bool)) :=
    {J | G ≤ J ∧ J ≤ hypercube n ∧ ¬ cycleGraph 4 ⊑ J}
  obtain ⟨J, ⟨hGJ, hJ, hF⟩, hmax⟩ :=
    (Set.toFinite s).exists_maximal ⟨G, le_rfl, hG, hf⟩
  have hs : B ≤ P n J := test J hJ hF fun K hJK hK hk =>
    le_antisymm (hmax ⟨hGJ.trans hJK, hK, hk⟩ hJK) hJK
  refine hs.trans (sum_le_sum fun v _ => ?_)
  rw [← cast_pairs n G hG v, ← cast_pairs n J hJ v]
  have h : J.degree v ≥ G.degree v := degree_le_of_le hGJ
  exact Nat.cast_le.mpr (Nat.mul_le_mul (by omega) (by omega))

