import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1
import Mathlib
-- Credit: @joe-salamy-2

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1.H1 := by
  intro j A h0 hb n
  classical
  let P x := x ∈ (j + 3) • A
  have h00 : P 0 := by simpa [P] using Set.nsmul_mem_nsmul (n := j + 3) h0
  refine ⟨Nat.findGreatest P n, Nat.findGreatest_le n,
    Nat.findGreatest_spec (Nat.zero_le n) h00, ?_⟩
  obtain ⟨f, hf, hs⟩ := Set.isAddBasisOfOrder_iff.mp hb n
  have key : ∀ i, n - Nat.findGreatest P n ≤ f i := fun i => by
    have : P (n - f i) := by
      rw [← hs, Fin.sum_univ_succAbove f i, Nat.add_sub_cancel_left]
      simpa [P] using Set.finsetSum_mem_finsetSum Finset.univ (fun _ => A)
        (fun k => f (i.succAbove k)) (fun _ _ => hf _)
    have := Nat.le_findGreatest (Nat.sub_le n (f i)) this
    omega
  simpa [hs] using Finset.sum_le_sum (s := Finset.univ) fun i _ => key i
