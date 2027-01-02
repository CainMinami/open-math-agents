import OMAReductions.R_oeis_a269513_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open Filter Finset OMA.S_oeis_a269513
open scoped Topology

theorem OMA.solution : OMA.R_oeis_a269513_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro D T L A hA h
  choose e he using h
  let u := fun n i => if i < n then e n i else (0 : ℝ)
  let box := fun i : ℕ => Set.Icc (0 : ℝ) (A * ((i : ℝ) + 1))
  have hbox : IsCompact (Set.univ.pi box) := isCompact_univ_pi fun i => isCompact_Icc
  have hu (n : ℕ) : u n ∈ Set.univ.pi box := by
    intro i _
    by_cases hi : i < n
    · have hi' : e n i ≤ ∑ j ∈ range (i+1), e n j :=
        single_le_sum (f := e n) (fun j hj => (he n).1 j (by
          have := mem_range.mp hj
          omega)) (mem_range.mpr (Nat.lt_succ_self i))
      have hsum := (he n).2.1 (i+1) hi
      push_cast at hsum
      simp only [u, if_pos hi]
      exact ⟨(he n).1 i hi, hi'.trans hsum⟩
    · simp only [u, if_neg hi]
      exact ⟨le_rfl, by positivity⟩
  obtain ⟨E, _, φ, hφ, ht⟩ := hbox.tendsto_subseq hu
  have hc (i : ℕ) : Tendsto (fun n => u (φ n) i) atTop (𝓝 (E i)) :=
    tendsto_pi_nhds.mp ht i
  refine ⟨E, ?_, ?_⟩
  · intro m
    apply le_of_tendsto (tendsto_finsetSum (f := fun i n => u (φ n) i) (range m)
      (fun i _ => hc i))
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
    refine le_trans (le_of_eq (sum_congr rfl ?_)) ((he (φ n)).2.1 m hn)
    intro j hj
    exact if_pos ((mem_range.mp hj).trans_le hn)
  · intro i j
    apply ge_of_tendsto (((hc i).add (hc j)).add_const (L * |T i - T j|))
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i),
      hφ.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hi hj
    simp only [u, if_pos hi, if_pos hj]
    exact (he (φ n)).2.2 i hi j hj
