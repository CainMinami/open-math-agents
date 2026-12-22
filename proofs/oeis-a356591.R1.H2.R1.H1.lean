import OMAReductions.R_oeis_a356591_R1_H2_R1
import Mathlib

open OMA.S_oeis_a356591 Filter

theorem OMA.solution : OMA.R_oeis_a356591_R1_H2_R1.H1 := by
  rintro ⟨heven_top, hratio⟩
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hden_lim :
      Tendsto
        (fun N : ℕ =>
          ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ) + 1)
        atTop (nhds (Real.goldenRatio + 1)) :=
    hratio.add tendsto_const_nhds
  have hquot := hratio.div hden_lim (by linarith)
  have hφ_id : Real.goldenRatio / (Real.goldenRatio + 1) = Real.goldenRatio⁻¹ := by
    rw [← Real.goldenRatio_sq, pow_two]
    field_simp [ne_of_gt hφ_pos]
  rw [hφ_id] at hquot
  refine hquot.congr' ?_
  filter_upwards [heven_top.eventually_gt_atTop 0] with N hEpos
  have hfin : {k | k ∈ S ∧ k ≤ N}.Finite := (Set.finite_Iic N).subset fun _ hk => hk.2
  have hfinO : {k | k ∈ S ∧ k ≤ N ∧ Odd k}.Finite := hfin.subset fun _ hk => ⟨hk.1, hk.2.1⟩
  have hfinE : {k | k ∈ S ∧ k ≤ N ∧ Even k}.Finite := hfin.subset fun _ hk => ⟨hk.1, hk.2.1⟩
  have hdisj : Disjoint {k | k ∈ S ∧ k ≤ N ∧ Odd k} {k | k ∈ S ∧ k ≤ N ∧ Even k} := by
    rw [Set.disjoint_left]
    rintro k ⟨-, -, hodd⟩ ⟨-, -, hev⟩
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hunion :
      {k | k ∈ S ∧ k ≤ N ∧ Odd k} ∪ {k | k ∈ S ∧ k ≤ N ∧ Even k} = {k | k ∈ S ∧ k ≤ N} := by
    ext k
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.even_or_odd k with hev | hodd
      · exact Or.inr ⟨h1, h2, hev⟩
      · exact Or.inl ⟨h1, h2, hodd⟩
  have hcard :
      {k | k ∈ S ∧ k ≤ N}.ncard =
        {k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard + {k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard := by
    rw [← hunion, Set.ncard_union_eq hdisj hfinO hfinE]
  simp only [Pi.div_apply]
  rw [hcard, Nat.cast_add]
  have hEnz : ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ) ≠ 0 := ne_of_gt hEpos
  field_simp [hEnz]
