import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1

/-
Step Erdos500.erdos_500.variants.turan_conjecture.R3.H2.R1.H1
Credit: @granaria

Proof of the Compensated-Cubic Stable Selection Theorem:
For any finite 3-graph G on Fin n with nonempty simplex, maximizing the continuous
recursively compensated cubic score on the compact standard simplex and breaking
ties by maximizing the strictly convex squared Euclidean norm ∑ i, w i ^ 2 yields a
global maximizer w ∈ Δ_{n-1} with strict symmetric-chord negative curvature.
-/

open Finset

theorem OMA.solution :
    OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1.H1 := by
  intro n G u hu
  let S := stdSimplex ℝ (Fin n)
  let score : (Fin n → ℝ) → ℝ := fun x =>
    54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3
  have hc : Continuous score := by
    dsimp only [score]
    fun_prop
  obtain ⟨z, hz, hm⟩ :=
    (isCompact_stdSimplex ℝ (Fin n)).exists_isMaxOn ⟨u, hu⟩ hc.continuousOn
  let C := S ∩ {x | score x = score z}
  have hC : IsCompact C :=
    (isCompact_stdSimplex ℝ (Fin n)).inter_right
      (isClosed_eq hc continuous_const)
  let q : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i ^ 2
  have hq : Continuous q := by
    dsimp only [q]
    fun_prop
  obtain ⟨w, hw, hmax⟩ :=
    hC.exists_isMaxOn ⟨z, hz, rfl⟩ hq.continuousOn
  have he : score w = score z := hw.2
  have top : ∀ a ∈ S, score a ≤ score w :=
    fun a ha => he.symm ▸ (show score a ≤ score z from hm ha)
  refine ⟨w, hw.1, top, ?_⟩
  intro x hx y hy hxy hne
  by_contra! h
  have tx : score x ≤ score w := top x hx
  have ty : score y ≤ score w := top y hy
  have ax : x ∈ C := ⟨hx, show score x = score z by linarith⟩
  have ay : y ∈ C := ⟨hy, show score y = score z by linarith⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hs : 2 * q w < q x + q y := by
    dsimp only [q]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_lt_sum
    · intro j _
      nlinarith [
        sq_nonneg (x j - y j),
        congrArg (fun t : ℝ => t ^ 2) (hxy j)]
    · refine ⟨i, mem_univ _, ?_⟩
      nlinarith [
        sq_pos_of_ne_zero (sub_ne_zero.mpr hi),
        congrArg (fun t : ℝ => t ^ 2) (hxy i)]
  linarith [
    show q x ≤ q w from hmax ax,
    show q y ≤ q w from hmax ay]
