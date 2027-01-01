import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1

-- Step Erdos500.erdos_500.variants.turan_conjecture.R3.H2.R1.H1
-- Reduction by @granaria. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The objective f is continuous and the simplex is compact, so f has a maximum value on it.
-- The set S of maximizers is a nonempty compact set. Take w in S maximizing the sum of squares.
-- If x + y = 2w with x, y in the simplex and x ≠ y, then f x + f y ≥ 2 f w would force x and y
-- into S. But the sum of squares of x plus that of y equals twice that of w plus a positive term,
-- so one of them would beat w. Hence the strict inequality holds.

open Finset

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1.H1 := by
  intro n G u hu
  classical
  let f : (Fin n → ℝ) → ℝ := fun x => 54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3
  let g : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i ^ 2
  have hfc : Continuous f := by fun_prop
  have hgc : Continuous g := by fun_prop
  have hK : IsCompact (stdSimplex ℝ (Fin n)) := isCompact_stdSimplex ℝ (Fin n)
  obtain ⟨w0, hw0, hmax0⟩ := hK.exists_isMaxOn ⟨u, hu⟩ hfc.continuousOn
  have hmax0' : ∀ x ∈ stdSimplex ℝ (Fin n), f x ≤ f w0 := fun x hx => hmax0 hx
  let S := stdSimplex ℝ (Fin n) ∩ {w | f w = f w0}
  have hS : IsCompact S := hK.inter_right (isClosed_eq hfc continuous_const)
  obtain ⟨w, hwS, hwmax⟩ := hS.exists_isMaxOn ⟨w0, hw0, rfl⟩ hgc.continuousOn
  have hwmax' : ∀ x ∈ S, g x ≤ g w := fun x hx => hwmax hx
  have hw : w ∈ stdSimplex ℝ (Fin n) := hwS.1
  have hfw : f w = f w0 := hwS.2
  refine ⟨w, hw, fun x hx => ?_, fun x hx y hy hxy hne => ?_⟩
  · show f x ≤ f w
    rw [hfw]
    exact hmax0' x hx
  · show f x + f y < 2 * f w
    by_contra hcon
    have hcon := not_lt.mp hcon
    have h1 := hmax0' x hx
    have h2 := hmax0' y hy
    have hxS : x ∈ S := ⟨hx, by show f x = f w0; linarith⟩
    have hyS : y ∈ S := ⟨hy, by show f y = f w0; linarith⟩
    have g1 := hwmax' x hxS
    have g2 := hwmax' y hyS
    have key : g x + g y = 2 * g w + (∑ i, (x i - y i) ^ 2) / 2 := by
      show ∑ i, x i ^ 2 + ∑ i, y i ^ 2 = 2 * ∑ i, w i ^ 2 + (∑ i, (x i - y i) ^ 2) / 2
      rw [← sum_add_distrib, mul_sum, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hi : w i = (x i + y i) / 2 := by linarith [hxy i]
      rw [hi]
      ring
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
    have hpos : 0 < ∑ j, (x j - y j) ^ 2 :=
      sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, mem_univ _, lt_of_le_of_ne (sq_nonneg _)
          (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hi)))⟩
    linarith
