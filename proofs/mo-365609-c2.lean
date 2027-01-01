import OMAStatements.S_mo_365609_c2

namespace OMA.P_mo_365609_c2

open Finset OMA.S_mo_365609_c2

private def weight : Fin 4 → Fin 4 → ℕ :=
  ![![8, 7, 5, 0], ![7, 8, 6, 1], ![5, 6, 8, 3], ![0, 1, 3, 8]]

private def scaledScore (p : Equiv.Perm (Fin 4)) : ℕ := tripleScore weight p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem maximizing_order :
    ∀ p : Equiv.Perm (Fin 4),
      scaledScore (Equiv.refl _) ≤ scaledScore p → p 0 < p 2 := by
  decide

private def total (i j : Fin 4) : ℕ := ∑ p ∈ preceding i j, scaledScore p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem totals :
    total 0 2 = 166 ∧ total 2 0 = 186 ∧
      (preceding (0 : Fin 4) 2).card = 12 ∧ (preceding (2 : Fin 4) 0).card = 12 := by
  decide

private noncomputable def coord : Fin 4 → ℝ :=
  ![0, 1 / 8, 3 / 8, 1]

private noncomputable def points {d : ℕ} (axis : Fin d) (i : Fin 4) :
    EuclideanSpace ℝ (Fin d) :=
  PiLp.single 2 axis (coord i)

private theorem weight_eq {d : ℕ} (axis : Fin d) (i j : Fin 4) :
    8 * (1 - dist (points axis i) (points axis j)) = (weight i j : ℝ) := by
  rw [points, points, PiLp.dist_single_same, Real.dist_eq]
  fin_cases i <;> fin_cases j <;> norm_num [coord, weight, abs_of_nonneg, abs_of_nonpos]

private theorem points_injective {d : ℕ} (axis : Fin d) :
    Function.Injective (points axis) := by
  intro i j h
  have hc := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x axis) h
  simp [points] at hc
  fin_cases i <;> fin_cases j <;> norm_num [coord] at hc <;> rfl

private theorem scaled_score_eq {d : ℕ} (axis : Fin d) (p : Equiv.Perm (Fin 4)) :
    8 * score (points axis) p = (scaledScore p : ℝ) := by
  unfold score scaledScore tripleScore
  simp only [mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  split <;> simp_all [weight_eq]

private theorem scaled_mean_eq {d : ℕ} (axis : Fin d) (i j : Fin 4) :
    8 * meanBefore (score (points axis)) i j =
      (total i j : ℝ) / ((preceding i j).card : ℝ) := by
  unfold meanBefore total
  simp only [mul_div_assoc', mul_sum, Nat.cast_sum, scaled_score_eq]

theorem positive_dimensional_counterexample {d : ℕ} (axis : Fin d) : ¬ Conjecture d := by
  intro h
  have bound (i j : Fin 4) : dist (points axis i) (points axis j) ≤ 1 := by
    have hn : 0 ≤ (weight i j : ℝ) := Nat.cast_nonneg _
    linarith [weight_eq axis i j]
  have diameter : ∃ i j, dist (points axis i) (points axis j) = 1 := by
    refine ⟨0, 3, ?_⟩
    have hw := weight_eq axis 0 3
    have hz : weight 0 3 = 0 := by decide
    rw [hz, Nat.cast_zero] at hw
    linarith
  obtain ⟨p, hp, hm⟩ := h 4 (points axis) (points_injective axis) bound diameter
  have hmax : scaledScore (Equiv.refl _) ≤ scaledScore p := by
    have hrefl := hp (Equiv.refl _)
    exact_mod_cast (show (scaledScore (Equiv.refl _) : ℝ) ≤ (scaledScore p : ℝ) by
      rw [← scaled_score_eq axis, ← scaled_score_eq axis]
      linarith)
  have hmean := hm 0 2 (maximizing_order p hmax)
  obtain ⟨h02, h20, hc02, hc20⟩ := totals
  have hforward := scaled_mean_eq axis 0 2
  have hreverse := scaled_mean_eq axis 2 0
  rw [h02, hc02] at hforward
  rw [h20, hc20] at hreverse
  norm_num at hforward hreverse
  linarith

theorem zero_dimensional : Conjecture 0 := by
  intro n pts _ _ h
  obtain ⟨i, j, hij⟩ := h
  rw [Subsingleton.elim (pts i) (pts j), dist_self] at hij
  norm_num at hij

end OMA.P_mo_365609_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365609_c2.main) := by
  intro h
  exact OMA.P_mo_365609_c2.positive_dimensional_counterexample (0 : Fin 1) (h 1)
