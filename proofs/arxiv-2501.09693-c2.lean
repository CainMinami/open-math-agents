import OMAStatements.S_arxiv_2501_09693_c2
import Mathlib

open OMA.S_arxiv_2501_09693_c2

namespace W05HeatContent

lemma term_nonneg (L t : ℝ) (hL : 0 < L) (k : ℕ) :
    0 ≤ 8 * L / ((2 * k + 1) ^ 2 * Real.pi ^ 2) *
      Real.exp (-t * ((2 * k + 1) * Real.pi / (2 * L)) ^ 2) := by
  apply mul_nonneg _ (Real.exp_pos _).le
  positivity

lemma path_summable (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t) :
    Summable (fun k : ℕ => 8 * L / ((2 * k + 1) ^ 2 * Real.pi ^ 2) *
      Real.exp (-t * ((2 * k + 1) * Real.pi / (2 * L)) ^ 2)) := by
  have hs : Summable (fun k : ℕ => 8 * L / Real.pi ^ 2 * (1 / ((k : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_nonneg_of_le (term_nonneg L t hL) ?_ hs
  intro k
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : Real.exp (-t * ((2 * k + 1) * Real.pi / (2 * L)) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ t * ((2 * k + 1) * Real.pi / (2 * L)) ^ 2 := by positivity
    linarith
  have h1 : 8 * L / ((2 * k + 1) ^ 2 * Real.pi ^ 2) ≤ 8 * L / Real.pi ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [div_mul_div_comm, mul_one]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : ((k : ℝ) + 1) ^ 2 ≤ (2 * k + 1) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg Real.pi)
    linarith
  calc _ ≤ 8 * L / ((2 * k + 1) ^ 2 * Real.pi ^ 2) * 1 := by
        apply mul_le_mul_of_nonneg_left hexp; positivity
    _ ≤ _ := by rw [mul_one]; exact h1

end W05HeatContent

open W05HeatContent in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_09693_c2.main := by
  intro L lam c hL hc hsum hL1 hmin hgap
  have hpi : 0 < Real.pi := Real.pi_pos
  set μ : ℝ := Real.pi ^ 2 / (4 * L ^ 2) with hμ
  set δ : ℝ := lam 0 - μ with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have ha : 0 < 8 / Real.pi ^ 2 := by positivity
  -- exp(-t δ) → 0
  have htend : Filter.Tendsto (fun t : ℝ => Real.exp (-(t * δ))) Filter.atTop (nhds 0) := by
    apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
    exact Filter.tendsto_id.atTop_mul_const hδpos
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds ha))
  refine ⟨max T0 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have htT : T0 ≤ t := le_trans (le_max_left _ _) ht
  have hsmall := hT0 t htT
  -- graph side bound
  have hgs : Summable (fun k => c k * Real.exp (-t * lam k)) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hc k) (Real.exp_pos _).le) (fun k => ?_) hsum
    have : Real.exp (-t * lam k) ≤ Real.exp (-t * lam 0) := by
      apply Real.exp_le_exp.mpr; nlinarith [hmin k]
    have h1 : Real.exp (-t * lam 0) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 < lam 0 := lt_trans (by positivity) hgap
      nlinarith
    nlinarith [hc k, Real.exp_pos (-t * lam k)]
  have hG : ∑' k, c k * Real.exp (-t * lam k) ≤ L * Real.exp (-t * lam 0) := by
    rw [← hL1, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k => ?_) hgs (hsum.mul_right _)
    apply mul_le_mul_of_nonneg_left _ (hc k)
    apply Real.exp_le_exp.mpr; nlinarith [hmin k]
  -- path side bound: first term
  have hP : 8 * L / Real.pi ^ 2 * Real.exp (-t * μ) ≤ pathHeat L t := by
    have := (path_summable L t hL ht0).le_tsum 0 (fun k _ => term_nonneg L t hL k)
    unfold pathHeat
    refine le_trans (le_of_eq ?_) this
    have hL0 : L ≠ 0 := hL.ne'
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul, hμ]
    congr 2
    field_simp
    ring
  -- compare
  have hsplit : Real.exp (-t * lam 0) = Real.exp (-(t * δ)) * Real.exp (-t * μ) := by
    rw [← Real.exp_add]; congr 1; rw [hδ]; ring
  have key : L * Real.exp (-t * lam 0) < 8 * L / Real.pi ^ 2 * Real.exp (-t * μ) := by
    rw [hsplit]
    have he := Real.exp_pos (-t * μ)
    have : L * Real.exp (-(t * δ)) < L * (8 / Real.pi ^ 2) := mul_lt_mul_of_pos_left hsmall hL
    calc L * (Real.exp (-(t * δ)) * Real.exp (-t * μ))
        = (L * Real.exp (-(t * δ))) * Real.exp (-t * μ) := by ring
      _ < (L * (8 / Real.pi ^ 2)) * Real.exp (-t * μ) := mul_lt_mul_of_pos_right this he
      _ = 8 * L / Real.pi ^ 2 * Real.exp (-t * μ) := by ring
  linarith
