import OMAReductions.R_OeisA247824_conjecture_1_R1_H2_R1_H2_R1
import Mathlib

/-! Sum by exponent, bounding each proper-power weight by the reciprocal exponent. -/

open ArithmeticFunction Finset

theorem defect_at (v : ℕ) :
    let w := vonMangoldt v / Real.log v
    w * (1-w) ≤ 0 ∨ ∃ e q : ℕ, q.Prime ∧ v = q^(e+2) ∧ e ≤ v ∧
      w * (1-w) ≤ 1/((e:ℝ)+2) := by
  by_cases pp : IsPrimePow v
  · obtain ⟨q,d,hq,hd,rfl⟩ := (isPrimePow_nat_iff v).mp pp
    have lp : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
    have h : vonMangoldt (q^d) / Real.log (↑(q^d : ℕ) : ℝ) = 1 / (d : ℝ) := by
      rw [vonMangoldt_apply_pow hd.ne', vonMangoldt_apply_prime hq, Nat.cast_pow, Real.log_pow]
      field_simp
    dsimp only
    rw [h]
    by_cases h1 : d = 1
    · left
      simp [h1]
    right
    have he : d-2+2 = d := by omega
    have hle : d < q^d := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hq.two_le d)
    refine ⟨d-2,q,hq,by rw [he],by omega,?_⟩
    rw [show ((d-2:ℕ):ℝ)+2 = d by exact_mod_cast he]
    nlinarith [sq_nonneg (1 / (d:ℝ))]
  · left
    simp [vonMangoldt_eq_zero_iff.mpr pp]

open scoped Classical in
theorem fiber_total (x b : ℕ → ℕ)
    (hb : Summable (fun e => (b e : ℝ) / ((e:ℝ)+2)))
    (hc : ∀ e T N : ℕ, ((Ico T N).filter (fun k => ∃ q : ℕ, q.Prime ∧ x k = q^(e+2))).card ≤ b e) :
    let w := fun k => vonMangoldt (x k) / Real.log (x k)
    ∃ C : ℝ, ∀ T N : ℕ, (∑ k ∈ Ico T N, w k * (1-w k)) ≤ C := by
  classical
  intro w
  let U := fun e k : ℕ => ∃ q : ℕ, q.Prime ∧ x k = q^(e+2)
  let f := fun e k : ℕ => if U e k then 1 / ((e:ℝ)+2) else 0
  have hf (e k : ℕ) : 0 ≤ f e k := by unfold f; split <;> positivity
  refine ⟨∑' e, (b e : ℝ) / ((e:ℝ)+2), ?_⟩
  intro T N
  let S := Ico T N
  let E := range ((∑ k ∈ S, x k) + 1)
  calc
    _ ≤ ∑ k ∈ S, ∑ e ∈ E, f e k := by
      refine sum_le_sum fun k hk => ?_
      rcases defect_at (x k) with h | ⟨e,q,hq,he,hl,hw⟩
      · exact h.trans (sum_nonneg fun _ _ => hf _ _)
      have hle : x k ≤ ∑ i ∈ S, x i := single_le_sum (f := x) (fun i _ => Nat.zero_le _) hk
      have mem : e ∈ E := mem_range.mpr (by omega)
      have hh := single_le_sum (f := fun i => f i k) (fun i _ => hf i k) mem
      exact hw.trans ((le_of_eq (if_pos (show U e k from ⟨q,hq,he⟩)).symm).trans hh)
    _ = ∑ e ∈ E, ∑ k ∈ S, f e k := sum_comm
    _ ≤ ∑ e ∈ E, (b e : ℝ) / ((e:ℝ)+2) := by
      refine sum_le_sum fun e _ => ?_
      simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hc e T N
    _ ≤ _ := hb.sum_le_tsum _ (fun _ _ => by positivity)

theorem OMA.solution : OMA.R_OeisA247824_conjecture_1_R1_H2_R1_H2_R1.H2 := fiber_total
