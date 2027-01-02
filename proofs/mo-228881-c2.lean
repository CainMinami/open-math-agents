import OMAStatements.S_mo_228881_c2

open MeasureTheory Real Filter OMA.S_mo_228881_c2
open scoped Topology

private lemma bounds (α t : ℝ) : s α t ∈ Set.Icc (0 : ℝ) 1 := by
  have h := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (t - α⁻¹)))
  unfold s
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr h)
    (sub_le_self _ (exp_pos _).le)), sub_le_self _ (pow_nonneg (sub_nonneg.mpr h) _)⟩

private lemma limitStep (t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun α : ℝ => s α t) (𝓝[>] 0)
      (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  have hi : Tendsto (fun α : ℝ => α⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have prod (α : ℝ) : exp ((α⁻¹)^2) * exp (-((t - α⁻¹)^2)) =
      exp (α⁻¹ * (2*t) - t^2) := by rw [← exp_add]; congr 1; ring
  rcases lt_or_gt_of_ne ht with hn | hp
  · rw [if_neg hn.not_gt]
    have hl : Tendsto (fun α : ℝ => α⁻¹ * (2*t) - t^2) (𝓝[>] 0) atBot := by
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [(hi.atTop_mul_const_of_neg (show 2*t < 0 by linarith)).eventually
        (eventually_le_atBot b)] with α h
      exact (sub_le_self _ (sq_nonneg t)).trans h
    have hu := (tendsto_const_nhds (x := (2 : ℝ))).mul (Real.tendsto_exp_atBot.comp hl)
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun α => (bounds α t).1) ?_
    intro α
    let u := exp (-((t - α⁻¹)^2))
    have hu1 : u ≤ 1 := exp_le_one_iff.mpr (by exact neg_nonpos.mpr (sq_nonneg _))
    have hd : (degree α : ℝ) ≤ 2 * exp ((α⁻¹)^2) := by
      unfold degree
      have := Nat.ceil_lt_add_one (exp_pos ((α⁻¹)^2)).le
      linarith [Real.add_one_le_exp ((α⁻¹)^2), sq_nonneg (α⁻¹)]
    change 1 - (1 - u)^degree α ≤ 2 * exp (α⁻¹ * (2*t) - t^2)
    rw [← prod, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) (degree α)
    rw [sub_eq_add_neg 1 u]
    linarith
  · rw [if_pos hp]
    have hl : Tendsto (fun α : ℝ => α⁻¹ * (2*t) - t^2) (𝓝[>] 0) atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [(hi.atTop_mul_const (show 0 < 2*t by positivity)).eventually
        (eventually_ge_atTop (b + t^2))] with α h
      exact le_sub_iff_add_le.mpr h
    have hu := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.comp hl))
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
    rw [sub_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_
      (fun α => (bounds α t).2)
    intro α
    let u := exp (-((t - α⁻¹)^2))
    have hu1 : u ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    change 1 - exp (-exp (α⁻¹ * (2*t) - t^2)) ≤ 1 - (1-u)^degree α
    apply sub_le_sub_left
    calc
      _ ≤ exp (-u) ^ degree α := pow_le_pow_left₀ (sub_nonneg.mpr hu1)
        (by linarith [Real.add_one_le_exp (-u)]) _
      _ ≤ _ := by
        rw [← exp_nat_mul, ← prod, mul_neg]
        exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
          (Nat.le_ceil _) (exp_pos _).le))

private noncomputable def term (b : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  exp (-((t - b)^2))^k * exp (-(t^2)/2)

private lemma evalTerm (b : ℝ) (k : ℕ) :
    Integrable (term b k) ∧
    (∫ t : ℝ, term b k t) =
      exp (-(k : ℝ) * b^2 / (2*k+1)) * √(π / (k + 1/2 : ℝ)) := by
  let a : ℝ := k + 1/2
  let c : ℝ := k * b / a
  have ha : 0 < a := by unfold a; positivity
  have he : term b k = fun t =>
      exp (-(k : ℝ) * b^2 / (2*k+1)) * exp (-a * (t-c)^2) := by
    funext t
    unfold term
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    change (k : ℝ) * (-((t-b)^2)) + -(t^2)/2 =
      -(k : ℝ) * b^2 / (2*(k : ℝ)+1) + -a * (t-c)^2
    have h : 2*(k : ℝ)+1 = 2*a := by unfold a; ring
    rw [h]
    unfold c
    field_simp
    unfold a
    ring
  rw [he]
  refine ⟨((integrable_exp_neg_mul_sq ha).comp_sub_right c).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => exp (-a * y^2)) c,
    integral_gaussian]

theorem OMA.solution : type_of% @OMA.S_mo_228881_c2.main := by
  refine ⟨fun α => ⟨?_, bounds α⟩, limitStep, ?_⟩
  · unfold s
    fun_prop
  intro x α _
  let n := degree α
  let b := x + α⁻¹
  let w := fun k : ℕ => (-1 : ℝ)^k * (n.choose k : ℝ)
  let f := fun k : ℕ => fun t : ℝ => w k * term b k t
  have hf : ∀ k ∈ Finset.range (n+1), Integrable (f k) :=
    fun k _ => (evalTerm b k).1.const_mul _
  have he : (fun t : ℝ => s α (t-x) * exp (-(t^2)/2)) =
      fun t => exp (-(1/2 : ℝ) * t^2) - ∑ k ∈ Finset.range (n+1), f k t := by
    funext t
    unfold s
    rw [sub_mul, one_mul, show -(1/2 : ℝ) * t^2 = -(t^2)/2 by ring,
      sub_sub, show (1 : ℝ) - exp (-((t - (x + α⁻¹))^2)) =
        (-1) * exp (-((t-b)^2)) + 1 by unfold b; ring, add_pow, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    unfold f w term n
    rw [one_pow, mul_pow]
    ring
  rw [he, integral_sub (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2))
    (integrable_finsetSum _ hf), integral_gaussian, integral_finsetSum _ hf]
  unfold value
  rw [show π / (1/2) = 2 * π by ring]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold f
  rw [integral_const_mul, (evalTerm b k).2]
