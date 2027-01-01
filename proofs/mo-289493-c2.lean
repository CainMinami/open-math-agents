import OMAStatements.S_mo_289493_c2

open Filter MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace

noncomputable section
namespace WeightedOrbit

/-!
Use the delta kernel on ℕ. For the forward shift S with strictly increasing
weights, ‖S x‖² - ‖S* x‖² is a sum of positive multiples of the squared
coordinates. This gap is strictly positive off zero but has no uniform
positive lower bound on the unit sphere. For A = S - S*, it equals the
negative orbital derivative of ⟪(2I - S)x,x⟫. Meanwhile A is skew, so
Euler steps increase squared norm only by a square-summable relative error.
-/

abbrev H := lp (fun _ : ℕ => ℝ) 2

def e (i : ℕ) : H := lp.single 2 i 1

lemma coord (i : ℕ) (x : H) : ⟪e i, x⟫_ℝ = x i := by
  simp [e, lp.inner_single_left]

def w (n : ℕ) : ℝ := n / ((n : ℝ) + 1)

lemma inc (n : ℕ) : w n < w (n+1) := by
  unfold w
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma squares (x : H) : Summable (fun n => (x n)^2) := by
  simpa [Real.inner_apply, sq] using lp.summable_inner (𝕜 := ℝ) x x

lemma energy (x : H) : ‖x‖^2 = ∑' n, (x n)^2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp [sq]

def raw (x : H) : ℕ → ℝ
  | 0 => 0
  | n+1 => w (n+1) * x n

lemma small (x : H) (n : ℕ) : (raw x (n+1))^2 ≤ (x n)^2 := by
  have a : 0 ≤ w (n+1) := by unfold w; positivity
  have b : w (n+1) ≤ 1 := by
    unfold w
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  rw [raw, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ a b)

lemma finiteEnergy (x : H) : Summable (fun n => (raw x n)^2) := by
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (small x) (squares x)

def shift (x : H) : H := ⟨raw x, by
  apply memℓp_gen
  simpa [Real.norm_eq_abs, sq_abs] using finiteEnergy x⟩

lemma contract (x : H) : ‖shift x‖ ≤ ‖x‖ := by
  suffices ‖shift x‖^2 ≤ ‖x‖^2 by nlinarith [norm_nonneg x]
  rw [energy, energy]
  change (∑' n, (raw x n)^2) ≤ _
  rw [(finiteEnergy x).tsum_eq_zero_add, raw, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact Summable.tsum_le_tsum (small x) ((summable_nat_add_iff 1).mpr (finiteEnergy x)) (squares x)

def S : H →L[ℝ] H :=
  LinearMap.mkContinuous (𝕜 := ℝ) (E := H) (F := H)
    { toFun := shift
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        change raw (x + y) n = raw x n + raw y n
        cases n <;> simp [raw, mul_add]
      map_smul' := by
        intro c x
        apply lp.ext
        funext n
        cases n <;> simp [shift, raw, mul_left_comm] }
    1 (by intro x; simpa using contract x)

lemma basis (n : ℕ) : S (e n) = w (n+1) • e (n+1) := by
  apply lp.ext
  funext i
  change raw (e n) i = w (n+1) * e (n+1) i
  cases i with
  | zero => simp [raw, e, lp.single_apply]
  | succ i =>
    by_cases hi : i = n
    · subst i; simp [raw, e, lp.single_apply]
    · simp [raw, e, lp.single_apply, hi]

lemma back (x : H) (n : ℕ) : adjoint S x n = w (n+1) * x (n+1) := by
  rw [← coord, adjoint_inner_right, basis, real_inner_smul_left, coord]

lemma gap (x : H) (hx : x ≠ 0) : ‖adjoint S x‖^2 < ‖S x‖^2 := by
  have h : Summable (fun n => (w n * x n)^2) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [back] using squares (adjoint S x)
  have h₁ : ‖adjoint S x‖^2 = ∑' n, (w n * x n)^2 := by
    rw [energy, h.tsum_eq_zero_add]
    simp [back, show w 0 = 0 by simp [w]]
  have h₂ : ‖S x‖^2 = ∑' n, (raw x (n+1))^2 := by
    rw [energy]
    change (∑' n, (raw x n)^2) = _
    rw [(finiteEnergy x).tsum_eq_zero_add]
    simp [raw]
  rw [h₁, h₂]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hx (lp.ext (funext he))
  have lt (n : ℕ) : w n ^ 2 < w (n+1)^2 :=
    pow_lt_pow_left₀ (inc n) (by unfold w; positivity) (by decide)
  apply Summable.tsum_lt_tsum (i := i) _ _ h ((summable_nat_add_iff 1).mpr (finiteEnergy x))
  · intro n
    simp only [raw, mul_pow]
    exact mul_le_mul_of_nonneg_right (lt n).le (sq_nonneg _)
  · simp only [raw, mul_pow]
    exact mul_lt_mul_of_pos_right (lt i) (sq_pos_of_ne_zero hi)


def A : H →L[ℝ] H := S - adjoint S

def P : H →L[ℝ] H := (2 : ℝ) • ContinuousLinearMap.id ℝ H - S

lemma orth (x : H) : ⟪x, A x⟫_ℝ = 0 := by
  simp only [A, sub_apply, inner_sub_right, adjoint_inner_right, real_inner_comm (S x) x,
    sub_self]

lemma coercive (x : H) : 1 * ‖x‖^2 ≤ ⟪P x, x⟫_ℝ := by
  have h : ⟪S x, x⟫_ℝ ≤ ‖x‖ * ‖x‖ :=
    (le_abs_self _).trans ((norm_inner_le_norm (𝕜 := ℝ) (S x) x).trans
      (mul_le_mul_of_nonneg_right (contract x) (norm_nonneg _)))
  simp only [P, sub_apply, smul_apply, id_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith

lemma decrease (x : H) (hx : x ≠ 0) : ⟪P (A x), x⟫_ℝ + ⟪P x, A x⟫_ℝ < 0 := by
  simp only [P, sub_apply, smul_apply, id_apply, inner_sub_left, real_inner_smul_left,
    real_inner_comm x (A x), orth]
  rw [← adjoint_inner_right S (A x) x]
  simp only [A, sub_apply, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [gap x hx]

def a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma steps : Summable (fun n => a n ^ 2) := by
  simpa [a, div_pow] using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

def y : ℕ → H
  | 0 => e 0
  | n+1 => y n + a n • A (y n)

lemma growth (n : ℕ) : ‖y (n+1)‖^2 = ‖y n‖^2 + a n ^ 2 * ‖A (y n)‖^2 := by
  rw [y, norm_add_sq_real, real_inner_smul_right, orth, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

lemma upper (n : ℕ) : ‖y n‖^2 ≤ ‖y 0‖^2 *
    Real.exp ((∑ i ∈ Finset.range n, a i ^ 2) * ‖A‖^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, Real.exp_add, ← mul_assoc, growth]
    calc
      _ ≤ ‖y n‖^2 + a n ^ 2 * (‖A‖ * ‖y n‖)^2 := by
        gcongr
        exact A.le_opNorm _
      _ = ‖y n‖^2 * (a n ^ 2 * ‖A‖^2 + 1) := by ring
      _ ≤ _ := mul_le_mul ih (Real.add_one_le_exp _) (by positivity) (by positivity)

lemma bounded : ∃ B : ℝ, ∀ n, ‖y n‖ ≤ B := by
  refine ⟨Real.sqrt (‖y 0‖^2 * Real.exp ((∑' i, a i ^ 2) * ‖A‖^2)), fun n => ?_⟩
  apply Real.le_sqrt_of_sq_le
  apply (upper n).trans
  gcongr
  exact steps.sum_le_tsum _ (fun i _ => sq_nonneg _)

lemma away : ¬ Tendsto y atTop (𝓝 0) := by
  intro hy
  have h : Monotone (fun n => ‖y n‖^2) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [growth]
    exact le_add_of_nonneg_right (by positivity)
  have h0 : y 0 ≠ 0 := by
    intro hz
    have := congrArg (fun x : H => x 0) hz
    simp [y, e, lp.single_apply] at this
  have hb := ge_of_tendsto (hy.norm.pow 2) (Eventually.of_forall fun n => h (Nat.zero_le n))
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h0)).not_ge (by simpa using hb)

end WeightedOrbit

open WeightedOrbit

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289493_c2.main) := by
  intro claim
  let μ : Measure Unit := Measure.dirac ()
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have inj : Function.Injective (fun x : H => fun i => innerSL ℝ (e i) x) := by
    intro x z hx
    apply lp.ext
    funext i
    rw [← coord, ← coord i z]
    exact congrFun hx i
  have lim := claim ℕ H Unit (fun i => innerSL ℝ (e i)) e (fun _ _ => rfl) inj μ
    (Filtration.const ℕ ⊤ le_top) (fun n _ => y n) (fun _ _ => 0) a A
    ⟨_, A.lipschitz⟩ (map_zero A) ⟨P, 1, one_pos, coercive, decrease⟩
    (fun n => by unfold a; positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    Real.tendsto_sum_range_one_div_nat_succ_atTop steps
    (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
    (fun _ => integrable_zero _ _ _) (by intro t; simp; exact EventuallyEq.rfl)
    (by intro t; simp) (by
      refine ⟨1, one_pos, fun t => ?_⟩
      simp
      <;> positivity)
    (by intro t; simp [y]) (Eventually.of_forall fun _ => bounded)
  exact away lim.exists.choose_spec
