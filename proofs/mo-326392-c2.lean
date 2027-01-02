import OMAStatements.S_mo_326392_c2
import Mathlib

open Filter Topology

namespace W6Quasi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma sq_le (T : E →L[ℂ] E) (hT : IsStarNormal T) (x : E) :
    ‖T x‖ ^ 2 ≤ ‖T (T x)‖ * ‖x‖ := by
  have h1 : ‖T x‖ ^ 2 = RCLike.re (inner ℂ (ContinuousLinearMap.adjoint T (T x)) x) := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  have h2 : ‖ContinuousLinearMap.adjoint T (T x)‖ = ‖T (T x)‖ :=
    ((ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.1 hT) (T x)).symm
  rw [h1, ← h2]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

lemma step (T : E →L[ℂ] E) (hT : IsStarNormal T) (q : E) (n : ℕ) :
    ‖(T ^ (n + 1)) q‖ ^ 2 ≤ ‖(T ^ (n + 2)) q‖ * ‖(T ^ n) q‖ := by
  have e1 : (T ^ (n + 1)) q = T ((T ^ n) q) := by rw [pow_succ', ContinuousLinearMap.mul_apply]
  have e2 : (T ^ (n + 2)) q = T (T ((T ^ n) q)) := by
    rw [pow_succ', ContinuousLinearMap.mul_apply, e1]
  rw [e1, e2]; exact sq_le T hT _

lemma growth (T : E →L[ℂ] E) (hT : IsStarNormal T) (q : E) (r : ℝ)
    (h0 : 0 < ‖q‖) (hr : ‖T q‖ = r * ‖q‖) (hr0 : 0 < r) :
    ∀ n : ℕ, 0 < ‖(T ^ n) q‖ ∧ r * ‖(T ^ n) q‖ ≤ ‖(T ^ (n + 1)) q‖ := by
  intro n
  induction n with
  | zero => simp only [pow_zero, ContinuousLinearMap.one_apply, zero_add, pow_one]; exact ⟨h0, hr.ge⟩
  | succ n ih =>
    obtain ⟨hp, hg⟩ := ih
    have hp' : 0 < ‖(T ^ (n + 1)) q‖ := lt_of_lt_of_le (mul_pos hr0 hp) hg
    refine ⟨hp', ?_⟩
    have hs := step T hT q n
    have : r * ‖(T ^ (n + 1)) q‖ * ‖(T ^ n) q‖ ≤ ‖(T ^ (n + 2)) q‖ * ‖(T ^ n) q‖ := by
      calc r * ‖(T ^ (n + 1)) q‖ * ‖(T ^ n) q‖ = ‖(T ^ (n + 1)) q‖ * (r * ‖(T ^ n) q‖) := by ring
        _ ≤ ‖(T ^ (n + 1)) q‖ * ‖(T ^ (n + 1)) q‖ := mul_le_mul_of_nonneg_left hg hp'.le
        _ = ‖(T ^ (n + 1)) q‖ ^ 2 := by ring
        _ ≤ _ := hs
    exact le_of_mul_le_mul_right this hp

lemma lower (T : E →L[ℂ] E) (hT : IsStarNormal T) (q : E) (r : ℝ)
    (h0 : 0 < ‖q‖) (hr : ‖T q‖ = r * ‖q‖) (hr0 : 0 < r) :
    ∀ n : ℕ, r ^ n * ‖q‖ ≤ ‖(T ^ n) q‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc r ^ (n + 1) * ‖q‖ = r * (r ^ n * ‖q‖) := by ring
      _ ≤ r * ‖(T ^ n) q‖ := mul_le_mul_of_nonneg_left ih hr0.le
      _ ≤ _ := (growth T hT q r h0 hr hr0 n).2

end W6Quasi

theorem OMA.solution : type_of% @OMA.S_mo_326392_c2.main := by
  intro E _ _ _ T hT hker q hq
  by_contra hne
  have h0 : 0 < ‖q‖ := norm_pos_iff.2 hne
  have hT0 : 0 < ‖T q‖ := norm_pos_iff.2 (fun h => hne (hker q h))
  set r := ‖T q‖ / ‖q‖ with hrdef
  have hr0 : 0 < r := div_pos hT0 h0
  have hr : ‖T q‖ = r * ‖q‖ := by rw [hrdef]; field_simp
  have hlow : ∀ n : ℕ, 1 ≤ n → r * ‖q‖ ^ (1 / (n : ℝ)) ≤ ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) := by
    intro n hn
    have hnr : (n : ℝ) ≠ 0 := by positivity
    have := Real.rpow_le_rpow (by positivity) (W6Quasi.lower T hT q r h0 hr hr0 n)
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [Real.mul_rpow (by positivity) h0.le, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
      mul_one_div_cancel hnr, Real.rpow_one] at this
    exact this
  have hc : Tendsto (fun n : ℕ => r * ‖q‖ ^ (1 / (n : ℝ))) atTop (𝓝 (r * 1)) := by
    have := (tendsto_const_nhds (x := ‖q‖)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl h0.ne')
    rw [Real.rpow_zero] at this
    exact this.const_mul r
  have := le_of_tendsto_of_tendsto hc hq (eventually_atTop.2 ⟨1, hlow⟩)
  linarith
