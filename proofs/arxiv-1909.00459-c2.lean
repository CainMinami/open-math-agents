import OMAStatements.S_arxiv_1909_00459_c2
-- Problem: arxiv-1909.00459-c2
-- Upstream: open-math-agents statements/arxiv-1909.00459-c2.lean (declaration OMA.S_arxiv_1909_00459_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! For `0 ≤ y ≤ x`, `log⁺(x + y) ≤ log⁺(2x) ≤ log 2 + log⁺ x`. For `p ≤ 1`, `(a + b)^p ≤ a^p + b^p`;
for any `p > 0`, `(a + b)^p ≤ (2 max a b)^p ≤ 2^p (a^p + b^p)`. Hence `1 + log⁺(x+y)^p ≤
(2^p) (1 + log^p 2)(1 + log⁺^p x)` and, as `x + y ≤ 2x`, `f_p(x + y) ≤ C f_p(x) ≤ C (f_p x + f_p y)`. -/

namespace OMA.P1909
open OMA.S_arxiv_1909_00459_c2

lemma posLog_nn (x : ℝ) : 0 ≤ Real.posLog x := by
  rw [Real.posLog_def]; exact le_max_left _ _

lemma f_nn (p x : ℝ) (hx : 0 ≤ x) : 0 ≤ f p x := by
  unfold f
  have := Real.rpow_nonneg (posLog_nn x) p
  positivity

lemma log_bound (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) :
    Real.posLog (x + y) ≤ Real.log 2 + Real.posLog x := by
  have h1 : Real.posLog (x + y) ≤ Real.posLog (2 * x) :=
    Real.posLog_le_posLog (by linarith) (by linarith)
  have h2 : Real.posLog (2 * x) ≤ Real.posLog 2 + Real.posLog x := Real.posLog_mul
  have h3 : Real.posLog 2 = Real.log 2 := by
    rw [Real.posLog_def]; exact max_eq_right (Real.log_nonneg (by norm_num))
  linarith

lemma reduce (p K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x y : ℝ, 0 ≤ y → y ≤ x → f p (x + y) ≤ K * f p x) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f p (x + y) ≤ K * (f p x + f p y) := by
  intro x y hx hy
  rcases le_total y x with hyx | hxy
  · have := h x y hy hyx
    have := f_nn p y hy
    nlinarith
  · have := h y x hx hxy
    have := f_nn p x hx
    rw [add_comm x y]; nlinarith

lemma part1 (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) :
    f p (x + y) ≤ 2 * (1 + Real.log 2 ^ p) * f p x := by
  have hx : 0 ≤ x := hy.trans hyx
  set a := Real.log 2
  set b := Real.posLog x
  set c := Real.posLog (x + y)
  have ha : 0 ≤ a := Real.log_nonneg (by norm_num)
  have hb : 0 ≤ b := posLog_nn x
  have hc : 0 ≤ c := posLog_nn _
  have hcab : c ^ p ≤ (a + b) ^ p := Real.rpow_le_rpow hc (log_bound x y hy hyx) hp.le
  have hsub : (a + b) ^ p ≤ a ^ p + b ^ p := Real.rpow_add_le_add_rpow ha hb hp.le hp1
  have hap := Real.rpow_nonneg ha p
  have hbp := Real.rpow_nonneg hb p
  have key : 1 + c ^ p ≤ (1 + a ^ p) * (1 + b ^ p) := by nlinarith
  unfold f
  calc (1 + c ^ p) * (x + y) ≤ ((1 + a ^ p) * (1 + b ^ p)) * (2 * x) := by
        apply mul_le_mul key (by linarith) (by linarith) (by positivity)
    _ = 2 * (1 + a ^ p) * ((1 + b ^ p) * x) := by ring

lemma part2 (p : ℝ) (hp : 0 < p) (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) :
    f p (x + y) ≤ 2 ^ (p + 1) * (1 + Real.log 2 ^ p) * f p x := by
  have hx : 0 ≤ x := hy.trans hyx
  set a := Real.log 2
  set b := Real.posLog x
  set c := Real.posLog (x + y)
  have ha : 0 ≤ a := Real.log_nonneg (by norm_num)
  have hb : 0 ≤ b := posLog_nn x
  have hc : 0 ≤ c := posLog_nn _
  have hcab : c ^ p ≤ (a + b) ^ p := Real.rpow_le_rpow hc (log_bound x y hy hyx) hp.le
  have hm : 0 ≤ max a b := le_max_of_le_left ha
  have hab2 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (by linarith) (by linarith [le_max_left a b, le_max_right a b]) hp.le
  have hmul : (2 * max a b) ^ p = 2 ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) hm
  have hap := Real.rpow_nonneg ha p
  have hbp := Real.rpow_nonneg hb p
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2p : 1 ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp.le
  have key : 1 + c ^ p ≤ 2 ^ p * ((1 + a ^ p) * (1 + b ^ p)) := by
    have : c ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
      calc c ^ p ≤ (a + b) ^ p := hcab
        _ ≤ (2 * max a b) ^ p := hab2
        _ = 2 ^ p * (max a b) ^ p := hmul
        _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
          apply mul_le_mul_of_nonneg_left hmax (by positivity)
    nlinarith [mul_nonneg hap hbp, mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ p) (mul_nonneg hap hbp)]
  have h2 : (2 : ℝ) ^ (p + 1) = 2 ^ p * 2 := Real.rpow_add_one (by norm_num) p
  unfold f
  rw [h2]
  calc (1 + c ^ p) * (x + y) ≤ (2 ^ p * ((1 + a ^ p) * (1 + b ^ p))) * (2 * x) := by
        apply mul_le_mul key (by linarith) (by linarith) (by positivity)
    _ = 2 ^ p * 2 * (1 + a ^ p) * ((1 + b ^ p) * x) := by ring

theorem sol_aux : type_of% @OMA.S_arxiv_1909_00459_c2.main := by
  refine ⟨fun p hp hp1 => reduce p _ ?_ (part1 p hp hp1), fun p hp => reduce p _ ?_ (part2 p hp)⟩
  · have := Real.rpow_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) p
    positivity
  · have := Real.rpow_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) p
    positivity

end OMA.P1909

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_00459_c2.main := OMA.P1909.sol_aux
