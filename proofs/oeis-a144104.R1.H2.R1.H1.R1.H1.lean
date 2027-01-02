import OMAReductions.R_oeis_a144104_R1_H2_R1_H1_R1
import Mathlib


open Real Finset
namespace PrimeEnvelope

lemma theta_step (n : ℕ) :
    Chebyshev.theta (n+1:ℕ) = Chebyshev.theta n +
      (((n+1).primeCounting:ℝ) - n.primeCounting) * log ((n+1:ℕ):ℝ) := by
  have h (k : ℕ) : Chebyshev.theta k = ∑ q ∈ k.primesLE, log q := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    congr 1
    ext q
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  rw [h,h]
  change (∑ q ∈ (range (n+1+1)).filter Nat.Prime, log q) =
    (∑ q ∈ (range (n+1)).filter Nat.Prime, log q) +
      ((Nat.count Nat.Prime (n+1+1):ℝ) - Nat.count Nat.Prime (n+1)) * _
  rw [sum_filter,sum_filter,sum_range_succ,Nat.count_succ]
  by_cases hp : Nat.Prime (n+1) <;> simp [hp]

/-- Discrete summation by parts for an arbitrary comparison sequence. -/
lemma identity (f : ℕ → ℝ) {m n : ℕ} (hn : m ≤ n) :
    ((n.primeCounting:ℝ)-f n)*log n =
      Chebyshev.theta n - Chebyshev.theta m +
      ((m.primeCounting:ℝ)-f m)*log m -
      (∑ k ∈ Ico m n, (f (k+1)-f k)*log ((k+1:ℕ):ℝ)) +
      ∑ k ∈ Ico m n, ((k.primeCounting:ℝ)-f k)*(log ((k+1:ℕ):ℝ)-log k) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [theta_step, sum_Ico_succ_top h, sum_Ico_succ_top h]
    linear_combination ih


noncomputable def D (t : ℝ) := t - 1 - 1/t - (383/100)/t^2
noncomputable def F (x : ℝ) := x / D (log x)
noncomputable def E (x : ℝ) := x + x/(10*(log x)^3)

lemma D_pos {t : ℝ} (ht : 7 ≤ t) : 0 < D t := by
  have hp : 0 < t := by linarith
  have h : 1/t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h' : (383/100)/t^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  unfold D
  linarith

set_option maxHeartbeats 700000 in
lemma coefficient {t : ℝ} (ht : 24 ≤ t) :
    (1 + 1/(10*t^3)) * (D t)^2 ≤
    t * (D t - (1 + 1/t^2 + (766/100)/t^3)) := by
  have hp : 0 < t := by linarith
  have dp := D_pos (by linarith : 7 ≤ t)
  have dl : D t ≤ t := by
    unfold D
    have : 0 < (383/100)/t^2 := by positivity
    have : 0 < 1/t := by positivity
    linarith
  have e : t^4 * (t * (D t - (1 + 1/t^2 + (766/100)/t^3)) - (D t)^2 - 1/(10*t)) =
      (73/100)*t^3 - (1632/100)*t^2 - (766/100)*t - (383/100)^2 := by
    unfold D
    field_simp
    ring
  have h2 : 0 ≤ (73/100)*t^3 - (1632/100)*t^2 - (766/100)*t - (383/100)^2 := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)]
  have h3 := nonneg_of_mul_nonneg_right (e.symm ▸ h2 :
    0 ≤ t^4 * (t * (D t - (1 + 1/t^2 + (766/100)/t^3)) - (D t)^2 - 1/(10*t))) (by positivity)
  have h4 : 1/(10*t^3)*(D t)^2 ≤ 1/(10*t) := by
    calc
      _ ≤ 1/(10*t^3)*t^2 := by gcongr
      _ = _ := by field_simp
  linarith

lemma derivD {t : ℝ} (ht : 0 < t) : HasDerivAt D (1 + 1/t^2 + (766/100)/t^3) t := by
  unfold D
  convert (((hasDerivAt_id' t).sub_const 1).sub
    ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht.ne')).sub
    ((hasDerivAt_const t (383/100:ℝ)).div ((hasDerivAt_id' t).pow 2) (pow_ne_zero 2 ht.ne')) using 1
  all_goals first | rfl | (norm_num; field_simp; ring)

lemma derivF {x : ℝ} (hx : 0 < x) (hl : 24 ≤ log x) :
    ∃ d : ℝ, HasDerivAt F d x ∧ 1+1/(10*(log x)^3) ≤ log x * d := by
  have hp : 0 < log x := by linarith
  have dp := D_pos (by linarith : 7 ≤ log x)
  have h := (hasDerivAt_id' x).div ((derivD hp).comp x (Real.hasDerivAt_log hx.ne')) dp.ne'
  refine ⟨_,h,?_⟩
  simp only [Function.comp_apply,one_mul]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine (coefficient hl).trans (le_of_eq ?_)
  field_simp


lemma tele {m n : ℕ} (mn : m ≤ n) :
    (∑ k ∈ Ico m n, (E (k+1:ℕ)-E k)) = E n - E m := by
  induction n, mn using Nat.le_induction with
  | base => simp
  | succ n h ih => rw [sum_Ico_succ_top h, ih]; ring

lemma growth {x y : ℝ} (hx : 0 < x) (hl : 24 ≤ log x) (hxy : x < y) :
    E y - E x ≤ (F y - F x) * log y := by
  have reg (t : ℝ) (h : x ≤ t) : DifferentiableAt ℝ F t := by
    obtain ⟨d,hd,_⟩ := derivF (hx.trans_le h) (hl.trans (log_le_log hx h))
    exact hd.differentiableAt
  obtain ⟨t,⟨xt,ty⟩,he⟩ := exists_deriv_eq_slope F hxy
    (fun t ht => (reg t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (reg t ht.1.le).differentiableWithinAt)
  have ht := hx.trans xt
  have lx : 0 < log x := by linarith
  have lt := log_le_log hx xt.le
  have ly := log_le_log ht ty.le
  have tp : 0 < log t := lx.trans_le lt
  have yp : 0 < log y := tp.trans_le ly
  obtain ⟨d,hd,lb⟩ := derivF ht (hl.trans lt)
  rw [hd.deriv] at he
  have dp : 0 < d := pos_of_mul_pos_right (by linarith [show 0 < 1/(10*(log t)^3) by positivity] :
    0 < log t*d) tp.le
  have low : 1 + 1/(10*(log y)^3) ≤ log y*d := by
    apply le_trans _ (lb.trans (mul_le_mul_of_nonneg_right ly dp.le))
    gcongr
  have dd := sub_pos.mpr hxy
  have hE : x/(10*(log y)^3) ≤ x/(10*(log x)^3) := by gcongr
  calc
    E y - E x ≤ (1 + 1/(10*(log y)^3))*(y-x) := by
      unfold E
      simp only [div_eq_mul_inv] at hE ⊢
      linarith only [hE]
    _ ≤ log y*d*(y-x) := mul_le_mul_of_nonneg_right low dd.le
    _ = _ := by rw [mul_assoc,(eq_div_iff dd.ne').mp he, mul_comm]

lemma transfer (m : ℕ) (hm : 0 < m) (hl : 24 ≤ log m)
    (start : ((m.primeCounting:ℝ)-F m)*log m < Chebyshev.theta m - E m)
    (theta : ∀ n : ℕ, m ≤ n → Chebyshev.theta n ≤ E n)
    (n : ℕ) (mn : m ≤ n) :
    (n.primeCounting:ℝ) < F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have mp : (0:ℝ) < m := by positivity
    have logm (k : ℕ) (h : m ≤ k) : 24 ≤ log k :=
      hl.trans (log_le_log mp (by exact_mod_cast h))
    have ln := logm n mn
    have env : E n - E m ≤ ∑ k ∈ Ico m n, (F (k+1:ℕ)-F k)*log (k+1:ℕ) := by
      rw [← tele mn]
      exact sum_le_sum fun k hk =>
        growth (by exact_mod_cast hm.trans_le (mem_Ico.mp hk).1)
          (logm k (mem_Ico.mp hk).1) (by exact_mod_cast Nat.lt_succ_self k)
    have neg : (∑ k ∈ Ico m n, ((k.primeCounting:ℝ)-F k)*
        (log (k+1:ℕ)-log k)) ≤ 0 := by
      apply sum_nonpos
      intro k hk
      obtain ⟨mk,kn⟩ := mem_Ico.mp hk
      apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ih k kn mk).le)
      exact sub_nonneg.mpr (log_le_log (by exact_mod_cast hm.trans_le mk) (by norm_cast; omega))
    have eq := identity (fun k : ℕ => F k) mn
    have lt : ((n.primeCounting:ℝ)-F n)*log n < 0 := by
      linarith [theta n mn]
    exact sub_neg.mp (neg_of_mul_neg_left lt (by linarith))



end PrimeEnvelope

theorem OMA.solution : OMA.R_oeis_a144104_R1_H2_R1_H1_R1.H1 := by
  intro m hm hl F E start theta n hn
  exact PrimeEnvelope.transfer m hm hl start theta n hn
