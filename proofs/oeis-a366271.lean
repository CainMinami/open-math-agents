import OMAStatements.S_oeis_a366271
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Kotesovec's product limit (OEIS A366271)

Each trapezoid error is controlled by the variation of the summand near the two
endpoints (where the derivative may blow up) and by the oscillation of the
derivative in the interior.
-/

namespace A366271
open Set MeasureTheory intervalIntegral Finset Filter Real OMA.S_oeis_a366271
open scoped Topology Interval
noncomputable section

/-- One trapezoid minus the integral over the same interval. -/
def localError (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b-a)*((f a+f b)/2) - ∫ x in a..b, f x

/-- A local upper bound on the change of f between any two ordered points. -/
def Controls (v f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x≤y → |f y-f x| ≤ v y-v x

lemma local_variation {a b : ℝ} {v f : ℝ → ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (hv : Controls v f (Icc a b)) :
    |localError f a b| ≤ (b-a)*(v b-v a) := by
  have h y (hy : y ∈ Ι a b) : ‖(f a+f b)/2-f y‖ ≤ v b-v a := by
    rw [uIoc_of_le hab] at hy
    have hy' := Ioc_subset_Icc_self hy
    obtain ⟨_,_⟩ := abs_le.1 (hv a (left_mem_Icc.2 hab) y hy' hy'.1)
    obtain ⟨_,_⟩ := abs_le.1 (hv y hy' b (right_mem_Icc.2 hab) hy'.2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have := norm_integral_le_of_norm_le_const h
  rw [integral_sub intervalIntegrable_const (hf.intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const,abs_of_nonneg (sub_nonneg.2 hab),mul_comm (v b-v a)] at this
  exact this

/-- The corrected right Riemann sum, for a function with monotone controls near both ends. -/
lemma corrected_sum {f L R : ℝ → ℝ} {c : ℝ} (hc : 0<c) (hc' : c<1)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, ContinuousAt f x) (hd : ContDiffOn ℝ 1 f (Ioo 0 1))
    (hl : Controls L f (Icc 0 c)) (hr : Controls R f (Icc c 1))
    (hL : ContinuousAt L 0) (hR : ContinuousAt R 1) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, f (point n i) - n*∫ x in (0:ℝ)..1, f x)
      atTop (𝓝 ((f 1-f 0)/2)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0<ε/3 := by positivity
  have hH := (hL.tendsto.sub_const (L 0)).add (tendsto_const_nhds (x := R 1).sub
    (hR.tendsto.comp ((continuous_sub_left (1:ℝ)).tendsto' 0 1 (sub_zero 1))))
  obtain ⟨δ,hvar,hδ,h⟩ := (((hH.mono_left nhdsWithin_le_nhds).eventually_lt_const
    (show _<ε/3 by simpa using hε')).and (Ioc_mem_nhdsGT (lt_min hc (sub_pos.2 hc')))).exists
  obtain ⟨hδc,hδc'⟩ := le_min_iff.1 h
  have sub : Icc (δ/2) (1-δ/2) ⊆ Ioo 0 1 := Icc_subset_Ioo (by linarith) (by linarith)
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous
    ((hd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono sub)) _ hε'
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (lt_min (half_pos hδ) hη)]
    with n hn h
  obtain ⟨hnδ,hnη⟩ := lt_min_iff.1 h
  let x : ℕ → ℝ := fun i => i/n
  have x0 : x 0 = 0 := by simp [x]
  have x1 : x n = 1 := by simp [x,hn.ne']
  have hx : Monotone x := fun i j h => by dsimp [x]; gcongr
  have step i : x (i+1)-x i = 1/n := by simp [x,add_div]
  have cell i (hi : i<n) : 0≤x i ∧ x (i+1)≤1 := ⟨x0.ge.trans (hx i.zero_le),(hx hi).trans_eq x1⟩
  have key : n*∑ i ∈ range n, localError f (x i) (x (i+1)) =
      ∑ i ∈ range n, f (point n i) - n*(∫ t in (0:ℝ)..1, f t) - (f 1-f 0)/2 := by
    have hs := sum_integral_adjacent_intervals (μ := volume) (f := f) (a := x) (n := n) fun i hi =>
      ContinuousOn.intervalIntegrable_of_Icc (hx i.le_succ) fun t ht => (hf t
        ⟨(cell i hi).1.trans ht.1,ht.2.trans (cell i hi).2⟩).continuousWithinAt
    have ht := sum_range_sub (fun i => f (x i)) n
    rw [sum_sub_distrib,x0,x1] at ht
    rw [x0,x1] at hs
    simp only [localError,step,sum_sub_distrib,← mul_sum,← sum_div,sum_add_distrib,hs,
      show ∀ i, point n i = x (i+1) from fun _ => rfl]
    field_simp
    linarith
  let V := fun t => L (min t δ)+R (max t (1-δ))
  have hV a b (h0 : 0≤a) (hab : a≤b) (h1 : b≤1) :
      |f (min b δ)-f (min a δ)|+|f (max b (1-δ))-f (max a (1-δ))| ≤ V b-V a := by
    have m t (h0 : 0≤t) (h1 : t≤1) : min t δ ∈ Icc 0 c ∧ max t (1-δ) ∈ Icc c 1 :=
      ⟨⟨le_min h0 hδ.le,min_le_of_right_le hδc⟩,le_max_of_le_right (by linarith),max_le h1 (by linarith)⟩
    have p := m a h0 (hab.trans h1)
    have q := m b (h0.trans hab) h1
    exact (add_le_add (hl _ p.1 _ q.1 (min_le_min_right _ hab))
      (hr _ p.2 _ q.2 (max_le_max_right _ hab))).trans_eq (add_sub_add_comm ..).symm
  have bound i (hi : i<n) : |localError f (x i) (x (i+1))| ≤
      ε/3*(1/n)^2+1/n*(V (x (i+1))-V (x i)) := by
    obtain ⟨h0,h1⟩ := cell i hi
    have hab : x i≤x (i+1) := hx i.le_succ
    rw [← step i] at hnδ hnη ⊢
    generalize x i = a, x (i+1) = b at *
    by_cases ht : b≤δ ∨ 1-δ≤a
    · refine (local_variation (v := V) hab
        (fun t ht => (hf t ⟨h0.trans ht.1,ht.2.trans h1⟩).continuousWithinAt)
        fun y hy z hz hyz => ?_).trans (le_add_of_nonneg_left (by positivity))
      have := hV y z (h0.trans hy.1) hyz (hz.2.trans h1)
      rcases ht with ht | ht
      · rw [min_eq_left (hz.2.trans ht),min_eq_left (hy.2.trans ht)] at this
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans this
      · rw [max_eq_left (ht.trans hz.1),max_eq_left (ht.trans hy.1)] at this
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans this
    · push Not at ht
      have S : Icc a b ⊆ Icc (δ/2) (1-δ/2) :=
        Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
      have D t (ht : t ∈ Icc a b) : HasDerivAt f (deriv f t) t :=
        ((hd.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds (sub (S ht)))).hasDerivAt
      have e : localError (fun t => f t-deriv f a*t) a b = localError f a b := by
        have I : IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable_of_Icc hab
          fun t ht => (D t ht).continuousAt.continuousWithinAt
        simp only [localError,integral_sub I (intervalIntegrable_id.const_mul _),
          intervalIntegral.integral_const_mul _ fun t : ℝ => t,integral_id]
        ring
      have h := local_variation (f := fun t => f t-deriv f a*t) (v := fun t => ε/3*t) hab
        (fun t ht => ((D t ht).continuousAt.sub (by fun_prop)).continuousWithinAt) fun y hy z hz hyz => by
          have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f' := fun t => deriv f t-deriv f a) (C := ε/3)
            (fun t ht => ((D t ht).sub (hasDerivAt_const_mul _)).hasDerivWithinAt)
            (fun t ht => (hu t (S ht) a (S (left_mem_Icc.2 hab)) (by
              rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2])).le) hy hz
          simpa only [Pi.sub_apply,norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hyz),mul_sub] using this
      rw [e] at h
      have := (by positivity : (0:ℝ)≤_).trans (hV a b h0 hab h1)
      linarith [mul_nonneg (sub_nonneg.2 hab) this]
  rw [Real.dist_eq,← key,abs_mul,Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i hi => bound i (mem_range.1 hi))) n.cast_nonneg).trans_lt
  rw [sum_add_distrib,sum_const,← mul_sum,sum_range_sub (fun i => V (x i)),card_range,nsmul_eq_mul,x0,x1]
  simp only [V,min_eq_right (hδc.trans hc'.le),min_eq_left hδ.le,
    max_eq_left (show 1-δ≤1 by linarith),max_eq_right (show 0≤1-δ by linarith)]
  field_simp
  dsimp at hvar
  linarith

def a (x : ℝ) := exp (x*log x)
def b (x : ℝ) := (1-x)^x
def f (x : ℝ) := log (a x+b x)

lemma a_eq {x : ℝ} (hx : 0≤x) : a x = x^x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [a]
  · rw [rpow_def_of_pos hx,a,mul_comm]

lemma one_le_sum {x : ℝ} (hx : x ∈ Set.Icc 0 1) : 1≤a x+b x := by
  rw [a_eq hx.1,b]
  linarith [self_le_rpow_of_le_one hx.1 hx.2 hx.2,
    self_le_rpow_of_le_one (sub_nonneg.2 hx.2) (sub_le_self 1 hx.1) hx.2]

lemma ac : Continuous a := continuous_exp.comp continuous_mul_log

lemma bc (x : ℝ) : ContinuousAt b x :=
  (continuousAt_const.sub continuousAt_id).rpow continuousAt_id
    ((ne_or_eq _ _).imp_right fun h => by dsimp at h ⊢; linarith)

lemma b_anti : AntitoneOn b (Set.Icc 0 1) := fun x hx y hy hxy =>
  (rpow_le_rpow (sub_nonneg.2 hy.2) (by linarith) hy.1).trans
    (rpow_le_rpow_of_exponent_ge' (sub_nonneg.2 hx.2) (sub_le_self _ hx.1) hx.1 hxy)

end
end A366271

open Real Set Filter A366271 in
theorem OMA.solution : type_of% @OMA.S_oeis_a366271.main :=
  by
  have pos : ∀ x ∈ Icc (0:ℝ) 1, 0<a x+b x := fun x hx => zero_lt_one.trans_le (one_le_sum hx)
  have hf : ∀ x ∈ Icc (0:ℝ) 1, ContinuousAt f x := fun x hx =>
    (ac.continuousAt.add (bc x)).log (pos x hx).ne'
  have T := corrected_sum (exp_pos (-1)) (exp_lt_one_iff.2 (by norm_num : (-1:ℝ)<0)) hf
    (fun x hx => (((contDiffAt_id.mul (contDiffAt_id.log hx.1.ne')).exp.add
      ((contDiffAt_const.sub contDiffAt_id).rpow contDiffAt_id (sub_pos.2 hx.2).ne')).log
      (pos x (Ioo_subset_Icc_self hx)).ne').contDiffWithinAt)
    (fun x hx y hy hxy => by
      have sub : Icc 0 (exp (-1)) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (exp_le_one_iff.2 (by norm_num))
      have h : f y ≤ f x := log_le_log (pos y (sub hy))
        (add_le_add (exp_le_exp.2 (mul_log_strictAntiOn.antitoneOn hx hy hxy)) (b_anti (sub hx) (sub hy) hxy))
      rw [abs_of_nonpos (sub_nonpos.2 h),Pi.neg_apply,Pi.neg_apply]
      linarith)
    (fun x hx y hy hxy => by
      have sub : Icc (exp (-1)) 1 ⊆ Icc 0 1 := Icc_subset_Icc (exp_pos _).le le_rfl
      have hA : a x≤a y := exp_le_exp.2 (mul_log_strictMonoOn.monotoneOn hx.1 hy.1 hxy)
      have hB := b_anti (sub hx) (sub hy) hxy
      have H (u v : ℝ) (hu : 1≤u) (hv : 1≤v) (h : v-u≤a y-b y-(a x-b x)) :
          log v-log u≤a y-b y-(a x-b x) := by
        rw [← log_div (by linarith) (by linarith)]
        exact (log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans
          (sub_le_iff_le_add.2 ((div_le_iff₀ (by linarith)).2 (by nlinarith)))
      exact abs_sub_le_iff.2 ⟨H _ _ (one_le_sum (sub hx)) (one_le_sum (sub hy)) (by linarith),
        H _ _ (one_le_sum (sub hy)) (one_le_sum (sub hx)) (by linarith)⟩)
    (hf 0 (by simp)).neg (ac.continuousAt.sub (bc 1))
  have mem n i (hi : i ∈ Finset.range n) : OMA.S_oeis_a366271.point n i ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (Nat.cast_le.2 (Finset.mem_range.1 hi)) n.cast_nonneg⟩
  have ef x (hx : x ∈ Icc (0:ℝ) 1) : exp (f x) = OMA.S_oeis_a366271.g x := by
    rw [f,exp_log (pos x hx),a_eq hx.1]; rfl
  refine ⟨exp (∫ x in (0:ℝ)..1, f x),exp_pos _,?_,?_⟩
  · have h := (T.div_atTop tendsto_natCast_atTop_atTop).add_const (∫ x in (0:ℝ)..1, f x)
    rw [zero_add] at h
    apply ((continuous_exp.tendsto _).comp h).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply,sub_div,mul_div_cancel_left₀ _ (by positivity),sub_add_cancel,
      Finset.sum_div,exp_sum]
    exact Finset.prod_congr rfl fun i hi => by rw [div_eq_mul_one_div,exp_mul,ef _ (mem n i hi)]
  · rw [show 1/√2 = exp ((f 1-f 0)/2) by norm_num [f,a,b,neg_div,exp_neg,exp_half,exp_log]]
    refine ((continuous_exp.tendsto _).comp T).congr fun n => ?_
    rw [Function.comp_apply,exp_sub,exp_nat_mul,exp_sum,div_eq_inv_mul,one_div]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => ef _ (mem n i hi))
