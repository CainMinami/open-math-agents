import OMAStatements.S_mse_2084716_c2

open OMA.S_mse_2084716_c2 Filter Set MeasureTheory Polynomial
open scoped Topology
noncomputable section
namespace Correction

private def q (m : ℕ) (t : ℝ) := t^(m+2) * (1-t)
private def wa (m : ℕ) (t : ℝ) := ((m+2:ℝ) - (m+3)*t) * t^m
private def wb (m : ℕ) (t : ℝ) := t^(m+2)
private def G (m : ℕ) (w : ℝ → ℝ) (t : ℝ) := w t / (1 - q m t)

private lemma qbound (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ q m t ∧ q m t ≤ 1/2 := by
  obtain ⟨h0,h1⟩ := ht
  unfold q
  refine ⟨mul_nonneg (pow_nonneg h0 _) (by linarith), ?_⟩
  calc
    _ ≤ t * (1-t) := mul_le_mul_of_nonneg_right
      (pow_le_of_le_one h0 h1 (by omega)) (by linarith)
    _ ≤ _ := by nlinarith [sq_nonneg (t - 1/2)]

private lemma contG (m : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    ContinuousOn (G m w) (Icc 0 1) :=
  hw.continuousOn.div (by unfold q; fun_prop) fun t ht => by
    have := (qbound m ht).2
    dsimp
    linarith

/- 在 [0,1] 上用几何级数展开 1/(1-q)，由 q ≤ 1/2 得到可求和的控制。 -/
private lemma series (m : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    HasSum (fun n : ℕ => ∫ t in (0:ℝ)..1, w t * q m t ^ n)
      (∫ t in (0:ℝ)..1, G m w t) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn : ContinuousOn w (Icc 0 1))
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).summable.mul_left C
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => C * (1/2)^n) (fun n => Continuous.aestronglyMeasurable
      (by unfold q; fun_prop)) (fun n => .of_forall fun t ht => ?_)
    (.of_forall fun _ _ => hs) intervalIntegrable_const (.of_forall fun t ht => ?_)
  · have h : t ∈ Icc (0:ℝ) 1 := by simpa using uIoc_subset_uIcc ht
    obtain ⟨hp,hl⟩ := qbound m h
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hp]
    exact mul_le_mul (hC t h) (pow_le_pow_left₀ hp hl n) (by positivity)
      ((norm_nonneg _).trans (hC t h))
  · have h : t ∈ Icc (0:ℝ) 1 := by simpa using uIoc_subset_uIcc ht
    obtain ⟨hp,hl⟩ := qbound m h
    simpa only [G, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hp (by linarith)).mul_left (w t)

private lemma beta (p n : ℕ) :
    (∫ t in (0:ℝ)..1, t^p * (1-t)^n) =
      (n.factorial : ℝ) * p.factorial / (p+n+1).factorial := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have H := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (p:ℂ)+1) (t := (n:ℂ)+1) (by simp; positivity) (by simp; positivity)
  rw [show (p:ℂ)+1+(n+1) = ((p+n+1:ℕ):ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at H
  simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast] at H
  push_cast
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
  rw [mul_comm, ← H, mul_comm]

private lemma moment (m d n : ℕ) :
    (∫ t in (0:ℝ)..1, t^d * q m t ^ n) =
      (n.factorial : ℝ) * (d+(m+2)*n).factorial / (d+(m+2)*n+n+1).factorial := by
  simp_rw [q, mul_pow, ← mul_assoc, ← pow_mul, ← pow_add]
  exact beta _ _

private lemma sumB (m : ℕ) : HasSum (b m) (∫ t in (0:ℝ)..1, G m (wb m) t) := by
  refine (series m (w := wb m) (by unfold wb; fun_prop)).congr_fun fun n => ?_
  unfold wb b
  rw [moment, show m+2+(m+2)*n+n+1 = (m+3)*n+m+3 by ring]

private lemma sumA (m : ℕ) : HasSum (a m) (∫ t in (0:ℝ)..1, G m (wa m) t) := by
  refine (series m (w := wa m) (by unfold wa; fun_prop)).congr_fun fun n => ?_
  have he : ∀ t : ℝ, wa m t * q m t ^ n =
      (m+2:ℝ) * (t^m * q m t ^ n) - (m+3:ℝ) * (t^(m+1) * q m t ^ n) := by
    intro t; unfold wa; ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; unfold q; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold q; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, moment, moment]
  let p := m+(m+2)*n
  unfold a
  rw [show m+1+(m+2)*n = p+1 by unfold p; ring,
      show p+1+n+1 = (p+n+1)+1 by ring,
      show (m+3)*n+m+2 = (p+n+1)+1 by unfold p; ring,
      Nat.factorial_succ (p+n+1), Nat.factorial_succ p]
  push_cast
  unfold p
  push_cast
  field_simp
  ring


private lemma posP (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 < x^(m+3) - x + 1 := by
  have h : x ≤ x^(m+3) := le_self_pow₀ hx (by omega)
  linarith

private lemma changeA (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    G m (wa m) x⁻¹ = x^2 * fa m x := by
  have hx0 : 0 < x := by linarith
  have hd : 1 - q m x⁻¹ ≠ 0 := by
    have := (qbound m (t := x⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ hx⟩).2
    linarith
  have hp := posP m hx
  unfold G fa wa
  apply (div_eq_iff hd).mpr
  unfold q
  simp only [inv_pow, pow_add]
  rw [pow_add] at hp
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity)).mpr
  field_simp
  ring

private lemma changeB (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    G m (wb m) x⁻¹ = x^2 * fb m x := by
  have hx0 : 0 < x := by linarith
  have hd : 1 - q m x⁻¹ ≠ 0 := by
    have := (qbound m (t := x⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ hx⟩).2
    linarith
  have hp := posP m hx
  unfold G fb wb
  apply (div_eq_iff hd).mpr
  unfold q
  simp only [inv_pow, pow_add]
  rw [pow_add] at hp
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity)).mpr
  field_simp
  ring

/- 在有限区间作 t = 1/x 的代换，再用原函数在 0 处的连续性取极限。 -/
private lemma improper {f g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (he : ∀ x : ℝ, 1 ≤ x → g x⁻¹ = x^2 * f x) :
    Tendsto (fun R : ℝ => ∫ x in (1:ℝ)..R, f x) atTop (𝓝 (∫ t in (0:ℝ)..1, g t)) := by
  have hc : ContinuousWithinAt (fun b => ∫ t in (1:ℝ)..b, g t) (Icc 0 1) 0 := by
    apply intervalIntegral.continuousWithinAt_primitive (by simp)
    simpa using (show IntervalIntegrable g volume 0 1 from
      ContinuousOn.intervalIntegrable (by simpa using hg))
  have ht : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hx⟩
  have hl := (hc.tendsto.comp ht).neg
  rw [intervalIntegral.integral_symm (a := (0:ℝ)) (b := 1), neg_neg] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hx : ∀ x ∈ uIcc (1:ℝ) R, 1 ≤ x := by
    rw [uIcc_of_le hR]; exact fun _ h => h.1
  have hd : ∀ x ∈ uIcc (1:ℝ) R, HasDerivAt (fun y : ℝ => y⁻¹) (-(1 / x^2)) x := by
    intro x h
    rw [← neg_div]
    exact (hasDerivAt_id' x).inv (by dsimp; linarith [hx x h])
  have hdc : ContinuousOn (fun x : ℝ => -(1 / x^2)) (uIcc 1 R) := by
    refine ContinuousOn.neg (continuousOn_const.div (by fun_prop) ?_)
    intro x h; exact pow_ne_zero _ (by linarith [hx x h])
  have him : ContinuousOn g ((fun x : ℝ => x⁻¹) '' (uIcc 1 R)) := by
    apply hg.mono
    rintro _ ⟨x,h,rfl⟩
    exact ⟨inv_nonneg.mpr (by linarith [hx x h]), inv_le_one_of_one_le₀ (hx x h)⟩
  have hh := intervalIntegral.integral_comp_mul_deriv' hd hdc him
  simp only [inv_one] at hh
  change -(∫ t in (1:ℝ)..R⁻¹, g t) = _
  rw [← hh, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x h
  simp only [Function.comp_apply, he x (hx x h)]
  have h0 : 0 < x := by linarith [hx x h]
  field_simp

private lemma degP (m : ℕ) : (poly m).natDegree = m+3 := by
  unfold poly
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, show (X - 1 : ℂ[X]) = X - C 1 by simp, natDegree_X_sub_C]
  omega

private lemma sumZero (m : ℕ) : (poly m).roots.sum = 0 := by
  have hm : (poly m).Monic := by
    apply monic_X_pow_sub
    rw [show (X - 1 : ℂ[X]) = X - C 1 by simp, degree_X_sub_C]
    exact_mod_cast (show 1 < m + 3 by omega)
  have h := (IsAlgClosed.splits (poly m)).nextCoeff_eq_neg_sum_roots_of_monic hm
  rw [nextCoeff_of_natDegree_pos (by rw [degP]; omega), degP] at h
  simp [poly, coeff_X_pow, coeff_X, coeff_one] at h
  exact h

private lemma evalP (m : ℕ) (z : ℂ) :
    (poly m).eval z = z^(m+3) - z + 1 := by
  simp [poly]; ring

private lemma noRoot (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (poly m).eval (x:ℂ) ≠ 0 := by
  rw [evalP]
  exact_mod_cast (posP m hx).ne'

/- 若根是实数，则它严格小于 1。因此线段 1-tz 避开主值对数的割线。 -/
private lemma safe (m : ℕ) {z : ℂ} (hz : z ∈ (poly m).roots)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - (t:ℂ)*z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
    add_zero]
  by_cases h : t = 0
  · simp [h]
  have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
  by_cases hi : z.im = 0
  · left
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have hl : z.re < 1 := by
      by_contra! hle
      have hn := noRoot m hle
      rw [he] at hn
      exact hn (isRoot_of_mem_roots hz)
    nlinarith [ht.2]
  · right
    simpa using mul_ne_zero h hi


private def K (w : ℂ → ℂ) (z : ℂ) (t : ℝ) := w z * z / (1 - (t:ℂ)*z)

private lemma logs (m : ℕ) (w : ℂ → ℂ) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, z ∈ (poly m).roots) :
    IntervalIntegrable (fun t => (s.map fun z => K w z t).sum) volume (0:ℝ) 1 ∧
    (∫ t in (0:ℝ)..1, (s.map fun z => K w z t).sum) =
      -(s.map fun z => w z * Complex.log (1-z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    obtain ⟨hint, hi⟩ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have hz := hs z (by simp)
    have hK : IntervalIntegrable (K w z) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      unfold K
      refine continuousOn_const.div (by fun_prop) fun t ht => ?_
      exact Complex.slitPlane_ne_zero (safe m hz (by simpa using ht))
    have he : (∫ t in (0:ℝ)..1, K w z t) = -(w z * Complex.log (1-z)) := by
      have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt
          (fun y : ℝ => -(w z * Complex.log (1-(y:ℂ)*z))) (K w z t) t := by
        intro t ht
        have h := (((hasDerivAt_id' (t:ℂ)).mul_const z).const_sub 1).clog
          (safe m hz (by simpa using ht))
        convert (h.comp_ofReal.const_mul (w z)).neg using 1
        all_goals first | rfl | (unfold K; ring)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hK
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨hK.add hint, ?_⟩
    rw [intervalIntegral.integral_add hK hint, he, hi, neg_add]


private def D (m : ℕ) (x : ℂ) : ℂ := (m+2:ℂ)*x - (m+3)
private def W (m : ℕ) (w : ℂ → ℂ) (x : ℂ) : ℂ :=
  ((poly m).roots.map fun z => w z * z / (x-z)).sum

private lemma diffne {m : ℕ} {x z : ℂ} (hx : (poly m).eval x ≠ 0)
    (hz : z ∈ (poly m).roots) : x-z ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h] at hx
  exact hx (isRoot_of_mem_roots hz)

/- 将 x P′(x)/P(x) 减去根的总数 k，得到 D(x)/P(x)。 -/
private lemma basic (m : ℕ) (x : ℂ) (hx : (poly m).eval x ≠ 0) :
    ((poly m).roots.map fun z => z / (x-z)).sum = D m x / (poly m).eval x := by
  have hc : ((poly m).roots.map fun _ => (1:ℂ)).sum = (m:ℂ)+3 := by
    change ((poly m).roots.map (Function.const ℂ (1:ℂ))).sum = _
    rw [Multiset.map_const, Multiset.sum_replicate,
      ← (IsAlgClosed.splits (poly m)).natDegree_eq_card_roots, degP]
    simp
  calc
    _ = ((poly m).roots.map fun z => x * (1 / (x-z)) - 1).sum := by
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
      have h := diffne hx hz
      field_simp; ring
    _ = x * ((poly m).derivative.eval x / (poly m).eval x) - ((m:ℂ)+3) := by
      rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, hc,
        (IsAlgClosed.splits (poly m)).eval_derivative_div_eval_of_ne_zero hx]
    _ = _ := by
      field_simp
      simp [poly, D]
      ring


private def c (m : ℕ) : ℝ := (m+3:ℝ)/(m+2)

private lemma cge (m : ℕ) : 1 ≤ c m := by
  unfold c
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma Dfactor (m : ℕ) (z : ℂ) :
    D m z = -((m:ℂ)+2) * ((c m : ℂ)-z) := by
  have hn : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (show (m:ℝ)+2 ≠ 0 by positivity)
  unfold D c
  push_cast
  field_simp
  ring

private lemma partA (m : ℕ) (x : ℂ) (hx : (poly m).eval x ≠ 0) :
    W m id x = x * (D m x / (poly m).eval x) := by
  calc
    _ = ((poly m).roots.map fun z => x * (z / (x-z)) - id z).sum := by
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
      have h := diffne hx hz
      simp only [id_eq]
      field_simp; ring
    _ = _ := by
      rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, basic m x hx,
        Multiset.map_id, sumZero, sub_zero]

/- 在 c = k/(k-1) 处上式为零。将两处的等式相减并约去 D(x)。 -/
private lemma partB (m : ℕ) (x : ℂ) (hx : (poly m).eval x ≠ 0)
    (hne : x ≠ (c m : ℂ)) :
    W m (fun z => (D m z)⁻¹) x = 1 / (poly m).eval x := by
  have hc := noRoot m (cge m)
  have hn : (m:ℂ)+2 ≠ 0 := by exact_mod_cast (show (m:ℝ)+2 ≠ 0 by positivity)
  have hd : D m x ≠ 0 := by
    rw [Dfactor]
    exact mul_ne_zero (neg_ne_zero.mpr hn) (sub_ne_zero.mpr (Ne.symm hne))
  apply mul_left_cancel₀ hd
  unfold W
  rw [← Multiset.sum_map_mul_left]
  calc
    _ = ((poly m).roots.map fun z => z / (x-z) - z / ((c m:ℂ)-z)).sum := by
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
      have hu := diffne hx hz
      have hv := diffne hc hz
      dsimp only
      rw [Dfactor, Dfactor]
      field_simp
      ring
    _ = _ := by
      rw [Multiset.sum_map_sub, basic m x hx, basic m _ hc,
        show D m (c m) = 0 by rw [Dfactor]; simp]
      ring


/- 求积分时可以忽略单点 t = 1/c，这使第二式中的约分合法。 -/
private lemma closedForm (m : ℕ) (w : ℂ → ℂ) (g : ℝ → ℝ)
    (h : ∀ x : ℝ, 1 ≤ x → x ≠ c m → (g x⁻¹ : ℂ) = (x:ℂ) * W m w x) :
    (↑(∫ t in (0:ℝ)..1, g t) : ℂ) =
      -((poly m).roots.map fun z => w z * Complex.log (1-z)).sum := by
  rw [← intervalIntegral.integral_ofReal, ← (logs m w _ (fun _ hz => hz)).2]
  apply intervalIntegral.integral_congr_ae
  have ha : ∀ᵐ t : ℝ ∂volume, t ≠ (c m)⁻¹ := by
    rw [ae_iff]
    simp
  filter_upwards [ha] with t ht
  intro ht'
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht'
  have h1 := (one_le_inv₀ ht'.1).mpr ht'.2
  have he : t⁻¹ ≠ c m := by
    intro heq
    apply ht
    rw [← heq, inv_inv]
  have hh := h t⁻¹ h1 he
  rw [inv_inv] at hh
  rw [hh, W, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => ?_)
  unfold K
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.1.ne'
  have e : (t:ℂ)⁻¹ - z = (1-(t:ℂ)*z) / t := by field_simp
  rw [Complex.ofReal_inv, e]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

end Correction

open Correction

theorem OMA.solution : type_of% @OMA.S_mse_2084716_c2.main := by
  intro m
  refine ⟨_, _, sumA m, sumB m, improper (contG m (by unfold wa; fun_prop)) (changeA m),
    improper (contG m (by unfold wb; fun_prop)) (changeB m), ?_, ?_⟩
  · apply closedForm m id
    intro x hx _
    rw [changeA m x hx, partA m _ (noRoot m hx), evalP]
    unfold fa D
    push_cast
    ring
  · have hb : ∀ x : ℝ, 1 ≤ x → x ≠ c m →
        (G m (wb m) x⁻¹ : ℂ) = (x:ℂ) * W m (fun z => (D m z)⁻¹) x := by
      intro x hx hne
      rw [changeB m x hx, partB m _ (noRoot m hx) (by exact_mod_cast hne), evalP]
      unfold fb
      push_cast
      have h0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
      field_simp
    simpa only [D, div_eq_mul_inv, mul_comm] using
      closedForm m (fun z => (D m z)⁻¹) (G m (wb m)) hb

end
