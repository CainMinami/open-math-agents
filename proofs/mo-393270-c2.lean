import OMAStatements.S_mo_393270_c2

open MeasureTheory Set Real Filter Topology
open OMA.S_mo_393270_c2
noncomputable section

namespace IntegralBranches

/- 对 x 作一次伸缩，使对数相位转动 π/2，消除振荡因子零点的影响。 -/
private lemma power_bound {t p d : ℝ} {f A w : ℝ → ℝ} (ht : t ≠ 0)
    (hf : IntegrableOn f (Ioi 0)) (hd : d ≠ 0)
    (hA : Tendsto A (𝓝[>] 0) (𝓝 d))
    (he : ∀ x : ℝ, 0 < x → f x = x ^ p * A x * w (t * log x / 2))
    (hw : ∀ y, 1 ≤ |w y| + |w (y + π / 2)|) : -1 < p := by
  let k := exp (π / t)
  have hk : 0 < k := exp_pos _
  have hkp := rpow_pos_of_pos hk p
  have hd' := abs_pos.mpr hd
  have hlim : Tendsto (fun x : ℝ => k * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using ((show Continuous (fun x : ℝ => k * x) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos hk hx
  have ha := hA.abs.eventually (lt_mem_nhds (show |d| / 2 < |d| by linarith))
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ha.and (hlim.eventually ha))
  have hf' : IntegrableOn (fun x => f (k * x)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hk).mpr (by simpa)
  have h₁ := hf.mono_set (show Ioo 0 u ⊆ Ioi 0 from Ioo_subset_Ioi_self)
  have h₂ := hf'.mono_set (show Ioo 0 u ⊆ Ioi 0 from Ioo_subset_Ioi_self)
  unfold IntegrableOn at h₁ h₂
  apply (intervalIntegral.integrableOn_Ioo_rpow_iff (s := p) hu).mp
  refine Integrable.mono' ((h₁.abs.add (h₂.abs.const_mul (k ^ p)⁻¹)).const_mul (|d| / 2)⁻¹)
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 := hx.1
  have hxp := rpow_pos_of_pos hx0 p
  have hh : |d| / 2 < |A x| ∧ |d| / 2 < |A (k * x)| := hu' hx
  have hlog : t * log (k * x) / 2 = t * log x / 2 + π / 2 := by
    rw [log_mul hk.ne' hx0.ne', show log k = π / t from log_exp _]
    field_simp
    ring
  change ‖x ^ p‖ ≤ (|d| / 2)⁻¹ * (|f x| + (k ^ p)⁻¹ * |f (k * x)|)
  simp only [Real.norm_eq_abs, he x hx0, he _ (mul_pos hk hx0), hlog, mul_rpow hk.le hx0.le,
    abs_mul, abs_of_pos hxp, abs_of_pos hkp]
  rw [← mul_le_mul_iff_right₀ (show 0 < |d| / 2 by positivity), mul_inv_cancel_left₀ (by positivity)]
  calc
    _ ≤ |d| / 2 * x ^ p * (|w (t * log x / 2)| + |w (t * log x / 2 + π / 2)|) :=
      le_mul_of_one_le_right (by positivity) (hw _)
    _ = x ^ p * (|d| / 2) * |w (t * log x / 2)| +
        (k ^ p)⁻¹ * (k ^ p * x ^ p * (|d| / 2) * |w (t * log x / 2 + π / 2)|) := by
      field_simp
    _ ≤ _ := by gcongr <;> first | exact hh.1.le | exact hh.2.le

private lemma phases (y : ℝ) : 1 ≤ |sin y| + |cos y| := by
  have aux (a : ℝ) (h : |a| ≤ 1) : a ^ 2 ≤ |a| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg a]
  linarith [sin_sq_add_cos_sq y, aux _ (abs_sin_le_one y), aux _ (abs_cos_le_one y)]

private lemma den_limit :
    Tendsto (fun x : ℝ => sinh (π * x) / x) (𝓝[>] 0) (𝓝 π) := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul π).sinh.tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using h

private lemma exp_power (s : ℝ) {x : ℝ} (hx : 0 < x) :
    exp (-s * log x / 2) = x ^ (-s / 2) := by
  rw [rpow_def_of_pos hx]
  congr 1
  ring

private lemma necessary {s c t : ℝ} (ht : t ≠ 0) (h : converges s c t) :
    s < (if c = 0 then 2 else 0) := by
  have hc : ∀ y, 1 ≤ |cos y| + |cos (y + π / 2)| := by
    intro y
    rw [cos_add_pi_div_two, abs_neg, add_comm]
    exact phases y
  have hs : ∀ y, 1 ≤ |sin y| + |sin (y + π / 2)| := by
    intro y
    rw [sin_add_pi_div_two]
    exact phases y
  split
  next h0 =>
    subst c
    have hnum : Tendsto (fun x => sinh (t * arctan x) / x) (𝓝[>] 0) (𝓝 t) := by
      simpa [div_eq_inv_mul] using
        ((hasDerivAt_arctan 0).const_mul t).sinh.tendsto_slope_zero_right
    have hcos : Tendsto (fun x => cos (s * arctan x)) (𝓝[>] 0) (𝓝 1) := by
      simpa using ((show Continuous (fun x => cos (s * arctan x)) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
    have hb := power_bound (p := -s / 2) ht h.1
      (div_ne_zero (mul_ne_zero ht (one_ne_zero : (1 : ℝ) ≠ 0)) pi_ne_zero)
      ((hnum.mul hcos).div den_limit pi_ne_zero) (by
        intro x hx
        simp only [left, add_zero, exp_power s hx, Pi.div_apply]
        field_simp [hx.ne', sinh_ne_zero.mpr (mul_pos pi_pos hx).ne']) hc
    linarith
  next h0 =>
    have aux (g : ℝ → ℝ) (hg : Continuous g) (hn : g 0 ≠ 0) (w : ℝ → ℝ)
        (hw : ∀ y, 1 ≤ |w y| + |w (y + π / 2)|)
        (hi : IntegrableOn (fun x => exp (-s * log x / 2) / sinh (π * x) *
          g x * w (t * log x / 2)) (Ioi 0)) : s < 0 := by
      have hb := power_bound (p := -s / 2 - 1) ht hi (div_ne_zero hn pi_ne_zero)
        (hg.continuousWithinAt.tendsto.div den_limit pi_ne_zero) (by
          intro x hx
          simp only [exp_power s hx, rpow_sub hx, rpow_one, Pi.div_apply]
          field_simp [hx.ne', sinh_ne_zero.mpr (mul_pos pi_pos hx).ne']) hw
      linarith
    by_cases hz : cos (s * c) = 0
    · have hn : sin (s * c) ≠ 0 := by
        intro e
        simpa [hz, e] using sin_sq_add_cos_sq (s * c)
      exact aux (fun x => cosh (t * (arctan x + c)) * sin (s * (arctan x + c)))
        (by fun_prop) (by simpa using mul_ne_zero (cosh_pos (t * c)).ne' hn) sin hs h.2
    · exact aux (fun x => sinh (t * (arctan x + c)) * cos (s * (arctan x + c)))
        (by fun_prop) (by simpa using mul_ne_zero (sinh_ne_zero.mpr (mul_ne_zero ht h0)) hz)
        cos hc h.1


private def weight (s r x : ℝ) := exp (-s * log x / 2) / sinh (π * x) * x ^ r

private lemma weight_int {s r : ℝ} (hp : -1 < -s / 2 + r - 1) :
    IntegrableOn (weight s r) (Ioi 0) := by
  have hpi := pi_pos
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow hp (p := 1) zero_lt_one
    (show 0 < π / 2 by positivity)
  unfold IntegrableOn at hi
  refine Integrable.mono' (hi.const_mul (2 / π)) (by unfold weight; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have hden : π * x / 2 * exp (π * x / 2) ≤ sinh (π * x) := by
    have hz : 0 < π * x / 2 := by positivity
    calc
      _ ≤ 2 * sinh (π * x / 2) * cosh (π * x / 2) := by
        rw [cosh_eq]
        have hu := self_le_sinh_iff.mpr hz.le
        have hv := sinh_pos_iff.mpr hz
        nlinarith [mul_le_mul_of_nonneg_right hu (exp_pos (π * x / 2)).le,
          mul_pos hv (exp_pos (-(π * x / 2)))]
      _ = _ := by rw [← sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hd := sinh_pos_iff.mpr (mul_pos pi_pos hx)
  rw [Real.norm_eq_abs, weight, abs_of_pos (by positivity), exp_power s hx]
  calc
    _ ≤ x ^ (-s / 2) / (π * x / 2 * exp (π * x / 2)) * x ^ r := by gcongr
    _ = _ := by
      rw [rpow_sub hx, rpow_add hx, rpow_one, show -(π / 2) * x = -(π * x / 2) by ring, exp_neg]
      field_simp

private lemma sinh_bound (u : ℝ) : |sinh u| ≤ |u| * exp |u| := by
  rw [abs_sinh, sinh_eq]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-2 * |u|)) (exp_pos |u|).le
  rw [← exp_add, show -2 * |u| + |u| = -|u| by ring] at h
  linarith

private lemma cosh_bound (u : ℝ) : |cosh u| ≤ exp |u| := by
  rw [abs_of_pos (cosh_pos _), cosh_eq]
  linarith [exp_le_exp.mpr (le_abs_self u), exp_le_exp.mpr (neg_le_abs u)]

private lemma bounds {s c t M r x : ℝ} (hx : 0 < x) (hm : 0 ≤ M)
    (ht : |t| ≤ M) (hs : |s| ≤ M) (ha : |arctan x + c| ≤ M)
    (hr : |arctan x + c| ≤ M * x ^ r) :
    ‖left s c t x‖ ≤ (M * M * exp (M * M)) * weight s r x ∧
    ‖right s c t x‖ ≤ (M * M * exp (M * M)) * weight s r x := by
  have ht' : |t * (arctan x + c)| ≤ M * M := by rw [abs_mul]; gcongr
  have ht'' : |t * (arctan x + c)| ≤ M * (M * x ^ r) := by rw [abs_mul]; gcongr
  have hs' : |sin (s * (arctan x + c))| ≤ M * (M * x ^ r) := by
    apply abs_sin_le_abs.trans
    rw [abs_mul]
    gcongr
  have he := exp_le_exp.mpr ht'
  have hd := sinh_pos_iff.mpr (mul_pos pi_pos hx)
  have hw : 0 < exp (-s * log x / 2) / sinh (π * x) := by positivity
  simp only [left, right, Real.norm_eq_abs, abs_mul, abs_of_pos hw, weight]
  constructor
  · have hb := (sinh_bound (t * (arctan x + c))).trans
      (mul_le_mul ht'' he (exp_pos _).le (by positivity))
    calc
      _ ≤ exp (-s * log x / 2) / sinh (π * x) *
          (M * (M * x ^ r) * exp (M * M) * 1) * 1 := by
            gcongr <;> apply abs_cos_le_one
      _ = _ := by ring
  · have hb := (cosh_bound (t * (arctan x + c))).trans he
    calc
      _ ≤ exp (-s * log x / 2) / sinh (π * x) *
          (exp (M * M) * (M * (M * x ^ r))) * 1 := by
            gcongr; apply abs_sin_le_one
      _ = _ := by ring


/- 同一局部可积上界既给出收敛性，也给出积分关于参数的连续性。 -/
private lemma regular {s : ℝ} {C T : ℝ → ℝ} (hC : Continuous C) (hT : Continuous T)
    (h : ∀ z, s < (if C z = 0 then 2 else 0)) (z : ℝ) :
    converges s (C z) (T z) ∧ ContinuousAt (fun y => residual s (C y) (T y)) z := by
  let r : ℝ := if s < 0 then 0 else 1
  have hp : -1 < -s / 2 + r - 1 := by
    have hz := h z
    unfold r
    split_ifs at * <;> linarith
  let M := |s| + |T z| + |C z| + π / 2 + 2
  have hm : 1 ≤ M := by
    unfold M
    linarith [abs_nonneg s, abs_nonneg (T z), abs_nonneg (C z), pi_pos]
  let B := fun x => (M * M * exp (M * M)) * weight s r x
  have hi : Integrable B (volume.restrict (Ioi 0)) := by
    have hw := weight_int hp
    unfold IntegrableOn at hw
    exact hw.const_mul _
  have hb : ∀ᶠ y in 𝓝 z, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ‖left s (C y) (T y) x‖ ≤ B x ∧ ‖right s (C y) (T y) x‖ ≤ B x := by
    filter_upwards [(hC.abs.tendsto z).eventually (gt_mem_nhds (lt_add_one |C z|)),
      (hT.abs.tendsto z).eventually (gt_mem_nhds (lt_add_one |T z|))] with y hy hy'
    change |C y| < |C z| + 1 at hy
    change |T y| < |T z| + 1 at hy'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    have hax := arctan_nonneg.mpr hx.le
    have ha : |arctan x + C y| ≤ M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hax]
      unfold M
      linarith [arctan_lt_pi_div_two x, abs_nonneg s, abs_nonneg (T z)]
    refine bounds hx (zero_le_one.trans hm) ?_ ?_ ha ?_
    · unfold M
      linarith [abs_nonneg s, abs_nonneg (C z), pi_pos]
    · unfold M
      linarith [abs_nonneg (T z), abs_nonneg (C z), pi_pos]
    · unfold r
      split
      · simpa using ha
      next hn =>
        have hcy : C y = 0 := by
          by_contra e
          exact hn (by simpa [e] using h y)
        rw [hcy, add_zero, abs_of_nonneg hax, rpow_one]
        have hle := le_tan hax (arctan_lt_pi_div_two x)
        rw [tan_arctan] at hle
        exact hle.trans (le_mul_of_one_le_left hx.le hm)
  have ml (y) : AEStronglyMeasurable (left s (C y) (T y)) (volume.restrict (Ioi 0)) := by
    unfold left
    fun_prop
  have mr (y) : AEStronglyMeasurable (right s (C y) (T y)) (volume.restrict (Ioi 0)) := by
    unfold right
    fun_prop
  constructor
  · exact ⟨hi.mono' (ml z) (hb.self_of_nhds.mono fun _ h' => h'.1),
      hi.mono' (mr z) (hb.self_of_nhds.mono fun _ h' => h'.2)⟩
  · unfold OMA.S_mo_393270_c2.residual
    apply ContinuousAt.sub
    · exact continuousAt_of_dominated (F := fun y => left s (C y) (T y))
        (Eventually.of_forall ml) (hb.mono fun _ he => he.mono fun _ h' => h'.1) hi
        (Eventually.of_forall fun x => by unfold left; fun_prop)
    · exact continuousAt_of_dominated (F := fun y => right s (C y) (T y))
        (Eventually.of_forall mr) (hb.mono fun _ he => he.mono fun _ h' => h'.2) hi
        (Eventually.of_forall fun x => by unfold right; fun_prop)

private lemma sufficient {s c : ℝ} (h : s < (if c = 0 then 2 else 0)) (t : ℝ) :
    converges s c t :=
  (regular (C := fun _ => c) (T := fun u => u) continuous_const continuous_id (fun _ => h) t).1

private lemma continuous_residual {s c : ℝ} (h : s < (if c = 0 then 2 else 0)) :
    Continuous (residual s c) :=
  continuous_iff_continuousAt.mpr fun t =>
    (regular (C := fun _ => c) (T := fun u => u) continuous_const continuous_id (fun _ => h) t).2


/- 连续性使有理采样下确界等于闭区间上的最小值。 -/
private def cost (s c : ℝ) (n : ℕ) (u : ℝ) := u + (n : ℝ) * |residual s c u|

private lemma minimum {s c a b : ℝ} (hs : s < (if c = 0 then 2 else 0))
    (hab : a < b) (n : ℕ) :
    (∀ x ∈ Icc a b, level s c a b n ≤ cost s c n x) ∧
    ∃ x ∈ Icc a b, cost s c n x ≤ level s c a b n := by
  let clip := fun x : ℝ => max a (min b x)
  have hclip (x) : clip x ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hc := continuous_residual hs
  have hf : Continuous (cost s c n) := by unfold cost; fun_prop
  have hq : BddBelow (range fun q : ℚ => cost s c n (clip q)) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact (hclip q).1.trans (le_add_of_nonneg_right (by positivity))
  constructor
  · intro x hx
    have he : clip x = x := by
      unfold clip
      rw [min_eq_right hx.2, max_eq_right hx.1]
    rw [← he]
    refine Rat.denseRange_cast.induction_on
      (p := fun y : ℝ => level s c a b n ≤ cost s c n (clip y)) x ?_ ?_
    · exact isClosed_le continuous_const (hf.comp (show Continuous clip by unfold clip; fun_prop))
    · intro q
      exact ciInf_le hq q
  · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf.continuousOn
    refine ⟨x, hx, le_ciInf fun q => ?_⟩
    exact isMinOn_iff.mp hmin _ (hclip q)

/- 所有层的次水平集嵌套，交集中的残差只能为零。 -/
private lemma recover {s c a b : ℝ} (hab : a < b) (hz : 0 ∉ Icc a b)
    (hs : s < (if c = 0 then 2 else 0)) (hb : ∀ n, level s c a b n ≤ b) :
    IsLeast (Icc a b ∩ roots s c) (branch c a b s) := by
  have hbdd : BddAbove (range (level s c a b)) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hb n
  let K := fun n => Icc a b ∩ {x | cost s c n x ≤ branch c a b s}
  have hc := continuous_residual hs
  have hclosed (n : ℕ) : IsClosed {x | cost s c n x ≤ branch c a b s} :=
    isClosed_le (show Continuous (cost s c n) by unfold cost; fun_prop) continuous_const
  have hsub (n) : K (n+1) ⊆ K n := by
    rintro x ⟨hx, h⟩
    refine ⟨hx, le_trans ?_ (show cost s c (n+1) x ≤ branch c a b s from h)⟩
    unfold cost
    gcongr
    omega
  have hne (n) : (K n).Nonempty := by
    obtain ⟨x, hx, h⟩ := (minimum hs hab n).2
    exact ⟨x, hx, h.trans (le_ciSup hbdd n)⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hsub hne (isCompact_Icc.inter_right (hclosed 0)) (fun n => isClosed_Icc.inter (hclosed n))
  have hx' (n : ℕ) : x + n * |residual s c x| ≤ branch c a b s := (mem_iInter.mp hx n).2
  have hxt : x ∈ Icc a b := (mem_iInter.mp hx 0).1
  have he : residual s c x = 0 := by
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt ((branch c a b s - x) / |residual s c x|)
    have hgt := (div_lt_iff₀ (abs_pos.mpr hn)).mp hn'
    linarith [hx' n]
  have hle : ∀ y ∈ Icc a b ∩ roots s c, branch c a b s ≤ y := by
    intro y hy
    apply ciSup_le
    intro n
    simpa [cost, hy.2.2.2] using (minimum hs hab n).1 y hy.1
  have hmem : x ∈ Icc a b ∩ roots s c :=
    ⟨hxt, fun h => hz (h ▸ hxt), sufficient hs x, he⟩
  have heq := le_antisymm (hle x hmem) (by simpa using hx' 0)
  exact ⟨heq.symm ▸ hmem, fun _ h => hle _ h⟩

private lemma criterion {s c a b : ℝ} (hab : a < b) (hz : 0 ∉ Icc a b) :
    ((Icc a b ∩ roots s c).Nonempty ↔
      s < (if c = 0 then 2 else 0) ∧ ∀ n, level s c a b n ≤ b) ∧
    ((Icc a b ∩ roots s c).Nonempty → IsLeast (Icc a b ∩ roots s c) (branch c a b s)) := by
  have forward : (Icc a b ∩ roots s c).Nonempty →
      s < (if c = 0 then 2 else 0) ∧ ∀ n, level s c a b n ≤ b := by
    rintro ⟨x, hx, hne, hi, he⟩
    have hs := necessary hne hi
    refine ⟨hs, fun n => le_trans ?_ hx.2⟩
    simpa [cost, he] using (minimum hs hab n).1 x hx
  exact ⟨⟨forward, fun h => ⟨_, (recover hab hz h.1 h.2).1⟩⟩,
    fun h => recover hab hz (forward h).1 (forward h).2⟩


private lemma all_roots (s c : ℝ) : roots s c = closure (samples c s) \ {0} := by
  ext t
  constructor
  · intro ht
    refine ⟨Metric.mem_closure_iff.mpr ?_, ht.1⟩
    intro ε hε
    let δ := min ε |t|
    have hd : 0 < δ := lt_min hε (abs_pos.mpr ht.1)
    obtain ⟨a, ha, hat⟩ := exists_rat_btwn (show t - δ < t by linarith)
    obtain ⟨b, htb, hb⟩ := exists_rat_btwn (show t < t + δ by linarith)
    have hab := hat.trans htb
    have hnear (u : ℝ) (hu : u ∈ Icc (a : ℝ) (b : ℝ)) : dist t u < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have hz : (0 : ℝ) ∉ Icc (a : ℝ) (b : ℝ) := by
      intro h
      have hlt := (hnear 0 h).trans_le (min_le_right ε |t|)
      simpa using hlt
    have hn : (Icc (a : ℝ) (b : ℝ) ∩ roots s c).Nonempty := ⟨t, ⟨hat.le, htb.le⟩, ht⟩
    have h := (criterion hab hz).1.mp hn
    have hmem := ((criterion hab hz).2 hn).1.1
    exact ⟨_, ⟨a, b, hab, hz, h.1, h.2, rfl⟩, (hnear _ hmem).trans_le (min_le_left _ _)⟩
  · rintro ⟨hcl, hne⟩
    have hsub : samples c s ⊆ roots s c := by
      rintro _ ⟨a, b, hab, hz, hs, hb, rfl⟩
      exact (recover hab hz hs hb).1.2
    obtain ⟨u, hu, _⟩ := Metric.mem_closure_iff.mp hcl 1 zero_lt_one
    have hs := necessary (hsub hu).1 (hsub hu).2.1
    have hc : IsClosed {y | residual s c y = 0} := isClosed_eq (continuous_residual hs) continuous_const
    exact ⟨hne, sufficient hs t, closure_minimal (fun _ hy => (hsub hy).2.2) hc hcl⟩

private lemma negative_root {s c t : ℝ} (h : t ∈ roots s c) : -t ∈ roots s c := by
  have e₁ : left s c (-t) = fun x => -(left s c t x) := by
    funext x
    simp [left, neg_mul, neg_div, cos_neg, sinh_neg]
  have e₂ : right s c (-t) = fun x => -(right s c t x) := by
    funext x
    simp [right, neg_mul, neg_div, sin_neg, cosh_neg]
  refine ⟨neg_ne_zero.mpr h.1, sufficient (necessary h.1 h.2.1) _, ?_⟩
  have he := h.2.2
  unfold OMA.S_mo_393270_c2.residual at he ⊢
  rw [e₁, e₂, integral_neg, integral_neg]
  linarith

private lemma shift_integral (f : ℝ → ℝ → ℝ) {d k : ℝ}
    (hp : IntegrableOn (f d) (Ioi 0)) (hm : IntegrableOn (f (-d)) (Ioi 0))
    (he : ∀ x, f d x + f (-d) x = k * f 0 x) :
    (∫ x in Ioi 0, f d x) + (∫ x in Ioi 0, f (-d) x) = k * ∫ x in Ioi 0, f 0 x := by
  rw [← integral_add hp hm, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall he)

/- 将 c 取为 0 和 ±π/s。两侧移位后的和等于中心值乘以严格负的系数。 -/
private lemma realize {s t : ℝ} (hs : s < 0) (ht : t ≠ 0) :
    ∃ c, t ∈ roots s c ∧ -t ∈ roots s c := by
  have hall (c : ℝ) : s < (if c = 0 then 2 else 0) := by split <;> linarith
  let F := fun c => residual s c t
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun z =>
    (regular (C := fun c => c) (T := fun _ => t) continuous_id continuous_const hall z).2
  let d := π / s
  have hd : s * d = π := mul_div_cancel₀ _ hs.ne
  let k := -2 * cosh (t * d)
  have hk : k < 0 := mul_neg_of_neg_of_pos (by norm_num) (cosh_pos _)
  have hp := sufficient (hall d) t
  have hm := sufficient (hall (-d)) t
  have hl := shift_integral (fun c => left s c t) (k := k) hp.1 hm.1 (by
    intro x
    unfold left k
    rw [add_zero, ← sub_eq_add_neg, mul_add t, mul_sub t, mul_add s, mul_sub s,
      hd, cos_add_pi, cos_sub_pi, sinh_add, sinh_sub]
    ring)
  have hr := shift_integral (fun c => right s c t) (k := k) hp.2 hm.2 (by
    intro x
    unfold right k
    rw [add_zero, ← sub_eq_add_neg, mul_add t, mul_sub t, mul_add s, mul_sub s,
      hd, sin_add_pi, sin_sub_pi, cosh_add, cosh_sub]
    ring)
  have he : F d + F (-d) = k * F 0 := by
    unfold F OMA.S_mo_393270_c2.residual
    linarith only [hl, hr]
  have hex : 0 ∈ range F := by
    rcases le_total 0 (F 0) with h | h
    · have hh := mul_nonpos_of_nonpos_of_nonneg hk.le h
      by_cases e : F d ≤ 0
      · exact intermediate_value_univ d 0 hF ⟨e, h⟩
      · exact intermediate_value_univ (-d) 0 hF ⟨by linarith, h⟩
    · have hh := mul_nonneg_of_nonpos_of_nonpos hk.le h
      by_cases e : 0 ≤ F d
      · exact intermediate_value_univ 0 d hF ⟨h, e⟩
      · exact intermediate_value_univ 0 (-d) hF ⟨h, by linarith⟩
  obtain ⟨c, hc⟩ := hex
  have hr' : t ∈ roots s c := ⟨ht, sufficient (hall c) t, hc⟩
  exact ⟨c, hr', negative_root hr'⟩

end IntegralBranches

open IntegralBranches

theorem OMA.solution : type_of% @OMA.S_mo_393270_c2.main := by
  exact ⟨fun _ _ t ht => ⟨necessary ht, fun h => sufficient h t⟩,
    fun _ _ _ _ hab hz => criterion hab hz, all_roots, fun _ _ hs ht => realize hs ht⟩

