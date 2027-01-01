import OMAStatements.S_mo_350270_c2

open OMA.S_mo_350270_c2 Filter Asymptotics Finset Real Chebyshev

noncomputable section
namespace SieveModel

/-- 令 v 中元素的落选权重为零，展开乘积便得到所有包含 v 的样本的总概率。 -/
private lemma inclusion (u v : Finset ℕ) (p : ℝ) (hv : v ⊆ u) :
    (∑ t ∈ u.powerset, if v ⊆ t then mass p u t else 0) = p ^ v.card := by
  let g : ℕ → ℝ := fun i => if i ∈ v then 0 else 1 - p
  calc
    _ = ∑ t ∈ u.powerset, (∏ _i ∈ t, p) * ∏ i ∈ u \ t, g i := by
      refine sum_congr rfl fun t _ => ?_
      by_cases h : v ⊆ t
      · have hg : ∀ i ∈ u \ t, g i = 1 - p := by
          intro i hi
          exact if_neg fun h' => (mem_sdiff.mp hi).2 (h h')
        rw [if_pos h, prod_congr rfl hg, prod_const, prod_const]
        rfl
      · obtain ⟨i, hi, ht⟩ := Finset.not_subset.mp h
        rw [if_neg h, prod_eq_zero (mem_sdiff.mpr ⟨hv hi, ht⟩) (show g i = 0 from if_pos hi),
          mul_zero]
    _ = ∏ i ∈ u, (p + g i) := (Finset.prod_add (fun _ => p) g u).symm
    _ = ∏ i ∈ u, (if i ∈ v then p else 1) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ v <;> simp [g, hi]
    _ = _ := by rw [Finset.prod_ite_mem, inter_eq_right.mpr hv, prod_const]

private lemma firstMoment {k : ℕ} (s : Tuples k) (p : ℝ) :
    meanCount p s = ∑ a ∈ s, p ^ (values a).card := by
  let u := s.biUnion values
  calc
    _ = ∑ t ∈ u.powerset, ∑ a ∈ s, if values a ⊆ t then mass p u t else 0 := by
      unfold meanCount
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => inclusion u (values a) p ?_
      exact fun _ hi => mem_biUnion.mpr ⟨a, ha, hi⟩

private lemma level_top : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (primorial n : ℝ)] with x hx
  exact Nat.le_findGreatest (le_primorial_self.trans (Nat.le_floor hx)) (Nat.le_floor hx)

private lemma q_top : Tendsto q atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes n
  filter_upwards [level_top.eventually (eventually_ge_atTop p)] with x hx
  exact hp.trans (Nat.le_findGreatest hx hp')

private lemma theta_q (x : ℝ) : θ (q x) = θ (level x) := by
  have h : Nat.primesLE (q x) = Nat.primesLE (level x) := by
    ext p
    simp only [Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hp'⟩ => ⟨hp.trans (Nat.findGreatest_le _), hp'⟩,
      fun ⟨hp, hp'⟩ => ⟨Nat.le_findGreatest hp hp', hp'⟩⟩
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log, h]

private lemma step_bound (n : ℕ) : primorial (n+1) ≤ primorial n * (n+1) := by
  unfold primorial
  rw [prod_filter, prod_filter, prod_range_succ]
  exact Nat.mul_le_mul_left _ (by split <;> omega)

private lemma level_bounds (x : ℝ) (hx : 2 ≤ x) :
    θ (level x) ≤ log x ∧ log x ≤ θ (level x) + log ((level x : ℝ) + 1) := by
  let n := level x
  have hf : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have h₁ : primorial n ≤ ⌊x⌋₊ :=
    Nat.findGreatest_spec (P := fun i => primorial i ≤ ⌊x⌋₊) hf (by simpa using hf)
  have h₂ : x < (primorial (n+1) : ℝ) := by
    by_contra! h
    have hle : n + 1 ≤ n :=
      Nat.le_findGreatest (le_primorial_self.trans (Nat.le_floor h)) (Nat.le_floor h)
    omega
  rw [theta_eq_log_primorial, Nat.floor_natCast]
  constructor
  · exact log_le_log (by exact_mod_cast primorial_pos n)
      (le_trans (by exact_mod_cast h₁ : (primorial n : ℝ) ≤ (⌊x⌋₊ : ℝ))
        (Nat.floor_le (by linarith)))
  · rw [← log_mul (by exact_mod_cast primorial_ne_zero n) (by positivity)]
    exact log_le_log (by linarith) (h₂.le.trans (by exact_mod_cast step_bound n))

private lemma log_shift {y : ℝ} (hy : 2 ≤ y) : log (y + 2) ≤ 2 * log y := by
  have h : y + 2 ≤ y ^ 2 := by nlinarith
  simpa using (log_le_log (by linarith : 0 < y + 2) h).trans_eq (log_pow y 2)

private def c : ℝ := log 2 / 4

private lemma c_pos : 0 < c := by unfold c; positivity

private lemma theta_lower : ∀ᶠ y : ℝ in atTop, c * y ≤ θ y := by
  have hl : log =o[atTop] sqrt := by
    simpa only [← Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num))
  have hp : 0 < log 2 / 16 := by positivity
  filter_upwards [eventually_ge_atTop 2, hl.bound hp, isLittleO_log_id_atTop.bound hp]
    with y hy hs ht
  have hy' : 1 ≤ y := by linarith
  have hy0 : 0 ≤ y := by linarith
  simp only [id, Real.norm_of_nonneg (log_nonneg hy'), Real.norm_of_nonneg (sqrt_nonneg y),
    Real.norm_of_nonneg hy0] at hs ht
  have hm := mul_le_mul_of_nonneg_left hs (sqrt_nonneg y)
  rw [← mul_assoc, mul_comm (√y) (log 2 / 16), mul_assoc, mul_self_sqrt hy0] at hm
  unfold c
  linarith [theta_ge' hy', log_shift hy, mul_le_mul_of_nonneg_right hy
    (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

private lemma log_theta : (fun y => log (θ y)) ~[atTop] log := by
  have b : ((fun y => log (θ y)) - log) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine IsBigO.of_bound (|log c| + |log (log 4)|) ?_
    filter_upwards [eventually_ge_atTop 2, theta_lower] with y hy hl
    have h0 : 0 < y := by linarith
    have hc := c_pos
    have h1 := log_le_log (by positivity) hl
    have h2 := log_le_log (theta_pos hy) (theta_le_log4_mul_x h0.le)
    rw [log_mul hc.ne' h0.ne'] at h1
    rw [log_mul (by positivity) h0.ne'] at h2
    rw [Pi.sub_apply, Real.norm_eq_abs, norm_one, mul_one, abs_le]
    constructor <;> linarith [abs_nonneg (log c), abs_nonneg (log (log 4)),
      le_abs_self (log (log 4)), neg_le_abs (log c)]
  exact (b.trans_isLittleO ((isLittleO_one_left_iff ℝ).mpr
    (tendsto_norm_atTop_atTop.comp tendsto_log_atTop))).isEquivalent

private lemma pi_theta :
    (fun y : ℝ => (Nat.primeCounting ⌊y⌋₊ : ℝ)) ~[atTop] (fun y => θ y / log y) := by
  have b : (fun y => y / log y) =O[atTop] (fun y => θ y / log y) := by
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_ge_atTop 2, theta_lower] with y hy hl
    have h0 : 0 < y := by linarith
    have ht := theta_pos hy
    have hlog := log_pos (show 1 < y by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_inv_mul_iff₀ c_pos).mpr hl) hlog.le
  refine IsLittleO.isEquivalent ((integral_theta_div_log_sq_isLittleO.trans_isBigO b).congr'
    ?_ (EventuallyEq.rfl))
  filter_upwards [eventually_ge_atTop 2] with y hy
  rw [Pi.sub_apply, primeCounting_eq_theta_div_log_add_integral hy, add_sub_cancel_left]

/-- 相邻素数阶乘的对数差可以忽略。结合 Chebyshev 估计即可比较原题的两种因子。 -/
private lemma theta_asymp : (fun x => θ (q x)) ~[atTop] log := by
  have htop : Tendsto (fun x => (level x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp level_top
  have b : (log - (fun x => θ (q x))) =O[atTop] (fun x => log (level x)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2, htop.eventually (eventually_ge_atTop 2)]
      with x hx hn
    obtain ⟨h1,h2⟩ := level_bounds x hx
    rw [Pi.sub_apply, theta_q, Real.norm_of_nonneg (sub_nonneg.mpr h1),
      Real.norm_of_nonneg (log_nonneg (show 1 ≤ (level x : ℝ) by linarith))]
    have h3 := log_le_log (by positivity : 0 < (level x : ℝ) + 1)
      (show (level x : ℝ) + 1 ≤ (level x : ℝ) + 2 by linarith)
    linarith [log_shift hn]
  have d : (fun x => (level x : ℝ)) =O[atTop] (fun x => θ (q x)) := by
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [htop.eventually theta_lower] with x hx
    rw [theta_q, Real.norm_of_nonneg (theta_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (le_inv_mul_iff₀ c_pos).mpr hx
  exact (b.trans_isLittleO
    ((isLittleO_log_id_atTop.comp_tendsto htop).trans_isBigO d)).isEquivalent.symm

private lemma log_q : (fun x => log (q x)) ~[atTop] (fun x => log (log x)) := by
  have htop : Tendsto (fun x => (q x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp q_top
  exact (log_theta.comp_tendsto htop).symm.trans (theta_asymp.log tendsto_log_atTop)

private lemma pi_q : (fun x => (Nat.primeCounting (q x) : ℝ)) ~[atTop]
    (fun x => log x / log (log x)) := by
  have htop : Tendsto (fun x => (q x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp q_top
  refine ((pi_theta.comp_tendsto htop).congr_left ?_).trans (theta_asymp.div log_q)
  filter_upwards with x
  simp

private lemma exact_density
    (h : density ~[atTop] fun n => exp (-eulerMascheroniConstant) / log n) :
    granvilleRate ~[atTop] rate := by
  refine ((h.comp_tendsto q_top).inv.div
    (IsEquivalent.refl (u := log))).congr_right ?_
  filter_upwards with x
  simp [rate, Real.exp_neg, div_eq_mul_inv, mul_comm]

private lemma rate_zero : Tendsto rate atTop (nhds 0) := by
  have h : (fun x => log (q x)) =o[atTop] log :=
    log_q.isBigO.trans_isLittleO (isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop)
  exact (h.const_mul_left (exp eulerMascheroniConstant)).tendsto_div_nhds_zero

private lemma valid {p : ℝ → ℝ} (hp : p ~[atTop] rate) :
    ∀ᶠ x in atTop, 0 < p x ∧ p x < 1 ∧
      ∀ u : Finset ℕ, (∑ t ∈ u.powerset, mass (p x) u t) = 1 ∧
        ∀ t ∈ u.powerset, 0 ≤ mass (p x) u t := by
  have hr : ∀ᶠ x in atTop, 0 < rate x := by
    filter_upwards [q_top.eventually (eventually_gt_atTop 1), eventually_gt_atTop 1]
      with x hq hx
    unfold rate
    exact div_pos (mul_pos (exp_pos _) (log_pos (by exact_mod_cast hq))) (log_pos hx)
  filter_upwards [hp.eventually_pos hr,
    (hp.symm.tendsto_nhds rate_zero).eventually (gt_mem_nhds zero_lt_one)] with x h1 h2
  refine ⟨h1, h2, fun u => ⟨?_, fun t _ => ?_⟩⟩
  · simpa using inclusion u ∅ (p x) (empty_subset _)
  · have h3 : 0 < 1 - p x := sub_pos.mpr h2
    unfold mass
    positivity

private def C (x : ℝ) := (Nat.primeCounting (q x) : ℝ) * exp (-eulerMascheroniConstant)
private def D (x : ℝ) := log x / log (log x) * exp (-eulerMascheroniConstant)

private lemma C_D : C ~[atTop] D :=
  pi_q.mul (IsEquivalent.refl (u := fun _ => exp (-eulerMascheroniConstant)))

private lemma rate_inv : rate ~[atTop] D⁻¹ := by
  have h := ((IsEquivalent.refl (u := fun _ : ℝ => exp eulerMascheroniConstant)).mul
    log_q).div (IsEquivalent.refl (u := log))
  refine h.congr_right ?_
  filter_upwards with x
  simp [D, Real.exp_neg, div_eq_mul_inv, mul_comm, mul_left_comm]

private lemma simple_form {k : ℕ} {T : ℝ → Tuples k} {l : Filter ℝ} (hl : l ≤ atTop) :
    conjecture T l ↔ S T ~[l] (A T * C ^ (k + 1)) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  refine (h.trans ((IsEquivalent.refl (u := A T)).mul
    ((C_D.mono hl).pow (k+1)))).congr_right ?_
  filter_upwards with x
  simp only [Pi.mul_apply, Pi.pow_apply, D, mul_pow, ← exp_nat_mul, mul_neg, neg_mul,
    mul_assoc]

private lemma corrected {k : ℕ} (T : ℝ → Tuples k) (p : ℝ → ℝ) :
    prediction p T - excess p T = S T * p ^ (k + 1) := by
  funext x
  simp only [Pi.sub_apply, prediction, firstMoment, excess, sum_sub_distrib, sub_sub_cancel,
    sum_const, nsmul_eq_mul, Pi.mul_apply, Pi.pow_apply, S]

private lemma connection {p : ℝ → ℝ} (hp : p ~[atTop] rate) {k : ℕ}
    (T : ℝ → Tuples k) {l : Filter ℝ} (hl : l ≤ atTop) :
    conjecture T l ↔ (prediction p T - excess p T) ~[l] A T := by
  have hp' : p ~[l] C⁻¹ := (hp.trans (rate_inv.trans C_D.symm.inv)).mono hl
  have hc : ∀ᶠ x in l, C x ≠ 0 := by
    have ht : Tendsto (fun x => (Nat.primeCounting (q x) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Nat.tendsto_primeCounting.comp q_top)
    filter_upwards [(ht.eventually_ne_atTop 0).filter_mono hl] with x hx
    exact mul_ne_zero hx (exp_ne_zero _)
  rw [simple_form hl, corrected]
  constructor
  · intro h
    refine (h.mul (hp'.pow (k+1))).congr_right ?_
    filter_upwards [hc] with x hx
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hx, one_pow, mul_one]
  · intro h
    have h' := ((IsEquivalent.refl (u := S T) (l := l)).mul
      (hp'.pow (k+1))).symm.trans h
    refine (h'.mul (IsEquivalent.refl (u := C ^ (k+1)))).congr_left ?_
    filter_upwards [hc] with x hx
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hx, one_pow, mul_one]

private lemma diag_prime (x : ℝ) : A diagonal x = Nat.primeCounting ⌊x⌋₊ := by
  let f : ℕ → Fin 2 → ℕ := fun n _ => n
  have hi : Function.Injective f := fun _ _ h => congrFun h 0
  have h : ((candidates diagonal x).filter fun a => ∀ i, (a i).Prime) =
      (Nat.primesLE ⌊x⌋₊).image f := by
    ext a
    simp only [candidates, diagonal, mem_filter, mem_image, mem_range, Nat.mem_primesLE,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨⟨n, hn, rfl⟩, _⟩, hp⟩
      exact ⟨n, ⟨hn, hp 0⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hp⟩, rfl⟩
      exact ⟨⟨⟨n, hn, rfl⟩, hn⟩, fun _ => hp⟩
  unfold A
  rw [h, card_image_of_injective _ hi, Nat.primesLE_card_eq_primeCounting]

private lemma diag_sieve {x : ℝ} (hx : 1 ≤ x) : S diagonal x ≤ 2 * x := by
  have h : (survivors diagonal x).card ≤ ⌊x⌋₊ + 1 := by
    unfold survivors candidates diagonal
    exact (card_filter_le _ _).trans ((card_filter_le _ _).trans
      (card_image_le.trans (le_of_eq (card_range _))))
  calc
    S diagonal x ≤ (⌊x⌋₊ : ℝ) + 1 := by unfold S; exact_mod_cast h
    _ ≤ 2 * x := by linarith [Nat.floor_le (show 0 ≤ x by linarith)]

/-- 对角族至多有 x+1 个候选，但猜想预言的筛后计数至少为常数倍的
x log x / (log log x)^2。这里只需要 Chebyshev 下界。 -/
private lemma diagonal_false : ¬ conjecture diagonal atTop := by
  intro h
  have hd : S diagonal ~[atTop] (A diagonal * D ^ 2) :=
    ((simple_form le_rfl).mp h).trans ((IsEquivalent.refl (u := A diagonal)).mul (C_D.pow 2))
  have hl : (fun y => log y * log y) =o[atTop] (fun y => y) := by
    have hs : log =o[atTop] sqrt := by
      simpa only [← Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num))
    refine (hs.mul hs).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 0] with y hy using mul_self_sqrt hy
  let b := exp (-eulerMascheroniConstant)
  have hb : 0 < b := exp_pos _
  have hc := c_pos
  obtain ⟨x, hx, hx', ht, hu, hv⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    ((tendsto_log_atTop.eventually (eventually_gt_atTop 1)).and
    (theta_lower.and ((hd.symm.isLittleO.bound zero_lt_one).and
    (tendsto_log_atTop.eventually (hl.bound (show 0 < c * b ^ 2 / 8 by positivity))))))).exists
  have h0 : 0 < x := by linarith
  have hs : 0 ≤ S diagonal x := by unfold S; positivity
  rw [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Real.norm_eq_abs,
    Real.norm_of_nonneg hs, one_mul] at hu
  have hupper : A diagonal x * D x ^ 2 ≤ 4 * x := by
    linarith [le_abs_self (A diagonal x * D x ^ 2 - S diagonal x),
      diag_sieve (show 1 ≤ x by linarith)]
  have hlow : c * x ≤ A diagonal x * log x := by
    rw [diag_prime]
    exact ht.trans (theta_le_pi_mul_log' x)
  have hlog : 0 < log x := by linarith
  have hll := log_pos hx'
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlog.le] at hv
  change A diagonal x * (log x / log (log x) * b) ^ 2 ≤ 4 * x at hupper
  field_simp at hupper
  have h1 := mul_le_mul_of_nonneg_right hlow (show 0 ≤ log x * b ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 4 * x by positivity)
  linarith [show 0 < c * x * log x * b ^ 2 by positivity]

end SieveModel

open SieveModel

theorem OMA.solution : type_of% @OMA.S_mo_350270_c2.main := by
  refine ⟨diagonal_false, pi_q, exact_density, fun p hp => ⟨valid hp, ?_⟩⟩
  intro k T l hl
  have h := connection hp T hl
  refine ⟨fun x => firstMoment _ _, h, ?_, ?_⟩
  · intro he
    rw [h]
    constructor
    · intro h'
      simpa using h'.add_isLittleO he
    · exact fun h' => h'.sub_isLittleO he
  · intro hi
    have hzero : prediction p T - excess p T =ᶠ[l] prediction p T := by
      filter_upwards [hi] with x hx
      rw [Pi.sub_apply, sub_eq_self]
      refine sum_eq_zero fun a ha => ?_
      simp [values, card_image_of_injective _ (hx a ha)]
    rw [h]
    exact ⟨fun h' => h'.congr_left hzero, fun h' => h'.congr_left hzero.symm⟩

end
