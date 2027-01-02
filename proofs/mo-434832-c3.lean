import OMAStatements.S_mo_434832_c3

open OMA.S_mo_434832_c3 Finset Filter Topology
noncomputable section

private def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private lemma hits (p x : ℕ) :
    ∑ i ∈ range x, hit p (i+1) = ((x / p : ℕ) : ℝ) := by
  simp [hit, Nat.card_multiples]

private lemma hits_low {p : ℕ} (hp : 0 < p) (x : ℕ) :
    (x : ℝ) * (1 / p) - 1 ≤ ∑ i ∈ range x, hit p (i+1) := by
  rw [hits, mul_one_div, sub_le_iff_le_add, div_le_iff₀ (by positivity : (0:ℝ) < p)]
  exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (x / p)) |>.le

private lemma hits_high (p x : ℕ) :
    ∑ i ∈ range x, hit p (i+1) ≤ (x : ℝ) * (1 / p) := by
  rw [hits, mul_one_div]
  exact Nat.cast_div_le

private lemma large_primes (M K : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ M < p) ∧
      (K : ℝ) < ∑ p ∈ S, (1 : ℝ) / p := by
  let g := Set.indicator {p : ℕ | p.Prime} (fun n => (1 : ℝ) / n)
  have hg (n : ℕ) : 0 ≤ g n := Set.indicator_nonneg (fun i _ => by positivity) _
  obtain ⟨N, hN⟩ : ∃ N, (K : ℝ) + ∑ i ∈ range (M+1), g i < ∑ i ∈ range N, g i := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_range_le hg h)
  let T := range N \ range (M+1)
  refine ⟨T.filter Nat.Prime, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpt, hpp⟩ := mem_filter.mp hp
    have hn := (Finset.mem_sdiff.mp hpt).2
    exact ⟨hpp, by simp only [mem_range] at hn; omega⟩
  · have hn : M+1 ≤ N := by
      by_contra! hh
      have hx := sum_le_sum_of_subset_of_nonneg (range_mono hh.le) (f := g) (fun i _ _ => hg i)
      linarith [(Nat.cast_nonneg (α := ℝ) K)]
    have he : ∑ p ∈ T.filter Nat.Prime, (1:ℝ) / p = ∑ p ∈ T, g p := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.Prime <;> simp [g, hp]
    rw [he]
    have he' : ∑ p ∈ T, g p + ∑ p ∈ range (M+1), g p = ∑ p ∈ range N, g p :=
      sum_sdiff (range_mono hn)
    linarith

private def countP (S : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ S, hit p n
private def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, (1 : ℝ) / p

private lemma first_moment {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (x : ℕ) :
    (x : ℝ) * mass S - S.card ≤ ∑ i ∈ range x, countP S (i+1) := by
  unfold countP mass
  rw [sum_comm, mul_sum]
  simpa [sum_sub_distrib] using
    (sum_le_sum (s := S) fun p hp => hits_low (hs p hp).pos x)

private lemma pair_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x : ℕ) :
    ∑ i ∈ range x, hit p (i+1) * hit q (i+1) ≤
      (x : ℝ) * (1 / p) * (1 / q) + if q = p then (x : ℝ) * (1 / p) else 0 := by
  by_cases h : q = p
  · subst q
    have hh (n : ℕ) : hit p n * hit p n = hit p n := by unfold hit; split <;> simp
    simp only [hh, if_true]
    exact (hits_high p x).trans (le_add_of_nonneg_left (by positivity))
  · have hc := (Nat.coprime_primes hp hq).mpr (Ne.symm h)
    have hh (n : ℕ) : hit p n * hit q n = hit (p*q) n := by
      have iff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
          fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases hpn : p ∣ n <;> simp [hit, iff, hpn]
    simp only [hh, if_neg h, add_zero]
    simpa [Nat.cast_mul, one_div, mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      hits_high (p*q) x

private lemma second_moment {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (x : ℕ) :
    ∑ i ∈ range x, countP S (i+1) ^ 2 ≤
      (x : ℝ) * mass S * mass S + x * mass S := by
  simp only [countP, sq, sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ S, ((x : ℝ) * (1 / p) * mass S + x * (1 / p)) := by
      refine sum_le_sum fun p hp => ?_
      simp only [mul_sum]
      rw [sum_comm]
      simpa [sum_add_distrib, ← mul_sum, hp, mass] using
        (sum_le_sum (s := S) fun q hq => pair_bound (hs p hp) (hs q hq) x)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum]; rfl

private lemma variance_bound {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {x : ℕ} (hx : 2 * S.card ≤ x) :
    ∑ i ∈ range x, (countP S (i+1) - mass S)^2 ≤ 2 * x * mass S := by
  have hm : 0 ≤ mass S := by unfold mass; exact sum_nonneg fun _ _ => by positivity
  have hx' : 2 * (S.card : ℝ) ≤ x := by exact_mod_cast hx
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  linarith only [second_moment hs x, mul_le_mul_of_nonneg_right (first_moment hs x) hm,
    mul_le_mul_of_nonneg_right hx' hm]

/- 对足够大的素数 p，b 的模 p 乘法阶大于 K，且与 p 互素。 -/
private lemma big_order {b K p : ℕ} (hb : 1 < b) (hk : 0 < K)
    (hp : p.Prime) (hbp : b^K < p) :
    K < orderOf (b : ZMod p) ∧ Nat.Coprime p (orderOf (b : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hlt : b < p := lt_of_le_of_lt (Nat.le_self_pow hk.ne' b) hbp
  have hne : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hlt
  have hd := ZMod.orderOf_dvd_card_sub_one hne
  have hpos := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hp.one_lt)
  constructor
  · by_contra! hle
    have hmod : b ^ orderOf (b : ZMod p) ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one]
    have hsmall := (Nat.pow_le_pow_right (by omega : 0 < b) hle).trans_lt hbp
    exact (Nat.one_lt_pow hpos.ne' hb).ne' (hmod.eq_of_lt_of_lt hsmall hp.one_lt)
  · rw [hp.coprime_iff_not_dvd]
    exact fun h => Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (by have := hp.one_lt; omega : p - 1 < p) (h.trans hd)

private lemma weight_nonneg (a n : ℕ) : 0 ≤ weight a n := by
  unfold weight
  split <;> positivity

private lemma weight_le (a n : ℕ) : weight a n ≤ 1 := by
  unfold weight
  split
  · by_cases hd : orderOf (a : ZMod n) = 0
    · simp [hd]
    · have h := Nat.pos_of_ne_zero hd
      apply (div_le_one (by positivity : (0 : ℝ) < orderOf (a : ZMod n))).mpr
      exact_mod_cast Nat.gcd_le_right n h
  · norm_num

/- 若权重大于 1/K，则 d / gcd(n,d) 整除 K!，从而 (a^(K!))^n ≡ 1。 -/
private lemma heavy {a n K : ℕ} (hn : 0 < n) (hw : 1 < K * weight a n) :
    ((↑(a ^ K.factorial) : ZMod n) ^ n) = 1 := by
  let d := orderOf (a : ZMod n)
  let g := Nat.gcd n d
  unfold weight at hw
  split at hw
  · change 1 < (K:ℝ) * ((g:ℝ) / d) at hw
    have hd : 0 < d := by
      by_contra! h
      norm_num [Nat.eq_zero_of_le_zero h] at hw
    have hg : 0 < g := Nat.gcd_pos_of_pos_left d hn
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity : (0:ℝ) < d), one_mul] at hw
    have hlt : d < K * g := by exact_mod_cast hw
    have hdiv : d / g ∣ K.factorial := Nat.dvd_factorial
      (Nat.div_pos (Nat.gcd_le_right n hd) hg) ((Nat.div_lt_iff_lt_mul hg).mpr hlt).le
    rw [Nat.cast_pow, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
    change d ∣ K.factorial * n
    calc
      d = d / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n d)).symm
      _ ∣ K.factorial * n := Nat.mul_dvd_mul hdiv (Nat.gcd_dvd_left n d)
  · norm_num at hw


private def joint (S : Finset ℕ) (b n : ℕ) : ℝ :=
  ∑ p ∈ S, hit (p * orderOf (b : ZMod p)) n

private lemma joint_eq {S : Finset ℕ} {b n : ℕ}
    (hc : ∀ p ∈ S, Nat.Coprime p (orderOf (b : ZMod p)))
    (he : (b : ZMod n)^n = 1) : joint S b n = countP S n := by
  refine sum_congr rfl fun p hp => ?_
  by_cases h : p ∣ n
  · have hd : orderOf (b : ZMod p) ∣ n := by
      rw [orderOf_dvd_iff_pow_eq_one]
      simpa only [map_pow, map_natCast, map_one] using
        congrArg (ZMod.castHom h (ZMod p)) he
    simp [hit, h, (hc p hp).mul_dvd_of_dvd_of_dvd h hd]
  · have hh : ¬ p * orderOf (b : ZMod p) ∣ n := fun hx => h (dvd_of_mul_right_dvd hx)
    simp [hit, h, hh]

private lemma joint_bound {S : Finset ℕ} {b K : ℕ}
    (ho : ∀ p ∈ S, K < orderOf (b : ZMod p)) (x : ℕ) :
    (K : ℝ) * ∑ i ∈ range x, joint S b (i+1) ≤ x * mass S := by
  unfold joint mass
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  let d := orderOf (b : ZMod p)
  have hl : (K : ℝ) ≤ d := by exact_mod_cast (ho p hp).le
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le K).trans_lt (ho p hp)
  calc
    _ ≤ (d:ℝ) * (x * (1 / (↑(p*d) : ℝ))) :=
      mul_le_mul hl (hits_high (p*d) x) (sum_nonneg fun i _ => by unfold hit; split <;> simp)
        hd.le
    _ = (x:ℝ) * (1 / p) := by rw [Nat.cast_mul, ← div_div]; field_simp

/- 逐项估计。大权重时 joint 等于素因子计数，通过展开平方控制这一项。 -/
private lemma point_bound {S : Finset ℕ} {a K n : ℕ} (hn : 0 < n)
    (hc : ∀ p ∈ S, Nat.Coprime p (orderOf (↑(a ^ K.factorial) : ZMod p))) :
    mass S ^ 2 * (K * weight a n) ≤
      mass S ^ 2 + K * (countP S n - mass S)^2 +
        2 * mass S * (K * joint S (a ^ K.factorial) n) := by
  have hm : 0 ≤ mass S := sum_nonneg fun _ _ => by positivity
  by_cases hw : 1 < K * weight a n
  · rw [joint_eq hc (heavy hn hw)]
    have hl := mul_le_mul_of_nonneg_left (weight_le a n)
      (show 0 ≤ mass S ^ 2 * (K:ℝ) by positivity)
    linarith only [hl, sq_nonneg (mass S),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (countP S n))]
  · have hj : 0 ≤ joint S (a ^ K.factorial) n :=
      sum_nonneg fun _ _ => by unfold hit; split <;> simp
    calc
      _ ≤ mass S ^ 2 * 1 := mul_le_mul_of_nonneg_left (le_of_not_gt hw) (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_one]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

private lemma ready_iff (m x : ℕ) :
    ready m x ↔ (((m+1)^2 : ℕ) : ℝ) < mass (primesFor m x) := by
  unfold ready mass
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

private lemma mass_mono {S T : Finset ℕ} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

private lemma ready_mono {m x z : ℕ} (hx : x ≤ z) (h : ready m x) : ready m z := by
  apply (ready_iff m z).2
  refine ((ready_iff m x).1 h).trans_le (mass_mono ?_)
  exact filter_subset_filter _ (range_mono (Nat.div_le_div_right hx))

private lemma eventually_ready (m : ℕ) : ∀ᶠ x in atTop, ready m x := by
  let K := (m+1)^2
  obtain ⟨S, hs, hm⟩ := large_primes (((m+1)^K.factorial)^K) K
  filter_upwards [eventually_ge_atTop (2 * (S.sup id + 1))] with x hx
  apply (ready_iff m x).2
  refine lt_of_lt_of_le hm (mass_mono (S := S) ?_)
  intro p hp
  refine mem_filter.mpr ⟨mem_range.mpr ?_, hs p hp⟩
  have hl : p ≤ S.sup id := le_sup (f := id) hp
  omega

private lemma row_bound {a m x : ℕ} (ha : 1 < a) (ham : a ≤ m+1) (hr : ready m x) :
    (((m+1)^2 : ℕ) : ℝ) * ∑ i ∈ range x, weight a (i+1) ≤ 5 * x := by
  let K := (m+1)^2
  have hk : 0 < K := by unfold K; positivity
  let S := primesFor m x
  have hs (p) (hp : p ∈ S) : p.Prime ∧ (a^K.factorial)^K < p := by
    have h := (mem_filter.mp hp).2
    exact ⟨h.1, lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.pow_le_pow_left ham _) _) h.2⟩
  have hx : 2*S.card ≤ x := by
    have hl : S.card ≤ x/2 := (card_filter_le _ _).trans_eq (card_range _)
    omega
  let b := a ^ K.factorial
  have hb : 1 < b := Nat.one_lt_pow (Nat.factorial_pos K).ne' ha
  have hm : (K:ℝ) < mass S := (ready_iff m x).1 hr
  have hpos : 0 < mass S := (Nat.cast_nonneg K).trans_lt hm
  have ho := fun p hp => big_order hb hk (hs p hp).1 (hs p hp).2
  have hv := variance_bound (S := S) (fun p h => (hs p h).1) hx
  have hj := joint_bound (S := S) (b := b) (K := K) (fun p h => (ho p h).1) x
  have hw := sum_le_sum (s := range x) (fun i _ =>
    point_bound (S := S) (a := a) (K := K) (Nat.succ_pos i) (fun p h => (ho p h).2))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hw
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
  change mass S ^ 2 * ((K : ℝ) * ∑ i ∈ range x, weight a (i+1)) ≤ _
  unfold b at hj
  linarith only [hw, mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) K),
    mul_le_mul_of_nonneg_left hj hpos.le,
    mul_le_mul_of_nonneg_right hm.le (show 0 ≤ (x : ℝ) * mass S by positivity)]


private lemma fixed_cutoff (m x : ℕ) (hr : ready m x) (hx0 : 0 < x) :
    1 ≤ f x (m+1) / (x:ℝ) ∧
      f x (m+1) / (x:ℝ) ≤ 1 + 5 * (1 / ((m:ℝ)+1)) := by
  have hx (i) (hi : i ∈ range m) :=
    row_bound (a := i+1+1) (by omega) (by simp only [mem_range] at hi; omega) hr
  have hpos : (0:ℝ) < x := by exact_mod_cast hx0
  have hf : f x (m+1) = (∑ i ∈ range m, ∑ j ∈ range x, weight (i+1+1) (j+1)) + x := by
    unfold f
    rw [sum_range_succ']
    have h1 (j : ℕ) : weight 1 (j+1) = 1 := by simp [weight]
    simp [h1]
  rw [hf]
  constructor
  · rw [le_div_iff₀ hpos, one_mul]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => weight_nonneg _ _)
  · have hs := sum_le_sum hx
    simp only [← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one] at hs
    rw [div_le_iff₀ hpos]
    have ht : (0:ℝ) < (m:ℝ)+1 := by positivity
    field_simp
    apply le_of_mul_le_mul_left _ ht
    linarith only [hs, hpos]

end

theorem OMA.solution : type_of% @OMA.S_mo_434832_c3.main := by
  letI (x : ℕ) : DecidablePred (fun m => ready m x) :=
    fun m => by unfold ready; infer_instance
  let u (x : ℕ) := Nat.findGreatest (fun m => ready m x) x
  have hu : Tendsto u atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m, eventually_ready m] with x hx hx'
    exact Nat.le_findGreatest hx hx'
  refine ⟨?_, ?_, ?_⟩
  · intro x z hx
    apply Nat.succ_le_succ
    exact Nat.findGreatest_mono (fun _ h => ready_mono hx h) hx
  · exact tendsto_atTop_mono (fun x => Nat.le_succ (u x)) hu
  · have he : ∀ᶠ x : ℕ in atTop, 1 ≤ f x (u x + 1) / (x:ℝ) ∧
        f x (u x + 1) / (x:ℝ) ≤ 1 + 5 * (1 / ((u x:ℝ)+1)) := by
      filter_upwards [eventually_ready 0, eventually_gt_atTop 0] with x hx hx0
      exact fixed_cutoff (u x) x (Nat.findGreatest_spec (P := fun m => ready m x)
        (Nat.zero_le x) hx) hx0
    have ht : Tendsto (fun x => 1 + 5 * (1 / ((u x:ℝ)+1))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using
        (tendsto_const_nhds (x := (1:ℝ))).add
          ((tendsto_const_nhds (x := (5:ℝ))).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hu))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

