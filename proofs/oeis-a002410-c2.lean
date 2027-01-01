import OMAStatements.S_oeis_a002410_c2

open Filter Finset OMA.S_oeis_a002410_c2

namespace A002410

/-- 每个素因子的指数 e 对约数个数贡献 e+1，对分母贡献 2^e。 -/
private lemma divisor_bound {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ≤ 2 ^ m.primeFactorsList.length := by
  rw [Nat.card_divisors hm, ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun p _ => Nat.lt_two_pow_self

/-- 对 r 所在的剩余类，记录 2r+1 的前 K 个候选奇约数中的命中数。 -/
private def hits (K r : ℕ) : ℕ :=
  ((range K).filter fun i => 2 * i + 1 ∣ 2 * r + 1).card

private lemma frequency {i M : ℕ} (hd : 2 * i + 1 ∣ M) :
    M / (2 * i + 1) ≤ ((range M).filter fun r => 2 * i + 1 ∣ 2 * r + 1).card := by
  let d := 2 * i + 1
  have dpos : 0 < d := by unfold d; omega
  rw [← card_range (M / (2 * i + 1))]
  refine card_le_card_of_injOn (fun j => d * j + i) ?_ ?_
  · intro j hj
    have h : d * (j + 1) ≤ M := calc
      _ ≤ d * (M / d) := Nat.mul_le_mul_left _ (mem_range.mp hj)
      _ = M := Nat.mul_div_cancel' hd
    rw [Nat.mul_add, Nat.mul_one] at h
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ⟨2 * j + 1, ?_⟩⟩
    · change d * j + i < M
      have : i < d := by unfold d; omega
      omega
    · unfold d
      ring
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left dpos (Nat.add_right_cancel h)

private lemma total_hits {K M : ℕ} (hd : ∀ i < K, 2 * i + 1 ∣ M) :
    (M : ℝ) * (∑ i ∈ range K, (1 / (i + 1) : ℝ)) ≤
      2 * (∑ r ∈ range M, (hits K r : ℝ)) := by
  simp only [hits, natCast_card_filter]
  rw [sum_comm (s := range M), mul_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sum_boole]
  have h := hd i (mem_range.mp hi)
  have hf : (↑(M / (2 * i + 1)) : ℝ) ≤
      ↑((range M).filter fun r => 2 * i + 1 ∣ 2 * r + 1).card := by
    exact_mod_cast frequency h
  have he : (2 * (i : ℝ) + 1) * ↑(M / (2 * i + 1)) = (M : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' h
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 2))
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  nlinarith [show (0 : ℝ) ≤ ↑(M / (2 * i + 1)) by positivity]

/-- M 为所有候选奇约数的公倍数时，沿同一剩余类平移仍保留这些约数。
引入因子 9 保证构造出来的数都是奇合数。 -/
private def candidate (M : ℕ) (p : Σ _ : ℕ, ℕ) : ℕ :=
  9 * (2 * (p.1 + M * p.2) + 1)

private lemma composite (M : ℕ) (p : Σ _ : ℕ, ℕ) : OddComposite (candidate M p) := by
  unfold candidate
  refine ⟨⟨9 * (p.1 + M * p.2) + 4, by ring⟩, by omega, ?_⟩
  refine Nat.not_prime_of_dvd_of_lt (m := 3) ?_ (by decide) (by omega)
  exact dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _

private lemma keep_divisors {K M : ℕ} (hd : ∀ i < K, 2 * i + 1 ∣ M)
    (p : Σ _ : ℕ, ℕ) :
    hits K p.1 ≤ 2 ^ (candidate M p).primeFactorsList.length := by
  have hn : candidate M p ≠ 0 := by unfold candidate; positivity
  refine le_trans ?_ (divisor_bound hn)
  unfold hits
  refine card_le_card_of_injOn (fun i => 2 * i + 1) ?_ ?_
  · intro i hi
    obtain ⟨hik, hir⟩ := mem_filter.mp hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hn⟩
    unfold candidate
    apply dvd_mul_of_dvd_right
    rw [show 2 * (p.1 + M * p.2) + 1 = (2 * p.1 + 1) + M * (2 * p.2) by ring]
    exact dvd_add hir (dvd_mul_of_dvd_left (hd i (mem_range.mp hik)) _)
  · intro i _ j _ he
    change 2 * i + 1 = 2 * j + 1 at he
    omega

/-- 对每个剩余类 r，取 hits K r 项。第 j 项的分母至少为 j+1，
故即使不同剩余类取的项数不同，权值上界仍统一为 18M。 -/
private def samples (K M : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range M).sigma fun r => range (hits K r)

private lemma small {K M : ℕ} (hd : ∀ i < K, 2 * i + 1 ∣ M)
    {p : Σ _ : ℕ, ℕ} (hp : p ∈ samples K M) :
    weight (candidate M p) ≤ 18 * (M : ℝ) := by
  have hr := mem_range.mp (mem_sigma.mp hp).1
  have hj : p.2 + 1 ≤ 2 ^ (candidate M p).primeFactorsList.length :=
    (mem_range.mp (mem_sigma.mp hp).2).trans_le (keep_divisors hd p)
  have hn : candidate M p ≤ 18 * M * 2 ^ (candidate M p).primeFactorsList.length := calc
    _ ≤ 18 * M * (p.2 + 1) := by
      unfold candidate
      rw [mul_assoc 18 M, Nat.mul_add M p.2 1, Nat.mul_one]
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ hj
  rw [weight, div_le_iff₀ (by positivity)]
  exact_mod_cast hn

private lemma distinct {K M : ℕ} (hM : 0 < M) :
    Set.InjOn (candidate M) (samples K M : Set (Σ _ : ℕ, ℕ)) := by
  rintro ⟨r, j⟩ hp ⟨s, k⟩ hq he
  have hr : r < M := mem_range.mp (mem_sigma.mp hp).1
  have hs : s < M := mem_range.mp (mem_sigma.mp hq).1
  simp only [candidate] at he
  have he' : r + M * j = s + M * k := by omega
  have hrs := congrArg (· % M) he'
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hrs
  subst s
  have hjk := Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel he')
  subst k
  rfl

private lemma rank_bound {K M n m : ℕ} (hM : 0 < M)
    (hd : ∀ i < K, 2 * i + 1 ∣ M) (hc : n ≤ (samples K M).card)
    (hm : IsA374074 n m) : weight m ≤ 18 * (M : ℝ) := by
  by_contra! hw
  have hmap : Set.MapsTo (candidate M) (samples K M : Set (Σ _ : ℕ, ℕ))
      {k : ℕ | OddComposite k ∧ weight k < weight m} :=
    fun p hp => ⟨composite M p, (small hd hp).trans_lt hw⟩
  have hcard := Set.encard_le_encard_of_injOn hmap (distinct hM)
  rw [Set.encard_coe_eq_coe_finsetCard] at hcard
  have he : ((samples K M).card : ℕ∞) + 1 ≤ n :=
    (add_le_add_left hcard 1).trans_eq hm.2
  have : (samples K M).card + 1 ≤ n := by exact_mod_cast he
  omega

/-- 先取 K 使调和和至少为 2D。再取最小的周期倍数 M 使 DM > n，
从而至少有 n 个权值不超过 18M 的奇合数，而充分大时 DM ≤ 2n。 -/
private lemma scaled_bound (D : ℕ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ m, IsA374074 n m → D * weight m ≤ 36 * (n : ℝ) := by
  obtain ⟨K, hK⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (2 * (D : ℝ)))).exists
  let F := (2 * K).factorial
  have hF : 0 < F := Nat.factorial_pos _
  have hDF : 0 < D * F := Nat.mul_pos hD hF
  filter_upwards [eventually_ge_atTop (D * F)] with n hn
  intro m hm
  let M := F * (n / (D * F) + 1)
  have hM : 0 < M := Nat.mul_pos hF (Nat.succ_pos _)
  have hd : ∀ i < K, 2 * i + 1 ∣ M := by
    intro i hi
    apply dvd_mul_of_dvd_left
    exact Nat.dvd_factorial (by omega) (by omega)
  have hlo : n ≤ D * M := by
    unfold M
    rw [← mul_assoc]
    exact (Nat.lt_mul_div_succ n hDF).le
  have hhi : D * M ≤ 2 * n := by
    unfold M
    rw [← mul_assoc, mul_add, mul_one, two_mul]
    exact Nat.add_le_add (Nat.mul_div_le n _) hn
  have hcount : D * M ≤ (samples K M).card := by
    rw [samples, card_sigma]
    simp only [card_range]
    have hh := (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg M)).trans (total_hits hd)
    have : (D : ℝ) * M ≤ ∑ r ∈ range M, (hits K r : ℝ) := by linarith only [hh]
    exact_mod_cast this
  have hw := rank_bound hM hd (hlo.trans hcount) hm
  have hhi' : (D : ℝ) * M ≤ 2 * (n : ℝ) := by exact_mod_cast hhi
  linarith only [hhi', mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg D)]

/-- 误差甚至至少为 |a(n)| + (1/2 - δ)n。这也排除了加上 o(n) 修正后
达到相对误差趋零的解释。反证只需零点高度为正，无需假设零点间距或黎曼猜想。 -/
private lemma error_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m a, IsA374074 n m → IsA002410 n a →
      |(a : ℝ)| + (1 / 2 - δ) * n ≤ |(a : ℝ) - prediction n m| := by
  obtain ⟨D, hD⟩ := exists_nat_gt (72 * Real.pi / δ)
  have hpos : 0 < D := by
    exact_mod_cast (show (0 : ℝ) < D from lt_trans (by positivity) hD)
  have hπ := (div_lt_iff₀ hδ).mp hD
  filter_upwards [scaled_bound D hpos] with n hn
  intro m a hm ha
  obtain ⟨z, hz, _, _, rfl⟩ := ha
  have ha : (0 : ℝ) ≤ (round z.im : ℝ) := by
    rw [round_eq, Int.cast_nonneg_iff, Int.floor_nonneg]
    exact add_nonneg hz.2.2.2.le (by norm_num)
  have hw : 0 ≤ weight m := by unfold weight; positivity
  have hup : 2 * Real.pi * weight m ≤ δ * n := by
    linarith only [mul_le_mul_of_nonneg_right hπ.le hw,
      mul_le_mul_of_nonneg_left (hn m hm) hδ.le]
  rw [abs_of_nonneg ha, prediction]
  exact le_trans (by linarith only [hup]) (le_abs_self _)

end A002410

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002410_c2.main) := by
  intro h
  obtain ⟨n, hn, he, hp⟩ := ((h (1 / 8) (by norm_num)).and
    ((A002410.error_bound (1 / 4) (by norm_num)).and (eventually_gt_atTop 0))).exists
  obtain ⟨m, a, hm, ha, hclose⟩ := hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hp
  linarith only [he m a hm ha, hclose, hn', abs_nonneg (a : ℝ)]
