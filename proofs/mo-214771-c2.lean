import OMAStatements.S_mo_214771_c2

open OMA.S_mo_214771_c2 Finset Filter

namespace TableComparison

noncomputable def P (n : ℕ) : ℝ := (table Nat.mul n).card
noncomputable def L (n : ℕ) : ℝ := (table Nat.lcm n).card

/-- 按最大公约数 d 分组。两个因数同除以 d 后互素，所以原乘积是其最小公倍数的 d² 倍。 -/
lemma cover (n : ℕ) : P n ≤ ∑ d ∈ Icc 1 n, L (n / d) := by
  let t := fun d : ℕ => (table Nat.lcm (n / d)).image (fun x => d ^ 2 * x)
  have hs : table Nat.mul n ⊆ (Icc 1 n).biUnion t := by
    intro x hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hx
    change (a,b) ∈ Icc 1 n ×ˢ Icc 1 n at hab
    simp only [mem_product, mem_Icc] at hab
    obtain ⟨⟨ha,han⟩,hb,hbn⟩ := hab
    have hg := Nat.gcd_pos_of_pos_left b ha
    have hga := Nat.gcd_le_left b ha
    have hgb := Nat.gcd_le_right a hb
    refine mem_biUnion.mpr ⟨a.gcd b, mem_Icc.mpr ⟨hg,hga.trans han⟩, ?_⟩
    refine mem_image.mpr ⟨_, mem_image.mpr ⟨(a / a.gcd b, b / a.gcd b),
      mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hga hg, Nat.div_le_div_right han⟩,
        mem_Icc.mpr ⟨Nat.div_pos hgb hg, Nat.div_le_div_right hbn⟩⟩, rfl⟩, ?_⟩
    simp only [Nat.mul_def, (Nat.coprime_div_gcd_div_gcd hg).lcm_eq_mul]
    calc
      _ = (a / a.gcd b * a.gcd b) * (b / a.gcd b * a.gcd b) := by ring
      _ = a * b := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),
        Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  have hc : (table Nat.mul n).card ≤ ∑ d ∈ Icc 1 n, (table Nat.lcm (n / d)).card :=
    (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  unfold P L
  exact_mod_cast hc

/-- 素数乘积与一个记录大小顺序的布尔值可以恢复有序素数对。 -/
lemma primes (n : ℕ) : (n.primeCounting : ℝ) ^ 2 ≤ 2 * P n := by
  have h : (n.primesLE ×ˢ n.primesLE).card ≤
      ((univ : Finset Bool) ×ˢ table Nat.mul n).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (decide (p.1 ≤ p.2), p.1 * p.2))
    · rintro ⟨a,b⟩ hab
      simp only [mem_coe, mem_product, Nat.mem_primesLE] at hab
      exact mem_product.mpr ⟨mem_univ _, mem_image.mpr ⟨(a,b), mem_product.mpr
        ⟨mem_Icc.mpr ⟨hab.1.2.pos,hab.1.1⟩, mem_Icc.mpr ⟨hab.2.2.pos,hab.2.1⟩⟩, rfl⟩⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      simp only [mem_coe, mem_product, Nat.mem_primesLE] at hab hcd
      simp only [Prod.mk.injEq, decide_eq_decide] at he
      have ha := hab.1.2
      have hd : a ∣ c * d := he.2 ▸ dvd_mul_right a b
      rcases ha.dvd_mul.mp hd with h | h
      · have e := (Nat.prime_dvd_prime_iff_eq ha hcd.1.2).mp h
        subst c
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.pos he.2)
      · have e := (Nat.prime_dvd_prime_iff_eq ha hcd.2.2).mp h
        subst d
        have f := Nat.eq_of_mul_eq_mul_left ha.pos (he.2.trans (mul_comm c a))
        subst c
        simp only [Prod.mk.injEq]
        omega
  simp only [card_product, Nat.primesLE_card_eq_primeCounting, card_univ, Fintype.card_bool] at h
  unfold P
  rw [pow_two]
  exact_mod_cast h


noncomputable def W (n : ℕ) : ℝ := (n : ℝ) ^ (1.5 : ℝ)
noncomputable def S : ℝ := ∑' d : ℕ, 1 / W d

lemma Wpos {n : ℕ} (hn : 1 ≤ n) : 0 < W n := by
  unfold W
  positivity

lemma Snonneg : 0 ≤ S := by
  unfold S W
  exact tsum_nonneg fun _ => by positivity

lemma bound {n : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ k ∈ Icc 1 n, L k / W k ≤ C) : P n ≤ C * S * W n := by
  have hs : Summable (fun d : ℕ => 1 / W d) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 1.5)
  calc
    P n ≤ _ := cover n
    _ ≤ ∑ d ∈ Icc 1 n, C * W n * (1 / W d) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hdn⟩ := mem_Icc.mp hd
      have hp := Nat.div_pos hdn hd
      have hw : W (n / d) * W d ≤ W n := by
        unfold W
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_mul_le_self n d)
          (by norm_num)
      have hl := (div_le_iff₀ (Wpos hp)).mp
        (h _ (mem_Icc.mpr ⟨hp, Nat.div_le_self n d⟩))
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (Wpos hd)]
      exact (mul_le_mul_of_nonneg_right hl (Wpos hd).le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw hc)
    _ ≤ C * W n * S := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold W; positivity)
      exact hs.sum_le_tsum _ (fun d _ => by unfold W; positivity)
    _ = _ := by ring


/-- 若比值趋于零，则 L(k)/k^(3/2) 在每个初始区间的最大值都只能在固定阈值之前取得。 -/
lemma growth (ht : Tendsto (fun n => L n / P n) atTop (nhds 0)) :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → P n ≤ B * W n := by
  have hs := Snonneg
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (S + 1) by positivity)))
  let f := fun k => L k / W k
  have hf (k : ℕ) : 0 ≤ f k := by unfold f L W; positivity
  refine ⟨(∑ k ∈ range N, f k) * S, ?_⟩
  intro n hn
  obtain ⟨m,hm,hmax⟩ := exists_max_image (Icc 1 n) f ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨hm1,hmn⟩ := mem_Icc.mp hm
  have hsmall : m < N := by
    by_contra! hlarge
    have hp : 0 < P m := by
      unfold P
      exact_mod_cast card_pos.mpr (show (table Nat.mul m).Nonempty from
        ⟨_,mem_image.mpr ⟨(1,1), mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,hm1⟩,
          mem_Icc.mpr ⟨le_rfl,hm1⟩⟩,rfl⟩⟩)
    have hlt := hN m hlarge
    change L m / P m < 1 / (S + 1) at hlt
    have hu := bound (n := m) (hf m) (fun k hk =>
      hmax k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans hmn⟩))
    change P m ≤ L m / W m * S * W m at hu
    rw [mul_right_comm, div_mul_cancel₀ _ (Wpos hm1).ne'] at hu
    have hl : 0 ≤ L m := by unfold L; positivity
    linarith [(div_lt_div_iff₀ hp (by positivity : 0 < S + 1)).mp hlt]
  apply bound (sum_nonneg fun k _ => hf k)
  exact fun k hk => (hmax k hk).trans
    (single_le_sum (f := f) (fun i _ => hf i) (mem_range.mpr hsmall))


/-- 在八次幂上应用 Chebyshev 下界，方便比较整数次幂。 -/
lemma many {m : ℕ} (hm : 64 ≤ (m : ℝ)) :
    (m : ℝ) ^ 7 ≤ 32 * ((m ^ 8).primeCounting : ℝ) := by
  have hm1 : 1 < (m : ℝ) := by linarith
  have hn : 1 < (m : ℝ) ^ 8 := one_lt_pow₀ hm1 (by decide)
  have hl : Real.log ((m : ℝ) ^ 8) ≤ 8 * m := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < m)]
  have hl' : Real.log ((m : ℝ) ^ 8 + 1) ≤ 1 + 8 * m := by
    have he := Real.log_le_log (by linarith : (0 : ℝ) < (m : ℝ)^8 + 1)
      (show (m : ℝ)^8 + 1 ≤ 2 * (m : ℝ)^8 by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at he
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp : 64 * (m : ℝ) ≤ (m : ℝ)^8 := by
    calc
      _ ≤ (m : ℝ)^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ hm1.le (by decide)
  have hc := Chebyshev.pi_ge (m^8)
  rw [Nat.cast_pow] at hc
  have hc' := (div_le_iff₀ (Real.log_pos hn)).mp hc
  have hx := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ ((m^8).primeCounting : ℝ) by positivity)
  have hy := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (show 0 ≤ (m : ℝ)^8 by positivity)
  apply le_of_mul_le_mul_right _ (by linarith : (0 : ℝ) < m)
  linarith

end TableComparison

open TableComparison

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214771_c2.main) := by
  intro ht
  obtain ⟨B,hB⟩ := growth ht
  obtain ⟨m,hm⟩ := exists_nat_gt (max 64 (2048 * B))
  obtain ⟨hm1,hm2⟩ := max_lt_iff.mp hm
  have hm0 : 1 ≤ (m : ℝ) := by linarith
  have hn : 1 ≤ m := by exact_mod_cast hm0
  have hw : W (m^8) = (m : ℝ)^12 := by
    unfold W
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
      show (↑(8 : ℕ) : ℝ) * 1.5 = ↑(12 : ℕ) by norm_num, Real.rpow_natCast]
  have hu := hB (m^8) (one_le_pow₀ hn)
  rw [hw] at hu
  have hs := pow_le_pow_left₀ (by positivity) (many hm1.le) 2
  have hlow : 2048 * B < (m : ℝ)^2 := hm2.trans_le (by nlinarith)
  have hstrict := mul_lt_mul_of_pos_right hlow (by positivity : 0 < (m : ℝ)^12)
  linarith [primes (m^8)]

