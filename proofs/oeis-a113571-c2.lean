import OMAStatements.S_oeis_a113571_c2

open Nat Finset OMA.S_oeis_a113571_c2

namespace HarmonicOccurrence

/-!
记 Lₙ = lcm(1,...,n)，Xₙ = Lₙ H(n)，gₙ = gcd(Xₙ,Lₙ)，aₙ = Xₙ/gₙ。
核心估计是 n ≥ 2 时 gₙ² L_{⌊n/2⌋} < Lₙ。小范围用递推验证，大范围用素数幂
同余控制 gₙ，再用中心二项式系数给出 Lₙ / L_{⌊n/2⌋} 的下界。

若 aₙ 整除更早的分子，则 Lₙ H(m) = t aₙ 且 0 < t < gₙ。下面的 split_prime
推出 Lₙ 整除 t(gₙ-t)L_{⌊n/2⌋}，与核心估计矛盾。若 aₙ 整除更早的分母，
则由互素性得到 aₙ ∣ gₙ，从而 Lₙ ≤ Xₙ ≤ gₙ²，同样矛盾。
-/

lemma term_dvd {i n : ℕ} (hi : 0 < i) (hin : i ≤ n) : i ∣ lcmUpto n :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hi, hin⟩)

lemma lcm_mono {m n : ℕ} (h : m ≤ n) : lcmUpto m ∣ lcmUpto n := by
  refine Finset.lcm_dvd fun i hi => ?_
  exact term_dvd (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans h)

lemma Lpos (n : ℕ) : 0 < lcmUpto n := by
  exact Nat.pos_of_ne_zero (by simp [lcmUpto])

lemma scale_zero (L : ℕ) : scaled L 0 = 0 := by simp [scaled]

lemma scale_step (L n : ℕ) : scaled L (n+1) = scaled L n + L / (n+1) :=
  sum_Icc_succ_top (by omega) _

lemma scale_mul {L n : ℕ} (h : lcmUpto n ∣ L) (c : ℕ) :
    scaled (c * L) n = c * scaled L n := by
  unfold scaled
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i hi => Nat.mul_div_assoc c ?_
  exact dvd_trans (term_dvd (mem_Icc.mp hi).1 (mem_Icc.mp hi).2) h

lemma scale_change {L n : ℕ} (h : lcmUpto n ∣ L) :
    scaled L n = L / lcmUpto n * scaled (lcmUpto n) n := by
  rw [← scale_mul (dvd_refl (lcmUpto n)), Nat.div_mul_cancel h]

lemma lcm_step (n : ℕ) : lcmUpto (n+1) = Nat.lcm (n+1) (lcmUpto n) := by
  refine Nat.dvd_antisymm (Finset.lcm_dvd ?_) (Nat.lcm_dvd
    (term_dvd (by omega) le_rfl) (lcm_mono (by omega)))
  intro i hi
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
  change i ∣ _
  rcases eq_or_lt_of_le h₂ with rfl | h
  · exact Nat.dvd_lcm_left _ _
  exact dvd_trans (term_dvd h₁ (by omega : i ≤ n)) (Nat.dvd_lcm_right _ _)

lemma half_step {n : ℕ} (hn : 0 < n) :
    Nat.lcm ((n+1)/2) (lcmUpto (n/2)) = lcmUpto ((n+1)/2) := by
  rcases show (n+1)/2 = n/2 ∨ (n+1)/2 = n/2 + 1 by omega with h | h
  · rw [h, Nat.lcm_eq_right (term_dvd (by omega) le_rfl)]
  · rw [h, lcm_step]

def Bound (n : ℕ) := cancellation n ^ 2 * lcmUpto (n/2) < lcmUpto n

/- 递推维护 Lₙ、Xₙ 和 L_{⌊n/2⌋}，一次遍历验证小范围内的估计。 -/
def checkBlock : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, n, L, X, M =>
    let L' := Nat.lcm (n+1) L
    let X' := L' / L * X + L' / (n+1)
    let M' := Nat.lcm ((n+1)/2) M
    decide (Nat.gcd X' L' ^ 2 * M' < L') && checkBlock k (n+1) L' X' M'

lemma block_sound {k n i : ℕ} (hn : 0 < n) (hi : n < i) (hik : i ≤ n+k)
    (hc : checkBlock k n (lcmUpto n) (scaled (lcmUpto n) n) (lcmUpto (n/2)) = true) :
    Bound i := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have hs : scaled (lcmUpto (n+1)) (n+1) = lcmUpto (n+1) / lcmUpto n *
        scaled (lcmUpto n) n + lcmUpto (n+1) / (n+1) := by
      rw [scale_step, scale_change (lcm_mono (Nat.le_succ n))]
    simp only [checkBlock, ← lcm_step, half_step hn, ← hs, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    rcases eq_or_lt_of_le (show n+1 ≤ i by omega) with rfl | hi'
    · exact hc.1
    exact ih (by omega) hi' (by omega) hc.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma small_bound {n : ℕ} (hn : 2 ≤ n) (h : n ≤ 6000) : Bound n := by
  have cert : checkBlock 5999 1 1 1 1 = true := by decide +kernel
  exact block_sound (n := 1) (k := 5999) (by decide) hn h cert

/- 模 p 计算通分后的和时，只需保留下标能被 p^e 整除的项。 -/
lemma scale_mod {p e n L : ℕ} (hp : p.Prime) (hL : lcmUpto n ∣ L) (hq : p^e ∣ L) :
    scaled L n ≡ scaled (L / p^e) (n / p^e) [MOD p] := by
  induction n with
  | zero => simp [scale_zero, Nat.ModEq]
  | succ n ih =>
    have hh := ih (dvd_trans (lcm_mono (Nat.le_succ n)) hL)
    have hd := dvd_trans (term_dvd (Nat.succ_pos n) le_rfl) hL
    rw [scale_step, Nat.succ_div]
    split_ifs with h
    · rw [scale_step]
      apply hh.add
      have hdv : (n+1) / p^e = n / p^e + 1 := by rw [Nat.succ_div, if_pos h]
      rw [Nat.div_div_eq_div_mul, ← hdv, Nat.mul_div_cancel' h]
    · have hx : p ∣ L / (n+1) := by
        by_contra hv
        apply h
        apply ((hp.coprime_iff_not_dvd.mpr hv).pow_left e).dvd_of_dvd_mul_left
        rwa [Nat.div_mul_cancel hd]
      simpa only [Nat.add_zero] using hh.add (Nat.modEq_zero_iff_dvd.mpr hx)

/- smallC 取 X₁ 到 X₁₉ 的最小公倍数，证明只用到各项均整除它。
   9699690 是小于 20 的素数之积。因为 2^5 ≥ 20，各取五次方足以
   覆盖从 L_{⌊n/20⌋} 到 Lₙ 时这些素数的指数增长。 -/
def smallC : ℕ :=
  262976719014299240831956398089524217305596323188211644765419394264297725

def C : ℕ := 9699690 ^ 5 * smallC

set_option maxHeartbeats 1500000 in
lemma small_div {i : ℕ} (hi : 0 < i) (hi' : i < 20) : scaled (lcmUpto i) i ∣ smallC := by
  have h : ∀ j : Fin 20, 0 < j.val → scaled (lcmUpto j.val) j.val ∣ smallC := by
    decide +kernel
  exact h ⟨i, hi'⟩ hi

lemma top_power {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ^ log p n ∣ lcmUpto n ∧ ¬p ∣ lcmUpto n / p ^ log p n := by
  have hd := term_dvd (pow_pos hp.pos (log p n)) (pow_log_le_self p hn.ne')
  refine ⟨hd, ?_⟩
  rw [Nat.dvd_div_iff_mul_dvd hd, ← pow_succ, ← factorization_lcmUpto n hp]
  exact Nat.pow_succ_factorization_not_dvd (Lpos n).ne' hp

lemma log_gap {p d n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : 20 ≤ p^d) :
    log p n ≤ log p (n/20) + d := by
  have h : n < p ^ ((log p (n/20) + d) + 1) := by
    rw [Nat.add_right_comm, pow_add]
    exact lt_of_lt_of_le (by omega : n < (n/20 + 1) * 20)
      (Nat.mul_le_mul (lt_pow_succ_log_self hp.one_lt (n/20)) hd)
  exact Nat.le_of_lt_succ (log_lt_of_lt_pow hn.ne' h)

lemma large_factor {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (he : log p (n/20) < log p n) (hd : p ∣ cancellation n) : p ∣ smallC := by
  let q := p ^ log p n
  have qpos : 0 < q := pow_pos hp.pos _
  obtain ⟨hql, hpt⟩ := top_power hp hn
  have hq : n/20 < q := lt_pow_of_log_lt hp.one_lt he
  have hk := (Nat.div_lt_iff_lt_mul qpos).mpr (by omega : n < 20 * q)
  have hk' := Nat.div_pos (pow_log_le_self p hn.ne') qpos
  have ht : lcmUpto (n/q) ∣ lcmUpto n / q := by
    refine Finset.lcm_dvd fun i hi => ?_
    obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp hi
    change i ∣ _
    rw [Nat.dvd_div_iff_mul_dvd hql, mul_comm]
    exact term_dvd (Nat.mul_pos hi₁ qpos) ((Nat.le_div_iff_mul_le qpos).mp hi₂)
  have hx : p ∣ scaled (lcmUpto n) n := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have ht' : p ∣ scaled (lcmUpto n / q) (n/q) :=
    ((scale_mod hp (dvd_refl _) hql).dvd_iff (dvd_refl _)).mp hx
  rw [scale_change ht] at ht'
  rcases hp.dvd_mul.mp ht' with h | h
  · exact (hpt (dvd_trans h (Nat.div_dvd_of_dvd ht))).elim
  exact dvd_trans h (small_div hk' hk)

lemma gpos (n : ℕ) : 0 < cancellation n := Nat.gcd_pos_of_pos_right _ (Lpos n)

lemma cancel_bound {n : ℕ} (hn : 0 < n) : cancellation n ≤ C * lcmUpto (n/20) := by
  have hc : 0 < C := by decide
  have hm := Nat.mul_pos hc (Lpos (n/20))
  apply Nat.le_of_dvd hm
  rw [← Nat.factorization_prime_le_iff_dvd (gpos n).ne' hm.ne']
  intro p hp
  rw [Nat.factorization_mul hc.ne' (Lpos _).ne', Finsupp.add_apply, factorization_lcmUpto _ hp]
  have hg := (Nat.factorization_prime_le_iff_dvd (gpos n).ne' (Lpos n).ne').mpr
    (Nat.gcd_dvd_right _ _) p hp
  rw [factorization_lcmUpto _ hp] at hg
  by_cases hs : p < 20
  · have hh : ∀ j : Fin 20, Nat.Prime j.val → j.val ∣ 9699690 := by decide +kernel
    have hd : p^5 ∣ C := dvd_trans (pow_dvd_pow_of_dvd (hh ⟨p, hs⟩ hp) 5) (Nat.dvd_mul_right _ _)
    have h := (Nat.factorization_prime_le_iff_dvd (pow_pos hp.pos 5).ne' hc.ne').mpr hd p hp
    rw [Nat.factorization_pow_self hp] at h
    have := log_gap (d := 5) hp hn ((by decide : 20 ≤ 2^5).trans (Nat.pow_le_pow_left hp.two_le 5))
    omega
  by_cases he : log p (n/20) < log p n
  · by_cases hd : p ∣ cancellation n
    · have hd' : p ∣ C := dvd_trans (large_factor hp hn he hd) (Nat.dvd_mul_left _ _)
      have h := hp.factorization_pos_of_dvd hc.ne' hd'
      have := log_gap (d := 1) hp hn (by rw [pow_one]; omega)
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
  omega

/- 用 Kummer 公式估计最小公倍数。将 n 拆成尽量相等的两部分相加时，
   大于较大部分且不超过 n 的每个素数幂都对应一次进位。
   将 ⌊n/2⌋ 与自身相加时，区间 (n/3, n/2] 中的素数幂都不对应进位。 -/
lemma gap_two {p n m : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n < (m+1) * 2) :
    log p n ≤ log p m + 1 := by
  have h' : n < p^((log p m + 1) + 1) := by
    rw [pow_succ]
    exact h.trans_le (Nat.mul_le_mul (lt_pow_succ_log_self hp.one_lt m) hp.two_le)
  exact Nat.le_of_lt_succ (log_lt_of_lt_pow hn.ne' h')

lemma upper_dvd {n : ℕ} (hn : 0 < n) :
    lcmUpto n ∣ lcmUpto (n - n/2) * n.choose (n/2) := by
  have hkn : n/2 ≤ n := by omega
  have hc := Nat.choose_ne_zero hkn
  rw [← Nat.factorization_prime_le_iff_dvd (Lpos n).ne' (mul_ne_zero (Lpos _).ne' hc)]
  intro p hp
  rw [Nat.factorization_mul (Lpos _).ne' hc, Finsupp.add_apply,
    factorization_lcmUpto _ hp, factorization_lcmUpto _ hp]
  by_cases h : log p n ≤ log p (n - n/2)
  · omega
  have hq := lt_pow_of_log_lt hp.one_lt (lt_of_not_ge h)
  have hl := pow_log_le_self p hn.ne'
  have he := gap_two (m := n - n/2) hp hn (by omega)
  rw [Nat.factorization_choose hp hkn (Nat.lt_succ_self _)]
  suffices 0 < #{i ∈ Ico 1 (log p n + 1) |
      p^i ≤ n/2 % p^i + (n - n/2) % p^i} by
    exact he.trans (Nat.add_le_add_left this _)
  refine Finset.card_pos.mpr ⟨log p n, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  rw [Nat.mod_eq_of_lt (by omega : n/2 < p ^ log p n), Nat.mod_eq_of_lt hq]
  omega

lemma upper (n : ℕ) : lcmUpto n ≤ 2^(2*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · interval_cases n <;> decide
    have hn : 0 < n := by omega
    have hc : n.choose (n/2) ≤ 2 ^ (n-1) := by
      simpa only [Nat.sub_add_cancel hn] using Nat.choose_succ_le_two_pow (n-1) (n/2)
    calc
      _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (Lpos _) (Nat.choose_pos (by omega))) (upper_dvd hn)
      _ ≤ _ := Nat.mul_le_mul (ih (n - n/2) (by omega)) hc
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma central_dvd {n : ℕ} (hn : 2 ≤ n) :
    centralBinom (n/2) * lcmUpto (n/2) ∣ lcmUpto n * lcmUpto (n/3) := by
  have hc := (centralBinom_pos (n/2)).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero hc (Lpos _).ne')
    (mul_ne_zero (Lpos _).ne' (Lpos _).ne')]
  intro p hp
  rw [Nat.factorization_mul hc (Lpos _).ne', Nat.factorization_mul (Lpos _).ne' (Lpos _).ne',
    Finsupp.add_apply, Finsupp.add_apply, factorization_lcmUpto _ hp,
    factorization_lcmUpto _ hp, factorization_lcmUpto _ hp]
  have hmn := Nat.log_mono_right (b := p) (by omega : 2 * (n/2) ≤ n)
  have hm := Nat.log_mono_right (b := p) (by omega : n/2 ≤ n)
  by_cases h : log p (n/2) ≤ log p (n/3)
  · exact Nat.add_le_add (Nat.factorization_choose_le_log.trans hmn) h
  have hg := gap_two (n := n/2) (m := n/3) hp (by omega) (by omega)
  have hq := lt_pow_of_log_lt hp.one_lt (lt_of_not_ge h)
  have hl := pow_log_le_self p (by omega : n/2 ≠ 0)
  have ht : (centralBinom (n/2)).factorization p < log p n := by
    unfold centralBinom
    rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_of_le hmn)]
    let A := Ico 1 (log p n + 1)
    have hcard : A.card = log p n := by simp [A]
    apply lt_of_lt_of_eq _ hcard
    apply Finset.card_lt_card
    refine ⟨filter_subset _ _, fun hh => ?_⟩
    have hmem : log p (n/2) ∈ A := mem_Ico.mpr ⟨by omega, by omega⟩
    have bad := (mem_filter.mp (hh hmem)).2
    rw [show 2 * (n/2) - n/2 = n/2 by omega, Nat.mod_eq_sub_mod hl,
      Nat.mod_eq_of_lt (by omega : n/2 - p^log p (n/2) < p^log p (n/2))] at bad
    omega
  omega

lemma linear_le_exp {k : ℕ} (hk : 60 ≤ k) : (k+1)*100 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    exact le_trans (by clear ih; omega) (Nat.mul_le_mul_right 2 ih)

lemma large_bound {n : ℕ} (hn : 6000 ≤ n) : Bound n := by
  have hpow : n/2 ≤ 2^(n/100) :=
    le_trans (by omega) (linear_le_exp (k := n/100) (by omega))
  have hc : C ≤ 2^354 := by decide +kernel
  have hg := (cancel_bound (by omega : 0 < n)).trans (Nat.mul_le_mul hc (upper (n/20)))
  have aux : n/2 * (cancellation n ^ 2 * lcmUpto (n/3)) ≤ 4^(n/2) := by
    apply le_trans (Nat.mul_le_mul hpow (Nat.mul_le_mul (Nat.pow_le_pow_left hg 2) (upper (n/3))))
    rw [← pow_add, ← pow_mul, ← pow_add, ← pow_add, show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlo := Nat.four_pow_lt_mul_centralBinom (n/2) (by omega)
  have hmid := Nat.lt_of_mul_lt_mul_left (aux.trans_lt hlo)
  have hhi := Nat.le_of_dvd (Nat.mul_pos (Lpos n) (Lpos (n/3))) (central_dvd (by omega : 2 ≤ n))
  have h := (Nat.mul_lt_mul_of_pos_right hmid (Lpos (n/2))).trans_le hhi
  rw [mul_right_comm] at h
  exact Nat.lt_of_mul_lt_mul_right h

theorem bound {n : ℕ} (hn : 2 ≤ n) : Bound n := by
  rcases le_total n 6000 with h | h
  · exact small_bound hn h
  exact large_bound h

lemma num_eq (n : ℕ) : numerator n * cancellation n = scaled (lcmUpto n) n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

lemma den_eq (n : ℕ) : denominator n * cancellation n = lcmUpto n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

lemma scale_ge {n : ℕ} (hn : 0 < n) (L : ℕ) : L ≤ scaled L n := by
  have h : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn⟩
  simpa only [scaled, Nat.div_one] using
    (Finset.single_le_sum (f := fun i => L / i) (fun i _ => Nat.zero_le _) h)

lemma scale_lt {m n : ℕ} (hmn : m < n) :
    scaled (lcmUpto n) m < scaled (lcmUpto n) n := by
  have hm : scaled (lcmUpto n) m ≤ scaled (lcmUpto n) (n-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
      (fun _ _ _ => Nat.zero_le _)
  have hn : 0 < n := by omega
  have h : scaled (lcmUpto n) n = scaled (lcmUpto n) (n-1) + lcmUpto n / n := by
    simpa only [Nat.sub_add_cancel hn] using scale_step (lcmUpto n) (n-1)
  have := Nat.div_pos (Nat.le_of_dvd (Lpos n) (term_dvd hn le_rfl)) hn
  omega

lemma den_pos (n : ℕ) : 0 < denominator n := by
  apply Nat.div_pos _ (gpos n)
  exact Nat.le_of_dvd (Lpos n) (Nat.gcd_dvd_right _ _)

lemma den_le_num {n : ℕ} (hn : 0 < n) : denominator n ≤ numerator n := by
  apply Nat.le_of_mul_le_mul_right _ (gpos n)
  rw [num_eq, den_eq]
  exact scale_ge hn _

lemma no_den {m n : ℕ} (hm : 0 < m) (hmn : m < n) : ¬numerator n ∣ denominator m := by
  intro h
  have hd : numerator n ∣ lcmUpto n :=
    dvd_trans h (dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) (lcm_mono hmn.le))
  have hcop : Nat.Coprime (numerator n) (denominator n) :=
    Nat.coprime_div_gcd_div_gcd (gpos n)
  rw [← den_eq] at hd
  have hle := Nat.le_of_dvd (gpos n) (hcop.dvd_of_dvd_mul_left hd)
  have hb : cancellation n ^ 2 * lcmUpto (n/2) < lcmUpto n := bound (by omega)
  have hs := scale_ge (by omega : 0 < n) (lcmUpto n)
  rw [← num_eq] at hs
  have ht : numerator n * cancellation n ≤ cancellation n ^ 2 * lcmUpto (n/2) := by
    rw [sq]
    exact (Nat.mul_le_mul_right _ hle).trans (Nat.le_mul_of_pos_right _ (Lpos _))
  exact (not_lt_of_ge (hs.trans ht)) hb

/- 若不超过 n 的最大 p 幂 q 大于 n/2，则 Lₙ H(m) 模 p 只能是 0 或 Lₙ/q，
   取决于 m 是否达到 q。因此 p 整除 t 或 gₙ - t。 -/
lemma split_prime {p n m t : ℕ} (hp : p.Prime) (hmn : m < n)
    (he : log p (n/2) < log p n)
    (ht : numerator n * t = scaled (lcmUpto n) m) (htg : t < cancellation n) :
    p ∣ t * (cancellation n - t) := by
  have hn : 0 < n := by omega
  let q := p ^ log p n
  have hq : n/2 < q := lt_pow_of_log_lt hp.one_lt he
  have hqn : q ≤ n := pow_log_le_self p hn.ne'
  obtain ⟨hql, hpt⟩ := top_power hp hn
  have hnq : n / q = 1 := by
    have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by simpa using hqn : 1 * q ≤ n)
    have h2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by omega : n < 2 * q)
    omega
  have hx : numerator n * cancellation n ≡ lcmUpto n / q [MOD p] := by
    rw [num_eq]
    have h := scale_mod hp (dvd_refl (lcmUpto n)) hql
    change scaled (lcmUpto n) n ≡ scaled (lcmUpto n / q) (n/q) [MOD p] at h
    rwa [hnq, show (1:ℕ) = 0+1 by rfl, scale_step, scale_zero, Nat.zero_add, Nat.div_one] at h
  have hpn : ¬p ∣ numerator n := fun h =>
    hpt ((hx.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_left h _))
  have hy : numerator n * t ≡ scaled (lcmUpto n / q) (m/q) [MOD p] := by
    rw [ht]
    exact scale_mod hp (lcm_mono hmn.le) hql
  rcases lt_or_ge m q with h | h
  · rw [Nat.div_eq_of_lt h, scale_zero] at hy
    exact dvd_mul_of_dvd_left ((hp.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp hy)).resolve_left hpn) _
  · have hmq : m / q = 1 := by
      have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by simpa using h : 1 * q ≤ m)
      have h2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by omega : m < 2 * q)
      omega
    rw [hmq, show (1:ℕ) = 0+1 by rfl, scale_step, scale_zero, Nat.zero_add, Nat.div_one] at hy
    have hs : numerator n * t + numerator n * (cancellation n - t) ≡
        numerator n * t + 0 [MOD p] := by
      rw [← mul_add, Nat.add_sub_of_le htg.le, Nat.add_zero]
      exact hx.trans hy.symm
    have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ hs)
    exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp hd).resolve_left hpn) _

lemma no_num {m n : ℕ} (hm : 0 < m) (hmn : m < n) : ¬numerator n ∣ numerator m := by
  intro hd
  have hd' : numerator n ∣ scaled (lcmUpto n) m := by
    rw [scale_change (lcm_mono hmn.le), ← num_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  obtain ⟨t, ht⟩ := hd'
  have ht0 : 0 < t := by
    have h := (Lpos n).trans_le (scale_ge hm (lcmUpto n))
    rw [ht] at h
    exact Nat.pos_of_ne_zero fun he => by simp [he] at h
  have htg : t < cancellation n := by
    have h := scale_lt hmn
    rw [ht, ← num_eq] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have htpos := Nat.mul_pos ht0 (Nat.sub_pos_of_lt htg)
  have hprod := Nat.mul_pos htpos (Lpos (n/2))
  have hdvd : lcmUpto n ∣ t * (cancellation n - t) * lcmUpto (n/2) := by
    rw [← Nat.factorization_prime_le_iff_dvd (Lpos n).ne' hprod.ne']
    intro p hp
    rw [Nat.factorization_mul htpos.ne' (Lpos _).ne', Finsupp.add_apply,
      factorization_lcmUpto _ hp, factorization_lcmUpto _ hp]
    by_cases he : log p (n/2) < log p n
    · have hf := hp.factorization_pos_of_dvd htpos.ne' (split_prime hp hmn he ht.symm htg)
      have hu := gap_two (m := n/2) hp (by omega : 0 < n) (by omega)
      omega
    omega
  have hb : cancellation n ^ 2 * lcmUpto (n/2) < lcmUpto n := bound (by omega)
  rw [sq] at hb
  have hle := Nat.mul_le_mul_right (lcmUpto (n/2)) (Nat.mul_le_mul htg.le
    (Nat.sub_le (cancellation n) t))
  exact (not_lt_of_ge ((Nat.le_of_dvd hprod hdvd).trans hle)) hb

end HarmonicOccurrence

open HarmonicOccurrence

theorem OMA.solution : type_of% @OMA.S_oeis_a113571_c2.main := by
  intro n hn
  refine ⟨⟨(den_pos n).trans_le (den_le_num hn), hn, Or.inl (dvd_refl _), ?_⟩, ?_⟩
  · intro m hm hmn
    exact not_or.mpr ⟨no_num hm hmn, no_den hm hmn⟩
  · intro d hd
    rcases hd.2.2.1 with h | h
    · exact Nat.le_of_dvd ((den_pos n).trans_le (den_le_num hn)) h
    exact (Nat.le_of_dvd (den_pos n) h).trans (den_le_num hn)


