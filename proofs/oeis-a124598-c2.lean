import OMAStatements.S_oeis_a124598_c2

/-!
# Xordan 猜想及 A124598 的特例刻画

下文 A124598.Interval 中的模 12 素数区间证明取自 @l0rinc 的 oeis-a126769 证明，
https://github.com/lefttosolve2/open-math-agents/pull/109925
（提交 51a6737d8c8e15a136b90a2796d122b37753512a，Apache-2.0）。
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
本文件调整命名空间与注释，改写分解构造以显式给出严格不等式，并补充 A124598 的双向刻画。

区间估计采用 Erdős 和 Moree 的初等方法，见 P. Moree, Comput. Math. Appl. 26
(1993), 35–43。小于一千万的左端点由四条素数链覆盖。
-/

namespace A124598.Interval

open Finset

/-- 公差为 12、首项为 a 的等差数列前 n 项之积。 -/
def progressionProduct (a n : ℕ) : ℕ := ∏ j ∈ range n, (12 * j + a)

/-- 从 n! 中除去全部因子 2 和 3 后的部分。 -/
def factorialPart (n : ℕ) : ℕ := ordCompl[3] (ordCompl[2] n.factorial)

/-- 用 n! 中与 12 互素的部分除等差数列的乘积。 -/
def normalizedProduct (a n : ℕ) : ℕ := progressionProduct a n / factorialPart n

theorem progressionProduct_pos {a n : ℕ} (ha : 0 < a) : 0 < progressionProduct a n :=
  Finset.prod_pos fun _ _ => by omega

theorem factorialPart_pos (n : ℕ) : 0 < factorialPart n :=
  Nat.ordCompl_pos 3 (Nat.ordCompl_pos 2 n.factorial_ne_zero).ne'

theorem factorial_eq_parts (n : ℕ) :
    2 ^ (n.factorial.factorization 2) * 3 ^ (n.factorial.factorization 3) * factorialPart n = n.factorial := by
  have h : (ordCompl[2] n.factorial).factorization 3 = n.factorial.factorization 3 := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : 3 ≠ 2)]
  rw [← h, mul_assoc, factorialPart, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]

/-- 若 d 与 12 互素，前 n 项中 d 的倍数有 ⌊n/d⌋ 或 ⌊n/d⌋ + 1 个。 -/
theorem count_dvd_bounds {a n d : ℕ} (hd : 0 < d) (hc : Nat.Coprime 12 d) :
    let count := ((range n).filter fun j => d ∣ 12 * j + a).card
    n / d ≤ count ∧ count ≤ n / d + 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  let u := ZMod.unitOfCoprime 12 hc
  let z : ZMod d := (↑u⁻¹ : ZMod d) * -(a : ZMod d)
  have eqv (j : ℕ) : d ∣ 12 * j + a ↔ j ≡ z.val [MOD d] := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val,
      Nat.cast_add, Nat.cast_mul, add_eq_zero_iff_eq_neg]
    change (u : ZMod d) * j = -(a : ZMod d) ↔ (j : ZMod d) = z
    exact (Units.eq_inv_mul_iff_mul_eq u).symm
  have he : (range n).filter (fun j => d ∣ 12 * j + a) =
      (range n).filter (fun j => j ≡ z.val [MOD d]) :=
    Finset.filter_congr fun j _ => eqv j
  dsimp only
  rw [he, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd]
  split <;> omega

private theorem progressionProduct_factorization {a n p b : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hb : ∀ j < n, 12 * j + a < p ^ b) :
    (progressionProduct a n).factorization p =
      ∑ i ∈ Ico 1 b, ((range n).filter fun j => p ^ i ∣ 12 * j + a).card := by
  rw [progressionProduct, Nat.factorization_prod_apply (fun j _ => by omega)]
  calc
    ∑ j ∈ range n, (12 * j + a).factorization p =
        ∑ j ∈ range n, ∑ i ∈ Ico 1 b, if p ^ i ∣ 12 * j + a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega) (hb j (mem_range.mp hj)),
        Finset.sum_boole]
      rfl
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_boole, Nat.cast_id]

private theorem valuation_bounds {a n p m : ℕ} (ha : 0 < a) (hp : p.Prime) (hc : Nat.Coprime 12 p)
    (hn : n ≤ m) (hm : ∀ j < n, 12 * j + a ≤ m) :
    n.factorial.factorization p ≤ (progressionProduct a n).factorization p ∧
    (progressionProduct a n).factorization p ≤ n.factorial.factorization p + Nat.log p m := by
  let b := Nat.log p m + 1
  have hn' : Nat.log p n < b := Nat.lt_add_one_of_le (Nat.log_mono_right hn)
  have hb (j : ℕ) (hj : j < n) : 12 * j + a < p ^ b :=
    (hm j hj).trans_lt (Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_succ_self _))
  rw [progressionProduct_factorization ha hp hb, Nat.factorization_factorial hp hn']
  have h i := count_dvd_bounds (a := a) (n := n) (d := p ^ i) (pow_pos hp.pos _) (hc.pow_right i)
  constructor
  · exact Finset.sum_le_sum fun i _ => (h i).1
  · calc
      _ ≤ ∑ i ∈ Ico 1 b, (n / p ^ i + 1) := Finset.sum_le_sum fun i _ => (h i).2
      _ = _ := by simp [Finset.sum_add_distrib, b]

private theorem coprime_twelve_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (h3 : p ≠ 3) : Nat.Coprime 12 p := by
  have htwo := (Nat.coprime_primes Nat.prime_two hp).mpr h2.symm
  have hthree := (Nat.coprime_primes Nat.prime_three hp).mpr h3.symm
  exact (htwo.mul_left htwo).mul_left hthree

theorem factorialPart_dvd {a n : ℕ} (ha : 0 < a) : factorialPart n ∣ progressionProduct a n := by
  rw [← Nat.factorization_le_iff_dvd (factorialPart_pos n).ne' (progressionProduct_pos ha).ne']
  intro p
  change ((ordCompl[3] (ordCompl[2] n.factorial)).factorization p) ≤ _
  rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl]
  by_cases h3 : p = 3
  · simp [h3]
  rw [Finsupp.erase_ne h3]
  by_cases h2 : p = 2
  · simp [h2]
  rw [Finsupp.erase_ne h2]
  by_cases hp : p.Prime
  · exact (valuation_bounds (m := 12 * n + a) ha hp (coprime_twelve_of_prime hp h2 h3)
      (by omega) (by intros; omega)).1
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem normalizedProduct_mul_factorialPart {a n : ℕ} (ha : 0 < a) :
    normalizedProduct a n * factorialPart n = progressionProduct a n :=
  Nat.div_mul_cancel (factorialPart_dvd ha)

theorem normalizedProduct_dvd_progressionProduct {a n : ℕ} (ha : 0 < a) : normalizedProduct a n ∣ progressionProduct a n :=
  ⟨factorialPart n, (normalizedProduct_mul_factorialPart ha).symm⟩

theorem normalizedProduct_pos {a n : ℕ} (ha : 0 < a) : 0 < normalizedProduct a n :=
  Nat.div_pos (Nat.le_of_dvd (progressionProduct_pos ha) (factorialPart_dvd ha)) (factorialPart_pos n)

theorem factorization_normalizedProduct_le_log {a n p : ℕ} (ha : 0 < a) (ha12 : a < 12) (hac : a.Coprime 12)
    (hp : p.Prime) : (normalizedProduct a n).factorization p ≤ Nat.log p (12 * n) := by
  by_cases hdiv : p ∣ 12
  · have hno : ¬ p ∣ a := hp.coprime_iff_not_dvd.mp (hac.coprime_dvd_right hdiv).symm
    have hv : (progressionProduct a n).factorization p = 0 := by
      rw [progressionProduct, Nat.factorization_prod_apply (fun j _ => by omega)]
      apply Finset.sum_eq_zero
      intro j _
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h
      exact hno ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdiv j)).mpr h)
    rw [normalizedProduct, Nat.factorization_div (factorialPart_dvd ha), Finsupp.tsub_apply, hv]
    simp
  · have hc := (hp.coprime_iff_not_dvd.mpr hdiv).symm
    have h2 : p ≠ 2 := fun he => hdiv (he ▸ (by decide : 2 ∣ 12))
    have h3 : p ≠ 3 := fun he => hdiv (he ▸ (by decide : 3 ∣ 12))
    have h := (valuation_bounds (n := n) (m := 12 * n) ha hp hc (by omega) (by intros; omega)).2
    rw [normalizedProduct, Nat.factorization_div (factorialPart_dvd ha), Finsupp.tsub_apply, factorialPart,
      Nat.factorization_ordCompl, Nat.factorization_ordCompl, Finsupp.erase_ne h3, Finsupp.erase_ne h2]
    omega

theorem factor_witness {a n p : ℕ} (ha : 0 < a) (hp : p.Prime) (hd : p ∣ normalizedProduct a n) :
    ∃ j < n, p ∣ 12 * j + a := by
  have h : p ∣ progressionProduct a n := hd.trans (normalizedProduct_dvd_progressionProduct ha)
  obtain ⟨j, hj, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  exact ⟨j, Finset.mem_range.mp hj, hdiv⟩

theorem prime_dvd_normalizedProduct {a x p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hpx : p ≤ x) (har : p % 12 = a) (hlo : x / 12 + 1 < p) : p ∣ normalizedProduct a (x / 12 + 1) := by
  let n := x / 12 + 1
  have hdiv : p ∣ progressionProduct a n := by
    apply (hp.prime.dvd_finsetProd_iff _).mpr
    refine ⟨p / 12, Finset.mem_range.mpr (by dsimp [n]; omega), ?_⟩
    have he : 12 * (p / 12) + a = p := by omega
    rw [he]
  rw [← normalizedProduct_mul_factorialPart ha] at hdiv
  apply (hp.dvd_mul.mp hdiv).resolve_right
  intro hs
  have hf : p ∣ n.factorial :=
    hs.trans ((Nat.ordCompl_dvd _ 3).trans (Nat.ordCompl_dvd _ 2))
  exact (Nat.not_le_of_gt hlo) (hp.dvd_factorial.mp hf)

/-! 等差数列归一化乘积的指数上下界。 -/

private theorem progressionProduct_succ (a n : ℕ) :
    progressionProduct a (n + 1) = progressionProduct a n * (12 * n + a) := by
  simp [progressionProduct, Finset.prod_range_succ]

private theorem progressionProduct_upper {a : ℕ} (ha : a ≤ 12) (n : ℕ) :
    progressionProduct a n ≤ 12 ^ n * n.factorial := by
  calc
    progressionProduct a n ≤ ∏ j ∈ Finset.range n, (12 * (j + 1)) := Finset.prod_le_prod' fun j _ => by omega
    _ = _ := by simp [Finset.prod_mul_distrib, Finset.prod_range_add_one_eq_factorial]

private theorem progressionProduct_lower {a : ℕ} (ha : 0 < a) (k : ℕ) :
    11 ^ k * (k + 10).factorial ≤ progressionProduct a (k + 10) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.factorial_eq_prod_range_add_one]
    exact Finset.prod_le_prod' fun j _ => by omega
  | succ k ih =>
    rw [show k + 1 + 10 = (k + 10) + 1 by omega, progressionProduct_succ, Nat.factorial_succ, pow_succ]
    calc
      _ = (11 ^ k * (k + 10).factorial) * (11 * ((k + 10) + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

/-- 归一化乘积的平方至多为 1728 的 n 次方。 -/
theorem normalizedProduct_sq_le {a n : ℕ} (ha : a ≤ 12) : normalizedProduct a n ^ 2 ≤ 1728 ^ n := by
  let e := n.factorial.factorization 2
  let f := n.factorial.factorization 3
  have he : e ≤ n := by simpa [e] using Nat.factorization_factorial_le_div_pred Nat.prime_two n
  have hf : f ≤ n / 2 := by simpa [f] using Nat.factorization_factorial_le_div_pred Nat.prime_three n
  have hT : normalizedProduct a n ≤ 12 ^ n * (2 ^ e * 3 ^ f) := by
    apply Nat.div_le_of_le_mul
    calc
      progressionProduct a n ≤ 12 ^ n * n.factorial := progressionProduct_upper ha n
      _ = 12 ^ n * (2 ^ e * 3 ^ f * factorialPart n) := by rw [factorial_eq_parts]
      _ = _ := by ac_rfl
  calc
    (normalizedProduct a n) ^ 2 ≤ (12 ^ n * (2 ^ e * 3 ^ f)) ^ 2 := Nat.pow_le_pow_left hT 2
    _ = (12 ^ 2) ^ n * (2 ^ (e * 2) * 3 ^ (f * 2)) := by simp only [mul_pow, ← pow_mul]; ac_rfl
    _ ≤ (12 ^ 2) ^ n * (2 ^ (2 * n) * 3 ^ n) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by omega : e * 2 ≤ 2 * n))
        (Nat.pow_le_pow_right (by decide) (by omega : f * 2 ≤ n)))
    _ = 1728 ^ n := by rw [pow_mul, ← mul_pow, ← mul_pow]; rfl

/-- n! 中 p 的倍数贡献 ⌊n/p⌋ 个因子 p，另加 ⌊n/p⌋! 中的因子 p。 -/
private theorem factorial_val_step (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n / p).factorial.factorization p + n / p ≤ n.factorial.factorization p := by
  rw [← Nat.factorization_factorial_mul hp]
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).2
    (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p

/-- 利用 11⁷ ≥ 2²⁴ 和 3² ≥ 2³，再计入 n! 中 2 和 4 的倍数，得到指数下界。 -/
theorem pow_le_normalizedProduct {a n : ℕ} (ha : 0 < a) (hn : 10000 ≤ n) : 2 ^ ((14 * n) / 3) ≤ normalizedProduct a n := by
  let u := (n-10) / 7
  let v := n / 6
  have htwo := factorial_val_step n Nat.prime_two
  have hfour := factorial_val_step (n / 2) Nat.prime_two
  have hthree := factorial_val_step n Nat.prime_three
  have h11 := Nat.pow_le_pow_left (by decide : 2 ^ 24 ≤ 11 ^ 7) u
  have h3 := Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) v
  simp only [← pow_mul] at h11 h3
  apply (Nat.le_div_iff_mul_le (factorialPart_pos n)).2
  calc
    2 ^ ((14 * n) / 3) * factorialPart n ≤
        (2 ^ (24 * u) * (2 ^ (n.factorial.factorization 2) * 2 ^ (3 * v))) * factorialPart n := by
      simp only [← pow_add]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      dsimp [u, v]
      omega
    _ ≤ (11 ^ (7 * u) * (2 ^ (n.factorial.factorization 2) * 3 ^ (2 * v))) * factorialPart n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h11 (Nat.mul_le_mul_left _ h3))
    _ ≤ (11 ^ (n-10) * (2 ^ (n.factorial.factorization 2) * 3 ^ (n.factorial.factorization 3))) *
        factorialPart n := by gcongr <;> omega
    _ = 11 ^ (n-10) * n.factorial := by rw [Nat.mul_assoc, factorial_eq_parts]
    _ ≤ progressionProduct a n := by
      convert progressionProduct_lower ha (n-10) using 1 <;> rw [Nat.sub_add_cancel (by omega : 10 ≤ n)]

/-- 不超过 x 且模 12 余 a 的素数。 -/
def classPrimes (a x : ℕ) := (Nat.primesLE x).filter (fun p => p % 12 = a)

def classProduct (a x : ℕ) := ∏ p ∈ classPrimes a x, p

@[simp] theorem mem_classPrimes {p a x : ℕ} :
    p ∈ classPrimes a x ↔ p.Prime ∧ p ≤ x ∧ p % 12 = a := by
  simp [classPrimes, Nat.mem_primesLE, and_assoc, and_left_comm]

theorem classProduct_pos (a x : ℕ) : 0 < classProduct a x :=
  prod_pos (fun _ hp => (mem_classPrimes.mp hp).1.pos)

/-- 用一个归一化乘积覆盖区间 (⌊x/12⌋+1, x] 内给定同余类中的素数。 -/
theorem classProduct_upper {a : ℕ} (ha : 0 < a) (hlt : a < 12) (x : ℕ) :
    classProduct a x ^ 20 ≤ 2 ^ (11 * x + 4000) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 132
    · have h0 : classProduct a x ≤ primorial x := by
        rw [classProduct, primorial_eq_prod_primesLE]
        apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) (by simp)
        intro p hp _
        exact (Nat.prime_of_mem_primesLE hp).one_le
      calc
        classProduct a x ^ 20 ≤ (4 ^ x) ^ 20 := Nat.pow_le_pow_left (h0.trans (primorial_le_four_pow x)) _
        _ = 2 ^ (40 * x) := by rw [show (4:ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]; congr 1; omega
        _ ≤ 2 ^ (11 * x + 4000) := Nat.pow_le_pow_right (by decide) (by omega)
    · let n := x / 12 + 1
      have hn : n < x := by dsimp [n]; omega
      have hsub : classPrimes a n ⊆ classPrimes a x := by
        intro p hp
        obtain ⟨pp, pn, pa⟩ := mem_classPrimes.mp hp
        exact mem_classPrimes.mpr ⟨pp, pn.trans hn.le, pa⟩
      have hdiv : (∏ p ∈ classPrimes a x \ classPrimes a n, p) ∣ normalizedProduct a n := by
        apply dvd_trans (Finset.prod_dvd_prod_of_subset _ (normalizedProduct a n).primeFactors id ?_)
          (Nat.prod_primeFactors_dvd _)
        intro p hp
        obtain ⟨hx', hn'⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨pp, px, pa⟩ := mem_classPrimes.mp hx'
        have pn : n < p := by
          by_contra! hle
          exact hn' (mem_classPrimes.mpr ⟨pp, hle, pa⟩)
        exact Nat.mem_primeFactors.mpr ⟨pp, prime_dvd_normalizedProduct ha pp px pa pn, (normalizedProduct_pos ha).ne'⟩
      have hprod : classProduct a x ≤ normalizedProduct a n * classProduct a n := by
        unfold classProduct
        rw [← Finset.prod_sdiff hsub]
        exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (normalizedProduct_pos ha) hdiv)
      have size : normalizedProduct a n ^ 2 ≤ 2 ^ (11 * n) := calc
        normalizedProduct a n ^ 2 ≤ 1728 ^ n := normalizedProduct_sq_le hlt.le
        _ ≤ (2 ^ 11) ^ n := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (11 * n) := (pow_mul _ _ _).symm
      calc
        classProduct a x ^ 20 ≤ (normalizedProduct a n * classProduct a n) ^ 20 := Nat.pow_le_pow_left hprod _
        _ = (normalizedProduct a n ^ 2) ^ 10 * classProduct a n ^ 20 := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 ^ (11 * n)) ^ 10 * 2 ^ (11 * n + 4000) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left size _) (ih n hn)
        _ = 2 ^ (121 * n + 4000) := by
          rw [← pow_mul, ← pow_add]
          exact congrArg (fun e : ℕ => 2 ^ e) (by omega)
        _ ≤ 2 ^ (11 * x + 4000) := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)

private lemma linear_le_exp {k : ℕ} (hk : 16 ≤ k) : 256 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- 底数不超过 √(12n) 的素数幂之积至多为 2 ^ (n / 8)。 -/
theorem smallPrimeContribution {n : ℕ} (hn : 2 ^ 21 ≤ n) :
    (12 * n) ^ ((12 * n).sqrt) ≤ 2 ^ (n / 8) := by
  let s := (12 * n).sqrt
  let j := s / 256
  have hs : s * s ≤ 12 * n := Nat.sqrt_le _
  have hs' : 12 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hbig : 4096 ≤ s := by
    by_contra! h
    have := Nat.mul_le_mul (show s + 1 ≤ 4096 by omega) (show s + 1 ≤ 4096 by omega)
    norm_num at hn
    omega
  have hj : 16 ≤ j := by dsimp [j]; omega
  have hbase : s + 1 ≤ 2 ^ j := by
    have := linear_le_exp hj
    dsimp [j] at *
    omega
  have h256 : j * 256 ≤ s := Nat.div_mul_le_self _ _
  have he : j * 2 * s ≤ n / 8 := by
    have ht := (Nat.mul_le_mul_right s h256).trans hs
    have : 128 * (j * 2 * s) ≤ 12 * n := by nlinarith only [ht]
    omega
  change (12 * n) ^ s ≤ _
  calc
    (12 * n) ^ s ≤ ((s + 1) ^ 2) ^ s := by
      apply Nat.pow_le_pow_left
      simpa only [pow_two] using hs'.le
    _ ≤ ((2 ^ j) ^ 2) ^ s := by gcongr
    _ = 2 ^ (j * 2 * s) := by rw [pow_mul, pow_mul]
    _ ≤ 2 ^ (n / 8) := Nat.pow_le_pow_right (by decide) he

private lemma pos_of_coprime {a : ℕ} (h : a.Coprime 12) : 0 < a := by
  by_contra! ha
  simp [show a = 0 by omega] at h

/-- 按余因子的剩余类分组，用四个乘积控制大素因子。 -/
private def largeBound (a n q : ℕ) : ℕ :=
  classProduct a q * classProduct ((a * 5) % 12) (12 * n / 5) *
  classProduct ((a * 7) % 12) (12 * n / 7) * classProduct ((a * 11) % 12) (12 * n / 11)

/-- 模 12 的每个单位都等于自身的逆元。 -/
private lemma residue_table : ∀ u v : Fin 12, let a := (u.val * v.val) % 12
    a.Coprime 12 →
     (u.val = a ∧ v.val = 1) ∨ (u.val = (a * 5) % 12 ∧ v.val = 5) ∨
     (u.val = (a * 7) % 12 ∧ v.val = 7) ∨ (u.val = (a * 11) % 12 ∧ v.val = 11) := by
  decide +kernel

private lemma classify {q p j : ℕ} (hca : (q % 12).Coprime 12) (hp : p.Prime)
    (hj : j < q / 3) (hj' : p ∣ 12 * j + q % 12)
    (hno : ¬ ∃ r : ℕ, r.Prime ∧ q < r ∧ r < 4 * q ∧ r % 12 = q % 12) :
    p ∣ largeBound (q % 12) (q / 3) q := by
  let a := q % 12
  let n := q / 3
  have ha : 0 < a := pos_of_coprime hca
  have hjmax : 12 * j + a < 12 * n := by dsimp [a,n]; omega
  obtain ⟨k,hk⟩ := hj'
  change 12 * j + a = p * k at hk
  have hmod : p % 12 * (k % 12) % 12 = a := by
    rw [← Nat.mul_mod, ← hk]
    dsimp [a]
    omega
  have h := residue_table ⟨p % 12, Nat.mod_lt _ (by decide)⟩ ⟨k % 12, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [hmod] at h
  have member {c x : ℕ} (hle : p ≤ x) (heq : p % 12 = c) : p ∣ classProduct c x :=
    Finset.dvd_prod_of_mem (fun i : ℕ => i) (mem_classPrimes.mpr ⟨hp,hle,heq⟩)
  have by_cofactor {c : ℕ} (hc : 0 < c) (hc' : k % 12 = c) : p ≤ 12 * n / c := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    have hk' : c ≤ k := by rw [← hc']; exact Nat.mod_le _ _
    exact (Nat.mul_le_mul_left p hk').trans (hk ▸ hjmax.le)
  rcases h hca with ⟨h1,-⟩|⟨h5,hk5⟩|⟨h7,hk7⟩|⟨h11,hk11⟩
  · have hp' : p ≤ 12 * j + a := Nat.le_of_dvd (by omega) ⟨k,hk⟩
    have hpq : p ≤ q := by
      by_contra! hgt
      apply hno
      refine ⟨p,hp,hgt,?_,h1⟩
      dsimp [n] at hjmax
      omega
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (member hpq h1) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (member (by_cofactor (by decide) hk5) h5) _) _) _
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (member (by_cofactor (by decide) hk7) h7) _) _
  · exact dvd_mul_of_dvd_right (member (by_cofactor (by decide) hk11) h11) _

/-- 假设 (q,4q) 内没有目标剩余类的素数，按各素因子的余因子模 12 的值给出乘积上界。 -/
theorem decompose {q W : ℕ} (hca : (q % 12).Coprime 12) (hq : 3 ≤ q) (hW : 0 < W)
    (hval : ∀ p : ℕ, p.Prime → W.factorization p ≤ Nat.log p (12 * (q / 3)))
    (hfactor : ∀ p : ℕ, p.Prime → p ∣ W → ∃ j < q / 3, p ∣ 12 * j + q % 12)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ q < p ∧ p < 4 * q ∧ p % 12 = q % 12) :
    let n := q / 3
    let a := q % 12
    W ≤ (12 * n) ^ (12 * n).sqrt * (classProduct a q * classProduct ((a * 5) % 12) (12 * n / 5) *
      classProduct ((a * 7) % 12) (12 * n / 7) * classProduct ((a * 11) % 12) (12 * n / 11)) := by
  let X := 12 * (q / 3)
  let s := X.sqrt
  let small := W.primeFactors.filter (fun p => p ≤ s)
  let large := W.primeFactors.filter (fun p => ¬p ≤ s)
  let B := largeBound (q % 12) (q / 3) q
  have hX : 0 < X := by dsimp [X]; omega
  have hB : 0 < B := by
    dsimp [B,largeBound]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (classProduct_pos _ _)
      (classProduct_pos _ _)) (classProduct_pos _ _)) (classProduct_pos _ _)
  have hS : (∏ p ∈ small, p ^ W.factorization p) ≤ X ^ s := by
    have hsub : small ⊆ Icc 1 s := by
      intro p h
      rcases mem_filter.mp h with ⟨h,hp⟩
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).pos,hp⟩
    have hcard : small.card ≤ s := by simpa using card_le_card hsub
    calc
      (∏ p ∈ small, p ^ W.factorization p) ≤ ∏ _p ∈ small, X := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p h
        have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
        exact (Nat.pow_le_pow_right hp.pos (hval p hp)).trans (Nat.pow_log_le_self p hX.ne')
      _ ≤ X ^ s := by rw [prod_const]; exact Nat.pow_le_pow_right hX hcard
  have hL : (∏ p ∈ large, p ^ W.factorization p) ≤ B := by
    have hsub : large ⊆ B.primeFactors := by
      intro p h
      obtain ⟨hp,hpd,-⟩ := Nat.mem_primeFactors.mp (mem_filter.mp h).1
      obtain ⟨j,hj,hj'⟩ := hfactor p hp hpd
      exact Nat.mem_primeFactors.mpr ⟨hp,classify hca hp hj hj' hno,hB.ne'⟩
    calc
      (∏ p ∈ large, p ^ W.factorization p) ≤ ∏ p ∈ large, p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p h
        obtain ⟨hpf,hp'⟩ := mem_filter.mp h
        have hp := Nat.prime_of_mem_primeFactors hpf
        have hlt : X < p ^ 2 := by simpa only [pow_two] using Nat.sqrt_lt.mp (not_le.mp hp')
        have hll := Nat.log_lt_of_lt_pow hX.ne' hlt
        have hv : W.factorization p ≤ 1 := (hval p hp).trans (Nat.le_of_lt_succ hll)
        simpa using Nat.pow_le_pow_right hp.pos hv
      _ ≤ B := Nat.le_of_dvd hB ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
          (Nat.prod_primeFactors_dvd B))
  have he := (Nat.prod_primeFactors_pow_factorization hW.ne').trans
    (prod_filter_mul_prod_filter_not W.primeFactors (fun p => p ≤ s)
      (fun p => p ^ W.factorization p)).symm
  exact he.symm ▸ Nat.mul_le_mul hS hL

/-- 把小素因子和四类大素因子的贡献合并。所得上界与归一化乘积的下界矛盾。 -/
theorem incompatible_bounds {q n W small A B C D : ℕ}
    (hbig : 10_000_000 ≤ q) (hn : n = q / 3)
    (lo : 2 ^ ((14 * n) / 3) ≤ W) (hi : W ≤ small * (A * B * C * D))
    (hs : small ≤ 2 ^ (n / 8)) (hA : A ^ 20 ≤ 2 ^ (11 * q + 4000))
    (hB : B ^ 20 ≤ 2 ^ (11 * (12 * n / 5) + 4000))
    (hC : C ^ 20 ≤ 2 ^ (11 * (12 * n / 7) + 4000))
    (hD : D ^ 20 ≤ 2 ^ (11 * (12 * n / 11) + 4000)) : False := by
  have h := (Nat.pow_le_pow_left (lo.trans hi) 20).trans <| show
      (small * (A * B * C * D)) ^ 20 ≤
        (2 ^ (n / 8)) ^ 20 * (2 ^ (11 * q + 4000) * 2 ^ (11 * (12 * n / 5) + 4000) *
          2 ^ (11 * (12 * n / 7) + 4000) * 2 ^ (11 * (12 * n / 11) + 4000)) by
    simp only [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hs _) <|
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC) hD
  simp only [← pow_mul, ← pow_add] at h
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-! 有限范围内使用经内核验证的同余素数链。 -/

/-- 链中的素数 p 覆盖从前一个素数起、严格小于 p 的所有左端点。 -/
private def check (a cap : ℕ) : ℕ → List ℕ → Prop
  | lo, [] => cap ≤ lo
  | lo, p::ps => (p.Prime ∧ p < 4 * lo ∧ p % 12 = a) ∧ check a cap p ps

private theorem of_check {a cap lo q : ℕ} {ps : List ℕ} (h : check a cap lo ps)
    (hl : lo ≤ q) (hu : q < cap) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ p < 4 * q ∧ p % 12 = a := by
  induction ps generalizing lo with
  | nil => simp [check] at h; omega
  | cons p ps ih =>
    change (_ ∧ _ ∧ _) ∧ _ at h
    by_cases hq : q < p
    · exact ⟨p, h.1.1, hq, by omega, h.1.2.2⟩
    · exact ih h.2 (by omega)

private def primeChain : ℕ → List ℕ
  | 1 => [13, 37, 109, 433, 1693, 6733, 26893, 107509, 430009, 1719901, 6879589, 10000141]
  | 5 => [17, 53, 197, 773, 3089, 12329, 49277, 197033, 788129, 3152489, 10000121]
  | 7 => [19, 67, 223, 883, 3511, 14011, 55987, 223939, 895651, 3582559, 10000303]
  | 11 => [11, 23, 83, 311, 1223, 4871, 19463, 77783, 311123, 1244483, 4977767, 10000019]
  | _ => []

private theorem checked : ∀ a : Fin 12, a.val.Coprime 12 → check a.val 10_000_000 5 (primeChain a.val) := by
  intro a ha
  fin_cases a <;> norm_num [primeChain, check, Nat.Coprime] at *

theorem finite_interval {q : ℕ} (hc : q.Coprime 12) (hlo : 5 ≤ q) (hhi : q < 10_000_000) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ p < 4 * q ∧ p % 12 = q % 12 :=
  of_check (checked ⟨q % 12, Nat.mod_lt _ (by decide)⟩ ((ZMod.coprime_mod_iff_coprime q 12).mpr hc)) hlo hhi

/-- 对每个不小于 5 且与 12 互素的 q，开区间 (q,4q) 内有与 q 模 12 同余的素数。 -/
theorem prime_in_interval {q : ℕ} (hcq : q.Coprime 12) (h5 : 5 ≤ q) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ p < 4 * q ∧ p % 12 = q % 12 := by
  by_cases hsmall : q < 10_000_000
  · exact finite_interval hcq h5 hsmall
  let a := q % 12
  let n := q / 3
  have hc : a.Coprime 12 := (ZMod.coprime_mod_iff_coprime q 12).2 hcq
  have hpos := pos_of_coprime hc
  have hlt : a < 12 := Nat.mod_lt q (by decide)
  have hu {c : ℕ} (hc' : c.Coprime 12) (x : ℕ) :
      classProduct ((a * c) % 12) x ^ 20 ≤ 2 ^ (11 * x + 4000) := by
    exact classProduct_upper (pos_of_coprime ((ZMod.coprime_mod_iff_coprime (a * c) 12).2
      (Nat.coprime_mul_iff_left.mpr ⟨hc, hc'⟩))) (Nat.mod_lt _ (by decide)) x
  by_contra hno
  have hdec := decompose (W := normalizedProduct a n) hc (by omega) (normalizedProduct_pos hpos)
    (fun _ hp => factorization_normalizedProduct_le_log hpos hlt hc hp)
    (fun _ hp hd => factor_witness hpos hp hd) hno
  exact incompatible_bounds (by omega) (show n = q / 3 from rfl)
    (pow_le_normalizedProduct hpos (by dsimp [n]; omega)) hdec
    (smallPrimeContribution (by dsimp [n]; omega))
    (classProduct_upper hpos hlt _) (hu (c := 5) (by decide) _)
    (hu (c := 7) (by decide) _) (hu (c := 11) (by decide) _)

end A124598.Interval

namespace A124598

open OMA.S_oeis_a124598_c2

/-- 每把四个 1 换成一个 2，平方和保持不变，四次方和增加 12。 -/
theorem xordan (q : ℕ) (hq : q.Prime) (h3 : 3 < q) : ∃ xs, Represents q xs := by
  have h5 : 5 ≤ q := by
    rcases hq.eq_two_or_odd' with he | ⟨k, hk⟩ <;> omega
  have hc : q.Coprime 12 := hq.coprime_iff_not_dvd.mpr fun hd => by
    rcases hq.dvd_mul.mp (show q ∣ 4 * 3 from hd) with h4 | hthree
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    · exact (not_le.mpr h3) (Nat.le_of_dvd (by decide : 0 < 3) hthree)
  obtain ⟨p, hp, hlo, hhi, hmod⟩ := Interval.prime_in_interval hc h5
  let m := (p - q) / 12
  let r := q - 4 * m
  have hm : 0 < m := by dsimp [m]; omega
  have hr : 0 < r := by dsimp [r, m]; omega
  let xs := List.replicate m 2 ++ List.replicate r 1
  have hfour : (xs.map (fun k => k ^ 4)).sum = p := by
    simp [xs, List.sum_replicate, r, m]
    omega
  refine ⟨xs, ?_, ?_, ?_, ?_, hfour ▸ hp, hfour ▸ hlo⟩
  · simp only [xs, List.length_append, List.length_replicate]
    omega
  · intro k hk
    simp only [xs, List.mem_append, List.mem_replicate] at hk
    rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  · exact ⟨2, List.mem_append_left _ (List.mem_replicate.mpr ⟨hm.ne', rfl⟩), by decide⟩
  · simp [xs, List.sum_replicate, r, m]
    omega

/-- 从正整数列表删去所有的 1 后，任意次幂和与列表长度的减少量相同。 -/
private theorem sum_filter_ones (xs : List ℕ) (hpos : ∀ k ∈ xs, 1 ≤ k) (e : ℕ) :
    let ys := xs.filter (fun x => decide (1 < x))
    (xs.map (fun x => x ^ e)).sum + ys.length =
      (ys.map (fun x => x ^ e)).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hpos a (by simp)
    have ht := ih (fun k hk => hpos k (List.mem_cons_of_mem _ hk))
    dsimp only at ht ⊢
    by_cases h : 1 < a
    · simp [h]
      omega
    · have heq : a = 1 := by omega
      subst a
      simp
      omega

/-- 余项个数由列表长度确定，与唯一大于 1 的底数所处的位置无关。 -/
theorem special_iff (q : ℕ) :
    isTerm q ↔ q.Prime ∧ ∃ xs, Represents q xs ∧ Special xs := by
  constructor
  · rintro ⟨hq, k, s, hk, hs, hbound, heq, hp, hlt⟩
    let xs := k :: List.replicate s 1
    have hfour : (xs.map (fun x => x ^ 4)).sum = k ^ 4 + s := by
      simp [xs, List.sum_replicate]
    refine ⟨hq, xs, ⟨?_, ?_, ⟨k, by simp [xs], hk⟩, ?_, hfour ▸ hp, hfour ▸ hlt⟩, k, ?_, ?_⟩
    · simp only [xs, List.length_cons, List.length_replicate]
      omega
    · intro x hx
      simp only [xs, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> omega
    · simpa [xs, List.sum_replicate] using heq.symm
    · have hempty (n : ℕ) : (List.replicate n 1).filter (fun x : ℕ => decide (1 < x)) = [] := by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, ih]
      simp [xs, hk, hempty]
    · simpa [xs] using hbound
  · rintro ⟨hq, xs, ⟨hlen, hpos, _, hsq, hp, hlt⟩, k, hfilter, hbound⟩
    have hmem : k ∈ xs.filter (fun x => decide (1 < x)) := by simp [hfilter]
    have hk : 1 < k := of_decide_eq_true (List.mem_filter.mp hmem).2
    have powers (e : ℕ) : (xs.map (fun x => x ^ e)).sum = k ^ e + (xs.length - 1) := by
      have h := sum_filter_ones xs hpos e
      simp only [hfilter, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero] at h
      omega
    rw [powers 4] at hp hlt
    exact ⟨hq, k, xs.length - 1, hk, by omega, hbound, hsq.symm.trans (powers 2), hp, hlt⟩

end A124598

theorem OMA.solution : type_of% @OMA.S_oeis_a124598_c2.main :=
  ⟨A124598.xordan, A124598.special_iff⟩
