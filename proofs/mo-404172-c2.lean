import OMAStatements.S_mo_404172_c2

/-!
# Proof for mo-404172-c2 (Hooley's exponential sum, Barban-Davenport-Halberstam VIII)

Notation: `K = k'`, `n = h l'`, `g = (K, q)`, `B = k''` (Hooley's part of `K` prime to `q`),
`A = K / B` (the part of `K` made of primes dividing `q`).
Facts: `A B = K`, `(A, B) = 1`, `(B, q) = 1`, `g ∣ A`, and every prime of `A` divides `q`.

1. The class of `a` mod `K` meets `b` mod `q` iff `a ≡ b (mod g)` (Bezout). If `a ≡ b (mod g)`
   then `a` is prime to `A` (a common prime would divide `g`, hence `b` and `q`), so
   `(a, K) = 1` iff `(a, B) = 1`. Hence `S = ∑_{0<a≤K, a ≡ b (g), (a,B)=1} e(na/K)`.
2. Möbius: `[(a, B) = 1] = ∑_{d ∣ (a, B)} μ(d)`, so
   `S = ∑_{d ∣ B} μ(d) ∑_{0<a≤K, a ≡ b (g), d ∣ a} e(na/K)`.
3. Fix a root `a*` of `a* ≡ 0 (B)`, `a* ≡ b (A)`. Since `(d, g) = 1`, the inner condition is
   `a ≡ a* (mod dg)`. For `M = dg ∣ K`, the sum of `e(na/K)` over `0 < a ≤ K`, `a ≡ c (M)`, is
   `(K/M) e(nc/K)` if `K/M ∣ n` and `0` otherwise (write `a = r + M t`, geometric sum).
4. `K/(dg) = (A/g)(B/d)` with coprime factors, so
   `S = [A/g ∣ n] (A/g) e(n a*/K) · R`, where `R = ∑_{d ∣ B} μ(d) [B/d ∣ n] (B/d)` is
   Ramanujan's sum `c_B(n)` in divisor form.
5. Hölder's evaluation `R = μ(m) φ(B)/φ(m)`, `m = B/(n, B)`: both sides are multiplicative in `B`
   (the left is the Dirichlet convolution `μ * F` with `F(e) = e [e ∣ n]`), and on a prime power
   `p^(j+1)` both equal `p^(j+1) - p^j`, `-p^j` or `0` according as `(n, p^(j+1))` is `p^(j+1)`,
   `p^j`, or smaller.
6. So `S = [A/g ∣ n] (A/g) μ(m) φ(B)/φ(m) e(n a*/K)`, which is nonzero iff `A/g ∣ n` and `m` is
   squarefree. If `(n, K) = 1` then `A/g ∣ n` iff `A = g` iff `(K/g, q) = 1`, and then
   `B = K/g = m`, giving Hooley's `S = μ(K/g) e(n a*/K)`.

Prior work: the value in the case `(h l', K) = 1` is C. Hooley's, "On the
Barban-Davenport-Halberstam theorem VIII", J. reine angew. Math. 499 (1998), pp. 16-17; the
Ramanujan-sum evaluation is classical (Hölder, 1936). No answer to the MathOverflow question
(https://mathoverflow.net/questions/404172) was found.
Proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_404172_c2_aux

open OMA.S_mo_404172_c2 Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The part of `K` made of primes dividing `q`. -/
def kq (K q : ℕ) : ℕ := ∏ p ∈ K.primeFactors with p ∣ q, p ^ K.factorization p

lemma kq_mul_kpp {K : ℕ} (hK : K ≠ 0) (q : ℕ) : kq K q * kpp K q = K := by
  unfold kq kpp
  rw [Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hK).symm

lemma kpp_pos (K q : ℕ) : 0 < kpp K q := by
  unfold kpp
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _

lemma coprime_kq_kpp (K q : ℕ) : Nat.Coprime (kq K q) (kpp K q) := by
  unfold kq kpp
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro p' hp'
  rw [Finset.mem_filter] at hp hp'
  have hpp := Nat.prime_of_mem_primeFactors hp.1
  have hpp' := Nat.prime_of_mem_primeFactors hp'.1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpp hpp']
  rintro rfl
  exact hp'.2 hp.2

lemma coprime_kpp_q (K q : ℕ) : Nat.Coprime (kpp K q) q := by
  unfold kpp
  apply Nat.Coprime.prod_left
  intro p hp
  rw [Finset.mem_filter] at hp
  exact Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp.1)).2 hp.2)

lemma prime_dvd_kq {K q p : ℕ} (hp : p.Prime) (h : p ∣ kq K q) : p ∣ q := by
  unfold kq at h
  obtain ⟨p', hp', hdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  rw [Finset.mem_filter] at hp'
  have h2 := Nat.prime_of_mem_primeFactors hp'.1
  have := (Nat.prime_dvd_prime_iff_eq hp h2).1 (hp.dvd_of_dvd_pow hdvd)
  subst this; exact hp'.2

lemma div_kpp {K : ℕ} (hK : K ≠ 0) (q : ℕ) : K / kpp K q = kq K q :=
  Nat.div_eq_of_eq_mul_left (kpp_pos K q) (kq_mul_kpp hK q).symm

lemma gcd_eq_gcd_kq {K : ℕ} (hK : K ≠ 0) (q : ℕ) : Nat.gcd K q = Nat.gcd (kq K q) q := by
  conv_lhs => rw [← kq_mul_kpp hK q]
  exact Nat.Coprime.gcd_mul_right_cancel _ (coprime_kpp_q K q)

lemma gcd_dvd_kq {K : ℕ} (hK : K ≠ 0) (q : ℕ) : Nat.gcd K q ∣ kq K q := by
  rw [gcd_eq_gcd_kq hK]; exact Nat.gcd_dvd_left _ _

/-! ### `e` -/

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_int (k : ℤ) : e k = 1 := by
  unfold e; rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by rw [e_add, e_int, mul_one]

lemma e_ne_zero (x : ℝ) : e x ≠ 0 := Complex.exp_ne_zero _

lemma e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold e; rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have : ((x : ℂ)) = k := by
      apply mul_left_cancel₀ h2
      rw [hk]; ring
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

lemma e_nat_mul (t : ℕ) (x : ℝ) : e (t * x) = e x ^ t := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma geom (N n : ℕ) (hN : 0 < N) :
    ∑ t ∈ range N, e ((n : ℝ) * t / N) = if N ∣ n then (N : ℂ) else 0 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs with h
  · obtain ⟨s, rfl⟩ := h
    have : ∀ t ∈ range N, e (((N * s : ℕ) : ℝ) * t / N) = 1 := by
      intro t _
      have : ((N * s : ℕ) : ℝ) * t / N = ((s * t : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, e_int]
    rw [sum_congr rfl this]; simp
  · have hx : ∀ t : ℕ, e ((n : ℝ) * t / N) = e (n / N) ^ t := by
      intro t; rw [← e_nat_mul]; congr 1; ring
    simp_rw [hx]
    have h1 : e (n / N) ≠ 1 := by
      rw [Ne, e_eq_one_iff]; rintro ⟨k, hk⟩
      apply h
      have h3 : (n : ℝ) = k * N := by field_simp at hk; linarith
      have h4 : (n : ℤ) = N * k := by
        have : ((n : ℤ) : ℝ) = ((N * k : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact Int.natCast_dvd_natCast.1 ⟨k, h4⟩
    rw [geom_sum_eq h1]
    have : e (n / N) ^ N = 1 := by
      rw [← e_nat_mul]
      have : (N : ℝ) * (n / N) = ((n : ℤ) : ℝ) := by push_cast; field_simp
      rw [this, e_int]
    rw [this]; simp

lemma ap_sum (K M n : ℕ) (hK : 0 < K) (hM : 0 < M) (hMK : M ∣ K) (c : ℤ) :
    ∑ a ∈ (Ioc 0 K).filter (fun a : ℕ => (a : ℤ) ≡ c [ZMOD M]), e ((n : ℝ) * a / K)
      = if K / M ∣ n then ((K / M : ℕ) : ℂ) * e ((n : ℝ) * c / K) else 0 := by
  obtain ⟨N, rfl⟩ := hMK
  have hN : 0 < N := Nat.pos_of_mul_pos_left hK
  rw [Nat.mul_div_cancel_left N hM]
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hr0 : 0 ≤ (c - 1) % (M : ℤ) := Int.emod_nonneg _ hMz.ne'
  have hrM : (c - 1) % (M : ℤ) < M := Int.emod_lt_of_pos _ hMz
  set r : ℕ := ((c - 1) % M).toNat + 1 with hr
  have hrZ : (r : ℤ) = (c - 1) % M + 1 := by
    simp only [hr]; push_cast; rw [Int.toNat_of_nonneg hr0]
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ M := by
    have : (r : ℤ) ≤ M := by omega
    exact_mod_cast this
  have hrc : (r : ℤ) ≡ c [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(c - 1) / M, ?_⟩
    rw [hrZ]
    have := Int.emod_add_mul_ediv (c - 1) M
    linarith
  have key : ∀ a ∈ (Ioc 0 (M * N)).filter (fun a : ℕ => (a : ℤ) ≡ c [ZMOD M]),
      r ≤ a ∧ M ∣ a - r ∧ a ≤ M * N := by
    intro a ha
    rw [mem_filter, mem_Ioc] at ha
    have hd : (M : ℤ) ∣ (r : ℤ) - a := (ha.2.trans hrc.symm).dvd
    have hra : r ≤ a := by
      by_contra hlt
      push Not at hlt
      have hx := Int.eq_zero_of_abs_lt_dvd hd (by
        rw [abs_of_pos (by omega)]; omega)
      omega
    refine ⟨hra, ?_, ha.1.2⟩
    have : (M : ℤ) ∣ ((a - r : ℕ) : ℤ) := by
      rw [Nat.cast_sub hra]
      have := dvd_neg.2 hd
      simpa using this
    exact Int.natCast_dvd_natCast.1 this
  rw [Finset.sum_nbij' (fun a => (a - r) / M) (fun t => r + M * t)
    (g := fun t => e ((n : ℝ) * ((r + M * t : ℕ) : ℝ) / ((M * N : ℕ) : ℝ)))]
  · have hsplit : ∀ t ∈ range N, e ((n : ℝ) * ((r + M * t : ℕ) : ℝ) / ((M * N : ℕ) : ℝ))
        = e ((n : ℝ) * r / ((M * N : ℕ) : ℝ)) * e ((n : ℝ) * t / N) := by
      intro t _
      rw [← e_add]
      congr 1
      have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      push_cast
      field_simp
    rw [sum_congr rfl hsplit, ← mul_sum, geom N n hN]
    split_ifs with hdiv
    · rw [mul_comm]
      congr 1
      obtain ⟨s, hs⟩ := hdiv
      obtain ⟨j, hj⟩ := hrc.dvd
      have : (n : ℝ) * r / ((M * N : ℕ) : ℝ) = (n : ℝ) * c / ((M * N : ℕ) : ℝ) + ((-(s * j) : ℤ) : ℝ) := by
        have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
        have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        have hj' : (c : ℝ) - r = M * j := by exact_mod_cast hj
        rw [hs]
        push_cast
        have hr' : (r : ℝ) = c - M * j := by linarith
        rw [hr']
        field_simp
        ring
      rw [this, e_add_int]
    · simp
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := key a ha
    rw [mem_range, Nat.div_lt_iff_lt_mul hM]
    have : a - r < M * N := by omega
    linarith [mul_comm M N]
  · intro t ht
    rw [mem_range] at ht
    rw [mem_filter, mem_Ioc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : M * t + M ≤ M * N := by nlinarith
      omega
    · push_cast
      have : ((r : ℤ) + M * t) ≡ r [ZMOD M] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-t, by ring⟩
      exact this.trans hrc
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := key a ha
    rw [Nat.mul_div_cancel' h2]
    omega
  · intro t _
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left t hM]
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := key a ha
    rw [Nat.mul_div_cancel' h2, Nat.add_sub_cancel' h1]

lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

lemma coprime_ind (a B : ℕ) (hB : B ≠ 0) :
    ∑ d ∈ B.divisors with d ∣ a, (μ d : ℤ) = if Nat.Coprime a B then 1 else 0 := by
  have hg : Nat.gcd a B ≠ 0 := Nat.gcd_ne_zero_right hB
  have : (B.divisors.filter (· ∣ a)) = (Nat.gcd a B).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [this, sum_moebius_divisors]

/-- `e ↦ e` if `e ∣ n`, else `0`. -/
def Fn (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun e => if e ∣ n then (e : ℤ) else 0, by simp⟩

lemma Fn_apply (n e : ℕ) : Fn n e = if e ∣ n then (e : ℤ) else 0 := rfl

lemma Fn_mult (n : ℕ) : (Fn n).IsMultiplicative := by
  refine ⟨by simp [Fn_apply], ?_⟩
  intro a b hab
  simp only [Fn_apply]
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n
  · rw [if_pos (hab.mul_dvd_of_dvd_of_dvd ha hb), if_pos ha, if_pos hb]; push_cast; ring
  · rw [if_neg (fun h => hb (dvd_of_mul_left_dvd h)), if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha (dvd_of_mul_right_dvd h)), if_neg ha, zero_mul]
  · rw [if_neg (fun h => ha (dvd_of_mul_right_dvd h)), if_neg ha, zero_mul]

/-- The divisor-sum form of Ramanujan's sum. -/
def R (n B : ℕ) : ℤ := ∑ d ∈ B.divisors, (μ d : ℤ) * (if B / d ∣ n then ((B / d : ℕ) : ℤ) else 0)

lemma R_eq (n B : ℕ) : R n B = (μ * Fn n) B := by
  rw [mul_apply, R]
  rw [Nat.sum_divisorsAntidiagonal (fun x y => (μ x : ℤ) * Fn n y)]
  rfl

/-- Hölder's closed form. -/
def T (n B : ℕ) : ℤ :=
  μ (B / Nat.gcd n B) * ((Nat.totient B / Nat.totient (B / Nat.gcd n B) : ℕ) : ℤ)

lemma T_mul (n a b : ℕ) (hab : Nat.Coprime a b) : T n (a * b) = T n a * T n b := by
  have hga : Nat.gcd n a ∣ a := Nat.gcd_dvd_right n a
  have hgb : Nat.gcd n b ∣ b := Nat.gcd_dvd_right n b
  have hM : a * b / Nat.gcd n (a * b) = (a / Nat.gcd n a) * (b / Nat.gcd n b) := by
    rw [Nat.Coprime.gcd_mul n hab, Nat.div_mul_div_comm hga hgb]
  have hcop : Nat.Coprime (a / Nat.gcd n a) (b / Nat.gcd n b) :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hga)
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgb) hab)
  unfold T
  rw [hM, isMultiplicative_moebius.map_mul_of_coprime hcop, Nat.totient_mul hab,
    Nat.totient_mul hcop,
    ← Nat.div_mul_div_comm (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd hga))
      (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd hgb))]
  push_cast
  ring

lemma R_mul (n a b : ℕ) (hab : Nat.Coprime a b) : R n (a * b) = R n a * R n b := by
  simp only [R_eq]
  exact (isMultiplicative_moebius.mul (Fn_mult n)).map_mul_of_coprime hab

lemma R_prime_pow (n p j : ℕ) (hp : p.Prime) :
    R n (p ^ (j + 1)) = Fn n (p ^ (j + 1)) - Fn n (p ^ j) := by
  rw [R_eq, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => (μ x : ℤ) * Fn n y),
    Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_range_succ', sum_range_succ']
  have h0 : ∑ i ∈ range j, (μ (p ^ (i + 1 + 1)) : ℤ) * Fn n (p ^ (j + 1) / p ^ (i + 1 + 1)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega), zero_mul]
  rw [h0, zero_add, pow_zero, Nat.div_one, moebius_apply_one, pow_one, moebius_apply_prime hp,
    pow_succ, Nat.mul_div_cancel _ hp.pos]
  ring

lemma R_eq_T_prime_pow (n p j : ℕ) (hp : p.Prime) : R n (p ^ (j + 1)) = T n (p ^ (j + 1)) := by
  rw [R_prime_pow n p j hp]
  obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right n (p ^ (j + 1)))
  have key : ∀ e, e ≤ j + 1 → (p ^ e ∣ n ↔ e ≤ i) := by
    intro e he
    have h1 : p ^ e ∣ p ^ (j + 1) := Nat.pow_dvd_pow p he
    rw [← Nat.pow_dvd_pow_iff_le_right hp.one_lt, ← hgi, Nat.dvd_gcd_iff]
    tauto
  have hM : p ^ (j + 1) / Nat.gcd n (p ^ (j + 1)) = p ^ (j + 1 - i) := by
    rw [hgi, Nat.pow_div hi hp.pos]
  unfold T
  rw [hM]
  simp only [Fn_apply]
  rcases Nat.lt_or_ge i j with hij | hij
  · -- i < j : everything vanishes
    have h1 : ¬ p ^ (j + 1) ∣ n := by rw [key _ le_rfl]; omega
    have h2 : ¬ p ^ j ∣ n := by rw [key _ (by omega)]; omega
    rw [if_neg h1, if_neg h2, moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  rcases Nat.lt_or_ge i (j + 1) with hij' | hij'
  · have h1 : ¬ p ^ (j + 1) ∣ n := by rw [key _ le_rfl]; omega
    have h2 : p ^ j ∣ n := by rw [key _ (by omega)]; omega
    rw [if_neg h1, if_pos h2,
      show j + 1 - i = 1 by omega, pow_one, moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel,
      Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]
    push_cast
    ring
  · have h1 : p ^ (j + 1) ∣ n := by rw [key _ le_rfl]; omega
    have h2 : p ^ j ∣ n := by rw [key _ (by omega)]; omega
    rw [if_pos h1, if_pos h2,
      show j + 1 - i = 0 by omega, pow_zero, moebius_apply_one, Nat.totient_one, Nat.div_one,
      Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel]
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, pow_succ]
    push_cast
    ring

lemma R_eq_T (n B : ℕ) (hB : 0 < B) : R n B = T n B := by
  induction B using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact R_eq_T_prime_pow n p j hp
  | zero => omega
  | one => simp [R, T]
  | coprime a b ha hb hab iha ihb =>
    rw [R_mul n a b hab, T_mul n a b hab, iha (by omega), ihb (by omega)]

lemma compat (K q : ℕ) (a b : ℤ) :
    (∃ x : ℤ, x ≡ a [ZMOD K] ∧ x ≡ b [ZMOD q]) ↔ a ≡ b [ZMOD (Nat.gcd K q : ℕ)] := by
  constructor
  · rintro ⟨x, h1, h2⟩
    have hgK : ((Nat.gcd K q : ℕ) : ℤ) ∣ K := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left K q)
    have hgq : ((Nat.gcd K q : ℕ) : ℤ) ∣ q := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right K q)
    exact (h1.of_dvd hgK).symm.trans (h2.of_dvd hgq)
  · intro h
    obtain ⟨s, hs⟩ := h.dvd
    have hbez := Int.gcd_eq_gcd_ab (K : ℤ) (q : ℤ)
    rw [Int.gcd_natCast_natCast] at hbez
    refine ⟨a + K * (Int.gcdA K q * s), ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]; exact ⟨-(Int.gcdA K q * s), by ring⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨Int.gcdB K q * s, by linear_combination hs + s * hbez⟩

lemma coprime_iff {K q : ℕ} (hK : K ≠ 0) {b : ℤ} (hb : Int.gcd b q = 1) (a : ℕ)
    (ha : (a : ℤ) ≡ b [ZMOD (Nat.gcd K q : ℕ)]) :
    Nat.Coprime a K ↔ Nat.Coprime a (kpp K q) := by
  constructor
  · intro h
    exact Nat.Coprime.coprime_dvd_right ⟨kq K q, by rw [mul_comm, kq_mul_kpp hK]⟩ h
  · intro h
    conv_rhs => rw [← kq_mul_kpp hK q]
    refine Nat.Coprime.mul_right ?_ h
    apply Nat.coprime_of_dvd
    intro p hp hpa hpA
    have hpq : p ∣ q := prime_dvd_kq hp hpA
    have hpK : p ∣ K := hpA.trans ⟨kpp K q, (kq_mul_kpp hK q).symm⟩
    have hpg : (p : ℤ) ∣ ((Nat.gcd K q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.dvd_gcd hpK hpq)
    have h1 : (p : ℤ) ∣ b - a := hpg.trans ha.dvd
    have h2 : (p : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.2 hpa
    have h3 : (p : ℤ) ∣ b := by
      have := dvd_add h1 h2
      simpa using this
    have h4 : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 hpq
    have h5 := Int.dvd_gcd h3 h4
    rw [hb] at h5
    have : p = 1 := by simpa using h5
    exact hp.one_lt.ne' this

lemma cong_iff {d g A B : ℕ} (hdB : d ∣ B) (hgA : g ∣ A) (hdg : Nat.Coprime d g) {b astar : ℤ}
    (h1 : astar ≡ 0 [ZMOD B]) (h2 : astar ≡ b [ZMOD A]) (a : ℕ) :
    ((a : ℤ) ≡ b [ZMOD g] ∧ d ∣ a) ↔ (a : ℤ) ≡ astar [ZMOD ((d * g : ℕ) : ℤ)] := by
  have h1' : astar ≡ 0 [ZMOD d] := h1.of_dvd (Int.natCast_dvd_natCast.2 hdB)
  have h2' : astar ≡ b [ZMOD g] := h2.of_dvd (Int.natCast_dvd_natCast.2 hgA)
  have e1 : d ∣ a ↔ (a : ℤ) ≡ astar [ZMOD d] := by
    rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h => h.trans h1'.symm, fun h => h.trans h1'⟩
  have e2 : (a : ℤ) ≡ b [ZMOD g] ↔ (a : ℤ) ≡ astar [ZMOD g] :=
    ⟨fun h => h.trans h2'.symm, fun h => h.trans h2'⟩
  rw [e1, e2, Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hdg)]
  tauto

lemma ram_term {A B g d n : ℕ} (hgA : g ∣ A) (hdB : d ∣ B) (hAB : Nat.Coprime A B) (E : ℂ) :
    (if A * B / (d * g) ∣ n then ((A * B / (d * g) : ℕ) : ℂ) * E else 0) =
      (if A / g ∣ n then ((A / g : ℕ) : ℂ) else 0) *
        (((if B / d ∣ n then ((B / d : ℕ) : ℤ) else 0 : ℤ)) : ℂ) * E := by
  have hsplit : A * B / (d * g) = (A / g) * (B / d) := by
    rw [Nat.div_mul_div_comm hgA hdB, mul_comm d g]
  have hcop : Nat.Coprime (A / g) (B / d) :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hgA)
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hdB) hAB)
  rw [hsplit]
  by_cases h1 : A / g ∣ n <;> by_cases h2 : B / d ∣ n
  · rw [if_pos (hcop.mul_dvd_of_dvd_of_dvd h1 h2), if_pos h1, if_pos h2, Int.cast_natCast,
      Nat.cast_mul]
  · rw [if_neg (fun h => h2 (dvd_of_mul_left_dvd h)), if_neg h2]; simp
  · rw [if_neg (fun h => h1 (dvd_of_mul_right_dvd h)), if_neg h1]; simp
  · rw [if_neg (fun h => h1 (dvd_of_mul_right_dvd h)), if_neg h1]; simp

theorem S_formula (h l' K q : ℕ) (b : ℤ) (hK : 0 < K) (hb : Int.gcd b q = 1) (astar : ℤ)
    (h1 : astar ≡ 0 [ZMOD kpp K q]) (h2 : astar ≡ b [ZMOD kq K q]) :
    S h l' K q b =
      (if kq K q / Nat.gcd K q ∣ h * l' then ((kq K q / Nat.gcd K q : ℕ) : ℂ) else 0) *
        (R (h * l') (kpp K q) : ℂ) * e (((h * l' : ℕ) : ℝ) * astar / K) := by
  classical
  have hK0 : K ≠ 0 := hK.ne'
  set B := kpp K q with hBdef
  set A := kq K q with hAdef
  set g := Nat.gcd K q with hgdef
  set n := h * l' with hndef
  have hAB : A * B = K := kq_mul_kpp hK0 q
  have hcopAB : Nat.Coprime A B := coprime_kq_kpp K q
  have hgA : g ∣ A := gcd_dvd_kq hK0 q
  have hB0 : B ≠ 0 := (kpp_pos K q).ne'
  set f : ℕ → ℂ := fun a => e ((n : ℝ) * a / K) with hf
  have hS : S h l' K q b =
      ∑ a ∈ (Ioc 0 K).filter (fun a : ℕ => (a : ℤ) ≡ b [ZMOD g]),
        (if Nat.Coprime a B then f a else 0) := by
    unfold S
    rw [← sum_filter, filter_filter]
    apply sum_congr
    · apply filter_congr
      intro a _
      rw [compat]
      constructor
      · rintro ⟨hc, hm⟩; exact ⟨hm, (coprime_iff hK0 hb a hm).1 hc⟩
      · rintro ⟨hm, hc⟩; exact ⟨(coprime_iff hK0 hb a hm).2 hc, hm⟩
    · intro a _
      simp only [hf, hndef]
      congr 1
      push_cast
      ring
  rw [hS]
  have step : ∀ a : ℕ, (if Nat.Coprime a B then f a else 0) =
      ∑ d ∈ B.divisors, (if d ∣ a then ((μ d : ℤ) : ℂ) * f a else 0) := by
    intro a
    rw [← sum_filter, ← sum_mul]
    have := congrArg (fun z : ℤ => (z : ℂ)) (coprime_ind a B hB0)
    simp only [Int.cast_sum] at this
    rw [this]
    split_ifs <;> simp
  simp_rw [step]
  rw [sum_comm]
  have step2 : ∀ d ∈ B.divisors,
      ∑ a ∈ (Ioc 0 K).filter (fun a : ℕ => (a : ℤ) ≡ b [ZMOD g]),
        (if d ∣ a then ((μ d : ℤ) : ℂ) * f a else 0) =
      ((μ d : ℤ) : ℂ) * ((if A / g ∣ n then ((A / g : ℕ) : ℂ) else 0) *
        (((if B / d ∣ n then ((B / d : ℕ) : ℤ) else 0 : ℤ)) : ℂ) * e ((n : ℝ) * astar / K)) := by
    intro d hd
    have hdB : d ∣ B := Nat.dvd_of_mem_divisors hd
    have hdg : Nat.Coprime d g :=
      Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right K q)
        (Nat.Coprime.coprime_dvd_left hdB (coprime_kpp_q K q))
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left q hK
    rw [← sum_filter, ← mul_sum, filter_filter]
    have hfil : (Ioc 0 K).filter (fun a : ℕ => (a : ℤ) ≡ b [ZMOD g] ∧ d ∣ a) =
        (Ioc 0 K).filter (fun a : ℕ => (a : ℤ) ≡ astar [ZMOD ((d * g : ℕ) : ℤ)]) :=
      filter_congr (fun a _ => cong_iff hdB hgA hdg h1 h2 a)
    rw [hfil]
    congr 1
    have hdgK : d * g ∣ K := by
      rw [← hAB, mul_comm A B]; exact Nat.mul_dvd_mul hdB hgA
    rw [ap_sum K (d * g) n hK (Nat.mul_pos hd0 hg0) hdgK astar]
    rw [← hAB]
    exact ram_term hgA hdB hcopAB _
  rw [sum_congr rfl step2]
  have hR : ((R n B : ℤ) : ℂ) = ∑ d ∈ B.divisors,
      ((μ d : ℤ) : ℂ) * (((if B / d ∣ n then ((B / d : ℕ) : ℤ) else 0 : ℤ)) : ℂ) := by
    simp only [R, Int.cast_sum, Int.cast_mul]
  rw [hR, mul_sum, sum_mul]
  apply sum_congr rfl
  intro d _
  ring

theorem main_proof : type_of% @OMA.S_mo_404172_c2.main := by
  intro h l' k' q b hk hq hb
  dsimp only
  have hk0 : k' ≠ 0 := hk.ne'
  rw [div_kpp hk0 q]
  set B := kpp k' q with hBdef
  set A := kq k' q with hAdef
  set g := Nat.gcd k' q with hgdef
  set n := h * l' with hndef
  have hAB : A * B = k' := kq_mul_kpp hk0 q
  have hcopAB : Nat.Coprime A B := coprime_kq_kpp k' q
  have hgA : g ∣ A := gcd_dvd_kq hk0 q
  have hBpos : 0 < B := kpp_pos k' q
  have hApos : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · rw [h0, zero_mul] at hAB; omega
    · exact h0
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left q hk
  have hAg : 0 < A / g := Nat.div_pos (Nat.le_of_dvd hApos hgA) hgpos
  set m := B / Nat.gcd n B with hmdef
  have hmB : m ∣ B := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n B)
  have hmpos : 0 < m :=
    Nat.div_pos (Nat.gcd_le_right _ hBpos) (Nat.gcd_pos_of_pos_right _ hBpos)
  -- (0) the literal reading when `q ∣ k'`
  have hlit : q ∣ k' → S h l' k' q b = Slit h l' k' q b := by
    intro hqk
    classical
    unfold S Slit
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro a _
    rw [compat, Nat.gcd_eq_right hqk]
  -- (1) a root of `a ≡ 0 mod k''`, `a ≡ b mod k₁`
  have hex : ∃ a : ℤ, a ≡ 0 [ZMOD B] ∧ a ≡ b [ZMOD A] := by
    have hbez := Int.gcd_eq_gcd_ab (B : ℤ) (A : ℤ)
    rw [Int.gcd_natCast_natCast, Nat.gcd_comm, Nat.Coprime.gcd_eq_one hcopAB] at hbez
    refine ⟨b * (B * Int.gcdA B A), ?_, ?_⟩
    · exact (Int.modEq_zero_iff_dvd).2 ⟨b * Int.gcdA B A, by ring⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨b * Int.gcdB B A, by push_cast at hbez; linear_combination b * hbez⟩
  -- (2) the value
  have hval : ∀ a : ℤ, a ≡ 0 [ZMOD B] → a ≡ b [ZMOD A] →
      S h l' k' q b = if A / g ∣ n then ((A / g : ℕ) : ℂ) * (μ m : ℂ) *
        ((Nat.totient B : ℂ) / Nat.totient m) * e ((n : ℝ) * a / k') else 0 := by
    intro a ha1 ha2
    rw [S_formula h l' k' q b hk hb a ha1 ha2, R_eq_T n B hBpos]
    unfold T
    rw [← hmdef]
    have hcast : ((Nat.totient B / Nat.totient m : ℕ) : ℂ) =
        (Nat.totient B : ℂ) / Nat.totient m :=
      Nat.cast_div (Nat.totient_dvd_of_dvd hmB)
        (by exact_mod_cast (Nat.totient_pos.2 hmpos).ne')
    split_ifs
    · rw [Int.cast_mul, Int.cast_natCast, hcast]; ring
    · simp
  -- (3) the criterion
  have hcrit : S h l' k' q b ≠ 0 ↔ A / g ∣ n ∧ Squarefree m := by
    obtain ⟨a, ha1, ha2⟩ := hex
    rw [hval a ha1 ha2]
    split_ifs with hdiv
    · have h1 : ((A / g : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hAg.ne'
      have h2 : (Nat.totient B : ℂ) / Nat.totient m ≠ 0 :=
        div_ne_zero (by exact_mod_cast (Nat.totient_pos.2 hBpos).ne')
          (by exact_mod_cast (Nat.totient_pos.2 hmpos).ne')
      have h3 := e_ne_zero ((n : ℝ) * a / k')
      rw [← moebius_ne_zero_iff_squarefree]
      constructor
      · intro hS
        refine ⟨hdiv, ?_⟩
        intro hμ
        apply hS
        rw [hμ]
        simp
      · rintro ⟨_, hμ⟩
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (by exact_mod_cast hμ)) h2) h3
    · simp only [ne_eq, not_true_eq_false, false_iff, not_and]
      intro hd
      exact absurd hd hdiv
  -- (4) Hooley's case
  have hKg : k' / g = (A / g) * B := by
    rw [← hAB, Nat.mul_comm A B, Nat.mul_div_assoc B hgA, Nat.mul_comm]
  have hcopiff : Nat.Coprime (k' / g) q ↔ A / g = 1 := by
    rw [hKg, Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨h1, _⟩
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpA : p ∣ A := hpd.trans (Nat.div_dvd_of_dvd hgA)
      have hpq : p ∣ q := prime_dvd_kq hp hpA
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.Coprime.coprime_dvd_left hpd h1) hpq
    · intro h1
      rw [h1]
      exact ⟨Nat.coprime_one_left q, coprime_kpp_q k' q⟩
  have hooley : Nat.Coprime n k' →
      (S h l' k' q b ≠ 0 ↔ Nat.Coprime (k' / g) q ∧ Squarefree (k' / g)) ∧
      (Nat.Coprime (k' / g) q → ∀ a : ℤ, a ≡ 0 [ZMOD (k' / g : ℕ)] → a ≡ b [ZMOD g] →
        S h l' k' q b = (μ (k' / g) : ℂ) * e ((n : ℝ) * a / k')) := by
    intro hnk
    have hdiv_iff : A / g ∣ n ↔ A / g = 1 := by
      constructor
      · intro hd
        have hdk : A / g ∣ k' := (Nat.div_dvd_of_dvd hgA).trans ⟨B, hAB.symm⟩
        have := Nat.dvd_gcd hd hdk
        rw [Nat.Coprime.gcd_eq_one hnk] at this
        exact Nat.dvd_one.1 this
      · intro h1; rw [h1]; exact one_dvd n
    have hgcdnB : Nat.gcd n B = 1 :=
      Nat.Coprime.gcd_eq_one
        (Nat.Coprime.coprime_dvd_right ⟨A, by rw [mul_comm]; exact hAB.symm⟩ hnk)
    have hmB' : m = B := by rw [hmdef, hgcdnB, Nat.div_one]
    refine ⟨?_, ?_⟩
    · rw [hcrit, hdiv_iff, hcopiff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hKg, h1, one_mul, ← hmB']
        exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hKg, h1, one_mul, ← hmB'] at h2
        exact h2
    · intro hc a ha1 ha2
      have h1 := hcopiff.1 hc
      have hAeq : A = g := by
        have := Nat.div_mul_cancel hgA
        rw [h1, one_mul] at this
        exact this.symm
      have hKgB : k' / g = B := by rw [hKg, h1, one_mul]
      rw [hKgB] at ha1 ⊢
      have ha2' : a ≡ b [ZMOD A] := by rw [hAeq]; exact ha2
      rw [hval a ha1 ha2', if_pos (by rw [h1]; exact one_dvd n), h1, hmB']
      have hφ : (Nat.totient B : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hBpos).ne'
      rw [div_self hφ]
      simp
  exact ⟨hlit, hex, hval, hcrit, hooley⟩

end OMA_mo_404172_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_404172_c2.main := by
  exact OMA_mo_404172_c2_aux.main_proof
