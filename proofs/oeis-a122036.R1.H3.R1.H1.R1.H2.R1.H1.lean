import OMAReductions.R_oeis_a122036_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
The cofactor argument through three_shape and even_exponents builds on
the verified rescue by worker i. We now extract the sorted three primes
and the precise excess equation. When the omitted prime is at least five,
at most five cofactor primes would give a ratio at most
(7/6)(11/10)(13/12)(17/16)^2, which is strictly below 8/5.
-/

open Finset ArithmeticFunction

private theorem geo_scale {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p^a) * (p-1) + 1 = p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := hp.one_lt
  induction a with
  | zero => simp; omega
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mul, pow_succ p (a+1)]
    have := Nat.mul_sub_left_distrib (p^(a+1)) p 1
    rw [Nat.mul_one] at this
    have hl := Nat.mul_le_mul_left (p^(a+1)) (by omega : 1 ≤ p)
    rw [Nat.mul_one] at hl
    omega


theorem sigma_bound {q Q : ℕ} (hq : q.Prime) (hQ : 1 ≤ Q) (le : Q ≤ q) (a : ℕ) :
    (Q-1)*sigma 1 (q^a) < Q*q^a := by
  have geo := geo_scale hq a
  rw [pow_succ] at geo
  have low : q^a ≤ sigma 1 (q^a) := by
    rw [sigma_one_apply_prime_pow hq]
    exact single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have qt : q-1+1 = q := by omega
  have Qt : Q-1+1 = Q := by omega
  have h1 := congrArg (fun r => r * sigma 1 (q^a)) qt
  have h2 := congrArg (fun r => r * sigma 1 (q^a)) Qt
  nlinarith

theorem density {p m : ℕ} (hp : 3 ≤ p)
    (h : p*(2*m-sigma 1 m) < 2*m) : 4*m < 3*sigma 1 m := by
  have := Nat.mul_le_mul_right (2*m-sigma 1 m) hp
  omega

theorem no_prime_power {p q a : ℕ} (hp : 3 ≤ p)
    (hq : q.Prime) (hlt : p < q) (h : p*(2*q^a-sigma 1 (q^a)) < 2*q^a) : False := by
  have := density hp h
  have := sigma_bound hq (by decide : 1 ≤ 4) (by omega) a
  omega

theorem pair_shape {p q r a b : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hq : q.Prime) (hr : r.Prime) (pq : p < q) (qr : q < r)
    (ab : 4*(q^a * r^b) < 3*(sigma 1 (q^a) * sigma 1 (r^b))) :
    p = 3 ∧ q = 5 ∧ (r = 7 ∨ r = 11 ∨ r = 13) := by
  have q5 : 5 ≤ q := by
    by_contra! h
    have e : q = 4 := by omega
    rw [e] at hq
    exact absurd hq (by decide)
  have qeq : q = 5 := by
    by_contra h
    have q7 : 7 ≤ q := by
      by_contra! e
      have eq : q = 6 := by omega
      rw [eq] at hq
      exact absurd hq (by decide)
    have hprod := Nat.mul_le_mul (sigma_bound hq (by decide : 1 ≤ 7) q7 a).le
      (sigma_bound hr (by decide : 1 ≤ 8) (by omega) b).le
    norm_num at hprod
    nlinarith only [hprod,ab]
  have r16 : r < 16 := by
    by_contra! h
    have hprod := Nat.mul_le_mul (sigma_bound hq (by decide : 1 ≤ 5) q5 a).le
      (sigma_bound hr (by decide : 1 ≤ 16) h b).le
    norm_num at hprod
    nlinarith only [hprod,ab]
  have peq : p = 3 := by
    by_contra h
    have eq : p = 4 := by omega
    rw [eq] at hp
    exact absurd hp (by decide)
  refine ⟨peq,qeq,?_⟩
  have r6 : 6 ≤ r := by omega
  interval_cases r <;> first | decide | exact absurd hr (by decide)

private theorem floor_geo {q A U : ℕ} (hq : q.Prime) {a : ℕ}
    (ha : A ≤ q^a) (h : U*(q-1)+1 = A*q) :
    U * q^a ≤ A * sigma 1 (q^a) := by
  apply Nat.le_of_mul_le_mul_right (c := q-1) _ (by have := hq.one_lt; omega)
  have geo := geo_scale hq a
  rw [pow_succ] at geo
  nlinarith only [ha, congrArg (fun z => z*A) geo, congrArg (fun z => z*q^a) h]

private theorem floor_pair {r A U B V a b : ℕ} (hr : r.Prime)
    (ha : A ≤ 5^a) (hb : B ≤ r^b) (hu : U*(5-1)+1 = A*5)
    (hv : V*(r-1)+1 = B*r) :
    A*B ≤ 5^a*r^b ∧
    U*V*(5^a*r^b) ≤ A*B*(sigma 1 (5^a)*sigma 1 (r^b)) := by
  refine ⟨Nat.mul_le_mul ha hb,?_⟩
  rw [mul_mul_mul_comm U V, mul_mul_mul_comm A B]
  exact Nat.mul_le_mul (floor_geo (by decide) ha hu) (floor_geo hr hb hv)

private theorem three_residue {m s : ℕ}
    (hd : 3 ≤ 2*m-s) (hl : 3*(2*m-s) < 2*m)
    (hr : 2 ≤ s % 3)
    (ho : ordCompl[3] (s+(3-1)*(s%3)) = 2*m-3*(2*m-s)) :
    ∃ t : ℕ, 0 < t ∧ 3^t*(3*s-4*m) = s+4 := by
  have ht : s+(3-1)*(s%3) = s+4 := by omega
  rw [ht] at ho
  have e := Nat.ordProj_mul_ordCompl_eq_self (s+4) 3
  rw [ho, show 2*m-3*(2*m-s) = 3*s-4*m by omega] at e
  exact ⟨_,Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega),e⟩

private theorem no_pair {r a b : ℕ} (hr : r.Prime)
    (opts : r = 7 ∨ r = 11 ∨ r = 13) (ha : 0 < a) (hb : 0 < b) :
    let m := 5^a * r^b
    let s := sigma 1 (5^a) * sigma 1 (r^b)
    2 ≤ s % 3 → ∀ t : ℕ, 0 < t → 3^t*(3*s-4*m) ≠ s+4 := by
  intro m s res t ht eq
  have ha2 : 2 ≤ a := by
    by_contra! hn
    have h : a = 1 := by omega
    have six : sigma 1 (5^a) = 6 := by
      rw [h,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      norm_num [sum_range_succ]
    dsimp only [s] at res
    rw [six] at res
    omega
  have x : 25 ≤ 5^a := Nat.pow_le_pow_right (by decide : 0 < 5) ha2
  have y : r ≤ r^b := by simpa using Nat.pow_le_pow_right hr.pos hb
  have up (u : ℕ) (hu : u ≤ t) : 3^u * (3*s-4*m) ≤ s+4 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hu)).trans_eq eq
  have down (u : ℕ) (hu : t ≤ u) : s+4 ≤ 3^u * (3*s-4*m) :=
    eq.symm.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hu))
  have cap {R : ℕ} (hR : 1 ≤ R) (l : R ≤ r) :
      4*(R-1)*s ≤ 5*R*m := by
    dsimp only [m,s]
    rw [mul_mul_mul_comm 4 (R-1),mul_mul_mul_comm 5 R]
    exact Nat.mul_le_mul (sigma_bound (by decide : Nat.Prime 5) (by decide : 1 ≤ 5) le_rfl a).le
      (sigma_bound hr hR l b).le
  rcases opts with rfl|opts
  · have c := cap (by decide : 1 ≤ 7) le_rfl
    have t2 : 2 ≤ t := by
      by_contra! h
      have := down 1 (by omega)
      omega
    have h := up 2 t2
    obtain ⟨L,F⟩ := floor_pair (U := 31) (V := 8) hr x y (by decide) (by decide)
    dsimp only [m,s] at h
    omega
  have c := cap (by decide : 1 ≤ 11) (by omega)
  have t3 : 3 ≤ t := by
    by_contra! h
    have := down 2 (by omega)
    omega
  have t4 : 4 ≤ t := by
    by_contra! h
    have e : t = 3 := by omega
    have dm : 5 ∣ m := dvd_mul_of_dvd_left (dvd_pow_self 5 ha.ne') _
    rw [e] at eq
    omega
  have h := up 4 t4
  dsimp only [m,s] at h
  rcases opts with rfl|rfl
  · obtain ⟨L,F⟩ := floor_pair (U := 31) (V := 12) hr x y (by decide) (by decide)
    omega
  by_cases aa : 3 ≤ a
  · have xx : 125 ≤ 5^a := Nat.pow_le_pow_right (by decide : 0 < 5) aa
    obtain ⟨L,F⟩ := floor_pair (U := 156) (V := 14) hr xx y (by decide) (by decide)
    omega
  by_cases bb : 2 ≤ b
  · have yy : 169 ≤ 13^b := Nat.pow_le_pow_right (by decide : 0 < 13) bb
    obtain ⟨L,F⟩ := floor_pair (U := 31) (V := 183) hr x yy (by decide) (by decide)
    omega
  have t5 : 5 ≤ t := by
    by_contra! tn
    have e : t = 4 := by omega
    dsimp only [m,s] at eq
    rw [e, show a = 2 by omega, show b = 1 by omega,
        sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 13)] at eq
    norm_num [sum_range_succ] at eq
  have h5 := up 5 t5
  dsimp only [m,s] at h5
  obtain ⟨L,F⟩ := floor_pair (U := 31) (V := 14) hr x y (by decide) (by decide)
  omega

/-- Any failure of the cofactor test has at least three distinct prime
factors in m, in addition to the prime that was removed. -/
theorem many_factors {m p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hsq : p^2 ≤ m) (hmin : p < m.minFac) (hd : p ≤ 2*m-sigma 1 m)
    (hl : p*(2*m-sigma 1 m) < 2*m) (hres : 2 ≤ sigma 1 m % p)
    (he : ordCompl[p] (sigma 1 m + (p-1)*(sigma 1 m % p)) =
      2*m-p*(2*m-sigma 1 m)) : 3 ≤ m.primeFactors.card := by
  have hm : 1 < m := by nlinarith
  have nz : m ≠ 0 := by omega
  have pi (q : ℕ) (hq : q ∈ m.primeFactors) : q.Prime ∧ p < q ∧ 0 < m.factorization q := by
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨pr,hmin.trans_le (Nat.minFac_le_of_dvd pr.two_le dvd),
      pr.factorization_pos_of_dvd nz dvd⟩
  have card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
  have dec := Nat.prod_primeFactors_pow_factorization nz
  by_contra! small
  have two : m.primeFactors.card = 2 := by
    by_contra! ne
    obtain ⟨q,hq⟩ := card_eq_one.mp (show m.primeFactors.card = 1 by omega)
    obtain ⟨pr,gt,_⟩ := pi q (by rw [hq]; simp)
    rw [hq,prod_singleton] at dec
    rw [dec] at hl
    exact no_prime_power h3 pr gt hl
  obtain ⟨q,r,qr,supp⟩ : ∃ q r : ℕ, q < r ∧ m.primeFactors = {q,r} := by
    obtain ⟨q,r,ne,eq⟩ := card_eq_two.mp two
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨q,r,h,eq⟩
    · exact ⟨r,q,h,eq.trans (Finset.pair_comm _ _)⟩
  obtain ⟨hq,pq,aq⟩ := pi q (by rw [supp]; simp)
  obtain ⟨hr,_,br⟩ := pi r (by rw [supp]; simp)
  rw [supp,prod_pair qr.ne] at dec
  let a := m.factorization q
  let b := m.factorization r
  change m = q^a * r^b at dec
  have sm : sigma 1 m = sigma 1 (q^a) * sigma 1 (r^b) := by
    exact (congrArg (sigma 1) dec).trans (isMultiplicative_sigma.map_mul_of_coprime
      ((((Nat.coprime_primes hq hr).mpr qr.ne).pow_left a).pow_right b))
  have den := density h3 hl
  rw [sm,dec] at den
  obtain ⟨peq,qeq,opts⟩ := pair_shape hp h3 hq hr pq qr den
  rw [peq] at hd hl hres he
  obtain ⟨t,ht,eq⟩ := three_residue hd hl hres he
  rw [sm] at hres eq
  rw [dec] at eq
  rw [qeq] at hres eq
  exact no_pair hr opts aq br hres t ht eq

/-- Small excess forces the divisor sum of the cofactor to be coprime to it. -/
theorem no_shared {m p s r : ℕ} (hp : 3 ≤ p) (hmin : p < m.minFac)
    (hr : 2 ≤ r) (hrp : r < p)
    (he : ordCompl[p] (s+(p-1)*r) = 2*m-p*(2*m-s)) :
    Nat.Coprime m s := by
  by_contra no
  obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd (show m.gcd s ≠ 1 from no)
  obtain ⟨qm,qs⟩ := Nat.dvd_gcd_iff.mp dv
  have gt := hmin.trans_le (Nat.minFac_le_of_dvd hq.two_le qm)
  have dt : q ∣ 2*m := dvd_mul_of_dvd_right qm 2
  have dc : q ∣ ordCompl[p] (s+(p-1)*r) := by
    rw [he]
    exact Nat.dvd_sub dt (dvd_mul_of_dvd_right (Nat.dvd_sub dt qs) _)
  have dv : q ∣ (p-1)*r :=
    (Nat.dvd_add_iff_right qs).mpr (dc.trans (Nat.ordCompl_dvd _ p))
  rcases hq.dvd_mul.mp dv with h|h
  · have := Nat.le_of_dvd (by omega : 0 < p-1) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < r) h
    omega

theorem uniform_bound {m Q : ℕ} (hm : m ≠ 0) (pos : 1 ≤ Q) (fac : Q ≤ m.minFac) :
    (Q-1)^m.primeFactors.card * sigma 1 m ≤ Q^m.primeFactors.card * m := by
  have b : (∏ q ∈ m.primeFactors, (Q-1)*sigma 1 (q^m.factorization q)) ≤
      ∏ q ∈ m.primeFactors, Q*q^m.factorization q := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    exact (sigma_bound pr pos (fac.trans (Nat.minFac_le_of_dvd pr.two_le dv)) _).le
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    ← Nat.prod_primeFactors_pow_factorization hm] at b
  have S : sigma 1 m = ∏ q ∈ m.primeFactors, sigma 1 (q^m.factorization q) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    apply prod_congr rfl
    intro q hq
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
    simp only [mul_one]
  rw [S]
  exact b

theorem three_shape {m p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hsq : p^2 ≤ m)
    (hmin : p < m.minFac) (hl : p*(2*m-sigma 1 m) < 2*m)
    (card : m.primeFactors.card = 3) :
    p = 3 ∧ (m.minFac = 5 ∨ m.minFac = 7) := by
  have hm : 1 < m := by nlinarith
  have nz : m ≠ 0 := by omega
  have hq := Nat.minFac_prime hm.ne'
  have small : m.minFac < 11 := by
    by_contra! h
    have B := uniform_bound nz (by decide : 1 ≤ 11) h
    rw [card] at B
    have := density h3 hl
    omega
  have pe : p = 3 := by
    by_contra no
    have h5 : 5 ≤ p := by
      by_contra! s
      rw [show p = 4 by omega] at hp
      exact absurd hp (by decide)
    have h7 : 7 ≤ m.minFac := by
      by_contra! s
      rw [show m.minFac = 6 by omega] at hq
      exact absurd hq (by decide)
    have B := uniform_bound nz (by decide : 1 ≤ 7) h7
    rw [card] at B
    have := Nat.mul_le_mul_right (2*m-sigma 1 m) h5
    omega
  refine ⟨pe,?_⟩
  generalize m.minFac = q at *
  have lo : 4 ≤ q := by omega
  interval_cases q <;> first | decide | exact absurd hq (by decide)

theorem even_exponents {m q : ℕ} (hm : m ≠ 0) (hres : 2 ≤ sigma 1 m % 3)
    (hq : q.Prime) (hmod : q % 3 = 2) : Even (m.factorization q) := by
  by_contra no
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp no
  have pow : q^(m.factorization q + 1) % 3 = 1 := by
    rw [hk,show 2*k+1+1=2*(k+1) by omega,pow_mul,Nat.pow_mod]
    have two : q^2 % 3 = 1 := by
      rw [pow_two,Nat.mul_mod,hmod]
    rw [two,one_pow]
    rfl
  have geo := geo_scale hq (m.factorization q)
  rw [← geo, Nat.add_mod, Nat.mul_mod, show (q-1)%3=1 by omega] at pow
  have dv : 3 ∣ sigma 1 (q^(m.factorization q)) := by omega
  have fact : sigma 1 (q^(m.factorization q)) * sigma 1 (ordCompl[q] m) = sigma 1 m := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hq hm).pow_left _),
      Nat.ordProj_mul_ordCompl_eq_self]
  have dd : 3 ∣ sigma 1 m := by rw [← fact]; exact dvd_mul_of_dvd_left dv _
  omega

private theorem reassemble {m s : ℕ}
    (hd : 3 ≤ 2*m-s) (hl : 3*(2*m-s) < 2*m)
    (hr : 2 ≤ s % 3)
    (ho : ordCompl[3] (s+(3-1)*(s%3)) = 2*m-3*(2*m-s)) :
    ∃ t : ℕ, 0 < t ∧ sigma 1 (3^t) * s = 2 * (3^t * m) + 2 := by
  obtain ⟨t, ht, he⟩ := three_residue hd hl hr ho
  refine ⟨t, ht, ?_⟩
  have hh : 3*s-4*m + 4*m = 3*s := by omega
  have c := congrArg (fun x => 3^t*x) hh
  have e := congrArg (fun x => x*s) (geo_scale Nat.prime_three t)
  rw [pow_succ] at e
  rw [show (3:ℕ)-1 = 2 by rfl] at e
  nlinarith only [c,e,he]

private def localRatio (p e : ℕ) : ℚ :=
  ((p^(e+1)-1 : ℕ) : ℚ) / (((p-1)*p^e : ℕ) : ℚ)
private def upperRatio (p : ℕ) : ℚ := (p : ℚ) / ((p-1 : ℕ) : ℚ)

private theorem ratio_formula {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    localRatio p e = ((p:ℚ) - 1 / (p:ℚ)^e) / ((p-1 : ℕ) : ℚ) := by
  have h : 1 ≤ p^(e+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h0 : 0 < (p:ℚ) := by positivity
  have h1 : 0 < p-1 := by omega
  unfold localRatio
  rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_one,pow_succ]
  field_simp

private theorem ratio_upper {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    localRatio p e ≤ upperRatio p := by
  rw [ratio_formula hp]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

private theorem product_formula (n : ℕ) (hn : n ≠ 0) :
    (sigma 1 n : ℚ) / n = ∏ p ∈ n.primeFactors, localRatio p (n.factorization p) := by
  have div (p : ℕ) (h : p ∈ n.primeFactors) :
      localRatio p (n.factorization p) =
        ((∑ i ∈ range (n.factorization p + 1), p ^ i : ℕ) : ℚ) /
          ((p^n.factorization p : ℕ) : ℚ) := by
    have hp := (Nat.prime_of_mem_primeFactors h).two_le
    have h1 : 0 < p-1 := by omega
    unfold localRatio
    rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ p),Nat.cast_mul,Nat.cast_mul]
    field_simp
  rw [Finset.prod_congr rfl div,prod_div_distrib,← Nat.cast_prod,← Nat.cast_prod,
    ← Nat.prod_primeFactors_pow_factorization hn,sigma_one_apply,Nat.sum_divisors hn]

private def corr (q : ℕ) : ℚ := if q < 17 then upperRatio q / (17/16) else 1

private theorem six_large {m p : ℕ} (hm : m ≠ 0) (hp : 5 ≤ p)
    (hmin : p < m.minFac) (hl : p*(2*m-sigma 1 m) < 2*m) :
    6 ≤ m.primeFactors.card := by
  by_contra! few
  have low : (8:ℚ)/5 < (sigma 1 m : ℚ) / m := by
    have := Nat.mul_le_mul_right (2*m-sigma 1 m) hp
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (show 8*m < sigma 1 m * 5 by omega)
  have lim : (∏ q ∈ m.primeFactors, localRatio q (m.factorization q)) ≤
      ∏ q ∈ m.primeFactors, ((17:ℚ)/16 * corr q) := by
    apply prod_le_prod
    · intro q _
      unfold localRatio
      positivity
    intro q hq
    have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
    apply le_trans (ratio_upper hq2 _)
    unfold corr
    split
    · exact le_of_eq (by ring)
    · unfold upperRatio
      rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,mul_one]
      have hq17 : (17:ℚ) ≤ q := by exact_mod_cast (show 17 ≤ q by omega)
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
  let u := m.primeFactors.filter (· < 17)
  have sub : u ⊆ ({7,11,13} : Finset ℕ) := by
    intro q hq
    obtain ⟨hq,lt⟩ := mem_filter.mp hq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have lo := hmin.trans_le (Nat.minFac_le_of_dvd pr.two_le dv)
    have hq6 : 6 ≤ q := by omega
    interval_cases q <;> first | decide | exact absurd pr (by decide)
  have tc : (∏ q ∈ m.primeFactors, corr q) ≤ ∏ q ∈ ({7,11,13}:Finset ℕ), corr q := by
    have e : (∏ q ∈ u, corr q) = ∏ q ∈ m.primeFactors, corr q := by
      apply prod_subset (filter_subset _ _)
      intro q hq no
      have nq : ¬ q < 17 := fun h => no (mem_filter.mpr ⟨hq,h⟩)
      simp [corr,nq]
    rw [← e]
    apply prod_le_prod_of_subset_of_one_le sub
    · intro q _
      unfold corr upperRatio
      split <;> positivity
    · intro q hq _
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl <;> norm_num [corr,upperRatio]
  rw [prod_mul_distrib,prod_const] at lim
  rw [product_formula m hm] at low
  have power : ((17:ℚ)/16)^m.primeFactors.card ≤ (17/16:ℚ)^5 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h := (low.trans_le lim).trans_le
    ((mul_le_mul_of_nonneg_left tc (by positivity)).trans
      (mul_le_mul_of_nonneg_right power (by norm_num [corr,upperRatio])))
  norm_num [corr,upperRatio] at h

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_oeis_a122036_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro m s d p r hp h3 hsq small hd hl hr he
  have hm : 1 < m := by nlinarith
  have nz : m ≠ 0 := by omega
  have bound := many_factors hp h3 hsq small hd hl hr he
  by_cases hc : m.primeFactors.card = 3
  · left
    obtain ⟨peq,opts⟩ := three_shape hp h3 hsq small hl hc
    change 3 ≤ p at h3
    have hd' : 3 ≤ 2*m-sigma 1 m := by exact h3.trans hd
    have hl' : 3*(2*m-sigma 1 m) < 2*m := lt_of_le_of_lt (Nat.mul_le_mul_right d h3) hl
    have hr' : 2 ≤ sigma 1 m % 3 := by
      change 2 ≤ sigma 1 m % p at hr
      rwa [peq] at hr
    have he' : ordCompl[3] (sigma 1 m + (3-1)*(sigma 1 m%3)) = 2*m-3*(2*m-sigma 1 m) := by
      change ordCompl[p] (sigma 1 m + (p-1)*(sigma 1 m%p)) = 2*m-p*(2*m-sigma 1 m) at he
      rwa [peq] at he
    obtain ⟨t,ht,eq⟩ := reassemble hd' hl' hr' he'
    let q := m.minFac
    have pq : q.Prime := Nat.minFac_prime hm.ne'
    have mq : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨pq,m.minFac_dvd,nz⟩
    have card : (m.primeFactors.erase q).card = 2 := by rw [card_erase_of_mem mq,hc]
    obtain ⟨u,v,uv,rest⟩ : ∃ u v : ℕ, u < v ∧ m.primeFactors.erase q = {u,v} := by
      obtain ⟨u,v,ne,e⟩ := card_eq_two.mp card
      rcases lt_or_gt_of_ne ne with hh|hh
      · exact ⟨u,v,hh,e⟩
      · exact ⟨v,u,hh,e.trans (Finset.pair_comm _ _)⟩
    have quv (w : ℕ) (hw : w ∈ m.primeFactors.erase q) :
        q < w ∧ w.Prime ∧ 0 < m.factorization w := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hw
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
      exact ⟨lt_of_le_of_ne (Nat.minFac_le_of_dvd pr.two_le dv) ne.symm,pr,
        pr.factorization_pos_of_dvd nz dv⟩
    obtain ⟨qu,pu,hu⟩ := quv u (by rw [rest]; simp)
    obtain ⟨qv,pv,hv⟩ := quv v (by rw [rest]; simp)
    have hq := pq.factorization_pos_of_dvd nz m.minFac_dvd
    refine ⟨q,u,v,t,m.factorization q,m.factorization u,m.factorization v,
      opts,qu,uv,pu,pv,ht,hq,hu,hv,?_⟩
    have dec := Nat.prod_primeFactors_pow_factorization nz
    have sm : sigma 1 m = ∏ z ∈ m.primeFactors, sigma 1 (z^m.factorization z) := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul nz]
      apply prod_congr rfl
      intro z hz
      rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hz)]
      simp only [mul_one]
    rw [← mul_prod_erase _ _ mq,rest,prod_pair uv.ne] at dec sm
    rw [sm] at eq
    conv_rhs at eq => rw [dec]
    simpa only [mul_assoc] using eq
  · right
    refine ⟨by omega, no_shared h3 small hr (Nat.mod_lt _ hp.pos) he, ?_, ?_⟩
    · by_cases e : p = 3
      · exact Or.inl e
      have big : 5 ≤ p := by
        by_contra! bad
        rw [show p = 4 by omega] at hp
        exact absurd hp (by decide)
      exact Or.inr (six_large nz big small hl)
    · intro eq q hq hmod
      have res : 2 ≤ sigma 1 m % 3 := by
        change 2 ≤ sigma 1 m % p at hr
        rwa [eq] at hr
      exact even_exponents nz res hq hmod
