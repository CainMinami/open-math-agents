import OMAStatements.S_oeis_a353638

-- Reduction oeis-a353638.R2 of A353638: a(n) = 1 if n is odd and A064989(sigma(n)) < A064989(n), otherwise 0. Here A064989 shifts the prime factorization one step towards
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a353638_R2

open Nat Finset ArithmeticFunction OMA.S_oeis_a353638

/- Write a/g = x and m/g = y, where a is the odd part of sigma(m) and
   g = gcd(a,m). Deleting an even-exponent component p^e leaves this
   ratio equal to p^e / (1+p+...+p^e), already in lowest terms.

   Both tests use one fewer distinct prime. At fixed r the cofactor is
   bounded, and the missing base is determined by x and y. We split by
   the presence of an exponent two, across all the multipliers at once.

   The shifted valuations, radical and odd-exponent bounds, and the
   passage from unequal shifts to the indicators are adapted from
   @baenregod's oeis-a353638.R1 in this repository (Apache-2.0). -/

/-- When some exponent is two, delete the largest such base. Its candidate
    is just one less than the denominator gap of the reduced odd ratio. -/
def H1 : Prop := ∀ r m : ℕ, Odd m → m.primeFactors.card+1 = r →
  let k := (sigma 1 m).factorization 2
  let a := sigma 1 m / 2^k
  let g := a.gcd m
  let x := a/g
  let y := m/g
  let d := y-x
  0 < k → 3*4^k < 4*r+3 → x < y →
  let p := d-1
  p.Prime → p ≠ 2 → ¬p ∣ m →
  (∃ q ∈ m.primeFactors, 3 ≤ m.factorization q) →
  (∀ q ∈ m.primeFactors, m.factorization q = 2 → q < p) →
  (2*r+1)*(((∏ q ∈ m.primeFactors, q)*m)*(p*x)) ≤ (2*r+1)^(2^(r+r)) →
  (∀ q ∈ y.primeFactors, q = 3 ∨ q%3 = 1) →
  x ≠ p^2

/-- With no exponent two, delete the largest even-exponent base. Test
    whether the square root is supported only at the recovered prime. -/
def H2 : Prop := ∀ r m : ℕ, Odd m → m.primeFactors.card+1 = r →
  let k := (sigma 1 m).factorization 2
  let a := sigma 1 m / 2^k
  let g := a.gcd m
  let x := a/g
  let y := m/g
  let d := y-x
  0 < k → 3*4^k < 4*r+3 → x < y →
  let p := (y-1)/d
  let t := Nat.sqrt x
  let h := d/(t+1)
  p.Prime → p ≠ 2 → ¬p ∣ m →
  (∀ q ∈ m.primeFactors, m.factorization q ≠ 2 ∧ (Even (m.factorization q) → q < p)) →
  (2*r+1)*(((∏ q ∈ m.primeFactors, q)*m)*(p*x)) ≤ (2*r+1)^(2^(r+r)) →
  d ∣ y-1 → t^2 = x → t+1 ∣ d → p+1 ≤ h → h ∣ t-1 → p ∣ t →
  (∀ q ∈ y.primeFactors, q ∣ 2*t.factorization p + 1 ∨
    1 < Nat.gcd (q-1) (2*t.factorization p + 1)) →
  t ≠ p^(t.factorization p)

lemma prev_inj {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (p2 : p≠2) (q2 : q≠2) (eq : (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) = (Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1))) : p=q := by
  have pos {x : ℕ} (pr : x.Prime) (ne : x≠2) : 0 < Nat.count Nat.Prime x := by
    by_contra! h
    have e := Nat.nth_count pr
    rw [show Nat.count Nat.Prime x=0 by omega, Nat.nth_prime_zero_eq_two] at e
    exact ne e.symm
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq
  change Nat.count Nat.Prime p-1 = Nat.count Nat.Prime q-1 at h
  have pc := pos pp p2
  have qc := pos qp q2
  rw [← Nat.nth_count pp, ← Nat.nth_count qp]
  congr 1
  omega

/-- The exponent of each odd prime survives, at the preceding prime. -/
lemma shifted_val (n p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) :
    (A064989 n).factorization ((Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1))) = n.factorization p := by
  classical
  let f : ℕ → ℕ := fun q => (if q=2 then 1 else (Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)))^n.factorization q
  have ef : A064989 n = ∏ q ∈ n.primeFactors, f q := rfl
  have nonzero (q : ℕ) : f q ≠ 0 := by
    by_cases h : q=2
    · simp [f,h]
    · exact pow_ne_zero _ (by simpa [h] using (Nat.prime_nth_prime (Nat.count Nat.Prime q-1)).ne_zero)
  rw [ef,Nat.factorization_prod (fun q _ => nonzero q),Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · simp [f,p2,(Nat.prime_nth_prime (Nat.count Nat.Prime p-1)).factorization_pow]
  · intro q hq ne
    by_cases h2 : q=2
    · simp [f,h2]
    · have qp := Nat.prime_of_mem_primeFactors hq
      have diff : (Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)) ≠ (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) := fun h => ne (prev_inj qp pp h2 p2 h)
      change ((if q = 2 then 1 else (Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)))^n.factorization q).factorization ((Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1))) = 0
      have prevPrime : ((Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1))).Prime := Nat.prime_nth_prime _
      rw [if_neg h2,prevPrime.factorization_pow]
      simp [Ne.symm diff]
  · intro hp
    have e : n.factorization p=0 := by simpa [← Nat.support_factorization] using hp
    simp [f,e]

lemma eq_dyadic {m n : ℕ} (hm : m≠0) (hn : Odd n) (eq : A064989 m=A064989 n) :
    m=2^(m.factorization 2)*n := by
  have nz : n≠0 := by intro h; simp [h] at hn
  apply Nat.eq_of_factorization_eq hm (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) nz)
  intro p
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) nz, Nat.prime_two.factorization_pow, Finsupp.add_apply]
  by_cases p2 : p=2
  · subst p
    have nd : ¬ 2 ∣ n := by simpa [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hn
    simp [Nat.factorization_eq_zero_of_not_dvd nd]
  · rw [Finsupp.single_eq_of_ne p2,zero_add]
    by_cases pp : p.Prime
    · rw [← shifted_val m p pp p2,← shifted_val n p pp p2,eq]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

lemma sigma_gt {n : ℕ} (hn : 1<n) : n < sigma 1 n := by
  have h := Finset.single_le_sum (f:=id) (fun (d : ℕ) _ => Nat.zero_le d) (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change 1 ≤ ∑ d ∈ n.properDivisors, d at h
  omega

lemma dyadic_of_equality {n : ℕ} (hn : 1 < n) (oddn : Odd n)
    (e : A064989 (sigma 1 n) = A064989 n) : ∃ k : ℕ, 0 < k ∧ sigma 1 n = 2^k*n := by
  have gt := sigma_gt hn
  have m := eq_dyadic (by omega) oddn e
  refine ⟨_,?_,m⟩
  by_contra! hz
  rw [show (sigma 1 n).factorization 2 = 0 by omega] at m
  simp at m
  omega

/-- A uniform upper bound on the possible multiplier uses only the prime support. -/
lemma radical_bound {n k : ℕ} (hn : 1<n) (eq : sigma 1 n=2^k*n) :
    2^k * (∏ p ∈ n.primeFactors, (p-1)) < ∏ p ∈ n.primeFactors, p := by
  let s := n.primeFactors
  let g := fun p : ℕ => ∑ j ∈ Finset.range (n.factorization p+1), p^j
  have sg : sigma 1 n = ∏ p ∈ s, g p := by
    simpa [s,g] using (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) (n:=n) (by omega))
  have low {p : ℕ} (h : p∈s) : 1<p := (Nat.prime_of_mem_primeFactors h).one_lt
  have pos (p : ℕ) : 0<g p := by
    have := Finset.single_le_sum (f:=fun j => p^j) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ (n.factorization p)))
    have h : 1 ≤ g p := by simpa only [g,pow_zero] using this
    omega
  have strict (p : ℕ) (hp : p∈s) : g p*(p-1)<p^(n.factorization p)*p := by
    have := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel (low hp).le,pow_succ] at this
    change (∑ j ∈ Finset.range (n.factorization p+1), p^j)*(p-1)<_
    omega
  have b := Finset.prod_lt_prod_of_nonempty (fun p hp => Nat.mul_pos (pos p) (by have := low hp; omega)) strict (Nat.nonempty_primeFactors.mpr hn)
  simp only [Finset.prod_mul_distrib] at b
  rw [←sg,eq] at b
  have pr : (∏ p ∈ s, p^n.factorization p) = n := (Nat.prod_primeFactors_pow_factorization (n:=n) (by omega)).symm
  rw [pr] at b
  exact (Nat.mul_lt_mul_left (by omega : 0<n)).mp (by simpa [s,mul_assoc,mul_left_comm,mul_comm] using b)

lemma even_geom {p e : ℕ} (oddp : Odd p) (odde : Odd e) :
    2 ∣ ∑ j ∈ Finset.range (e+1), p^j := by
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  have po : (p : ZMod 2)=1 := by
    rw [← Nat.cast_one (R:= ZMod 2), ZMod.natCast_eq_natCast_iff']
    simpa using Nat.odd_iff.mp oddp
  push_cast
  simp only [po,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact (ZMod.natCast_eq_zero_iff _ 2).mpr (by obtain ⟨j,h⟩ := odde; omega)

/-- Every odd exponent contributes a factor two to the divisor sum. -/
lemma odd_count_bound {n k : ℕ} (hn : 1<n) (oddn : Odd n) (eq : sigma 1 n=2^k*n) :
    (n.primeFactors.filter (fun p => Odd (n.factorization p))).card ≤ k := by
  let g := fun p : ℕ => ∑ j ∈ Finset.range (n.factorization p+1), p^j
  have sg : sigma 1 n = ∏ p ∈ n.primeFactors, g p := by
    simpa [g] using (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) (n:=n) (by omega))
  let S := n.primeFactors.filter (fun p => Odd (n.factorization p))
  have hdiv : 2^S.card ∣ ∏ p ∈ S, g p := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact even_geom (Odd.of_dvd_nat oddn (Nat.dvd_of_mem_primeFactors h.1)) h.2
  have d := hdiv.trans (Finset.prod_dvd_prod_of_subset _ _ g (Finset.filter_subset _ _))
  rw [← sg,eq] at d
  have cop : Nat.Coprime (2^S.card) n := (Nat.coprime_two_left.mpr oddn).pow_left _
  have bound := (Nat.le_of_dvd (by positivity : 0<2^k) (cop.dvd_of_dvd_mul_right d))
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound

lemma even_exponent {n k : ℕ} (hn : 1 < n) (ho : Odd n) (eq : sigma 1 n = 2^k*n) :
    ∃ p ∈ n.primeFactors, Even (n.factorization p) := by
  by_contra! h
  have oddall : ∀ p ∈ n.primeFactors, Odd (n.factorization p) :=
    fun p hp => Nat.not_even_iff_odd.mp (h p hp)
  have ob := odd_count_bound hn ho eq
  rw [Finset.filter_true_of_mem oddall] at ob
  have f (p) (hp : p ∈ n.primeFactors) : p ≤ 2*(p-1) := by
    have := (prime_of_mem_primeFactors hp).two_le
    omega
  have hprod := Finset.prod_le_prod' f
  rw [prod_mul_distrib, prod_const] at hprod
  exact (radical_bound hn eq).not_ge (hprod.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ob)))

-- Exact recovery of a deleted component.
lemma geom_rec (p e : ℕ) :
    (∑ i ∈ range (e+1), p^i) = 1 + p * ∑ i ∈ range e, p^i := by
  rw [Finset.sum_range_succ']
  simp only [pow_succ', ← Finset.mul_sum, pow_zero, add_comm]

lemma geom_coprime (p e : ℕ) :
    (p^e).Coprime (∑ i ∈ range (e+1), p^i) := by
  rw [geom_rec]
  exact ((Nat.coprime_add_mul_left_right _ _ _).mpr (Nat.coprime_one_right _)).pow_left e

lemma geom_odd {p e : ℕ} (hp : Odd p) (he : Even e) :
    Odd (∑ i ∈ range (e+1), p^i) := by
  obtain ⟨r,rfl⟩ := he
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show r.succ + r.succ + 1 = r + r + 1 + 1 + 1 by omega,
      sum_range_succ, sum_range_succ]
    exact (ih.add_odd hp.pow).add_odd hp.pow

lemma erase_power {n p k : ℕ} (hn : 1 < n) (ho : Odd n)
    (hp : p ∈ n.primeFactors) (he : Even (n.factorization p))
    (eq : sigma 1 n = 2^k * n) :
    let e := n.factorization p
    let m := n / p^e
    let a := sigma 1 m / 2^(sigma 1 m).factorization 2
    let g := a.gcd m
    (sigma 1 m).factorization 2 = k ∧ 0 < g ∧ a = g * p^e ∧ m = g * (∑ i ∈ range (e+1), p^i) := by
  let e := n.factorization p
  let m := n / p^e
  let s := ∑ i ∈ range (e+1), p^i
  have hpp := prime_of_mem_primeFactors hp
  have hop := Odd.of_dvd_nat ho (dvd_of_mem_primeFactors hp)
  have fac : p^e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have cm : (p^e).Coprime m := (Nat.coprime_ordCompl hpp (by omega : n ≠ 0)).pow_left e
  have hprod : s * sigma 1 m = 2^k * (p^e * m) := by
    calc
      _ = sigma 1 (p^e) * sigma 1 m := by simp [s, sigma_apply_prime_pow hpp]
      _ = sigma 1 (p^e * m) := (isMultiplicative_sigma.map_mul_of_coprime cm).symm
      _ = _ := by rw [fac, eq]
  have hs : Odd s := geom_odd hop he
  have cs : (p^e).Coprime s := geom_coprime p e
  have d : s ∣ m := (cs.symm.dvd_of_dvd_mul_left
    (((Nat.coprime_two_left.mpr hs).pow_left k).symm.dvd_of_dvd_mul_left
      (hprod ▸ dvd_mul_right s (sigma 1 m))))
  obtain ⟨t,ht⟩ := d
  have htpos : 0 < t := by
    by_contra! h
    rw [ht, show t = 0 by omega, mul_zero, mul_zero] at fac
    omega
  have hm : Odd m := Odd.of_dvd_nat ho (fac ▸ dvd_mul_left m (p^e))
  have hot : Odd t := Odd.of_dvd_nat hm (ht ▸ dvd_mul_left t s)
  have sm : sigma 1 m = 2^k * (t * p^e) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < s by obtain ⟨j,hj⟩ := hs; omega)
    rw [hprod, ht]
    ring
  have hv : (sigma 1 m).factorization 2 = k := by
    have nd : ¬ 2 ∣ t * p^e := by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr (hot.mul hop.pow)
    have nz := hpp.pos
    rw [sm,Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd nd,
      add_zero]
  have ha : sigma 1 m / 2^(sigma 1 m).factorization 2 = t * p^e := by
    rw [hv, sm, Nat.mul_div_cancel_left _ (by positivity)]
  have hg : (t * p^e).gcd m = t := by
    rw [ht, mul_comm s, Nat.gcd_mul_left, cs.gcd_eq_one, mul_one]
  refine ⟨hv, ?_⟩
  change 0 < (sigma 1 m / 2^(sigma 1 m).factorization 2).gcd m ∧
    sigma 1 m / 2^(sigma 1 m).factorization 2 =
      (sigma 1 m / 2^(sigma 1 m).factorization 2).gcd m * p^e ∧
    m = (sigma 1 m / 2^(sigma 1 m).factorization 2).gcd m * s
  rw [ha, hg]
  exact ⟨htpos, rfl, ht.trans (mul_comm _ _)⟩

lemma recover {p e : ℕ} (he : 0 < e) :
    let x := p^e
    let y := ∑ i ∈ range (e+1), p^i
    x < y ∧ y-1 = (y-x)*p ∧ (y-1)/(y-x) = p := by
  let u := ∑ i ∈ range e, p^i
  have hu : 0 < u := by
    have hh := single_le_sum (f:=fun i => p^i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr he)
    exact lt_of_lt_of_le (by simp) hh
  let y := ∑ i ∈ range (e+1), p^i
  have hy : y = u + p^e := sum_range_succ _ _
  have hyd : y - p^e = u := by omega
  have hyp : y - 1 = u * p := by rw [show y = 1+p*u from geom_rec p e, Nat.add_sub_cancel_left, mul_comm]
  change p^e < y ∧ y-1 = (y-p^e)*p ∧ (y-1)/(y-p^e) = p
  rw [hyd,hyp,Nat.mul_div_cancel_left _ hu]
  exact ⟨by omega, rfl, rfl⟩

/- To bound the search for each r, reveal p and p^e in increasing order.
   Until both are known we use 1 or p/(p-1) for the local abundancy.
   The next lemmas track the error after clearing all denominators. -/
lemma error_product {ι : Type} (s : Finset ι) (x y : ι → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, t * x i ≤ t * y i + x i) :
    t * (∏ i ∈ s, x i) ≤ t * (∏ i ∈ s, y i) + s.card * (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a := h i (mem_insert_self i s)
    have b := ih (fun j hj => h _ (mem_insert_of_mem hj))
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    let X := ∏ j ∈ s, x j
    let Y := ∏ j ∈ s, y j
    change t * (x i * X) ≤ t * (y i * Y) + (s.card+1)*(x i * X)
    change t*X ≤ t*Y + s.card*X at b
    rcases le_total (x i) (y i) with l|l
    · nlinarith only [Nat.mul_le_mul_left (x i) b, Nat.mul_le_mul_left (t*Y) l,
        Nat.zero_le (x i*X)]
    · nlinarith only [Nat.mul_le_mul_right X a, Nat.mul_le_mul_left (y i) b,
        Nat.mul_le_mul_left (s.card*X) l]

lemma integral_gap {a b t r : ℕ} (h : a ≠ b)
    (ha : t*a ≤ t*b+r*a) (hb : t*b ≤ t*a+r*b) : t ≤ r * (a+1) := by
  by_contra! ht
  have tr : r < t := by nlinarith
  rcases lt_or_gt_of_ne h with l|l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b from l)
    nlinarith [Nat.mul_le_mul_right d tr.le]
  · nlinarith [Nat.mul_le_mul_left t (show b+1 ≤ a from l)]

-- Insert one endpoint at a time, using only strictly smaller endpoints
-- to bound its value. This also handles ties when an exponent is one.
lemma ordered_product {ι : Type} (s : Finset ι) (f : ι → ℕ) (r : ℕ)
    (pos : ∀ i ∈ s, 0 < f i)
    (step : ∀ i ∈ s, f i - 1 ≤ r * ((∏ j ∈ s with f j ≤ f i - 1, f j) + 1)) :
    (2*r+1) * (∏ i ∈ s, f i) ≤ (2*r+1)^(2^s.card) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨i,hi,hm⟩ := exists_max_image s f h
    have cut (j) (hj : j ∈ s) :
        (s.erase i).filter (fun l => f l ≤ f j - 1) = s.filter (fun l => f l ≤ f j - 1) := by
      have h1 := hm j hj
      have h2 := pos j hj
      ext l
      simp only [mem_filter, mem_erase]
      by_cases he : l = i
      · subst l; simp [show ¬ f i ≤ f j - 1 by omega]
      · simp [he]
    have ps := fun j (hj : j ∈ s.erase i) => pos j (mem_of_mem_erase hj)
    have recb := ih (s.erase i) (erase_ssubset hi) ps (fun j hj => by
      have ej := mem_of_mem_erase hj
      rw [cut j ej]
      exact step j ej)
    have pr : 0 < ∏ j ∈ s.erase i, f j := prod_pos ps
    have hi' := step i hi
    rw [←cut i hi] at hi'
    have bound := Nat.le_of_dvd pr (prod_dvd_prod_of_subset _ _ f
      (filter_subset (fun l => f l ≤ f i - 1) (s.erase i)))
    have b : f i ≤ (2*r+1) * ∏ j ∈ s.erase i, f j := by
      have hh := Nat.sub_le_iff_le_add.mp hi'
      have pr' : 1 ≤ ∏ j ∈ s.erase i, f j := pr
      nlinarith only [hh, pr', Nat.mul_le_mul_left r bound, Nat.mul_le_mul_left r pr']
    rw [← prod_erase_mul s f hi, ← mul_assoc, ← card_erase_add_one hi, pow_succ, pow_mul, sq]
    exact Nat.mul_le_mul recb (b.trans recb)

lemma geom_shape {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    let s := ∑ i ∈ range (e+1), p^i
    p^e < s ∧ s * (p-1) + 1 = p * p^e ∧ s ≤ p * p^e := by
  let s := ∑ i ∈ range (e+1), p^i
  have g : s * (p-1) + 1 = p * p^e := by
    have h := geom_sum_mul_add (p-1) (e+1)
    rw [Nat.sub_add_cancel hp.one_lt.le, pow_succ'] at h
    exact h
  refine ⟨(recover (p:=p) he).1, g, ?_⟩
  have : 1 ≤ p-1 := by have := hp.two_le; omega
  exact (Nat.le_mul_of_pos_right s this).trans (by omega)

lemma term_error {p q s t : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) (hs : q < s)
    (hg : s*(p-1) + 1 = p*q) :
    let x := (if q ≤ t then s else if p ≤ t then p else 1) * q
    let y := (if q ≤ t then q else if p ≤ t then p-1 else 1) * s
    t * x ≤ t * y + x ∧ t * y ≤ t * x + y := by
  dsimp only
  by_cases a : q ≤ t
  · rw [if_pos a, if_pos a, mul_comm s q]; omega
  rw [if_neg a, if_neg a]
  by_cases b : p ≤ t
  · rw [if_pos b, if_pos b, mul_comm (p-1), ← hg]
    have := Nat.le_mul_of_pos_right s (show 0 < p - 1 by omega)
    rw [mul_add t _ 1, mul_one]
    omega
  rw [if_neg b, if_neg b, one_mul, one_mul]
  have h : t*(s-q) ≤ (p-1)*(s-q) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_sub, Nat.mul_sub] at h
  have h1 := Nat.sub_add_cancel (show 1 ≤ p by omega)
  have h2 : p*q = (p-1)*q+q := by rw [← add_one_mul, h1]
  rw [mul_comm (p-1) s] at h
  exact ⟨(Nat.mul_le_mul_left _ hs.le).trans (Nat.le_add_right _ _),by omega⟩

/- A truncated product cannot already be exact. The denominator of any
   unfinished p/(p-1) is even. Equality would force the numerator to
   contain more factors of two than the full divisor sum. With only
   complete components, each omitted abundancy is strictly above one. -/
lemma no_prefix_balance (S : Finset ℕ) (q s : ℕ → ℕ) (n K t : ℕ)
    (kn : 0 < K) (oddn : Odd n) (po : ∀ p ∈ S, Odd p) (qle : ∀ p ∈ S, p ≤ q p)
    (sq : ∀ p ∈ S, q p < s p) (pq : (∏ p ∈ S, q p) = n) (ps : (∏ p ∈ S, s p) = K*n)
    (missing : ∃ p ∈ S, t < q p) :
    (∏ p ∈ S, if q p ≤ t then s p else if p ≤ t then p else 1) ≠
    K * (∏ p ∈ S, if q p ≤ t then q p else if p ≤ t then p-1 else 1) := by
  let A := fun p => if q p ≤ t then s p else if p ≤ t then p else 1
  let B := fun p => if q p ≤ t then q p else if p ≤ t then p-1 else 1
  change (∏ p ∈ S, A p) ≠ K * (∏ p ∈ S, B p)
  intro eq
  by_cases ha : ∃ p ∈ S, t < q p ∧ p ≤ t
  · obtain ⟨p,pm,hq,hp⟩ := ha
    have h2 : 2 ∣ B p := by
      simp only [B, if_neg (not_le.mpr hq), if_pos hp]
      obtain ⟨a,ha⟩ := po p pm
      exact ⟨a,by omega⟩
    have d : 2 ∣ ∏ p ∈ S, B p := h2.trans (Finset.dvd_prod_of_mem B pm)
    have ad : (∏ p ∈ S, A p) ∣ (∏ p ∈ S, s p * p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p _
      unfold A
      split_ifs <;> simp
    rw [eq, prod_mul_distrib, ps, mul_assoc K n] at ad
    have h : 2 ∣ n * (∏ p ∈ S, p) := d.trans ((Nat.mul_dvd_mul_iff_left kn).mp ad)
    have cop : Nat.Coprime 2 (n * ∏ p ∈ S, p) :=
      (Nat.coprime_two_left.mpr oddn).mul_right
        (Nat.Coprime.prod_right (fun i hi => Nat.coprime_two_left.mpr (po i hi)))
    exact Nat.prime_two.not_dvd_one (by rw [←cop.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl 2) h)
  · push Not at ha
    have nz (p) (hp : p ∈ S) : 0 < q p := by
      have := qle p hp
      obtain ⟨x,hx⟩ := po p hp
      omega
    have bi (p) (hp : p ∈ S) (h : ¬q p ≤ t) : ¬p ≤ t := not_le.mpr (ha p hp (lt_of_not_ge h))
    have lt : (∏ p ∈ S, A p * q p) < ∏ p ∈ S, B p * s p := by
      apply Finset.prod_lt_prod
      · intro p hp
        have h := nz p hp
        have := sq p hp
        by_cases hh : q p ≤ t
        · simp only [A, if_pos hh]; exact Nat.mul_pos (by omega) h
        · simp [A,hh,bi p hp hh,h]
      · intro p hp
        by_cases hh : q p ≤ t
        · simp [A,B,hh,mul_comm]
        · simp [A,B,hh,bi p hp hh,(sq p hp).le]
      · obtain ⟨p,pm,hp⟩ := missing
        exact ⟨p,pm,by simp [A,B,hp.not_ge,bi p pm hp.not_ge,sq p pm]⟩
    rw [prod_mul_distrib, prod_mul_distrib, pq, ps, eq] at lt
    exact lt_irrefl _ (lt.trans_eq (by ac_rfl))

lemma endpoint_gap (S : Finset ℕ) (q s : ℕ → ℕ) (n K t : ℕ)
    (kn : 0 < K) (oddn : Odd n) (po : ∀ p ∈ S, Odd p) (low : ∀ p ∈ S, 2 ≤ p)
    (qle : ∀ p ∈ S, p ≤ q p)
    (shape : ∀ p ∈ S, q p < s p ∧ s p * (p-1) + 1 = p*q p ∧ s p ≤ p*q p)
    (pq : (∏ p ∈ S, q p) = n) (ps : (∏ p ∈ S, s p) = K*n)
    (missing : ∃ p ∈ S, t < q p) :
    t ≤ S.card * ((∏ p ∈ S, if q p ≤ t then s p else if p ≤ t then p else 1) + 1) := by
  let A := fun p => if q p ≤ t then s p else if p ≤ t then p else 1
  let B := fun p => if q p ≤ t then q p else if p ≤ t then p-1 else 1
  let x := fun p => A p * q p
  let y := fun p => B p * s p
  have hx : ∀ p ∈ S, t*x p ≤ t*y p + x p ∧ t*y p ≤ t*x p + y p := fun p hp =>
    term_error (low p hp) (qle p hp) (shape p hp).1 (shape p hp).2.1
  have px : (∏ p ∈ S, x p) = (∏ p ∈ S, A p) * n := by
    unfold x
    rw [prod_mul_distrib, pq]
  have py : (∏ p ∈ S, y p) = (K * (∏ p ∈ S, B p)) * n := by
    unfold y
    rw [prod_mul_distrib, ps]
    ac_rfl
  have hn : 0 < n := by obtain ⟨a,ha⟩ := oddn; omega
  have h₁ := error_product S x y t (fun p hp => (hx p hp).1)
  have h₂ := error_product S y x t (fun p hp => (hx p hp).2)
  rw [px,py, ← mul_assoc t _ n, ← mul_assoc t _ n, ← mul_assoc S.card _ n, ← add_mul] at h₁ h₂
  exact integral_gap (no_prefix_balance S q s n K t kn oddn po qle
    (fun p hp => (shape p hp).1) pq ps missing)
    (Nat.le_of_mul_le_mul_right h₁ hn) (Nat.le_of_mul_le_mul_right h₂ hn)

-- This bound works for every positive integral multiplier K.
lemma finite_bound {n K : ℕ} (hn : 1 < n) (ho : Odd n) (hk : 0 < K) (eq : sigma 1 n = K*n) :
    let r := n.primeFactors.card
    (2*r+1) * ((∏ p ∈ n.primeFactors, p) * n) ≤ (2*r+1)^(2^(r+r)) := by
  let S := n.primeFactors
  let q := fun p => p ^ n.factorization p
  let s := fun p => ∑ i ∈ range (n.factorization p + 1), p^i
  have prime (p) (hp : p ∈ S) := prime_of_mem_primeFactors hp
  have po (p) (hp : p ∈ S) := Odd.of_dvd_nat ho (dvd_of_mem_primeFactors hp)
  have e (p) (hp : p ∈ S) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hp))
  have pq : (∏ p ∈ S, q p) = n := (Nat.prod_primeFactors_pow_factorization (n:=n) (by omega)).symm
  have ps : (∏ p ∈ S, s p) = K*n := by
    rw [←eq, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega : n ≠ 0)]
    simp only [mul_one]; rfl
  have qle (p) (hp : p ∈ S) : p ≤ q p := Nat.le_self_pow (e p hp).ne' _
  have shape : ∀ p ∈ S, q p < s p ∧ s p * (p-1) + 1 = p*q p ∧ s p ≤ p*q p :=
    fun p hp => geom_shape (prime p hp) (e p hp)
  let f : ℕ ⊕ ℕ → ℕ := Sum.elim id q
  have pos (i) (hi : i ∈ S.disjSum S) : 0 < f i := by
    rcases mem_disjSum.mp hi with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · exact (prime p hp).pos
    · exact (prime p hp).pos.trans_le (qle p hp)
  have bound := ordered_product (S.disjSum S) f S.card pos (by
    intro i hi
    let t := f i - 1
    have miss : ∃ p ∈ S, t < q p := by
      have lt : t < f i := Nat.sub_lt (pos i hi) (by decide)
      rcases mem_disjSum.mp hi with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
      · exact ⟨p,hp,lt.trans_le (qle p hp)⟩
      · exact ⟨p,hp,lt⟩
    have gap := endpoint_gap S q s n K t hk ho po (fun p hp => (prime p hp).two_le)
      qle shape pq ps miss
    apply gap.trans
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    rw [prod_filter, prod_disjSum, ← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    change (if q p ≤ t then s p else if p ≤ t then p else 1) ≤
      (if p ≤ t then p else 1) * (if q p ≤ t then q p else 1)
    by_cases hq : q p ≤ t
    · simpa [hq, (qle p hp).trans hq] using (shape p hp).2.2
    · simp [hq])
  rw [prod_disjSum, card_disjSum] at bound
  change (2*S.card+1) * ((∏ p ∈ S, p) * (∏ p ∈ S, q p)) ≤ _ at bound
  rw [pq] at bound
  exact bound

-- The j-th odd integer above one is 2j+1. Squaring the product allows
-- a linear upper bound in the number of distinct primes.
lemma odd_product_bound (S : Finset ℕ) (h : ∀ p ∈ S, 3 ≤ p ∧ Odd p) :
    3 * (∏ p ∈ S, p)^2 ≤ (4*S.card+3) * (∏ p ∈ S, (p-1))^2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S mx ih =>
    have hp := h p (mem_insert_self p S)
    have hs := fun i (hi : i ∈ S) => h i (mem_insert_of_mem hi)
    have pn : p ∉ S := fun hm => (mx p hm).false
    have sub : S ⊆ (range ((p-3)/2)).image (fun i => 2*i+3) := by
      intro q hq
      obtain ⟨h3,j,hj⟩ := hs q hq
      obtain ⟨i,hi⟩ := hp.2
      have lt := mx q hq
      exact mem_image.mpr ⟨j-1,mem_range.mpr (by omega), by omega⟩
    have c := (card_le_card sub).trans card_image_le
    rw [card_range] at c
    have z : 2*S.card+3 ≤ p := by omega
    have aux : (4*S.card+3)*p^2 ≤ (4*(S.card+1)+3)*(p-1)^2 := by
      have h1 := Nat.sub_add_cancel (show 1 ≤ p by omega)
      have h2 : 2*S.card+2 ≤ p-1 := by omega
      conv_lhs => rw [←h1]
      nlinarith [Nat.mul_le_mul_right (p-1) h2]
    rw [prod_insert pn,prod_insert pn,card_insert_of_notMem pn,mul_pow,mul_pow]
    calc
      _ = p^2 * (3 * (∏ i ∈ S, i)^2) := by ring
      _ ≤ p^2 * ((4*S.card+3) * (∏ i ∈ S, (i-1))^2) := Nat.mul_le_mul_left _ (ih hs)
      _ = ((4*S.card+3)*p^2) * (∏ i ∈ S, (i-1))^2 := by ring
      _ ≤ _ := by rw [←mul_assoc (4*(S.card+1)+3)]; exact Nat.mul_le_mul_right _ aux

lemma support_lower {n k : ℕ} (hn : 1 < n) (ho : Odd n)
    (eq : sigma 1 n = 2^k*n) :
    3 * 4^k < 4*n.primeFactors.card + 3 := by
  have h (p) (hp : p ∈ n.primeFactors) : 3 ≤ p ∧ Odd p := by
    have := (prime_of_mem_primeFactors hp).two_le
    have hh := Odd.of_dvd_nat ho (dvd_of_mem_primeFactors hp)
    exact ⟨by obtain ⟨j,hj⟩ := hh; omega, hh⟩
  have b := odd_product_bound _ h
  have r := radical_bound hn eq
  have l := (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left r (by decide : 2 ≠ 0))
    (by decide : 0 < 3)).trans_le b
  rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_assoc] at l
  exact Nat.lt_of_mul_lt_mul_right l

-- A geometric sum of length three has a prime divisor that is 1 modulo 3.
lemma square_input {p : ℕ} (hp : 3 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q%3 = 1 ∧ q ∣ 1+p+p^2 := by
  have nd : ¬ 9 ∣ 1+p+p^2 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod 1 p, Nat.pow_mod]
    have h := Nat.mod_lt p (by decide : 0 < 9)
    interval_cases p % 9 <;> decide
  obtain ⟨q,hq,d,ne⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ 1+p+p^2 ∧ q ≠ 3 := by
    by_cases h : 3 ∣ 1+p+p^2
    · obtain ⟨a,ha⟩ := h
      obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
      refine ⟨q,hq,ha.symm ▸ dvd_mul_of_dvd_right d 3, ?_⟩
      rintro rfl
      rw [ha] at nd
      exact nd (Nat.mul_dvd_mul_left _ d)
    · obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show 1+p+p^2 ≠ 1 by omega)
      exact ⟨q,hq,d,fun e => h (e ▸ d)⟩
  refine ⟨q,hq,?_,d⟩
  let : Fact q.Prime := ⟨hq⟩
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr d
  push_cast at z
  have a : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at z
  have b : (p : ZMod q) ≠ 1 := by
    intro h
    have v : ((3:ℕ) : ZMod q) = 0 := by
      rw [h] at z
      norm_num at z ⊢
      exact z
    exact ne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff _ _).mp v))
  have c : (p : ZMod q)^3 = 1 := by
    linear_combination ((p : ZMod q)-1) * z
  have u : orderOf (p : ZMod q) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr c
  have v : orderOf (p : ZMod q) ∣ q-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one a)
  have o := (Nat.dvd_prime Nat.prime_three).mp u
  have e := o.resolve_left (mt orderOf_eq_one_iff.mp b)
  rw [e] at v
  have := hq.two_le
  omega

lemma val_balance {n k : ℕ} (hn : 1 < n) (eq : sigma 1 n = 2^k*n)
    (q : ℕ) (hq : q ≠ 2) :
    ∑ p ∈ n.primeFactors, (∑ i ∈ range (n.factorization p+1), p^i).factorization q =
      n.factorization q := by
  let g := fun p => ∑ i ∈ range (n.factorization p+1), p^i
  have nz (p) (_ : p ∈ n.primeFactors) : g p ≠ 0 := by
    unfold g
    rw [geom_rec]
    omega
  have sg : (∏ p ∈ n.primeFactors, g p) = 2^k*n := by
    rw [←eq, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega : n ≠ 0)]
    simp [g]
  change (∑ p ∈ n.primeFactors, (g p).factorization q) = _
  rw [← Nat.factorization_prod_apply nz, sg, Nat.factorization_mul (by positivity) (by omega),
    Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq, zero_add]

/- Each exponent two requires one prime factor that is 1 modulo 3.
   Each such prime occurring to exponent two in n also contributes a
   factor 3 to sigma(n). Count with multiplicities on both sides. -/
lemma square_budget {n k : ℕ} (hn : 1 < n) (ho : Odd n) (eq : sigma 1 n = 2^k*n) :
    n.primeFactors.card ≤ 2 * n.factorization 3 +
      ∑ p ∈ n.primeFactors, if n.factorization p = 2 then 0 else n.factorization p + 1 := by
  let S := n.primeFactors
  let g := fun p => ∑ i ∈ range (n.factorization p + 1), p^i
  let T := S.filter (fun q => q%3 = 1)
  let u := fun p => if n.factorization p = 2 then 1 else 0
  let v := fun p => if p%3 = 1 then n.factorization p else 0
  let w := fun p => if n.factorization p = 2 then 0 else n.factorization p+1
  have nz (p) : g p ≠ 0 := by unfold g; rw [geom_rec]; omega
  have two (p) (h : n.factorization p = 2) : g p = 1+p+p^2 := by
    simp [g,h,Finset.sum_range_succ]
  have give (p) (hp : p ∈ S) : u p ≤ ∑ q ∈ T, (g p).factorization q := by
    unfold u
    split_ifs with e
    · have := (prime_of_mem_primeFactors hp).two_le
      obtain ⟨j,hj⟩ := Odd.of_dvd_nat ho (dvd_of_mem_primeFactors hp)
      obtain ⟨q,hq,h3,d⟩ := square_input (show 3 ≤ p by omega)
      rw [← two p e] at d
      have pv := hq.factorization_pos_of_dvd (nz p) d
      have l := Finset.single_le_sum (f:=fun i => (g i).factorization q)
        (fun _ _ => Nat.zero_le _) hp
      have bal : ∑ i ∈ S, (g i).factorization q = n.factorization q :=
        val_balance hn eq q (by omega)
      rw [bal] at l
      have qm : q ∈ S := Finsupp.mem_support_iff.mpr (pv.trans_le l).ne'
      have qt : q ∈ T := mem_filter.mpr ⟨qm,h3⟩
      exact pv.trans_le (single_le_sum (f:=fun i => (g p).factorization i)
        (fun _ _ => Nat.zero_le _) qt)
    · exact Nat.zero_le _
  have uv : (∑ p ∈ S, u p) ≤ ∑ q ∈ S, v q := by
    apply (Finset.sum_le_sum give).trans
    rw [sum_comm]
    unfold v
    rw [←sum_filter]
    apply le_of_eq
    apply sum_congr rfl
    intro q hq
    have h3 := (mem_filter.mp hq).2
    exact val_balance hn eq q (by omega)
  have all (p) (hp : p ∈ S) :
      1 + v p ≤ u p + (2 * (g p).factorization 3 + w p) := by
    by_cases e : n.factorization p = 2
    · by_cases h : p%3 = 1
      · have d : 3 ∣ g p := by
          rw [two p e,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod 1 p,Nat.pow_mod,h]
        have := Nat.prime_three.factorization_pos_of_dvd (nz p) d
        simp [v,u,w,h,e]
        omega
      · simp [v,u,h,e]
    · unfold u v w
      split_ifs <;> omega
  have l := Finset.sum_le_sum all
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ←Finset.mul_sum] at l
  have bal : ∑ i ∈ S, (g i).factorization 3 = n.factorization 3 := val_balance hn eq 3 (by decide)
  change S.card ≤ 2*n.factorization 3 + ∑ p ∈ S, w p
  omega

lemma small_budget {n k : ℕ} (hn : 1 < n) (ho : Odd n) (eq : sigma 1 n = 2^k*n)
    (small : ∀ p ∈ n.primeFactors, n.factorization p ≤ 2) :
    n.primeFactors.card ≤ 2*n.factorization 3 + 2*k := by
  apply (square_budget hn ho eq).trans
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.mul_le_mul_left 2 (odd_count_bound hn ho eq))
  rw [← Nat.cast_id (n.primeFactors.filter (fun p => Odd (n.factorization p))).card,
    ← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have e := small p hp
  have ep := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hp))
  simp only [Nat.odd_iff]
  split_ifs <;> omega

/- The two counts exclude cubefree inputs for k at least two. For k = 1,
   the chain from 3 forces a third distinct square contributing to the
   3-adic valuation, independent of which prime has exponent one. -/
lemma forced_high {n k : ℕ} (hn : 1 < n) (ho : Odd n) (hk : 0 < k)
    (eq : sigma 1 n = 2^k*n) :
    ∃ p ∈ n.primeFactors, 3 ≤ n.factorization p := by
  by_contra! hs
  have small := fun p (hp : p ∈ n.primeFactors) => Nat.le_of_lt_succ (hs p hp)
  have ub := small_budget hn ho eq small
  have lb := support_lower hn ho eq
  have mem (p) (h : 0 < n.factorization p) : p ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr h.ne'
  have e3 : n.factorization 3 ≤ 2 := by
    by_cases h : 0 < n.factorization 3
    · exact small 3 (mem 3 h)
    · omega
  have hk1 : k = 1 := by
    by_contra! h
    have hlarge (a : ℕ) : 8*(a+2)+19 ≤ 3*4^(a+2) := by
      induction a with
      | zero => decide
      | succ a ih =>
        rw [show a.succ+2 = a+2+1 by omega, pow_succ]
        omega
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    have h' := hlarge a
    rw [add_comm a 2, ← ha] at h'
    omega
  subst k
  norm_num at lb eq
  let g := fun p => ∑ i ∈ range (n.factorization p+1), p^i
  have sg : (∏ p ∈ n.primeFactors, g p) = 2*n := by
    rw [←eq,sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega : n ≠ 0)]
    simp [g]
  have dg (p e) (h : n.factorization p = e) (ep : 0 < e) :
      (∑ i ∈ range (e+1), p^i) ∣ 2*n := by
    rw [←sg, ←h]
    exact Finset.dvd_prod_of_mem g (mem p (h.symm ▸ ep))
  have casesp (p) (h : 0 < n.factorization p) :
      n.factorization p = 2 ∨ (n.factorization p = 1 ∧ ¬ 4 ∣ p+1) := by
    have := small p (mem p h)
    by_cases h2 : n.factorization p = 2
    · exact Or.inl h2
    have hp : n.factorization p = 1 := by omega
    refine Or.inr ⟨hp, fun d => ?_⟩
    have u : p+1 ∣ 2*n := by simpa [sum_range_succ,add_comm] using dg p 1 hp (by decide)
    have : 2 ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (d.trans u)
    obtain ⟨z,hz⟩ := ho
    omega
  have force (p e q) (he : n.factorization p = e)
      (hc : 0 < e ∧ q.Prime ∧ q ≠ 2 ∧ q ∣ (∑ i ∈ range (e+1), p^i)) :
      n.factorization q = 2 ∨ (n.factorization q = 1 ∧ ¬ 4 ∣ q+1) := by
    obtain ⟨pe,qp,q2,d⟩ := hc
    have qd := (qp.dvd_mul.mp (d.trans (dg p e he pe))).resolve_left
      (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))
    exact casesp q (qp.factorization_pos_of_dvd (by omega) qd)
  have triple (a b c : ℕ) (ea : n.factorization a = 2) (eb : n.factorization b = 2)
      (ec : n.factorization c = 2)
      (hc : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a%3=1 ∧ b%3=1 ∧ c%3=1) : False := by
    obtain ⟨ab,ac,bc,ha,hb,hc⟩ := hc
    have sub : ({a,b,c} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> exact mem _ (by omega)
    have ge (p) (e : n.factorization p = 2) (h : p%3=1) : 0 < (g p).factorization 3 := by
      apply Nat.prime_three.factorization_pos_of_dvd
      · unfold g; rw [geom_rec]; omega
      · have hh : g p = 1+p+p^2 := by simp [g,e,sum_range_succ]
        rw [hh,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod 1 p,Nat.pow_mod,h]
    have l := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => (g p).factorization 3)
      sub (fun _ _ _ => Nat.zero_le _)
    have bal : ∑ p ∈ n.primeFactors, (g p).factorization 3 = n.factorization 3 :=
      val_balance hn (k:=1) (by simpa using eq) 3 (by decide)
    rw [bal, sum_insert (by simp [ab,ac]), sum_insert (by simp [bc]), sum_singleton] at l
    have va := ge a ea ha
    have vb := ge b eb hb
    have vc := ge c ec hc
    omega
  have h3 := casesp 3 (by omega)
  have e : n.factorization 3 = 2 := by omega
  rcases force 3 2 13 e (by decide) with u|⟨u,_⟩
  · rcases force 13 2 61 u (by decide) with v|⟨v,_⟩
    · rcases force 61 2 97 v (by decide) with w|⟨w,_⟩
      · exact triple 13 61 97 u v w (by decide)
      · have z := force 97 1 7 w (by decide)
        exact triple 13 61 7 u v (by omega) (by decide)
    · have z := force 61 1 31 v (by decide)
      have y : n.factorization 31 = 2 := by omega
      have x := force 31 2 331 y (by norm_num [Finset.sum_range_succ])
      exact triple 13 31 331 u y (by omega) (by decide)
  · have z := force 13 1 7 u (by decide)
    have y : n.factorization 7 = 2 := by omega
    have x := force 7 2 19 y (by decide)
    have w : n.factorization 19 = 2 := by omega
    have v := force 19 2 127 w (by decide)
    exact triple 7 19 127 y w (by omega) (by decide)

-- If e = 2j, the gap factors as (p^j+1) times a sum of length j.
lemma half_step {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) :
    let t := p^j
    let x := p^(j+j)
    let y := ∑ i ∈ range (j+j+1), p^i
    let d := y-x
    t^2 = x ∧ t+1 ∣ d ∧ p+1 ≤ d/(t+1) ∧ d/(t+1) ∣ t-1 ∧ p ∣ t := by
  let h := ∑ i ∈ range j, p^i
  let t := p^j
  let y := ∑ i ∈ range (j+j+1), p^i
  have hy : y-p^(j+j) = (t+1)*h := by
    unfold y t h
    rw [sum_range_succ, Nat.add_sub_cancel, sum_range_add]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    ring
  have hh : p+1 ≤ h := by
    have u : (∑ i ∈ range 2, p^i) ≤ h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hj) (fun _ _ _ => Nat.zero_le _)
    simpa [sum_range_succ, add_comm] using u
  have hd : h ∣ t-1 := by
    have a := geom_sum_mul_add (p-1) j
    rw [Nat.sub_add_cancel hp.one_lt.le] at a
    exact ⟨p-1,by unfold t h; omega⟩
  change t^2 = p^(j+j) ∧ t+1 ∣ y-p^(j+j) ∧ p+1 ≤ (y-p^(j+j))/(t+1) ∧
    (y-p^(j+j))/(t+1) ∣ t-1 ∧ p ∣ t
  rw [hy, Nat.mul_div_cancel_left _ (by omega : 0 < t+1)]
  exact ⟨by rw [pow_add, sq],dvd_mul_right _ _,hh,hd,dvd_pow_self _ (by omega)⟩

lemma cofactor_data {n k p : ℕ} (hn : 1 < n) (ho : Odd n) (eq : sigma 1 n = 2^k*n)
    (hp : p ∈ n.primeFactors) (he : Even (n.factorization p)) :
    let e := n.factorization p
    let m := n / p^e
    let a := sigma 1 m / 2^(sigma 1 m).factorization 2
    let g := a.gcd m
    let x := a/g
    let y := m/g
    let r := n.primeFactors.card
    Odd m ∧ ¬p ∣ m ∧ m.primeFactors.card + 1 = r ∧ (sigma 1 m).factorization 2 = k ∧
    x = p^e ∧ y = ∑ i ∈ range (e+1), p^i ∧
    (2*r+1) * (((∏ q ∈ m.primeFactors, q) * m) * (p*x)) ≤ (2*r+1)^(2^(r+r)) ∧
    (∀ q ∈ m.primeFactors, q ≠ p ∧ q ∈ n.primeFactors ∧ m.factorization q = n.factorization q) ∧
    (∀ q ∈ n.primeFactors, q ≠ p → q ∈ m.primeFactors) := by
  intro e m a g x y r
  have hpp := prime_of_mem_primeFactors hp
  have fac : p^e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm : Odd m := Odd.of_dvd_nat ho (fac ▸ dvd_mul_left m (p^e))
  have erased : m.factorization = Finsupp.erase p n.factorization :=
    Nat.factorization_ordCompl n p
  have supp : m.primeFactors = n.primeFactors.erase p := by
    rw [← Nat.support_factorization,erased,Finsupp.support_erase,Nat.support_factorization]
  obtain ⟨hv,hg,hx,hy⟩ := erase_power hn ho hp he eq
  have xp : x = p^e := Nat.div_eq_of_eq_mul_right hg hx
  have yp : y = ∑ i ∈ range (e+1), p^i := Nat.div_eq_of_eq_mul_right hg hy
  refine ⟨hm,Nat.not_dvd_ordCompl hpp (by omega : n ≠ 0),by rw [supp,card_erase_add_one hp],
    hv,xp,yp,?_,?_,?_⟩
  · have u := finite_bound hn ho (by positivity : 0 < 2^k) eq
    have hprod : (∏ q ∈ m.primeFactors, q)*p = ∏ q ∈ n.primeFactors, q := by
      rw [supp]; exact prod_erase_mul _ (fun q => q) hp
    have hh : ((∏ q ∈ m.primeFactors, q) * m) * (p*x) = (∏ q ∈ n.primeFactors, q)*n := by
      rw [xp, ← hprod, ← fac]
      ac_rfl
    rw [hh]
    exact u
  · intro q hq
    rw [supp,mem_erase] at hq
    exact ⟨hq.1, hq.2, by rw [erased, Finsupp.erase_ne hq.1]⟩
  · intro q hq ne
    rw [supp]
    exact mem_erase.mpr ⟨ne,hq⟩

-- If p is 1 modulo q, the length must be divisible by q. Otherwise
-- the nontrivial order of p divides both q-1 and the length.
lemma length_test {p e q : ℕ} (hq : q.Prime)
    (dv : q ∣ ∑ i ∈ range (e+1), p^i) :
    q ∣ e+1 ∨ 1 < Nat.gcd (q-1) (e+1) := by
  let : Fact q.Prime := ⟨hq⟩
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr dv
  push_cast at z
  by_cases h1 : (p : ZMod q) = 1
  · left
    simp only [h1,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at z
    exact (ZMod.natCast_eq_zero_iff _ q).mp z
  right
  have ge : (p : ZMod q)^(e+1) = 1 := by
    have gg := geom_sum_mul (p : ZMod q) (e+1)
    rw [z,zero_mul] at gg
    exact sub_eq_zero.mp gg.symm
  have nz : (p : ZMod q) ≠ 0 := by intro h; simp [h] at ge
  have u : orderOf (p : ZMod q) ∣ e+1 := orderOf_dvd_iff_pow_eq_one.mpr ge
  have v : orderOf (p : ZMod q) ∣ q-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)
  have epos := Nat.pos_of_dvd_of_pos u (Nat.succ_pos _)
  have ne := mt orderOf_eq_one_iff.mp h1
  exact lt_of_lt_of_le (by omega : 1 < orderOf (p : ZMod q))
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos e)) (Nat.dvd_gcd v u))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353638.main := by
  intro sq_case high_case n hn
  by_cases oddn : Odd n
  · have modn := Nat.odd_iff.mp oddn
    have neq : A064989 (sigma 1 n) ≠ A064989 n := by
      intro e
      obtain ⟨k,hk,eq⟩ := dyadic_of_equality hn oddn e
      have low := support_lower hn oddn eq
      by_cases hs : ∃ q ∈ n.primeFactors, n.factorization q = 2
      · let T := n.primeFactors.filter (fun q => n.factorization q = 2)
        have nt : T.Nonempty := by
          obtain ⟨q,hq,e⟩ := hs
          exact ⟨q, mem_filter.mpr ⟨hq,e⟩⟩
        let p := T.max' nt
        have pm : p ∈ T := max'_mem _ _
        obtain ⟨hp,ep⟩ := mem_filter.mp pm
        have pp := prime_of_mem_primeFactors hp
        have po := Odd.of_dvd_nat oddn (dvd_of_mem_primeFactors hp)
        have ne : p ≠ 2 := by obtain ⟨u,hu⟩ := po; omega
        let m := n / p^n.factorization p
        let a := sigma 1 m / 2^(sigma 1 m).factorization 2
        let g := a.gcd m
        let x := a/g
        let y := m/g
        have he : Even (n.factorization p) := by rw [ep]; decide
        obtain ⟨om,nd,cr,hv,hx,hy,bound,fw,bw⟩ := cofactor_data hn oddn eq hp he
        change x = p^n.factorization p at hx
        change y = ∑ i ∈ range (n.factorization p+1), p^i at hy
        rw [ep] at hx hy
        have ye : y = 1+p+p^2 := by simp [hy,sum_range_succ]
        have lt : x < y := by omega
        have pd : y-x-1 = p := by omega
        have high : ∃ q ∈ m.primeFactors, 3 ≤ m.factorization q := by
          obtain ⟨q,hq,eq3⟩ := forced_high hn oddn hk eq
          have diff : q ≠ p := by intro h; subst q; omega
          have qm := bw q hq diff
          exact ⟨q,qm,by rw [(fw q qm).2.2]; exact eq3⟩
        have largest (q) (hq : q ∈ m.primeFactors) (e : m.factorization q = 2) : q < p := by
          obtain ⟨diff,qn,ef⟩ := fw q hq
          have qt : q ∈ T := mem_filter.mpr ⟨qn,ef.symm.trans e⟩
          exact lt_of_le_of_ne (Finset.le_max' T q qt) diff
        have h := sq_case n.primeFactors.card m om cr
          (hv.symm ▸ hk) (by rw [hv]; exact low) lt
        change (y-x-1).Prime → y-x-1 ≠ 2 → ¬(y-x-1) ∣ m → _ at h
        rw [pd] at h
        have sieve (q) (hq : q ∈ y.primeFactors) : q = 3 ∨ q%3 = 1 := by
          have qp := prime_of_mem_primeFactors hq
          have qd := dvd_of_mem_primeFactors hq
          rw [hy] at qd
          rcases length_test qp qd with d|d
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp d)
          · have div := Nat.gcd_dvd_right (q-1) 3
            have ge := ((Nat.dvd_prime Nat.prime_three).mp div).resolve_left (ne_of_gt d)
            have l := Nat.gcd_dvd_left (q-1) 3
            rw [ge] at l
            have := qp.two_le
            right
            omega
        exact h pp ne nd high largest bound sieve hx
      · push Not at hs
        let T := n.primeFactors.filter (fun q => Even (n.factorization q))
        have nt : T.Nonempty := by
          obtain ⟨q,hq,e⟩ := even_exponent hn oddn eq
          exact ⟨q,mem_filter.mpr ⟨hq,e⟩⟩
        let p := T.max' nt
        have pm : p ∈ T := max'_mem _ _
        obtain ⟨hp,he⟩ := mem_filter.mp pm
        have pp := prime_of_mem_primeFactors hp
        have po := Odd.of_dvd_nat oddn (dvd_of_mem_primeFactors hp)
        have ne : p ≠ 2 := by obtain ⟨u,hu⟩ := po; omega
        let m := n / p^n.factorization p
        let a := sigma 1 m / 2^(sigma 1 m).factorization 2
        let g := a.gcd m
        let x := a/g
        let y := m/g
        obtain ⟨om,nd,cr,hv,hx,hy,bound,fw,_⟩ := cofactor_data hn oddn eq hp he
        change x = p^n.factorization p at hx
        change y = ∑ i ∈ range (n.factorization p+1), p^i at hy
        have ep := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (show p ∈ n.factorization.support from hp))
        have recp : x < y ∧ y-1 = (y-x)*p ∧ (y-1)/(y-x) = p := by
          rw [hx,hy]; exact recover ep
        have largest (q) (hq : q ∈ m.primeFactors) :
            m.factorization q ≠ 2 ∧ (Even (m.factorization q) → q < p) := by
          obtain ⟨diff,qn,ef⟩ := fw q hq
          rw [ef]
          refine ⟨hs q qn,fun h => ?_⟩
          have qt : q ∈ T := mem_filter.mpr ⟨qn,h⟩
          exact lt_of_le_of_ne (Finset.le_max' T q qt) diff
        obtain ⟨j,hj⟩ := he
        have ej : 2 ≤ j := by have := hs p hp; omega
        have t : Nat.sqrt x = p^j := by
          rw [hx,hj,pow_add,Nat.sqrt_eq]
        have prop : (Nat.sqrt x)^2 = x ∧ Nat.sqrt x+1 ∣ y-x ∧
            p+1 ≤ (y-x)/(Nat.sqrt x+1) ∧ (y-x)/(Nat.sqrt x+1) ∣ Nat.sqrt x-1 ∧ p ∣ Nat.sqrt x := by
          rw [t,hx,hy,hj]
          exact half_step pp ej
        obtain ⟨sqx,hd,hl,hm,ht⟩ := prop
        have h := high_case n.primeFactors.card m om cr
          (hv.symm ▸ hk) (by rw [hv]; exact low) recp.1
        change ((y-1)/(y-x)).Prime → (y-1)/(y-x) ≠ 2 → ¬((y-1)/(y-x)) ∣ m → _ at h
        rw [recp.2.2] at h
        have sieve (q) (hq : q ∈ y.primeFactors) :
            q ∣ 2*(Nat.sqrt x).factorization p+1 ∨
            1 < Nat.gcd (q-1) (2*(Nat.sqrt x).factorization p+1) := by
          have qd := dvd_of_mem_primeFactors hq
          rw [hy] at qd
          rw [t, Nat.factorization_pow_self pp, two_mul, ← hj]
          exact length_test (prime_of_mem_primeFactors hq) qd
        exact h pp ne nd largest bound ⟨p,recp.2.1⟩ sqx hd hl hm ht sieve
          (by rw [t,Nat.factorization_pow_self pp])
    rcases lt_or_gt_of_ne neq with h|h
    · simp [a,b,oddn,modn,h,not_lt_of_gt h]
    · simp [a,b,oddn,modn,h,not_lt_of_gt h]
  · have modn : n%2=0 := by rw [Nat.odd_iff] at oddn; omega
    simp [a,b,oddn,modn]

end OMA.R_oeis_a353638_R2
