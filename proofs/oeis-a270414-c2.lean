import OMAStatements.S_oeis_a270414_c2

open OMA.S_oeis_a270414_c2 Nat Finset
open ArithmeticFunction hiding sigma

private lemma lower {n : ℕ} (hn : 0 < n) : n ≤ sigma n :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩)

private lemma pp {n : ℕ} (h : (sigma n).Prime) : IsPrimePow n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
  | zero => simp [sigma] at h; have := h.two_le; omega
  | one => simp [sigma] at h; have := h.two_le; omega
  | coprime a b ha hb hab _ _ =>
    have e : sigma (a*b) = sigma a * sigma b := by
      simpa only [sigma, sigma_one_apply] using
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hab
    rw [e] at h
    have hx := lower (show 0 < a by omega)
    have hy := lower (show 0 < b by omega)
    rcases h.eq_one_or_self_of_dvd _ (dvd_mul_right (sigma a) (sigma b)) with h1|h1
    · omega
    · nlinarith

private lemma twoPower {n : ℕ} (h : (sigma n).Prime) (he : Even n) :
    ∃ k : ℕ, n = 2^k := by
  obtain ⟨p,k,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp (pp h)
  have hd := prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp he)
  exact ⟨k, by rw [(prime_dvd_prime_iff_eq prime_two hp).mp hd]⟩

private lemma squareOdd {n : ℕ} (h : (sigma n).Prime) (ho : Odd n) (hn : 2 < n) :
    ∃ x : ℕ, Odd x ∧ n = x^2 := by
  have hs := h.odd_of_ne_two (ne_of_gt (hn.trans_le (lower (by omega))))
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (pp h)
  have op := hp.odd_of_ne_two (by
    intro e
    subst p
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (dvd_pow_self _ hk.ne')))
  unfold sigma at hs
  rw [← sigma_one_apply, sigma_one_apply_prime_pow hp, odd_sum_iff_odd_card_odd,
      filter_true_of_mem (fun i _ => op.pow), card_range, Nat.odd_iff] at hs
  obtain ⟨j,rfl⟩ := Nat.even_iff.mpr (show k % 2 = 0 by omega)
  exact ⟨p^j,op.pow, by rw [pow_add, sq]⟩

/- 奇数 d 的欧拉函数若为 2 的幂，则 d 是若干互异费马素数之积。归纳中同时记录最大因子和整除上界。 -/
private lemma structureOdd {d k : ℕ} (hd : 1 < d) (ho : Odd d) (ht : d.totient ∣ 2^k) :
    ∃ i : ℕ, (fermatNumber i).Prime ∧ fermatNumber i ∣ d ∧
      d ∣ ∏ j ∈ range (i+1), fermatNumber j := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p n hp hn =>
    have pn := hp.two_le
    have hne : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (dvd_pow_self _ hn.ne'))
    rw [totient_prime_pow hp hn] at ht
    have hn1 : n = 1 := by
      by_contra hn1
      have hpd : p ∣ 2^k := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self p (show n-1 ≠ 0 by omega)) _) ht
      exact hne ((prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow hpd))
    obtain ⟨a,_,ha⟩ := (dvd_prime_pow prime_two).mp (dvd_trans (dvd_mul_left _ _) ht)
    have ep : 2^a + 1 = p := by omega
    obtain ⟨i,rfl⟩ := pow_of_pow_add_prime (by decide : 1 < (2:ℕ)) (by rintro rfl; simp at ep; omega)
      (ep.symm ▸ hp : (2^a+1).Prime)
    change fermatNumber i = p at ep
    rw [hn1,pow_one,← ep]
    exact ⟨i,ep.symm ▸ hp,dvd_refl _,dvd_prod_of_mem _ (mem_range.mpr (by omega))⟩
  | coprime a b ha hb hab ia ib =>
    rw [totient_mul hab] at ht
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
    obtain ⟨i,hi,di,ui⟩ := ia ha oa (dvd_trans (dvd_mul_right _ _) ht)
    obtain ⟨j,hj,dj,uj⟩ := ib hb ob (dvd_trans (dvd_mul_left _ _) ht)
    rcases le_total i j with hij|hji
    · exact ⟨j,hj,dvd_mul_of_dvd_right dj _,hab.mul_dvd_of_dvd_of_dvd
        (ui.trans (prod_dvd_prod_of_subset _ _ _ (range_mono (by omega)))) uj⟩
    · exact ⟨i,hi,dvd_mul_of_dvd_left di _,hab.mul_dvd_of_dvd_of_dvd ui
        (uj.trans (prod_dvd_prod_of_subset _ _ _ (range_mono (by omega))))⟩

private lemma factorOdd {d k : ℕ} (hd : 1 < d) (ho : Odd d) (ht : d.totient ∣ 2^k) :
    ∃ i b : ℕ, (fermatNumber i).Prime ∧ d = fermatNumber i * b ∧
      b ∣ fermatNumber i - 2 := by
  obtain ⟨i,hi,⟨b,rfl⟩,hu⟩ := structureOdd hd ho ht
  rw [prod_range_succ,prod_fermatNumber,mul_comm (fermatNumber i - 2)] at hu
  exact ⟨i,b,hi,rfl,Nat.dvd_of_mul_dvd_mul_left hi.pos hu⟩

/- 若 m 为奇数，最大费马素因子 f 满足 f - 1 ∣ m - 1，故余因子 b ≡ 1 (mod f - 1)。 -/
private lemma oddCase {m k : ℕ} (hm : 2 < m) (ho : Odd m)
    (ht : m.totient ∣ 2^k) (hs : (sigma (m-1)).Prime) : m.Prime := by
  obtain ⟨i,b,hi,em,hb⟩ := factorOdd (by omega : 1 < m) ho ht
  have hf := three_le_fermatNumber i
  have ub := Nat.le_of_dvd (by omega : 0 < fermatNumber i - 2) hb
  obtain ⟨j,hj⟩ := twoPower hs (Nat.even_iff.mpr (by rw [Nat.odd_iff] at ho; omega))
  have le : fermatNumber i ≤ m := Nat.le_of_dvd (by omega) ⟨b,em⟩
  have hle : 2^i ≤ j := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    unfold fermatNumber at le
    omega
  have hdiv : fermatNumber i - 1 ∣ m-1 := by
    rw [hj,fermatNumber,Nat.add_sub_cancel]
    exact pow_dvd_pow 2 hle
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro e; simp [e] at em; omega)
  have ed : m-1 = (fermatNumber i-1)*b + (b-1) := by
    rw [Nat.sub_mul,one_mul]
    have : b ≤ fermatNumber i*b := by nlinarith
    omega
  rw [ed] at hdiv
  have db := (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hdiv
  have eb : b = 1 := by
    by_contra h
    have := Nat.le_of_dvd (by omega : 0 < b-1) db
    omega
  rw [em,eb,mul_one]
  exact hi

/- 取带符号的平方根 z，使 f ∣ x - z。商为正奇数且小于 3，故 x = f + z。 -/
private lemma rootBound {f x z b : ℤ} (hf : 5 ≤ f) (hz : z^2+1=f)
    (hx : 0 ≤ x) (he : x^2+1=2*f*b) (hb : 1 ≤ b) (hu : b ≤ f-2)
    (hd : f ∣ x-z) (ox : Odd x) (oz : Even z) : x = f+z := by
  obtain ⟨q,hq⟩ := hd
  have h1 : 0 < x-z := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ f by omega)]
  have h2 : x < 2*f := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ f by omega)]
  have h3 : -f < z := by nlinarith [sq_nonneg (z+1)]
  have lq : 0 < q := by by_contra! h; nlinarith
  have uq : q < 3 := by by_contra! h; nlinarith
  obtain ⟨a,ha⟩ := ox
  obtain ⟨c,hc⟩ := oz
  interval_cases q <;> omega

/- 由 x = f + z 得 2b = f + 2z + 1。结合 b ∣ f - 2 可得 b ∣ 2z + 3，进而 b ∣ 5。 -/
private lemma small {f x z b : ℤ} (hf : 5 ≤ f) (hz : z^2+1=f)
    (hx : 0 ≤ x) (he : x^2+1=2*f*b) (hb : 1 ≤ b) (hu : b ≤ f-2)
    (hd : f ∣ x-z) (ox : Odd x) (oz : Even z) (db : b ∣ f-2) :
    2*f*b = 10 ∨ 2*f*b = 170 := by
  have ex := rootBound hf hz hx he hb hu hd ox oz
  have eb : 2*b = f+2*z+1 := by
    apply mul_left_cancel₀ (show f ≠ 0 by omega)
    rw [ex] at he
    nlinarith
  have d1 : b ∣ 2*z+3 := by
    rw [show 2*z+3 = 2*b-(f-2) by omega]
    exact dvd_sub (dvd_mul_left _ _) db
  have d5 : b ∣ (5 : ℤ) := by
    rw [show (5:ℤ) = 4*(f-2)-(2*z+3)*(2*z-3) by nlinarith]
    exact dvd_sub (dvd_mul_of_dvd_right db _) (dvd_mul_of_dvd_left d1 _)
  have b5 : b = 1 ∨ b = 5 := by
    have h : b.toNat ∣ 5 := by
      apply Int.natCast_dvd_natCast.mp
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ b)]
      exact d5
    have := (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ h
    omega
  rcases b5 with rfl|rfl
  · left
    have hzero : z*(z+2) = 0 := by nlinarith
    have : z = -2 := by rcases mul_eq_zero.mp hzero with h|h <;> omega
    subst z
    norm_num at hz
    omega
  · right
    have : (z-2)*(z+4) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h|h
    · have : z = 2 := by omega
      subst z
      norm_num at hz
      omega
    · have : z = -4 := by omega
      subst z
      norm_num at hz
      omega

private lemma roots {f x t b : ℕ} (hp : f.Prime) (hf : 5 ≤ f) (hz : t^2+1=f)
    (he : x^2+1=2*f*b) (hb : 1 ≤ b) (hu : b ≤ f-2)
    (ox : Odd x) (ot : Even t) (db : b ∣ f-2) :
    2*f*b = 10 ∨ 2*f*b = 170 := by
  have pf := Nat.prime_iff_prime_int.mp hp
  have e : (x:ℤ)^2+1=2*f*b := by exact_mod_cast he
  have z : (t:ℤ)^2+1=f := by exact_mod_cast hz
  have dv : (f:ℤ) ∣ ((x:ℤ)-t)*(x+t) :=
    ⟨2*(b:ℤ)-1,by nlinarith⟩
  have ud : (b:ℤ) ≤ (f:ℤ)-2 := by omega
  have dd : (b:ℤ) ∣ (f:ℤ)-2 := by
    have := Int.natCast_dvd_natCast.mpr db
    rwa [Int.natCast_sub (by omega : 2 ≤ f)] at this
  have o : Odd (x:ℤ) := by exact_mod_cast ox
  have a : Even (t:ℤ) := by exact_mod_cast ot
  rcases pf.dvd_or_dvd dv with d|d
  · exact_mod_cast small (by omega) z (by omega) e (by omega) ud d o a dd
  · rw [← sub_neg_eq_add] at d
    exact_mod_cast small (by omega) (show (-(t:ℤ))^2+1=f by simpa using z)
      (by omega) e (by omega) ud d o a.neg dd

private lemma evenCase {m k : ℕ} (hm : 2 < m) (ho : Even m)
    (ht : m.totient ∣ 2^k) (hs : (sigma (m-1)).Prime) : m = 10 := by
  obtain ⟨d,rfl⟩ := even_iff_two_dvd.mp ho
  obtain ⟨x,ox,ex⟩ := squareOdd hs (Nat.odd_iff.mpr (by omega)) (by omega)
  have oddD : Odd d := by
    obtain ⟨a,ha⟩ := ox
    exact ⟨a*a+a, by nlinarith [show 2*d = x^2+1 by omega]⟩
  rw [totient_two_mul_of_odd oddD] at ht
  obtain ⟨i,b,hi,ed,db⟩ := factorOdd (show 1 < d by omega) oddD ht
  have hf := three_le_fermatNumber i
  have ub := Nat.le_of_dvd (by omega : 0 < fermatNumber i - 2) db
  have bp : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega,mul_zero] at ed
    omega
  cases i with
  | zero =>
    norm_num [fermatNumber] at ub ed
    have : x^2 = 5 := by omega
    have : x ≤ 2 ∨ 3 ≤ x := by omega
    rcases this with h|h <;> nlinarith
  | succ i =>
    have ht2 : 2 ≤ 2^(2^i) := le_self_pow (by positivity) _
    have hz : (2^(2^i))^2 + 1 = fermatNumber (i+1) := by
      rw [fermatNumber,pow_succ 2 i,pow_mul]
    have eq : 2*d = 2*fermatNumber (i+1)*b := by rw [ed,mul_assoc]
    have r := roots hi (by nlinarith) hz (by omega : x^2+1=2*fermatNumber (i+1)*b)
      bp ub ox (even_iff_two_dvd.mpr (dvd_pow_self _ (by positivity))) db
    rcases r with h|h
    · omega
    · rw [show 2*d-1 = 13^2 by omega] at hs
      unfold sigma at hs
      rw [← sigma_one_apply,sigma_one_apply_prime_pow (by decide : Nat.Prime 13)] at hs
      norm_num [sum_range_succ] at hs

theorem OMA.solution : type_of% @OMA.S_oeis_a270414_c2.main := by
  intro m hm
  constructor
  · rintro ⟨hs,ht⟩
    by_cases h : m = 2
    · exact Or.inr ⟨h.symm ▸ prime_two,hs⟩
    have hm' : 2 < m := by omega
    obtain ⟨k,hk⟩ := twoPower ht (totient_even hm')
    rcases Nat.even_or_odd m with he|ho
    · exact Or.inl (evenCase hm' he (dvd_of_eq hk) hs)
    · exact Or.inr ⟨oddCase hm' ho (dvd_of_eq hk) hs,hs⟩
  · rintro (rfl|⟨hp,hs⟩)
    · decide
    · rw [totient_prime hp]
      exact ⟨hs,hs⟩
