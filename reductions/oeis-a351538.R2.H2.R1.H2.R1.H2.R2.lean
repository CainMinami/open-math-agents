import OMAReductions.R_oeis_a351538_R2_H2_R1_H2_R1

-- Credit: @retiredrats
-- Source: Antti Karttunen's conjecture in https://oeis.org/A351538
-- We extract the unique distinguished prime from the two valuation
-- conditions, and exploit several forced prime divisors of the divisor sum.

namespace OMA.R_oeis_a351538_R2_H2_R1_H2_R1_H2_R2

open OMA.S_oeis_a351538 Finset

lemma geom_mod {p m : ℕ} (hp : p % m = 1) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % m = n % m := by
  have hpm : p ≡ 1 [MOD m] := by
    change p % m = 1 % m
    calc p % m = p % m % m := (Nat.mod_mod p m).symm
      _ = 1 % m := congrArg (· % m) hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h : p ^ n ≡ 1 ^ n [MOD m] := hpm.pow n
    rw [one_pow] at h
    exact Nat.ModEq.add (show (∑ i ∈ range n, p ^ i) ≡ n [MOD m] from ih) h

lemma geom_pair (p a : ℕ) : p + 1 ∣ ∑ j ∈ range (a+a), p ^ j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+(a+1) = a+a+1+1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    exact dvd_add ih ⟨p^(a+a), by ring⟩

lemma distinguished {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Odd e)
    (h4 : ¬4 ∣ sigma (p^e)) (h3 : ¬3 ∣ sigma (p^e)) :
    p % 12 = 1 ∧ e % 4 = 1 ∧ e % 3 ≠ 2 := by
  unfold sigma at h4 h3
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h4 h3
  have hd : p+1 ∣ ∑ i ∈ range (e+1), p^i := by
    obtain ⟨a, ha⟩ := he
    rw [show e+1=(a+1)+(a+1) by omega]
    exact geom_pair _ _
  have h4' : ¬4 ∣ p+1 := fun h => h4 (h.trans hd)
  have h3' : ¬3 ∣ p+1 := fun h => h3 (h.trans hd)
  have hpo := Nat.odd_iff.mp ho
  have hp4 : p%4=1 := by omega
  have hn : ¬3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hp3 : p%3=1 := by omega
  rw [Nat.dvd_iff_mod_eq_zero,geom_mod hp4] at h4
  rw [Nat.dvd_iff_mod_eq_zero,geom_mod hp3] at h3
  have := Nat.odd_iff.mp he
  omega

lemma shape (n : ℕ) (ho : Odd n) (h4 : ¬4 ∣ sigma n) (h3 : ¬3 ∣ sigma n) :
    (Odd (sigma n) ∧ ∃ x : ℕ, n = x^2) ∨
    (Even (sigma n) ∧ ∃ p e x : ℕ, p.Prime ∧ p % 12 = 1 ∧
      e % 4 = 1 ∧ e % 3 ≠ 2 ∧ ¬p ∣ x ∧ n = p^e * x^2) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at ho
  | one =>
    exact Or.inl ⟨by norm_num [sigma, ArithmeticFunction.sigma_one_apply], 1, by simp⟩
  | prime_pow_mul r p e hp hnr he ih =>
    have hc : (p^e).Coprime r := (hp.coprime_iff_not_dvd.mpr hnr).pow_left e
    have hs : sigma (p^e * r) = sigma (p^e) * sigma r :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
    rw [hs] at h4 h3 ⊢
    obtain ⟨hpe, hr⟩ := Nat.odd_mul.mp ho
    have hpo := (Nat.odd_pow_iff he.ne').mp hpe
    have hind := ih hr (fun h => h4 (dvd_mul_of_dvd_right h _))
      (fun h => h3 (dvd_mul_of_dvd_right h _))
    have hg : sigma (p^e) % 2 = (e+1)%2 := by
      rw [sigma, ArithmeticFunction.sigma_one_apply_prime_pow hp]
      exact geom_mod (Nat.odd_iff.mp hpo) _
    rcases Nat.even_or_odd e with even | odd
    · have hso : Odd (sigma (p^e)) := Nat.odd_iff.mpr (by
        have := Nat.even_iff.mp even
        omega)
      obtain ⟨a, ea⟩ := even
      rcases hind with ⟨hro,x,hx⟩ | ⟨hre,q,b,x,hq,hq12,hb,hb',hnq,hx⟩
      · exact Or.inl ⟨hso.mul hro,p^a*x,by rw [ea,hx,pow_add]; ring⟩
      · have hpq : ¬q ∣ p := by
          intro h
          have e' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
          have hbpos : b ≠ 0 := by omega
          exact hnr (by rw [hx,← e']; exact dvd_mul_of_dvd_left (dvd_pow_self q hbpos) _)
        have hq' : ¬q ∣ p^a * x := fun h => (hq.dvd_mul.mp h).elim
          (fun u => hpq (hq.dvd_of_dvd_pow u)) hnq
        exact Or.inr ⟨hre.mul_left _,q,b,p^a*x,hq,hq12,hb,hb',hq',by rw [ea,hx,pow_add]; ring⟩
    · have hse : Even (sigma (p^e)) := Nat.even_iff.mpr (by
        have := Nat.odd_iff.mp odd
        omega)
      obtain ⟨p12,e4,e3⟩ := distinguished hp hpo odd
        (fun h => h4 (dvd_mul_of_dvd_left h _)) (fun h => h3 (dvd_mul_of_dvd_left h _))
      rcases hind with ⟨_,x,hx⟩ | ⟨hre,_⟩
      · have hn : ¬p ∣ x := by
          intro h
          exact hnr (by rw [hx, pow_two]; exact dvd_mul_of_dvd_left h _)
        exact Or.inr ⟨hse.mul_right _,p,e,x,hp,p12,e4,e3,hn,by rw [hx]⟩
      · exact (h4 (show 2*2 ∣ _ from Nat.mul_dvd_mul
          (even_iff_two_dvd.mp hse) (even_iff_two_dvd.mp hre))).elim

lemma extract {k : ℕ} (hk : InSeq k) :
    ∃ q e x : ℕ, q.Prime ∧ q % 12 = 1 ∧ e % 4 = 1 ∧ e % 3 ≠ 2 ∧
      Odd x ∧ ¬q ∣ x ∧ (k / 2).primeFactors.card ≤ 1 + x.primeFactors.card ∧
      ¬3 ∣ sigma (x^2) ∧
      k = 2 * (q^e * x^2) ∧ sigma k = 3 * (sigma (q^e) * sigma (x^2)) := by
  obtain ⟨hk4, hs4, hs3⟩ := hk
  let n := k / 2
  have kn : k = 2 * n := by unfold n; omega
  have hno : Odd n := Nat.odd_iff.mpr (by unfold n; omega)
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2 ∣ n by have := Nat.odd_iff.mp hno; omega)
  have ks : sigma k = 3 * sigma n := by
    conv_lhs => rw [kn]
    unfold sigma
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    rfl
  have h3 : ¬3 ∣ sigma n := by
    intro ht
    have h9 : 3^2 ∣ sigma k := by rw [ks, pow_two]; exact Nat.mul_dvd_mul_left 3 ht
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (show sigma k ≠ 0 by omega)).mp h9
    omega
  rcases shape n hno (by omega) h3 with ⟨h,_⟩ | ⟨_,q,e,x,hq,hq12,he,he3,hnq,hn⟩
  · have := Nat.odd_iff.mp h
    omega
  have hxo := (Nat.odd_pow_iff (show (2:ℕ) ≠ 0 by decide)).mp
    (Nat.odd_mul.mp (hn ▸ hno : Odd (q^e * x^2))).2
  have xs : sigma n = sigma (q^e) * sigma (x^2) := by
    rw [hn]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (((hq.coprime_iff_not_dvd.mpr hnq).pow_left e).pow_right 2)
  have x0 : x ≠ 0 := by have := Nat.odd_iff.mp hxo; omega
  have hc' : (k/2).primeFactors.card ≤ 1 + x.primeFactors.card := by
    change n.primeFactors.card ≤ 1 + x.primeFactors.card
    rw [hn,Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ x0),
      Nat.primeFactors_pow _ (show e ≠ 0 by omega),Nat.primeFactors_pow _ (by decide),
      hq.primeFactors]
    have hu := card_union_le ({q} : Finset ℕ) x.primeFactors
    rw [card_singleton] at hu
    omega
  refine ⟨q,e,x,hq,hq12,he,he3,hxo,hnq,hc',?_,kn.trans (congrArg (2 * ·) hn),by rw [ks,xs]⟩
  exact fun h => h3 (by rw [xs]; exact dvd_mul_of_dvd_right h _)

/-- For any consecutive primes a,b with b odd and b dividing the divisor sum,
vanishing of A351555 forces a or b into the prime support of k. -/
lemma neighbours {k a b : ℕ} (hk : InSeq k) (hz : A351555 k = 0)
    (ha : a.Prime) (hb : b.Prime) (hab : a < b) (hb2 : 2 < b)
    (hg : ∀ j : Fin b, a < j.val → ¬j.val.Prime)
    (hd : b ∣ sigma k) : a ∣ k ∨ b ∣ k := by
  by_cases h : b ∣ k
  · exact Or.inr h
  have h0 : sigma k ≠ 0 := by have := hk.2.1; omega
  have hv := Nat.factorization_eq_zero_of_not_dvd h
  have hv' := hb.factorization_pos_of_dvd h0 hd
  have shift : b ∣ A003961 k := by
    by_contra hns
    have hm : b ∈ (sigma k).primeFactors.filter (fun p =>
        p ≠ 2 ∧ ¬p ∣ A003961 k ∧ k.factorization p ≠ (sigma k).factorization p) :=
      mem_filter.mpr ⟨hb.mem_primeFactors hd h0,by omega,hns,by omega⟩
    exact (card_pos.mpr ⟨b,hm⟩).ne' hz
  unfold A003961 at shift
  rw [Finsupp.prod, Nat.support_factorization] at shift
  obtain ⟨r,hr,hpow⟩ := hb.prime.exists_mem_finset_dvd shift
  obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
  have beq := (Nat.prime_dvd_prime_iff_eq hb (Nat.prime_nth_prime _)).mp
    (hb.dvd_of_dvd_pow hpow)
  have hrb : r < b := by
    rw [beq]
    have h' := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr
      (Nat.lt_succ_self (Nat.count Nat.Prime r))
    simpa only [Nat.nth_count hrp] using h'
  have hra : a ≤ r := by
    rw [beq] at hab
    exact (Nat.le_nth_of_lt_nth_succ hab ha).trans_eq (Nat.nth_count hrp)
  have hle : r ≤ a := le_of_not_gt (fun u => hg ⟨r,hrb⟩ u hrp)
  exact Or.inl ((le_antisymm hra hle).symm ▸ hrd)

lemma sqsum {x p : ℕ} (hp : p.Prime) (hx : p ∣ x) :
    p^2 ∣ x ∨ p^2+p+1 ∣ sigma (x^2) := by
  obtain ⟨m,rfl⟩ := hx
  by_cases h : p ∣ m
  · exact Or.inl (by rw [pow_two]; exact Nat.mul_dvd_mul_left p h)
  right
  rw [mul_pow,sigma,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).pow_right 2),
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  apply dvd_mul_of_dvd_left
  have he : ∑ i ∈ range (2+1), p ^ i = p^2+p+1 := by
    simp [sum_range_succ]
    ring
  rw [he]

/- A 75 by 67 grid enumerates the square roots below 5025. The
implications implement support constraints proved in support_bounds. -/
set_option synthInstance.maxSize 700 in
set_option maxHeartbeats 2400000 in
lemma sieve : ∀ (i : Fin 75) (j : Fin 67),
    let x := 67*i.val+j.val
    x % 2 = 1 →
    (3 ∣ x → 9 ∣ x ∨ 5 ∣ x ∨ 7 ∣ x ∨ 11 ∣ x ∨ 13 ∣ x) →
    (9 ∣ x → 27 ∣ x ∨ 7 ∣ x ∨ 11 ∣ x) →
    (5 ∣ x → 25 ∣ x ∨ 29 ∣ x ∨ 31 ∣ x) →
    (25 ∣ x → 125 ∣ x ∨ 67 ∣ x ∨ 71 ∣ x) →
    (7 ∣ x → 49 ∣ x) →
    (11 ∣ x → 121 ∣ x ∨ 17 ∣ x ∨ 19 ∣ x) →
    (11 ∣ x → 121 ∣ x ∨ 5 ∣ x ∨ 7 ∣ x) →
    (13 ∣ x → 169 ∣ x) →
    (17 ∣ x → 289 ∣ x ∨ 293 ∣ x ∨ 307 ∣ x) →
    (29 ∣ x → 841 ∣ x ∨ 11 ∣ x ∨ 13 ∣ x ∨ 61 ∣ x ∨ 67 ∣ x) →
    (31 ∣ x → 961 ∣ x) →
    (49 ∣ x → 3 ∣ x → 343 ∣ x ∨ 2797 ∣ x ∨ 2801 ∣ x ∨
      9 ∣ x ∨ 11 ∣ x ∨ 13 ∣ x) → (2 ≤ x.primeFactors.card → 363 ≤ x) ∧
    x.primeFactors.card < 3 := by
  decide +kernel


/-- An exact divisor r^i of the square root x contributes the whole geometric
sum of r to exponent 2*i, independently of all the other prime powers. -/
lemma force_pow {x r i : ℕ} (hr : r.Prime) (hd : r^i ∣ x) :
    r^(i+1) ∣ x ∨ (∑ j ∈ range (2*i+1), r^j) ∣ sigma (x^2) := by
  obtain ⟨m,rfl⟩ := hd
  by_cases h : r ∣ m
  · exact Or.inl (by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h)
  right
  rw [mul_pow,sigma,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    ((((hr.coprime_iff_not_dvd.mpr h).pow_left i).pow_left 2).pow_right 2),
    ← pow_mul, Nat.mul_comm i 2, ArithmeticFunction.sigma_one_apply_prime_pow hr]
  exact dvd_mul_right _ _

lemma force_support {k q e x : ℕ} (hk : InSeq k) (hz : A351555 k = 0)
    (hq : q.Prime) (hform : k = 2 * (q^e*x^2))
    {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a < b) (ha2 : 2 < a)
    (hg : ∀ j : Fin b, a < j.val → ¬j.val.Prime) (hd : b ∣ sigma k) :
    q = a ∨ q = b ∨ a ∣ x ∨ b ∣ x := by
  have dis (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (d : p ∣ k) : q = p ∨ p ∣ x := by
    rw [hform] at d
    rcases hp.dvd_mul.mp d with d | d
    · exact (hp2.not_ge (Nat.le_of_dvd (by decide) d)).elim
    rcases hp.dvd_mul.mp d with d | d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow d)).symm
    · exact Or.inr (hp.dvd_of_dvd_pow d)
  rcases neighbours hk hz ha hb hab (by omega) hg hd with h | h
  · exact (dis a ha ha2 h).elim Or.inl (fun d => Or.inr (Or.inr (Or.inl d)))
  · exact (dis b hb (by omega) h).elim (fun d => Or.inr (Or.inl d))
      (fun d => Or.inr (Or.inr (Or.inr d)))

lemma support_bounds {k q e x : ℕ} (hk : InSeq k) (hz : A351555 k = 0)
    (hq : q.Prime) (hq12 : q%12=1) (he : e%4=1)
    (hform : k = 2 * (q^e*x^2)) (hxo : Odd x) (hc : 2 ≤ x.primeFactors.card)
    (h3 : ¬3 ∣ sigma (x^2)) (hs : sigma k = 3 * (sigma (q^e) * sigma (x^2))) :
    363 ≤ x ∧ (3 ≤ x.primeFactors.card → 5025 ≤ x) := by
  by_cases big : 5025 ≤ x
  · exact ⟨by omega,fun _ => big⟩
  have hforce (r i a b : ℕ) (hr : r.Prime) (ha : a.Prime) (hb : b.Prime)
      (hab : a < b) (ha2 : 2 < a) (hg : ∀ j : Fin b, a < j.val → ¬j.val.Prime)
      (hbdiv : b ∣ ∑ j ∈ range (2*i+1), r^j) (hd : r^i ∣ x) :
      r^(i+1) ∣ x ∨ q = a ∨ q = b ∨ a ∣ x ∨ b ∣ x := by
    rcases force_pow hr hd with h | h
    · exact Or.inl h
    · exact Or.inr (force_support hk hz hq hform ha hb hab ha2 hg (by
        rw [hs]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hbdiv.trans h) _) _))
  have hthree (r : ℕ) (hr : r.Prime) (hdiv : 3 ∣ r^2+r+1) (d : r ∣ x) : r^2 ∣ x :=
    (sqsum hr d).resolve_right (fun h => h3 (hdiv.trans h))
  have hq13 : q = 13 → 5 ∣ x ∨ 7 ∣ x := by
    intro eq
    have hd : 7 ∣ sigma k := by
      rw [hs, sigma, ArithmeticFunction.sigma_one_apply_prime_pow hq]
      apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_left
      obtain ⟨a,ha⟩ := (Nat.odd_iff.mpr (show e%2=1 by omega))
      rw [show e+1=(a+1)+(a+1) by omega]
      exact dvd_trans (show 7 ∣ q+1 by omega) (geom_pair q _)
    have hh := force_support hk hz hq hform (a:=5) (b:=7)
      (by norm_num) (by norm_num) (by decide) (by decide) (by decide +kernel) hd
    omega

  have v := sieve ⟨x/67,by omega⟩ ⟨x%67,by omega⟩
  dsimp only at v
  rw [show 67*(x/67)+x%67=x by omega] at v
  have aux : (2 ≤ x.primeFactors.card → 363 ≤ x) ∧ x.primeFactors.card < 3 := by
    apply v (Nat.odd_iff.mp hxo)
    · intro hx
      have h0 := hforce 3 1 11 13 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      norm_num at h0
      omega
    · intro hx
      have h0 := hforce 3 2 7 11 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      norm_num at h0
      omega
    · intro hx
      have h0 := hforce 5 1 29 31 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      norm_num at h0
      omega
    · intro hx
      have h0 := hforce 5 2 67 71 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      norm_num at h0
      omega
    · exact hthree 7 (by norm_num) (by decide)
    · intro hx
      have h0 := hforce 11 1 17 19 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      norm_num at h0
      omega
    · intro hx
      have h0 := hforce 11 1 5 7 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      norm_num at h0
      omega
    · exact hthree 13 (by norm_num) (by decide)
    · intro hx
      have h0 := hforce 17 1 293 307 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      norm_num at h0
      omega
    · intro hx
      have h0 := hforce 29 1 11 13 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      have h1 := hforce 29 1 61 67 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hx
      norm_num at h0 h1
      omega
    · exact hthree 31 (by norm_num) (by decide)
    · intro hx hy
      have h0 := hforce 7 2 2797 2801 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by
          intro j hj
          have hl := j.isLt
          generalize j.val = u at hj hl ⊢
          interval_cases u <;> norm_num) (by decide +kernel) hx
      have h1 := hforce 3 1 11 13 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) hy
      norm_num at h0 h1
      omega
  exact ⟨aux.1 hc,fun bad => (aux.2.not_ge bad).elim⟩


/-- Explicit consequences of the sieve. There is no finite upper
restriction on k or on the exponent of its distinguished prime. -/
lemma absolute_bounds {k : ℕ} (hk : InSeq k) (hc : 3 ≤ (k/2).primeFactors.card)
    (hz : A351555 k = 0) :
    3425994 ≤ k ∧ (4 ≤ (k/2).primeFactors.card → 656516250 ≤ k) := by
  obtain ⟨q,e,x,hq,hq12,he,_,hx,_,hcx,h3,hkq,hs⟩ := extract hk
  obtain ⟨hlo,hhi⟩ := support_bounds hk hz hq hq12 he hkq hx (by omega) h3 hs
  have hq13 : 13 ≤ q := by have := hq.two_le; omega
  have hqe : 13 ≤ q^e :=
    hq13.trans (Nat.le_self_pow (show e ≠ 0 by omega) q)
  have aux {t : ℕ} (ht : t ≤ x) : 2*(13*t^2) ≤ k := by
    rw [hkq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hqe (Nat.pow_le_pow_left ht 2))
  exact ⟨aux hlo, fun h4 => aux (hhi (by omega))⟩

/-- The residual case with exactly three odd prime factors. The two
primes of x must account for any consecutive-prime obstruction left
by q+1 and the geometric sums in the square part. -/
def H1 : Prop :=
  ∀ q e x : ℕ, q.Prime → q % 12 = 1 → e % 4 = 1 → e % 3 ≠ 2 →
    Odd x → ¬q ∣ x → ¬3 ∣ sigma (x^2) → x.primeFactors.card = 2 → 363 ≤ x →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b → 2 < a →
      (∀ j : Fin b, a < j.val → ¬j.val.Prime) →
      b ∣ (q+1) * sigma (x^2) → q = a ∨ q = b ∨ a ∣ x ∨ b ∣ x) →
    A351555 (2 * (q^e * x^2)) ≠ 0

/-- The residual case with four or more odd prime factors. -/
def H2 : Prop :=
  ∀ q e x : ℕ, q.Prime → q % 12 = 1 → e % 4 = 1 → e % 3 ≠ 2 →
    Odd x → ¬q ∣ x → ¬3 ∣ sigma (x^2) → 3 ≤ x.primeFactors.card → 5025 ≤ x →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b → 2 < a →
      (∀ j : Fin b, a < j.val → ¬j.val.Prime) →
      b ∣ (q+1) * sigma (x^2) → q = a ∨ q = b ∨ a ∣ x ∨ b ∣ x) →
    A351555 (2 * (q^e * x^2)) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a351538_R2_H2_R1_H2_R1.H2 := by
  intro small large k _ hk hc hz
  obtain ⟨q,e,x,hq,hq12,he,he3,hx,hqx,hcx,h3,hkq,hs⟩ := extract hk
  obtain ⟨hlo,hhi⟩ := support_bounds hk hz hq hq12 he hkq hx (by omega) h3 hs
  have hplus : q+1 ∣ sigma (q^e) := by
    rw [sigma, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    obtain ⟨a,ha⟩ := (Nat.odd_iff.mpr (show e%2=1 by omega))
    rw [show e+1=(a+1)+(a+1) by omega]
    exact geom_pair q _
  have close (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a < b) (ha2 : 2 < a)
      (hgap : ∀ j : Fin b, a < j.val → ¬j.val.Prime)
      (hd : b ∣ (q+1) * sigma (x^2)) :
      q = a ∨ q = b ∨ a ∣ x ∨ b ∣ x := by
    apply force_support hk hz hq hkq ha hb hab ha2 hgap
    rw [hs]
    exact dvd_mul_of_dvd_right (hd.trans (Nat.mul_dvd_mul_right hplus _)) _
  rw [hkq] at hz
  by_cases h : x.primeFactors.card = 2
  · exact small q e x hq hq12 he he3 hx hqx h3 h hlo close hz
  · have h' : 3 ≤ x.primeFactors.card := by omega
    exact large q e x hq hq12 he he3 hx hqx h3 h' (hhi h') close hz

end OMA.R_oeis_a351538_R2_H2_R1_H2_R1_H2_R2
