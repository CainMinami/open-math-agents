import OMAReductions.R_oeis_a351538_R2_H1_R1

-- Credit: @retiredrats
-- Source: Antti Karttunen's conjecture in https://oeis.org/A351538
-- We extract the unique distinguished prime from the two valuation
-- conditions, then convert the small-support case to two coupled systems
-- of prime-power equations. The Euler-form lemmas are shared with
-- my complementary >= 3 odd primes argument (site receipt 222371).

namespace OMA.R_oeis_a351538_R2_H1_R1_H2_R1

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
      Odd x ∧ ¬q ∣ x ∧ (k / 2).primeFactors.card = 1 + x.primeFactors.card ∧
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
  have hc' : (k/2).primeFactors.card = 1 + x.primeFactors.card := by
    change n.primeFactors.card = 1 + x.primeFactors.card
    rw [hn,Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ x0),
      Nat.primeFactors_pow _ (show e ≠ 0 by omega),Nat.primeFactors_pow _ (by decide),
      hq.primeFactors]
    have hnmem : q ∉ x.primeFactors := fun m => hnq (Nat.mem_primeFactors.mp m).2.1
    rw [singleton_union,card_insert_of_notMem hnmem]
    omega
  refine ⟨q,e,x,hq,hq12,he,he3,hxo,hnq,hc',?_,kn.trans (congrArg (2 * ·) hn),by rw [ks,xs]⟩
  exact fun h => h3 (by rw [xs]; exact dvd_mul_of_dvd_right h _)



lemma succ_gt {r : ℕ} (hr : r.Prime) :
    r < Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1) := by
  have h := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr
    (Nat.lt_succ_self (Nat.count Nat.Prime r))
  simpa only [Nat.nth_count hr] using h

lemma shifted {p k : ℕ} (hp : p.Prime) (hd : p ∣ A003961 k) :
    ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ p = Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1) := by
  unfold A003961 at hd
  rw [Finsupp.prod, Nat.support_factorization] at hd
  obtain ⟨r,hm,h⟩ := hp.prime.exists_mem_finset_dvd hd
  obtain ⟨hr,d,_⟩ := Nat.mem_primeFactors.mp hm
  exact ⟨r,hr,d,(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime _)).mp
    (hp.dvd_of_dvd_pow h)⟩

lemma balance {k p : ℕ} (hk : InSeq k) (hz : A351555 k = 0)
    (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ sigma k) (hn : ¬p ∣ A003961 k) :
    p ∣ k ∧ (sigma k).factorization p = k.factorization p := by
  have h0 : sigma k ≠ 0 := by have := hk.2.1; omega
  have he : (sigma k).factorization p = k.factorization p := by
    by_contra hv
    have hm : p ∈ (sigma k).primeFactors.filter (fun b =>
        b ≠ 2 ∧ ¬b ∣ A003961 k ∧ k.factorization b ≠ (sigma k).factorization b) :=
      mem_filter.mpr ⟨hp.mem_primeFactors hd h0,by omega,hn,Ne.symm hv⟩
    exact (card_pos.mpr ⟨p,hm⟩).ne' hz
  refine ⟨?_,he⟩
  by_contra h
  have := hp.factorization_pos_of_dvd h0 hd
  rw [he,Nat.factorization_eq_zero_of_not_dvd h] at this
  omega

lemma first_smaller {k q e x : ℕ} (hk : InSeq k) (hz : A351555 k = 0)
    (hq : q.Prime) (hq12 : q%12=1) (he : e%4=1)
    (hkq : k = 2 * (q^e*x^2)) (hs : sigma k = 3 * (sigma (q^e) * sigma (x^2))) :
    ∃ r : ℕ, r.Prime ∧ r ∣ x ∧ r < q := by
  have hq13 : 13 ≤ q := by have := hq.two_le; omega
  let t := (q+1)/2
  have ht : t%6=1 := by unfold t; omega
  have htq : t < q := by unfold t; omega
  have ht1 : 1 < t := by unfold t; omega
  have hd : t ∣ sigma k := by
    rw [hs, sigma, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    obtain ⟨a,ha⟩ := (Nat.odd_iff.mpr (show e%2=1 by omega))
    rw [show e+1=(a+1)+(a+1) by omega]
    exact dvd_trans (show t ∣ q+1 from ⟨2, by unfold t; omega⟩) (geom_pair q _)
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd ht1.ne'
  have hpq := (Nat.le_of_dvd (show 0 < t by omega) hpt).trans_lt htq
  have hp3 : 3 < p := by
    have := hp.two_le
    by_contra! h
    have h' : p = 2 ∨ p = 3 := by omega
    rcases h' with h'|h' <;> subst p <;> omega
  have into (r : ℕ) (hr : r.Prime) (hr2 : 2 < r) (hrq : r < q) (hrk : r ∣ k) :
      ∃ u : ℕ, u.Prime ∧ u ∣ x ∧ u < q := by
    rw [hkq] at hrk
    rcases hr.dvd_mul.mp hrk with h | h
    · exact (hr2.not_ge (Nat.le_of_dvd (by decide) h)).elim
    rcases hr.dvd_mul.mp h with h | h
    · exact (hrq.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))).elim
    exact ⟨r,hr,hr.dvd_of_dvd_pow h,hrq⟩
  by_cases hh : p ∣ A003961 k
  · obtain ⟨r,hr,hrk,heq⟩ := shifted hp hh
    have hrp : r < p := by rw [heq]; exact succ_gt hr
    have hr2 : 2 < r := by
      have := hr.two_le
      by_contra! h
      have h2 : r=2 := by omega
      rw [h2,show Nat.count Nat.Prime 2 = 0 by decide,zero_add,
        Nat.nth_prime_one_eq_three] at heq
      omega
    exact into r hr hr2 (by omega) hrk
  · exact into p hp (by omega) hpq (balance hk hz hp (by omega) (hpt.trans hd) hh).1

lemma support_power {n r : ℕ} (hn : n ≠ 0) (hr : r.Prime)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p = r) :
    n = r ^ n.factorization r := by
  have h : n / r ^ n.factorization r = 1 := by
    by_contra h1
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have := hs p hp (hd.trans (Nat.ordCompl_dvd n r))
    subst p
    exact Nat.not_dvd_ordCompl hr hn hd
  simpa only [h,mul_one] using (Nat.ordProj_mul_ordCompl_eq_self n r).symm

lemma support_pair {n r s : ℕ} (hn : n ≠ 0) (hr : r.Prime) (hs : s.Prime)
    (hf : ∀ p : ℕ, p.Prime → p ∣ n → p = r ∨ p = s) :
    ∃ u v : ℕ, n = r^u * s^v := by
  let m := n / r ^ n.factorization r
  have hnm : n = r ^ n.factorization r * m := (Nat.ordProj_mul_ordCompl_eq_self n r).symm
  have hm : m ≠ 0 := by intro h; rw [h,mul_zero] at hnm; contradiction
  refine ⟨n.factorization r,m.factorization s,hnm.trans (congrArg (_ * ·)
    (support_power hm hs ?_))⟩
  intro p hp hd
  exact (hf p hp (hd.trans (Nat.ordCompl_dvd n r))).resolve_left
    (fun h => by subst p; exact Nat.not_dvd_ordCompl hr hn hd)


lemma support_options {n p e s t : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hs : s.Prime) (ht : t.Prime)
    (hf : ∀ y : ℕ, y.Prime → y ∣ n → y ≠ s → y ≠ t →
      y = p ∧ n.factorization y = e) :
    (∃ i j : ℕ, n = s^i * t^j) ∨
    (p ∣ n ∧ ∃ i j : ℕ, n = p^e * (s^i * t^j)) := by
  by_cases h : ∀ y : ℕ, y.Prime → y ∣ n → y = s ∨ y = t
  · exact Or.inl (support_pair hn hs ht h)
  push Not at h
  obtain ⟨y,hy,hd,hys,hyt⟩ := h
  obtain ⟨rfl,hv⟩ := hf y hy hd hys hyt
  right
  refine ⟨hd,?_⟩
  let m := n / y ^ n.factorization y
  have hnm : n = y ^ n.factorization y * m := (Nat.ordProj_mul_ordCompl_eq_self n y).symm
  have hm : m ≠ 0 := by intro h; rw [h,mul_zero] at hnm; contradiction
  have hmst (z : ℕ) (hz : z.Prime) (d : z ∣ m) : z = s ∨ z = t := by
    by_contra! hn'
    have hz' := (hf z hz (d.trans (Nat.ordCompl_dvd n y)) hn'.1 hn'.2).1
    subst z
    exact Nat.not_dvd_ordCompl hy hn d
  obtain ⟨i,j,hij⟩ := support_pair hm hs ht hmst
  exact ⟨i,j,by rw [← hv,← hij];exact hnm⟩

lemma self_free {p : ℕ} (hp : p.Prime) (e : ℕ) : ¬p ∣ sigma (p^e) := by
  rw [sigma,ArithmeticFunction.sigma_one_apply_prime_pow hp,
    sum_range_succ',pow_zero]
  have hd : p ∣ ∑ i ∈ range e, p ^ (i+1) := by
    exact dvd_sum (fun _ _ => by rw [pow_succ]; exact dvd_mul_left _ _)
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)

lemma sigma_ratio {p : ℕ} (hp : p.Prime) (i v : ℕ) (h : v+1 ≤ p) :
    v * sigma (p^i) < (v+1)*p^i := by
  rw [sigma, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    have hle : (v+1)*p^i ≤ p^(i+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ h
    linarith

/-- Both original prime powers cannot simultaneously occur to full
multiplicity in the opposite geometric sum. -/
lemma no_exchange {q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq4 : 4 ≤ q) (hr3 : 3 ≤ r) (hqR : q^a ∣ sigma (r^b))
    (hrQ : 2*r^b ∣ sigma (q^a)) (hQ : sigma (q^a) ≠ 0) (hR : sigma (r^b) ≠ 0) :
    False := by
  have qr := Nat.le_of_dvd (Nat.pos_of_ne_zero hR) hqR
  have rq := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hrQ
  have h1 := sigma_ratio hq a 3 hq4
  have h2 := sigma_ratio hr b 2 hr3
  omega

lemma val_part {n x y p : ℕ} (hn : n ≠ 0) (eq : n = x*y) (hy : ¬p ∣ y) :
    n.factorization p = x.factorization p := by
  rw [eq] at hn ⊢
  obtain ⟨hx0,hy0⟩ := mul_ne_zero_iff.mp hn
  rw [Nat.factorization_mul hx0 hy0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hy,add_zero]

lemma narrow {k p q r a b s t : ℕ} (hk : InSeq k) (hz : A351555 k = 0)
    (hq : q.Prime) (hr : r.Prime) (hkq : k = 2 * (q^a*r^b))
    (hS : s = Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1))
    (hT : t = Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1))
    (hp : p.Prime) (hd : 6 * p ∣ sigma k) (hps : p ≠ s) (hpt : p ≠ t) :
    (p=q ∨ p=r) ∧ ¬p ∣ 6 ∧ (sigma k).factorization p = k.factorization p := by
  have h4 := hk.2.1
  have h3 := hk.2.2
  have hp2 : 2 < p := by
    have := hp.two_le
    by_contra! h
    have : p = 2 := by omega
    subst p
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h9 : 3^2 ∣ sigma k := (show (3:ℕ)^2 ∣ 6*3 by decide).trans hd
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (show sigma k ≠ 0 by omega)).mp h9
    omega
  have split (u : ℕ) (hu : u.Prime) (h : u ∣ k) : u=2 ∨ u=q ∨ u=r := by
    rw [hkq] at h
    rcases hu.dvd_mul.mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).mp h)
    rcases hu.dvd_mul.mp h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu hq).mp (hu.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu hr).mp (hu.dvd_of_dvd_pow h)))
  have ns : ¬p ∣ A003961 k := by
    intro d
    obtain ⟨u,hu,du,eq⟩ := shifted hp d
    rcases split u hu du with eu|eu|eu
    · rw [eu,show Nat.count Nat.Prime 2 = 0 by decide,zero_add,
        Nat.nth_prime_one_eq_three] at eq
      contradiction
    · rw [eu,← hT] at eq
      contradiction
    · rw [eu,← hS] at eq
      contradiction
  obtain ⟨pk,bal⟩ := balance hk hz hp hp2 ((dvd_mul_left p 6).trans hd) ns
  refine ⟨(split p hp pk).resolve_left hp2.ne',?_,bal⟩
  change ¬p ∣ 2 * 3
  rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
  omega


lemma coupled {k q r a b s t Q R : ℕ} (hk : InSeq k) (hz : A351555 k = 0)
    (hq : q.Prime) (hr : r.Prime) (hr2 : 2 < r) (hrq : r < q)
    (hkq : k = 2 * (q^a*r^b)) (hsig : sigma k = 6 * (Q*R))
    (hQ : sigma (q^a) = 2 * Q) (hR : sigma (r^b) = R)
    (hS : s = Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1))
    (hT : t = Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1)) :
    ((∃ i j : ℕ, Q = s^i * t^j) ∧
      ((∃ u v : ℕ, R = s^u * t^v) ∨ (∃ u v : ℕ, R = q^a * (s^u * t^v)))) ∨
    ((∃ i j : ℕ, Q = r^b * (s^i * t^j)) ∧ (∃ u v : ℕ, R = s^u * t^v)) := by
  have hk0 : k ≠ 0 := by have := hk.1; omega
  have hs0 : sigma k ≠ 0 := by have := hk.2.1; omega
  have hQ0 : Q ≠ 0 := by intro h; rw [h,zero_mul,mul_zero] at hsig; contradiction
  have hR0 : R ≠ 0 := by intro h; rw [h,mul_zero,mul_zero] at hsig; contradiction
  have hs : s.Prime := by rw [hS]; exact Nat.prime_nth_prime _
  have ht : t.Prime := by rw [hT]; exact Nat.prime_nth_prime _
  have hnQ : ¬q ∣ Q := fun d => self_free hq a (by rw [hQ]; exact dvd_mul_of_dvd_right d _)
  have hnR : ¬r ∣ R := hR ▸ self_free hr b
  have forQ (p : ℕ) (hp : p.Prime) (hd : p ∣ Q) (hps : p ≠ s) (hpt : p ≠ t) :
      p = r ∧ Q.factorization p = b := by
    have d : 6*p ∣ sigma k := by
      rw [hsig]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _)
    obtain ⟨hm,h6,hv⟩ := narrow hk hz hq hr hkq hS hT hp d hps hpt
    have eq : p=r := hm.resolve_left (fun h => hnQ (h ▸ hd))
    subst p
    have nc : ¬r ∣ 2 * q^a := by
      rw [hr.dvd_mul]
      exact not_or.mpr ⟨fun h => hr2.not_ge (Nat.le_of_dvd (by decide) h),
        fun h => hrq.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))⟩
    have nd : ¬r ∣ 6*R := by rw [hr.dvd_mul];exact not_or.mpr ⟨h6,hnR⟩
    rw [val_part hs0 (show sigma k = Q * (6*R) by rw [hsig]; ring) nd,
      val_part hk0 (show k = r^b * (2*q^a) by rw [hkq]; ring) nc,
      hr.factorization_pow,Finsupp.single_eq_same] at hv
    exact ⟨rfl,hv⟩
  have forR (p : ℕ) (hp : p.Prime) (hd : p ∣ R) (hps : p ≠ s) (hpt : p ≠ t) :
      p = q ∧ R.factorization p = a := by
    have d : 6*p ∣ sigma k := by
      rw [hsig]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right hd _)
    obtain ⟨hm,h6,hv⟩ := narrow hk hz hq hr hkq hS hT hp d hps hpt
    have eq : p=q := hm.resolve_right (fun h => hnR (h ▸ hd))
    subst p
    have nc : ¬q ∣ 2 * r^b := by
      rw [hq.dvd_mul]
      exact not_or.mpr ⟨fun h => (hr2.trans hrq).not_ge (Nat.le_of_dvd (by decide) h),
        fun h => hrq.ne' ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h))⟩
    have nd : ¬q ∣ 6*Q := by rw [hq.dvd_mul];exact not_or.mpr ⟨h6,hnQ⟩
    rw [val_part hs0 (show sigma k = R * (6*Q) by rw [hsig]; ring) nd,
      val_part hk0 (show k = q^a * (2*r^b) by rw [hkq]; ring) nc,
      hq.factorization_pow,Finsupp.single_eq_same] at hv
    exact ⟨rfl,hv⟩
  have rchoices := support_options hR0 hq hs ht forR
  rcases support_options hQ0 hr hs ht forQ with h | ⟨_,i,j,hij⟩
  · exact Or.inl ⟨h,rchoices.imp_right And.right⟩
  right
  refine ⟨⟨i,j,hij⟩,?_⟩
  rcases rchoices with h | ⟨_,u,v,huv⟩
  · exact h
  have qr : q^a ∣ sigma (r^b) := by rw [hR,huv];exact dvd_mul_right _ _
  have rq : 2*r^b ∣ sigma (q^a) := by
    rw [hQ,hij];exact Nat.mul_dvd_mul_left 2 (dvd_mul_right _ _)
  exact (no_exchange hq hr (by omega) hr2 qr rq (by rw [hQ];omega) (by rwa [hR])).elim


lemma fact_right {n s t i j : ℕ} (hn : n ≠ 0) (hs : s.Prime) (ht : t.Prime)
    (hlt : n < t) (hd : n ∣ s^i*t^j) : ∃ h : ℕ, n = s^h := by
  refine ⟨_,support_power hn hs ?_⟩
  intro p hp d
  rcases hp.dvd_mul.mp (d.trans hd) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp hs).mp (hp.dvd_of_dvd_pow h)
  · have he := (Nat.prime_dvd_prime_iff_eq hp ht).mp (hp.dvd_of_dvd_pow h)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d
    omega

lemma fact_both {n r s t b i j : ℕ} (hn : n ≠ 0) (hr : r.Prime)
    (hs : s.Prime) (ht : t.Prime) (hlt : n < t) (hd : n ∣ r^b*(s^i*t^j)) :
    ∃ h l : ℕ, n = r^h * s^l := by
  refine support_pair hn hr hs ?_
  intro p hp d
  rcases hp.dvd_mul.mp (d.trans hd) with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h))
  rcases hp.dvd_mul.mp h with h | h
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hs).mp (hp.dvd_of_dvd_pow h))
  · have he := (Nat.prime_dvd_prime_iff_eq hp ht).mp (hp.dvd_of_dvd_pow h)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d
    omega

/-- No cross-contribution at r. Here (q+1)/2 must be a power of the
immediate successor of r, and q may occur to its full exponent in the
opposite geometric sum. -/
def H1 : Prop :=
  ∀ q r a b s t : ℕ, q.Prime → r.Prime → 2 < r → r < q →
    q % 12 = 1 → a % 4 = 1 → a % 3 ≠ 2 → 4 ≤ b → Even b → b % 3 ≠ 2 →
    ¬3 ∣ sigma (r^b) →
    s = Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1) →
    t = Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) →
    (∃ h : ℕ, q+1 = 2*s^h) →
    (∃ i j : ℕ, sigma (q^a) = 2*(s^i*t^j)) →
    ((∃ u v : ℕ, sigma (r^b) = s^u*t^v) ∨
      (∃ u v : ℕ, sigma (r^b) = q^a*(s^u*t^v))) → False

/-- The full r^b occurs in the geometric sum at q. The reverse exchange
is impossible, leaving the geometric sum at r supported on s and t alone. -/
def H2 : Prop :=
  ∀ q r a b s t : ℕ, q.Prime → r.Prime → 3 < r → r < q →
    q % 12 = 1 → a % 4 = 1 → a % 3 ≠ 2 → 4 ≤ b → Even b → b % 3 ≠ 2 →
    ¬3 ∣ sigma (r^b) →
    s = Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1) →
    t = Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) →
    (∃ h l : ℕ, q+1 = 2*(r^h*s^l)) →
    (∃ i j : ℕ, sigma (q^a) = 2*(r^b*(s^i*t^j))) →
    (∃ u v : ℕ, sigma (r^b) = s^u*t^v) → False

theorem main : H1 → H2 → OMA.R_oeis_a351538_R2_H1_R1.H2 := by
  intro h1 h2 k hk hc outside hz
  obtain ⟨q,a,x,hq,hq12,ha,ha3,hx,hqx,hcx,h3,hkq,hs⟩ := extract hk
  obtain ⟨r,hr,hd,hrq⟩ := first_smaller hk hz hq hq12 ha hkq hs
  have x0 : x ≠ 0 := by have := Nat.odd_iff.mp hx;omega
  have hr2 : 2 < r := by
    have := hr.two_le
    have := Nat.odd_iff.mp hx
    by_contra! h
    have he : r=2 := by omega
    subst r
    omega
  have hrm := hr.mem_primeFactors hd x0
  have hx1 : x.primeFactors.card = 1 := by
    have := card_pos.mpr ⟨_,hrm⟩
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hx1
  have hp' : r=p := mem_singleton.mp (hp ▸ hrm : r ∈ ({p} : Finset ℕ))
  have ex : x = r ^ x.factorization r := by
    apply support_power x0 hr
    intro z hzp hzd
    have hm := hzp.mem_primeFactors hzd x0
    rw [hp] at hm
    exact (mem_singleton.mp hm).trans hp'.symm
  let b := x.factorization r * 2
  have hxb : x^2 = r^b := by
    unfold b
    rw [pow_mul]
    exact congrArg (· ^ 2) ex
  have eb : Even b := ⟨x.factorization r,by unfold b;omega⟩
  have pb : 0 < b := by
    have := hr.factorization_pos_of_dvd x0 hd
    unfold b
    omega
  rw [hxb] at h3 hkq hs
  have hq13 : 13 ≤ q := by have := hq.two_le;omega
  have haodd : Odd a := Nat.odd_iff.mpr (by omega)
  have hb3 : b%3 ≠ 2 := by
    intro h
    exact outside ⟨q,r,a,b/3,hq,hr,by omega,hr2,hrq.ne',haodd,
      by rw [← show b = 3*(b/3)+2 by omega];exact hkq⟩
  have hb4 : 4 ≤ b := by have := Nat.even_iff.mp eb;omega
  let n := (q+1)/2
  have n0 : n ≠ 0 := by unfold n;omega
  have neq : q+1 = 2*n := by unfold n;omega
  have hplus : q+1 ∣ sigma (q^a) := by
    rw [sigma, ArithmeticFunction.sigma_one_apply_prime_pow hq]
    obtain ⟨d,dd⟩ := haodd
    rw [show a+1=(d+1)+(d+1) by omega]
    exact geom_pair q _
  obtain ⟨w,hw⟩ := hplus
  let Q := n*w
  have hQ : sigma (q^a) = 2*Q := by rw [hw,neq,mul_assoc]
  have hsig : sigma k = 6*(Q*sigma (r^b)) := by rw [hs,hQ];ring
  let s := Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1)
  let t := Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1)
  have hsp : s.Prime := Nat.prime_nth_prime _
  have htp : t.Prime := Nat.prime_nth_prime _
  have hnt : n < t := (show n < q by unfold n;omega).trans (succ_gt hq)
  have dn : n ∣ Q := dvd_mul_right _ _
  rcases coupled (s:=s) (t:=t) hk hz hq hr hr2 hrq hkq hsig hQ rfl rfl rfl with
    ⟨⟨i,j,hij⟩,rchoice⟩ | ⟨⟨i,j,hij⟩,rchoice⟩
  · obtain ⟨h,hh⟩ := fact_right n0 hsp htp hnt (hij ▸ dn : n ∣ s^i*t^j)
    exact h1 q r a b s t hq hr hr2 hrq hq12 ha ha3 hb4 eb hb3 h3 rfl rfl
      ⟨h,by rw [neq,hh]⟩ ⟨i,j,by rw [hQ,hij]⟩ rchoice
  · obtain ⟨h,l,hhl⟩ := fact_both n0 hr hsp htp hnt (hij ▸ dn : n ∣ r^b*(s^i*t^j))
    have hr3 : 3 < r := by
      by_contra! ht
      have er : r=3 := by omega
      have ht3 : 3 ∣ Q := by
        rw [hij,er]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ pb.ne') _
      have h9 : 3^2 ∣ sigma k := by
        rw [hsig]
        exact Nat.mul_dvd_mul (by decide : 3 ∣ 6) (dvd_mul_of_dvd_left ht3 _)
      have := hk.2.1
      have := hk.2.2
      have := (Nat.prime_three.pow_dvd_iff_le_factorization (show sigma k ≠ 0 by omega)).mp h9
      omega
    exact h2 q r a b s t hq hr hr3 hrq hq12 ha ha3 hb4 eb hb3 h3 rfl rfl
      ⟨h,l,by rw [neq,hhl]⟩ ⟨i,j,by rw [hQ,hij]⟩ rchoice

end OMA.R_oeis_a351538_R2_H1_R1_H2_R1
