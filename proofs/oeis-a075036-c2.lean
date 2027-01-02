import OMAStatements.S_oeis_a075036_c2

open OMA.S_oeis_a075036_c2
namespace PairProof

private lemma tau_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q ^ e).divisors.card = e + 1 := by
  simp [Nat.divisors_prime_pow hq]

private lemma tau_form {e m : ℕ} (hm : form e m) :
    m.divisors.card = 2 * (e + 1) := by
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hm
  have hc : r.Coprime (s ^ e) := (Nat.coprime_primes hr hs).mpr hrs |>.pow_right _
  rw [hc.card_divisors_mul, tau_pow hs, show r.divisors.card = 2 by
    simpa using tau_pow hr 1]

private lemma subset {n : ℕ} (hn : 1 < n) : special (n - 1) ⊆ pairs n := by
  intro k h
  exact ⟨by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using tau_form h.1,
    by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using tau_form h.2⟩

private lemma tau_one {n : ℕ} (h : n.divisors.card = 1) : n = 1 := by
  have hn := Nat.card_divisors_le_self n
  have hn0 : n ≠ 0 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have h₁ : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩
  have h₂ : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hn0⟩
  simp only [ha, Finset.mem_singleton] at h₁ h₂
  exact h₂.trans h₁.symm

private lemma split_tau {n : ℕ} (h : 2 ≤ n.divisors.card) :
    ∃ q e m : ℕ, q.Prime ∧ 0 < e ∧ ¬q ∣ m ∧ n = q ^ e * m ∧
      n.divisors.card = (e + 1) * m.divisors.card := by
  have hl := h.trans (Nat.card_divisors_le_self n)
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) q hq.ne_one
  have he0 : 0 < e := by
    by_contra! hz
    apply hm
    simpa [he, show e = 0 by omega] using hd
  refine ⟨q,e,m,hq,he0,hm,he,?_⟩
  rw [he, ((hq.coprime_iff_not_dvd.mpr hm).pow_left e).card_divisors_mul, tau_pow hq]

private lemma prime_tau {n p : ℕ} (hp : p.Prime) (h : n.divisors.card = p) :
    ∃ q : ℕ, q.Prime ∧ n = q ^ (p - 1) := by
  obtain ⟨q,e,m,hq,he,_,hm,ht⟩ := split_tau (h.symm ▸ hp.two_le : 2 ≤ n.divisors.card)
  rw [h] at ht
  have hep := (hp.dvd_iff_eq (by omega : e+1 ≠ 1)).mp (Dvd.intro _ ht.symm)
  have ho : m.divisors.card = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < e+1)
    rw [← ht, mul_one, hep]
  exact ⟨q,hq,by rw [hm,tau_one ho,mul_one,show p-1=e by omega]⟩

private lemma two_factors {x y p : ℕ} (hp : p.Prime) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (h : x*y = 2*p) : (x=p ∧ y=2) ∨ (x=2 ∧ y=p) := by
  rcases hp.dvd_mul.mp (show p ∣ x*y by rw [h]; exact dvd_mul_left _ _) with hd|hd
  · have hl := Nat.le_of_dvd (by omega : 0 < x) hd
    left
    have : x=p := by nlinarith
    exact ⟨this, by nlinarith⟩
  · have hl := Nat.le_of_dvd (by omega : 0 < y) hd
    right
    have : y=p := by nlinarith
    exact ⟨by nlinarith, this⟩

/- 拆出一个素因子的全部幂次。约数个数为 2p 时，若余因子不为 1，
   则两个互素因子的约数个数只能分别是 2 和 p，次序可交换。 -/
private lemma classify {n p : ℕ} (hp : p.Prime) (h : n.divisors.card = 2*p) :
    form (p-1) n ∨ ∃ q : ℕ, q.Prime ∧ n = q ^ (2*(p-1)+1) := by
  have hl := hp.two_le
  obtain ⟨q,e,m,hq,he,hd,hm,ht⟩ := split_tau (by omega : 2 ≤ n.divisors.card)
  rw [h] at ht
  by_cases ho : m.divisors.card = 1
  · rw [ho,mul_one] at ht
    exact Or.inr ⟨q,hq,by rw [hm,tau_one ho,mul_one,show 2*(p-1)+1=e by omega]⟩
  have h2 : 2 ≤ m.divisors.card := by
    by_contra! hc
    rw [show m.divisors.card = 0 by omega, mul_zero] at ht
    omega
  left
  rcases two_factors hp (by omega) h2 ht.symm with ⟨heq,hc⟩ | ⟨heq,hc⟩
  · obtain ⟨r,hr,hrm⟩ := prime_tau Nat.prime_two hc
    norm_num at hrm
    subst m
    exact ⟨r,q,hr,hq,fun he' => hd (he' ▸ dvd_refl _),
      by rw [hm,show p-1=e by omega,mul_comm]⟩
  · obtain ⟨r,hr,hrm⟩ := prime_tau hp hc
    subst m
    exact ⟨q,r,hq,hr,fun he' => hd (by rw [he']; exact dvd_pow_self _ (by omega)),
      by rw [hm,show e=1 by omega,pow_one]⟩

private def Adj (x y : ℕ) := x + 1 = y ∨ y + 1 = x

/- 由提升指数引理，若 3^a 整除 2^(2a+1)+1，则它也整除更小的 3(2a+1)。 -/
private lemma no_three {a : ℕ} (ha : 4 ≤ a) :
    ¬3^a ∣ 2^(2*a+1) + 1 := by
  intro h
  have hlt : 3*(2*a+1) < 3^a := by
    clear h
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ]; omega
  have hv := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide)
    (by decide) (by decide) (show Odd (2*a+1) from ⟨a,rfl⟩)
  rw [one_pow,show 2+1=3 by rfl,padicValNat.self (by decide : 1 < 3)] at hv
  have hle := (padicValNat_dvd_iff_le (by positivity)).mp h
  have hd : 3^a ∣ 3*(2*a+1) := by
    apply dvd_trans (Nat.pow_dvd_pow 3 (show a ≤ padicValNat 3 (2*a+1) + 1 by omega))
    rw [pow_succ']
    exact mul_dvd_mul_left _ pow_padicValNat_dvd
  exact hlt.not_ge (Nat.le_of_dvd (by positivity) hd)

/- 底数为 2 时，大小和奇偶性迫使 s = 3，再按相邻方向分别用提升指数和模 3 排除。 -/
private lemma even_base {a r s : ℕ} (ha : 4 ≤ a) (hr : r.Prime) (hs : s.Prime)
    (h : Adj (2^(2*a+1)) (r*s^a)) : False := by
  have hr2 := hr.two_le
  have hs2 := hs.two_le
  have hd : s ∣ r*s^a := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have he : 2 ∣ 2^(2*a+1) := dvd_pow_self _ (by omega)
  unfold Adj at h
  have hs3 : s ≠ 2 := by intro e; subst s; omega
  have hs4 : s < 5 := by
    by_contra! h5
    have hlt := Nat.pow_lt_pow_left (show 4 < s by omega) (by omega : a ≠ 0)
    rw [pow_succ, pow_mul,show 2^2=4 by rfl] at h
    have := Nat.mul_le_mul_right (s^a) hr2
    omega
  have heq : s = 3 := by
    by_contra hne
    rw [show s=4 by omega] at hs
    exact (by decide : ¬ Nat.Prime 4) hs
  subst s
  have hm : 2^(2*a+1) ≡ 2 [MOD 3] := by
    rw [pow_succ,pow_mul]
    simpa using (((show 2^2 ≡ 1 [MOD 3] by decide).pow a).mul_right 2)
  unfold Nat.ModEq at hm
  rcases h with h|h
  · apply no_three ha
    rw [h]
    exact dvd_mul_left _ _
  · omega

/- 若奇素数 q 的奇次幂与 m 相邻，则在同一方向上与 q 相邻的 t
   整除 m，且 m/t 为奇数。 -/
private lemma near_odd {q m a : ℕ} (hq : 3 ≤ q) (ho : q % 2 = 1)
    (h : Adj (q^(2*a+1)) m) :
    ∃ t, 2 ≤ t ∧ t ≤ q+1 ∧ t ∣ m ∧ ¬2*t ∣ m ∧
      ((q+1=t ∧ q^(2*a+1)+1=m) ∨ (t+1=q ∧ m+1=q^(2*a+1))) := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, (q+1=t ∧ q^(2*a+1)+1=m) ∨
      (t+1=q ∧ m+1=q^(2*a+1)) := by
    rcases h with h|h
    · exact ⟨q+1, Or.inl ⟨rfl,h⟩⟩
    · exact ⟨q-1, Or.inr ⟨by omega,h⟩⟩
  have hq2 : 1 ≡ q^2 [MOD 2*t] := by
    apply (Nat.modEq_iff_dvd' (by nlinarith)).mpr
    have he : q^2-1 = (q-1)*(q+1) := by
      have e : q= q-1+1 := by omega
      have : q^2 = (q-1)*(q+1)+1 := by nlinarith [congrArg (· * (q+1)) e]
      omega
    rw [he]
    rcases ht with ⟨e,_⟩|⟨e,_⟩
    · rw [← e]
      exact mul_dvd_mul (by omega) (dvd_refl _)
    · rw [mul_comm 2,show q-1=t by omega]
      exact mul_dvd_mul (dvd_refl _) (by omega)
  have he : q ≡ q^(2*a+1) [MOD 2*t] := by
    rw [pow_succ,pow_mul]
    simpa using (hq2.pow a).mul_right q
  have hm : t ≡ m [MOD 2*t] := by
    rcases ht with ⟨e,f⟩|⟨e,f⟩
    · rw [← e] at he ⊢; rw [← f]
      exact he.add_right _
    · apply Nat.ModEq.add_right_cancel' 1
      rwa [e,f]
  refine ⟨t,by omega,by omega,(hm.dvd_iff (dvd_mul_left _ _)).mp (dvd_refl _),?_,ht⟩
  intro hd
  have := Nat.le_of_dvd (by omega : 0 < t) ((hm.dvd_iff (dvd_refl _)).mpr hd)
  omega

/- 当 q = 3 且 2s^a + 1 = 3^(2a+1) 时，比较幂得到 9 < s < 11。 -/
private lemma base_three {a s : ℕ} (ha : 4 ≤ a) (hs : s.Prime)
    (h : 2*s^a + 1 = 3^(2*a+1)) : False := by
  rw [pow_succ,pow_mul,show 3^2=9 by rfl] at h
  have h9 : 9 < s := by
    by_contra! he
    have := Nat.pow_le_pow_left he a
    have := Nat.pow_le_pow_right (by decide : 0 < 9) ha
    norm_num at this
    omega
  have h11 : s < 11 := by
    by_contra! he
    have hl : 3*9^a < 2*11^a := by
      clear h
      induction a, ha using Nat.le_induction with
      | base => decide
      | succ a _ ih => rw [pow_succ,pow_succ]; omega
    have := Nat.pow_le_pow_left he a
    omega
  rw [show s=10 by omega] at hs
  exact (by decide : ¬ Nat.Prime 10) hs

/- 若 m = 2s^a，则 s > q+1，所以 t 只能整除 2，进而 q = 3。 -/
private lemma small_factor {a q s t : ℕ} (ha : 4 ≤ a) (hq : 3 ≤ q)
    (hs : s.Prime) (ht : 2 ≤ t) (htq : t ≤ q+1) (hd : t ∣ 2*s^a)
    (h : (q+1=t ∧ q^(2*a+1)+1=2*s^a) ∨ (t+1=q ∧ 2*s^a+1=q^(2*a+1))) :
    False := by
  have hlt : q+1 < s := by
    by_contra! he
    have hs' := Nat.pow_le_pow_left (show s ≤ q^2 by nlinarith) a
    have hl := Nat.one_lt_pow (by omega : a ≠ 0) (show 1 < q^2 by nlinarith)
    rw [pow_succ,pow_mul] at h
    rcases h with h|h <;> nlinarith [Nat.mul_le_mul_left ((q^2)^a) hq]
  have hc := hs.coprime_pow_of_not_dvd (m:=a)
    (show ¬ s ∣ t from fun hd' => by have := Nat.le_of_dvd (by omega : 0 < t) hd'; omega)
  have ht2 := Nat.le_of_dvd (by decide : 0 < 2) (hc.dvd_of_dvd_mul_right hd)
  have he : q=3 := by omega
  subst q
  exact base_three ha hs (by omega)

/- 若 a+1 和 2^a+1 都是素数，连续两次应用费马素数的必要条件，
   得到 a 是 2 的偶数次幂，故 3 整除 2a+1。 -/
private lemma fermat_index {a : ℕ} (ha : 4 ≤ a) (hp : (a+1).Prime)
    (hq : (2^a+1).Prime) : 3 ∣ 2*a+1 := by
  obtain ⟨b,hb⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega) hq
  have hb2 : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> norm_num at hb <;> omega
  rw [hb] at hp
  obtain ⟨c,hc⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega) hp
  have he : 2 ∣ b := by
    rw [hc]
    apply dvd_pow_self
    intro e
    rw [e] at hc
    norm_num at hc
    omega
  obtain ⟨d,hd⟩ := he
  have hm : a ≡ 1 [MOD 3] := by
    rw [hb,hd,pow_mul]
    simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow d
  unfold Nat.ModEq at hm
  omega

/- 若 m = r·2^a，则 r > q³。故 t 整除 2^a，而 m/t 为奇数，迫使 t = 2^a。
   q = 2^a−1 与 a 为大于 2 的偶数矛盾。若 q = 2^a+1，则 q³−1 也整除 m，
   从而它应整除 2^a = q−1，这不可能。 -/
private lemma large_factor {a q r t : ℕ} (ha : 4 ≤ a) (hp : (a+1).Prime)
    (hq : q.Prime) (hq3 : 3 ≤ q) (hr : r.Prime) (ht : 2 ≤ t) (htq : t ≤ q+1)
    (hd : t ∣ r*2^a) (hn : ¬2*t ∣ r*2^a)
    (h : (q+1=t ∧ q^(2*a+1)+1=r*2^a) ∨ (t+1=q ∧ r*2^a+1=q^(2*a+1))) :
    False := by
  have hrq : q^3 < r := by
    by_contra! he
    have hl : r*2^a < q^(2*a) := calc
      r*2^a ≤ q^3*q^a := Nat.mul_le_mul he (Nat.pow_le_pow_left hq.two_le _)
      _ = q^(3+a) := (pow_add _ _ _).symm
      _ < q^(2*a) := Nat.pow_lt_pow_right hq.one_lt (by omega)
    have := Nat.pow_lt_pow_right hq.one_lt (show 2*a < 2*a+1 by omega)
    omega
  have hqcu : q+1 < q^3 := by
    have := Nat.pow_le_pow_right hq.pos (show 2 ≤ 3 by decide)
    nlinarith
  have cut : ∀ d : ℕ, 0 < d → d ≤ q^3 → d ∣ r*2^a → d ∣ 2^a := by
    intro d hd0 hdq hd'
    have hc := hr.coprime_iff_not_dvd.mpr
      (show ¬r ∣ d from fun hrd => by have := Nat.le_of_dvd hd0 hrd; omega)
    exact hc.symm.dvd_of_dvd_mul_left hd'
  have hte : t = 2^a := by
    obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (cut t (by omega) (by omega) hd)
    by_cases hia : i = a
    · rwa [hia] at he
    exfalso
    apply hn
    apply dvd_mul_of_dvd_right
    rw [he,← pow_succ']
    exact Nat.pow_dvd_pow 2 (by omega)
  rcases h with ⟨e,_⟩|⟨e,f⟩
  · have hq' : (2^a-1).Prime := by rwa [← hte,← e,Nat.add_sub_cancel]
    have hpa := (Nat.prime_of_pow_sub_one_prime (by omega) hq').2
    have hev := hp.even_sub_one (by omega)
    rw [Nat.add_sub_cancel] at hev
    have := (Nat.dvd_prime hpa).mp (even_iff_two_dvd.mp hev)
    omega
  · have hq' : (2^a+1).Prime := by rwa [← hte,e]
    have hd3 := Nat.pow_sub_one_dvd_pow_sub_one q (fermat_index ha hp hq')
    rw [← f,Nat.add_sub_cancel] at hd3
    have := Nat.le_of_dvd (by positivity : 0 < 2^a)
      (cut (q^3-1) (by omega) (by omega) hd3)
    omega

private lemma no_mixed {a q m : ℕ} (ha : 4 ≤ a) (hp : (a+1).Prime)
    (hq : q.Prime) (hm : form a m) (h : Adj (q^(2*a+1)) m) : False := by
  obtain ⟨r,s,hr,hs,_,rfl⟩ := hm
  rcases hq.eq_two_or_odd with e|ho
  · subst q
    exact even_base ha hr hs h
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  obtain ⟨t,ht,htq,hd,hn,h'⟩ := near_odd hq3 ho h
  have he : 2 ∣ r*s^a := by
    have hodd : Odd (q^(2*a+1)) := (Nat.odd_iff.mpr ho).pow
    rw [Nat.odd_iff] at hodd
    unfold Adj at h
    omega
  rcases Nat.prime_two.dvd_mul.mp he with h2|h2
  · have := (hr.dvd_iff_eq (by decide : 2 ≠ 1)).mp h2
    subst r
    exact small_factor ha hq3 hs ht htq hd h'
  · have := (hs.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.prime_two.dvd_of_dvd_pow h2)
    subst s
    exact large_factor ha hp hq hq3 hr ht htq hd hn h'

private lemma pow_gap {q r d : ℕ} (hq : 2 ≤ q) (hd : 0 < d) (h : q < r) :
    q^(d+1)+1 < r^(d+1) := by
  have hl := Nat.pow_lt_pow_left h hd.ne'
  have h1 := Nat.mul_le_mul_right q hl
  have h2 := Nat.mul_le_mul_left (r^d) h.le
  rw [pow_succ,pow_succ]
  rw [Nat.succ_mul] at h1
  omega

private lemma no_powers {q r d : ℕ} (hq : q.Prime) (hr : r.Prime) (hd : 0 < d)
    (h : Adj (q^(d+1)) (r^(d+1))) : False := by
  unfold Adj at h
  rcases lt_trichotomy q r with hqr|hqr|hqr
  · have := pow_gap hq.two_le hd hqr
    omega
  · subst q
    omega
  · have := pow_gap hr.two_le hd hqr
    omega

/- 小下标必须使用最小性。例如 242 与 243 都有六个约数，但更早已有 44 与 45。
   对 p ≥ 5，任意满足条件的相邻对都不含纯素数幂。 -/
private lemma no_pure_min {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hk : IsLeast (pairs p) k)
    (he : k = q^(2*(p-1)+1) ∨ k+1 = q^(2*(p-1)+1)) : False := by
  obtain ⟨hk₀,hk₁⟩ := hk.1
  have hq2 := hq.two_le
  by_cases hp2 : p=2
  · subst p
    have hk14 : k ≤ 14 := hk.2 (subset (by decide : 1 < 2)
      (show 14 ∈ special (2-1) from
        ⟨⟨2,7,by decide,by decide,by decide,rfl⟩,
         ⟨3,5,by decide,by decide,by decide,rfl⟩⟩))
    have hqe : q=2 := by
      by_contra h
      have hl := Nat.pow_le_pow_left (show 3 ≤ q by omega) (2*(2-1)+1)
      norm_num at hl he
      omega
    subst q
    norm_num at he
    rcases he with he|he
    · rw [he] at hk₁
      exact (by decide : ¬ (8+1 : ℕ).divisors.card = 2*2) hk₁
    · rw [show k=7 by omega] at hk₀
      exact (by decide : ¬ (7 : ℕ).divisors.card = 2*2) hk₀
  by_cases hp3 : p=3
  · subst p
    have hk44 : k ≤ 44 := hk.2 (subset (by decide : 1 < 3)
      (show 44 ∈ special (3-1) from
        ⟨⟨11,2,by decide,by decide,by decide,rfl⟩,
         ⟨5,3,by decide,by decide,by decide,rfl⟩⟩))
    have hqe : q=2 := by
      by_contra h
      have hl := Nat.pow_le_pow_left (show 3 ≤ q by omega) (2*(3-1)+1)
      norm_num at hl he
      omega
    subst q
    norm_num at he
    rcases he with he|he
    · rw [he] at hk₁
      exact (by decide : ¬ (32+1 : ℕ).divisors.card = 2*3) hk₁
    · rw [show k=31 by omega] at hk₀
      exact (by decide : ¬ (31 : ℕ).divisors.card = 2*3) hk₀
  have ha : 4 ≤ p-1 := by
    have := hp.two_le
    have := hp.eq_two_or_odd
    omega
  have hp' : (p-1+1).Prime := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have aux : ∀ m : ℕ, m.divisors.card = 2*p → Adj (q^(2*(p-1)+1)) m → False := by
    intro m hm hadj
    rcases classify hp hm with hf|⟨r,hr,rfl⟩
    · exact no_mixed ha hp' hq hf hadj
    · exact no_powers hq hr (by omega) hadj
  rcases he with he|he
  · exact aux _ hk₁ (Or.inl (by rw [← he]))
  · exact aux _ hk₀ (Or.inr he)

private lemma min_special {p k : ℕ} (hp : p.Prime) (hk : IsLeast (pairs p) k) :
    IsLeast (special (p-1)) k := by
  refine ⟨⟨?_,?_⟩,fun _ h => hk.2 (subset hp.one_lt h)⟩
  · rcases classify hp hk.1.1 with hf|⟨q,hq,he⟩
    · exact hf
    · exact (no_pure_min hp hq hk (Or.inl he)).elim
  · rcases classify hp hk.1.2 with hf|⟨q,hq,he⟩
    · exact hf
    · exact (no_pure_min hp hq hk (Or.inr he)).elim

private lemma upper (n b : ℕ) (hn : 1 < n) (hb : IsLeast (special (n-1)) b) :
    ∃ a, IsLeast (pairs n) a ∧ a ≤ b := by
  have hm := subset hn hb.1
  exact ⟨sInf (pairs n),⟨Nat.sInf_mem ⟨b,hm⟩,fun _ h => Nat.sInf_le h⟩,Nat.sInf_le hm⟩

end PairProof

open PairProof

theorem OMA.solution : type_of% @OMA.S_oeis_a075036_c2.main := by
  refine ⟨upper,fun p k hp => ⟨min_special hp,?_⟩⟩
  intro hk
  obtain ⟨a,ha,hle⟩ := upper p k hp.one_lt hk
  have he := le_antisymm hle (hk.2 (min_special hp ha).1)
  exact he ▸ ha
