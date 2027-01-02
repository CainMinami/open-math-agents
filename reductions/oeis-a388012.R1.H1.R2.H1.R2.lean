import OMAReductions.R_oeis_a388012_R1_H1_R2

-- Reduction oeis-a388012.R1.H1.R2.H1.R2 of step oeis-a388012.R1.H1.R2.H1
-- Credit: @MonMothma1ABY

/-!
The factor 5 singles out a full prime power p^e in u. Every prime except 5
in the five-term sum at p must occur in the cofactor, including some q
distinct from p. Both primes are 1 modulo 5. The proofs below rule out
all u supported on at most three primes, with unrestricted exponents.
For 17 we force a second pair of primes. Otherwise the ratio bounds give
finite ranges certified by small_rows, including a bound on the last prime.

Write S = σ(u²), g = gcd(S,u²). Following the reduced numerator observation
of @sdphadke, we eliminate b. The exponent of 13 in S has to be 2b-1,
and 169S - 180u² has to equal either 5g or 15g. In the first case 61²
divides u and all primes are at least 23. In the second case we isolate
the prime power responsible for the single factor of 3 in S.

The remaining tests use the cofactor z after removing both p and q.
Only the divisor sum of z² is needed to compute the reduced ratio.
-/

namespace OMA.R_oeis_a388012_R1_H1_R2_H1_R2

open ArithmeticFunction

def H1 : Prop :=
  ∀ p e q f z : ℕ,
  let w := q^f*z
  let u := p^e*w
  let T := (∑ j ∈ Finset.range (2*f+1), q^j) * sigma 1 (z^2)
  let S := (∑ j ∈ Finset.range (2*e+1), p^j) * T
  let g := S.gcd (u^2)
  p.Prime → q.Prime → p ≠ q → p % 5 = 1 → q % 5 = 1 →
  5 ∣ 2*e+1 → 0 < f → ¬ p ∣ w → ¬ q ∣ z → ¬ 5 ∣ T →
  q ∣ p^4+p^3+p^2+p+1 →
  (∀ t : ℕ, t.Prime → t ≠ 5 → t ∣ p^4+p^3+p^2+p+1 → t ∣ w) →
  (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ∣ z ∧ t ∣ z ∧ r ≠ t) →
  (∀ t : ℕ, t.Prime → t ∣ u → 23 ≤ t) →
  61^2 ∣ u → ¬ 3 ∣ S →
  Odd (S.factorization 13) → S = 5*g*13^(S.factorization 13) →
  169*S ≠ 180*u^2 + 5*g

def H2 : Prop :=
  ∀ p e q f z : ℕ,
  let w := q^f*z
  let u := p^e*w
  let T := (∑ j ∈ Finset.range (2*f+1), q^j) * sigma 1 (z^2)
  let S := (∑ j ∈ Finset.range (2*e+1), p^j) * T
  let g := S.gcd (u^2)
  p.Prime → q.Prime → p ≠ q → p % 5 = 1 → q % 5 = 1 →
  5 ∣ 2*e+1 → 0 < f → ¬ p ∣ w → ¬ q ∣ z → ¬ 5 ∣ T →
  q ∣ p^4+p^3+p^2+p+1 →
  (∀ t : ℕ, t.Prime → t ≠ 5 → t ∣ p^4+p^3+p^2+p+1 → t ∣ w) →
  (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ∣ z ∧ t ∣ z ∧ r ≠ t) →
  (∀ t : ℕ, t.Prime → t ∣ u → 17 ≤ t) →
  3 ∣ S → ¬ 9 ∣ S →
  (∃ r a v : ℕ, r.Prime ∧ r % 3 = 1 ∧ 3 ∣ 2*a+1 ∧ u = r^a*v ∧ ¬ r ∣ v ∧
    ¬ 3 ∣ sigma 1 (v^2)) →
  (17 ∣ u → ∃ a c : ℕ, a.Prime ∧ c.Prime ∧ a ∣ u ∧ c ∣ u ∧ a ≠ c ∧
    a % 17 = 1 ∧ c % 17 = 1) →
  Odd (S.factorization 13) → S = 15*g*13^(S.factorization 13) →
  169*S ≠ 180*u^2 + 15*g

/-- A number of odd order modulo a Fermat prime is 1 modulo that prime. -/
theorem odd_power_fermat {d k a n : ℕ} (hd : d.Prime) (hk : d-1 = 2^k) (h : Odd n) (ha : (a : ZMod d) ^ n = 1) :
    (a : ZMod d) = 1 := by
  let : Fact (Nat.Prime d) := ⟨hd⟩
  have ha0 : (a : ZMod d) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (show n ≠ 0 by obtain ⟨k,hk⟩ := h; omega)] at ha
    exact zero_ne_one ha
  have h4 : orderOf (a : ZMod d) ∣ d-1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  have hn := orderOf_dvd_of_pow_eq_one ha
  rw [hk] at h4
  have hg := Nat.dvd_gcd h4 hn
  have hc : Nat.Coprime (2^k) n := by
    have h2 : Nat.Coprime 2 n :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k,hk⟩ := h; omega)
    exact h2.pow_left k
  rw [hc.gcd_eq_one] at hg
  simpa using orderOf_dvd_iff_pow_eq_one.mp hg

theorem five_exact {u b : ℕ} (h5 : ¬ 5 ∣ u)
    (he : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2) :
    5 ∣ sigma 1 (u ^ 2) ∧ ¬ 25 ∣ sigma 1 (u ^ 2) := by
  constructor
  · have hx : 5 ∣ sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 5 ∣ 180) _) _
    rcases Nat.prime_five.dvd_mul.mp hx with h | h
    · exact h
    have hp : 0 < (13 : ℕ) ^ (2*b+1) := by positivity
    have hz := (ZMod.natCast_eq_zero_iff _ 5).mpr h
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hz
    exact absurd (odd_power_fermat (k:=2) Nat.prime_five rfl ⟨b,rfl⟩ hz) (by decide)
  · intro h
    have h25 := dvd_mul_of_dvd_left h (13 ^ (2*b+1) - 1)
    rw [he, show (180 : ℕ) = 5 * 36 from rfl, mul_assoc, mul_assoc] at h25
    have hd := Nat.dvd_of_mul_dvd_mul_left (m := 5) (by decide : 0 < 5) h25
    simp only [Nat.prime_five.dvd_mul] at hd
    rcases hd with h36 | h13 | hu
    · exact (by decide : ¬ 5 ∣ 36) h36
    · exact (by decide : ¬ 5 ∣ 13) (Nat.prime_five.dvd_of_dvd_pow h13)
    · exact h5 (Nat.prime_five.dvd_of_dvd_pow hu)

theorem fermat_source {d k p e : ℕ} (hd : d.Prime) (hk : d-1 = 2^k)
    (hp : p.Prime) (h : d ∣ sigma 1 (p ^ (2*e))) :
    p % d = 1 ∧ d ∣ 2*e+1 := by
  let : Fact d.Prime := ⟨hd⟩
  rw [sigma_one_apply_prime_pow hp] at h
  have hz := (ZMod.natCast_eq_zero_iff _ d).mpr h
  push_cast at hz
  have he := geom_sum_mul (p : ZMod d) (2*e+1)
  rw [hz, zero_mul] at he
  have h1 := odd_power_fermat hd hk (a := p) (n := 2*e+1) ⟨e,rfl⟩ (sub_eq_zero.mp he.symm)
  constructor
  · exact (ZMod.val_natCast d p).symm.trans ((congrArg ZMod.val h1).trans (by
      have h1d : (1 : ZMod d) = ((1 : ℕ) : ZMod d) := by simp
      rw [h1d,ZMod.val_natCast,Nat.mod_eq_of_lt hd.one_lt]))
  · apply (ZMod.natCast_eq_zero_iff _ d).mp
    simpa [h1] using hz

/-- Isolate a whole prime power supplying the specified factor of the divisor sum. -/
theorem source_block {l : ℕ} (hl : l.Prime) (u : ℕ) (hu : u ≠ 0)
    (hd : l ∣ sigma 1 (u ^ 2)) :
    ∃ p e w : ℕ, p.Prime ∧ 0 < e ∧ ¬ p ∣ w ∧ u = p ^ e * w ∧
      l ∣ sigma 1 (p ^ (2*e)) := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    have h1 : u ≠ 1 := by
      rintro rfl
      simp [hl.ne_one] at hd
    let r := u.minFac
    have hr : r.Prime := Nat.minFac_prime h1
    obtain ⟨f,v,hrv,hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu r hr.ne_one
    have hf : 0 < f := by
      by_contra! h
      have hr' : r ∣ u := Nat.minFac_dvd u
      rw [hv, Nat.eq_zero_of_le_zero h, pow_zero, one_mul] at hr'
      exact hrv hr'
    have hv0 : v ≠ 0 := fun h => hu (by rw [hv,h,mul_zero])
    have hc := (hr.coprime_iff_not_dvd.mpr hrv).pow (2*f) 2
    rw [hv, mul_pow, ← pow_mul, mul_comm f, isMultiplicative_sigma.map_mul_of_coprime hc] at hd
    rcases hl.dvd_mul.mp hd with h | h
    · exact ⟨r,f,v,hr,hf,hrv,hv,h⟩
    have hvlt : v < u := by
      rw [hv]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hv0) (one_lt_pow₀ hr.one_lt hf.ne')
    obtain ⟨p,e,w,hp,he,hpw,hvw,hpe⟩ := ih v hvlt hv0 h
    have hpr : ¬ p ∣ r := by
      intro hdpr
      have hrp := (hr.dvd_iff_eq hp.ne_one).mp hdpr
      exact hrv (by rw [hvw,hrp]; exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _)
    refine ⟨p,e,r^f*w,hp,he,?_,?_,hpe⟩
    · exact fun hdiv => (hp.dvd_mul.mp hdiv).elim
        (fun h' => hpr (hp.dvd_of_dvd_pow h')) hpw
    · rw [hv,hvw]; ring

theorem block_sum_dvd {p d e : ℕ} (hp : p.Prime) (he : d ∣ 2*e+1) :
    (∑ i ∈ Finset.range d, p^i) ∣ sigma 1 (p^(2*e)) := by
  rw [sigma_one_apply_prime_pow hp]
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hp.one_lt)
  rw [geom_sum_mul_of_one_le hp.one_le, geom_sum_mul_of_one_le hp.one_le]
  obtain ⟨k,hk⟩ := he
  rw [hk,pow_mul]
  exact ⟨∑ i ∈ Finset.range k, (p^d)^i, by
    rw [mul_comm,geom_sum_mul_of_one_le (one_le_pow₀ hp.one_le)]⟩

theorem sum_factor {d p q : ℕ} (hl : d.Prime) (hq : q.Prime)
    (hd : q ∣ ∑ i ∈ Finset.range d, p^i) (hne : q ≠ d) :
    q ≠ p ∧ d ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hz
  have hpow : (p : ZMod q)^d = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hz, zero_mul]
  have hn : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl.ne_zero] at hpow
    exact zero_ne_one hpow
  have h1 : (p : ZMod q) ≠ 1 := by
    intro hh
    have hqd : q ∣ d := (ZMod.natCast_eq_zero_iff _ q).mp (by simpa [hh] using hz)
    exact hne ((Nat.dvd_prime hl).mp hqd |>.resolve_left hq.ne_one)
  have ho := (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hpow)
  have hod : orderOf (p : ZMod q) = d := ho.resolve_left (fun h => h1 (orderOf_eq_one_iff.mp h))
  have hdd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)
  rw [hod] at hdd
  exact ⟨fun h => hn ((ZMod.natCast_eq_zero_iff _ q).mpr (h ▸ dvd_refl _)), hdd⟩

theorem fifth_sum (p : ℕ) :
    p^4+p^3+p^2+p+1 = ∑ i ∈ Finset.range 5, p^i := by
  simp [Finset.sum_range_succ]; ring

theorem fifth_factor {p q : ℕ} (hq : q.Prime) (hd : q ∣ p^4+p^3+p^2+p+1)
    (h5 : q ≠ 5) : q ≠ p ∧ q % 5 = 1 := by
  rw [fifth_sum] at hd
  obtain ⟨h,h'⟩ := sum_factor Nat.prime_five hq hd h5
  exact ⟨h,by have := hq.two_le; omega⟩

theorem fifth_quot {p : ℕ} (h : p % 5 = 1) :
    ∃ a : ℕ, p^4+p^3+p^2+p+1 = 5*a ∧ ¬ 5 ∣ a := by
  obtain ⟨k,hk⟩ : ∃ k, p = 5*k + 1 := ⟨p/5,by omega⟩
  refine ⟨125*k^4+125*k^3+50*k^2+10*k+1, ?_, by omega⟩
  rw [hk]
  ring

theorem fifth_transfer {p u b : ℕ}
    (he : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2)
    (hd : p^4+p^3+p^2+p+1 ∣ sigma 1 (u^2))
    {q : ℕ} (hq : q.Prime) (h5 : q ≠ 5) (hdq : q ∣ p^4+p^3+p^2+p+1) :
    q ≠ p ∧ q % 5 = 1 ∧ q ∣ u := by
  obtain ⟨hneq,h1⟩ := fifth_factor hq hdq h5
  have hr := dvd_mul_of_dvd_left (hdq.trans hd) (13^(2*b+1)-1)
  rw [he] at hr
  refine ⟨hneq,h1,?_⟩
  rcases hq.dvd_mul.mp hr with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rw [show (180 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 by decide] at h
      rcases hq.dvd_mul.mp h with k | k
      · rcases hq.dvd_mul.mp k with r | r
        · have := (Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow r)
          omega
        · have := (Nat.prime_three.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow r)
          omega
      · exact absurd ((Nat.dvd_prime Nat.prime_five).mp k |>.resolve_left hq.ne_one) h5
    · have := ((by norm_num : Nat.Prime 13).dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h)
      omega
  · exact hq.dvd_of_dvd_pow h

theorem split_sigma {u p e w : ℕ} (hp : p.Prime) (hw : ¬ p ∣ w) (hu : u = p^e*w) :
    sigma 1 (u^2) = sigma 1 (p^(2*e)) * sigma 1 (w^2) := by
  rw [hu, mul_pow, ← pow_mul, mul_comm e]
  exact isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hw).pow _ _)

theorem forced_pair {u b : ℕ} (h5 : ¬ 5 ∣ u)
    (he : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2) :
    ∃ p e w q : ℕ, p.Prime ∧ p % 5 = 1 ∧ 5 ∣ 2*e+1 ∧ ¬ p ∣ w ∧ u = p^e*w ∧
    ¬ 5 ∣ sigma 1 (w^2) ∧ q.Prime ∧ q % 5 = 1 ∧ p ≠ q ∧ q ∣ w ∧
    q ∣ p^4+p^3+p^2+p+1 ∧
    (∀ t : ℕ, t.Prime → t ≠ 5 → t ∣ p^4+p^3+p^2+p+1 → t ∣ w) := by
  have hu : u ≠ 0 := fun h => h5 (h ▸ dvd_zero _)
  obtain ⟨h,h25⟩ := five_exact h5 he
  obtain ⟨p,e,w,hp,_,hpw,hu',hs⟩ := source_block Nat.prime_five u hu h
  obtain ⟨hp1,he5⟩ := fermat_source (k:=2) Nat.prime_five rfl hp hs
  have hsig := split_sigma hp hpw hu'
  have hw : ¬ 5 ∣ sigma 1 (w^2) := by
    intro hw
    apply h25
    rw [hsig]
    exact Nat.mul_dvd_mul hs hw
  have hd : p^4+p^3+p^2+p+1 ∣ sigma 1 (u^2) := by
    rw [hsig,fifth_sum]
    exact dvd_mul_of_dvd_left (block_sum_dvd hp he5) _
  have ht : ∀ t : ℕ, t.Prime → t ≠ 5 → t ∣ p^4+p^3+p^2+p+1 → t ∣ w := by
    intro t htp ht5 htd
    obtain ⟨hne,_,htu⟩ := fifth_transfer he hd htp ht5 htd
    rw [hu'] at htu
    exact ((Nat.coprime_primes htp hp).mpr hne).pow_right e |>.dvd_of_dvd_mul_left htu
  obtain ⟨a,ha,ha5⟩ := fifth_quot hp1
  have ha1 : a ≠ 1 := by
    have := hp.two_le
    have : 4 ≤ p^2 := by nlinarith
    omega
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd ha1
  have hq5 : q ≠ 5 := by rintro rfl; exact ha5 hqa
  have hqd : q ∣ p^4+p^3+p^2+p+1 := ha.symm ▸ dvd_mul_of_dvd_right hqa _
  obtain ⟨hqp,hq1⟩ := fifth_factor hq hqd hq5
  exact ⟨p,e,w,q,hp,hp1,he5,hpw,hu',hw,hq,hq1,hqp.symm,ht q hq hq5 hqd,hqd,ht⟩

theorem ratio_window {u b : ℕ} (hb : 1 ≤ b) (hu : 0 < u)
    (he : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2) :
    180*u^2 < 169*sigma 1 (u^2) ∧ 61*sigma 1 (u^2) ≤ 65*u^2 := by
  let a := 13^(2*b-1)
  have ha : 13 ≤ a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 13) (show 1 ≤ 2*b-1 by omega)
    simpa [a] using this
  have hpow : 13^(2*b+1) = 169*a := by
    rw [show 2*b+1 = 2+(2*b-1) by omega, pow_add]
    rfl
  rw [hpow] at he
  have hs : 0 < sigma 1 (u^2) := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    rw [h0, zero_mul] at he
    have : 0 < 180 * 13^(2*b-1) * u^2 := by positivity
    omega
  have hmain : 169*sigma 1 (u^2)*a = 180*u^2*a + sigma 1 (u^2) := by
    calc
      _ = sigma 1 (u^2) * ((169*a-1)+1) := by rw [Nat.sub_add_cancel (by omega)]; ring
      _ = _ := by rw [mul_add,he]; dsimp [a]; ring
  have h2 : 180*u^2 < 169*sigma 1 (u^2) := by
    by_contra! h
    have := Nat.mul_le_mul_right a h
    omega
  refine ⟨h2,?_⟩
  have h3 := Nat.mul_le_mul_left (169*sigma 1 (u^2)-180*u^2) ha
  rw [Nat.sub_mul,Nat.sub_mul] at h3
  omega

set_option maxHeartbeats 600000 in
theorem seventeen_quot {p : ℕ} (hp : 17 ≤ p) (h : p % 17 = 1) :
    ∃ a : ℕ, (∑ i ∈ Finset.range 17, p^i) = 17*a ∧ ¬ 17 ∣ a ∧ a ≠ 1 := by
  have hm : (∑ i ∈ Finset.range 17, p^i) % 289 = 17 := by
    obtain ⟨k,hk⟩ : ∃ k, p = 17*k+1 := ⟨p/17,by omega⟩
    rw [hk]
    have hh : ((∑ i ∈ Finset.range 17, (17*k+1)^i : ℕ) : ZMod 289) = 17 := by
      push_cast
      have hpow (i : ℕ) : (17*(k : ZMod 289)+1)^i = 17*k*i+1 := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ, ih, Nat.cast_succ]
          have h289 : (289 : ZMod 289) = 0 := by decide
          linear_combination (k : ZMod 289)^2*i * h289
      simp only [hpow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      rw [show (∑ i ∈ Finset.range 17, (i : ZMod 289)) = 136 from by
        norm_num [Finset.sum_range_succ]]
      push_cast
      have h289 : (289 : ZMod 289) = 0 := by decide
      linear_combination 8*(k : ZMod 289) * h289
    rw [← ZMod.val_natCast, hh]
    decide
  have hl : 17 < ∑ i ∈ Finset.range 17, p^i := by
    have hle := Finset.sum_le_sum_of_subset (f := fun i => p^i)
      (Finset.range_mono (show 2 ≤ 17 by decide))
    rw [show (∑ i ∈ Finset.range 2, p^i) = 1+p by simp [Finset.sum_range_succ]] at hle
    omega
  exact ⟨(∑ i ∈ Finset.range 17, p^i)/17, by omega, by omega, by omega⟩

theorem forced_seventeen {u b : ℕ} (hu : u ≠ 0) (h17 : 17 ∣ u)
    (hmin : ∀ t : ℕ, t.Prime → t ∣ u → 17 ≤ t)
    (he : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ u ∧ q ∣ u ∧ p ≠ q ∧ p % 17 = 1 ∧ q % 17 = 1 := by
  have hpr : Nat.Prime 17 := by norm_num
  have hds : 17 ∣ sigma 1 (u^2) := by
    have hx : 17 ∣ sigma 1 (u^2) * (13^(2*b+1)-1) := by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_pow h17 (by decide : 2 ≠ 0)) _
    rcases hpr.dvd_mul.mp hx with h | h
    · exact h
    have hp : 0 < (13 : ℕ) ^ (2*b+1) := by positivity
    have hz := (ZMod.natCast_eq_zero_iff _ 17).mpr h
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hz
    exact absurd (odd_power_fermat (k:=4) hpr rfl ⟨b,rfl⟩ hz) (by decide)
  obtain ⟨p,e,w,hp,hpos,hpw,huw,hs⟩ := source_block hpr u hu hds
  have hpu : p ∣ u := huw.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _
  obtain ⟨hp1,he17⟩ := fermat_source (k:=4) hpr rfl hp hs
  obtain ⟨a,ha,ha17,ha1⟩ := seventeen_quot (hmin p hp hpu) hp1
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd ha1
  have hq17 : q ≠ 17 := by rintro rfl; exact ha17 hqa
  have hqd : q ∣ ∑ i ∈ Finset.range 17, p^i := ha.symm ▸ dvd_mul_of_dvd_right hqa _
  obtain ⟨hn,h1⟩ := sum_factor hpr hq hqd hq17
  have hq2 := hq.two_le
  have hdq : q ∣ sigma 1 (u^2) := by
    rw [split_sigma hp hpw huw]
    exact dvd_mul_of_dvd_left (hqd.trans (block_sum_dvd hp he17)) _
  have hr := dvd_mul_of_dvd_left hdq (13^(2*b+1)-1)
  rw [he] at hr
  refine ⟨p,q,hp,hq,hpu,?_,hn.symm,hp1,by omega⟩
  have hqgt : 17 < q := by omega
  rcases hq.dvd_mul.mp hr with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rw [show (180 : ℕ) = 12 * 15 from rfl] at h
      rcases hq.dvd_mul.mp h with h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega
    · have := Nat.le_of_dvd (by decide : 0 < 13) (hq.dvd_of_dvd_pow h)
      omega
  · exact hq.dvd_of_dvd_pow h

theorem pp_upper {p : ℕ} (hp : p.Prime) (e a : ℕ) (_ha : 1 ≤ a) (hle : a ≤ p) :
    sigma 1 (p^(2*e)) * (a-1) ≤ p^(2*e) * a := by
  let s := sigma 1 (p^(2*e))
  have hid : s * (p-1) = p^(2*e)*p-1 := by
    dsimp [s]
    rw [sigma_one_apply_prime_pow hp,geom_sum_mul_of_one_le hp.one_le,pow_succ]
  have hab : p*(a-1) ≤ a*(p-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,mul_comm p a]
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hp.one_lt)
  calc
    _ = s * (p-1) * (a-1) := by dsimp [s]; ring
    _ ≤ p^(2*e)*p*(a-1) := Nat.mul_le_mul_right _ (hid.le.trans (Nat.sub_le _ _))
    _ = p^(2*e)*(p*(a-1)) := by ring
    _ ≤ p^(2*e)*(a*(p-1)) := Nat.mul_le_mul_left _ hab
    _ = _ := by ring

theorem pp_lower {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p^(2*e) * (p^2+p+1) ≤ sigma 1 (p^(2*e)) * p^2 := by
  have hle : p^2 ≤ p^(2*e) := Nat.pow_le_pow_right hp.pos (by omega)
  have hpos := hp.one_lt
  have hh : (p^2+p+1)*(p-1)+1 = p^3 := by
    obtain ⟨n,h⟩ : ∃ n, p = n+1 := ⟨p-1,by omega⟩
    rw [h,Nat.add_sub_cancel]; ring
  have hid : sigma 1 (p^(2*e)) * (p-1) + 1 = p^(2*e)*p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le,pow_succ]
    exact Nat.sub_add_cancel (Nat.mul_pos (pow_pos hp.pos _) hp.pos)
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hp.one_lt)
  have hh' := congrArg (fun t => p^(2*e) * t) hh
  have hid' := congrArg (fun t => p^2 * t) hid
  linarith only [hle,hh',hid']

theorem bound3 {p q r e f g : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hlo : 180*(p^(2*e)*q^(2*f)*r^(2*g)) <
      169*(sigma 1 (p^(2*e))*sigma 1 (q^(2*f))*sigma 1 (r^(2*g))))
    {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hx' : x ≤ p) (hy' : y ≤ q) (hz' : z ≤ r) :
    180*((x-1)*(y-1)*(z-1)) < 169*(x*y*z) := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (pp_upper hp e x (by omega) hx')
    (pp_upper hq f y (by omega) hy')) (pp_upper hr g z (by omega) hz')
  have hn := Nat.mul_lt_mul_of_pos_right hlo
    (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hx) (Nat.sub_pos_of_lt hy)) (Nat.sub_pos_of_lt hz))
  apply Nat.lt_of_mul_lt_mul_right (a := p^(2*e)*q^(2*f)*r^(2*g))
  linarith only [hn,hm]

theorem floor3 {p q r e f g : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (hhi : 61*(sigma 1 (p^(2*e))*sigma 1 (q^(2*f))*sigma 1 (r^(2*g))) ≤
      65*(p^(2*e)*q^(2*f)*r^(2*g))) :
    61*((p^2+p+1)*(q^2+q+1)*(r^2+r+1)) ≤ 65*(p^2*q^2*r^2) := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (pp_lower hp he) (pp_lower hq hf)) (pp_lower hr hg)
  have hn := Nat.mul_le_mul_right (p^2*q^2*r^2) hhi
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos (2*e))
    (pow_pos hq.pos (2*f))) (pow_pos hr.pos (2*g)))
  linarith only [hn,hm]

theorem small_coprime {p : ℕ} (hp : p.Prime) (h : 17 ≤ p) : p.gcd 30030 = 1 := by
  apply hp.coprime_iff_not_dvd.mpr
  rw [show (30030 : ℕ) = 2*3*5*7*11*13 by decide]
  simp only [hp.dvd_mul]
  rintro (((((d|d)|d)|d)|d)|d) <;> have := Nat.le_of_dvd (by decide) d <;> omega

theorem tens {p : ℕ} (hp : p.Prime) (h : 17 ≤ p) (h5 : p % 5 = 1) :
    31 ≤ p ∧ 10 ∣ p-1 := by
  have h2 := hp.eq_two_or_odd
  have h21 : p ≠ 21 := by rintro rfl; norm_num at hp
  omega

theorem both_primes {p : ℕ} (hp : p.Prime) (h : 17 ≤ p)
    (h5 : p % 5 = 1) (h17 : p % 17 = 1) : 1021 ≤ p := by
  have hd := (by decide : Nat.Coprime 10 17).mul_dvd_of_dvd_of_dvd (tens hp h h5).2
    (by omega : 17 ∣ p-1)
  have h1 : p ≠ 171 := by rintro rfl; norm_num at hp
  have h2 : p ≠ 341 := by rintro rfl; norm_num at hp
  have h3 : p ≠ 511 := by rintro rfl; norm_num at hp
  have h4 : p ≠ 681 := by rintro rfl; norm_num at hp
  have h6 : p ≠ 851 := by rintro rfl; norm_num at hp
  omega

/- The first two size bounds discard whole rows. The first conclusion bounds the
last prime even though the hypotheses do not impose an upper bound on it. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem small_rows :
    ((List.range 23).all fun i =>
      let x := 10*i+1
      if 31 ≤ x ∧ x.gcd 30030 = 1 then
        (List.range 181).all fun r =>
          if 19 ≤ r ∧ r.gcd 30030 = 1 ∧ x ≠ r ∧
              61*((x^2+x+1)*(r^2+r+1)) ≤ 65*(x^2*r^2) ∧
              180*((x-1)*(x-1)*(r-1)) < 169*(x*x*r) then
            decide (169*(x*760*r) ≤ 180*((x-1)*759*(r-1))) &&
            (List.range 76).all fun j =>
              let y := 10*j+1
              decide (¬ (x < y ∧ y.gcd 30030 = 1 ∧ y ≠ r ∧
                61*((x^2+x+1)*(y^2+y+1)*(r^2+r+1)) ≤ 65*(x^2*y^2*r^2) ∧
                180*((x-1)*(y-1)*(r-1)) < 169*(x*y*r) ∧
                ((y ∣ x^4+x^3+x^2+x+1 ∧ ¬ 11 ∣ x^4+x^3+x^2+x+1 ∧
                  (41 ∣ x^4+x^3+x^2+x+1 → y = 41 ∨ r = 41)) ∨
                 (x ∣ y^4+y^3+y^2+y+1 ∧ ¬ 11 ∣ y^4+y^3+y^2+y+1 ∧
                  (41 ∣ y^4+y^3+y^2+y+1 → x = 41 ∨ r = 41)))))
          else true
      else true) = true := by
  decide +kernel

theorem exclude_rows {x y r : ℕ} (hx : x.Prime) (hy : y.Prime) (hr : r.Prime)
    (hxs : 17 ≤ x) (hys : 17 ≤ y) (hrs : 19 ≤ r) (hx5 : x % 5 = 1) (hy5 : y % 5 = 1)
    (hxy : x < y) (hxr : x ≠ r) (hyr : y ≠ r)
    (hl : 61*((x^2+x+1)*(y^2+y+1)*(r^2+r+1)) ≤ 65*(x^2*y^2*r^2))
    (hu : ∀ a b c : ℕ, 1 < a → 1 < b → 1 < c → a ≤ x → b ≤ y → c ≤ r →
       180*((a-1)*(b-1)*(c-1)) < 169*(a*b*c))
    (hphi : (y ∣ x^4+x^3+x^2+x+1 ∧ ¬ 11 ∣ x^4+x^3+x^2+x+1 ∧
             (41 ∣ x^4+x^3+x^2+x+1 → y = 41 ∨ r = 41)) ∨
            (x ∣ y^4+y^3+y^2+y+1 ∧ ¬ 11 ∣ y^4+y^3+y^2+y+1 ∧
             (41 ∣ y^4+y^3+y^2+y+1 → x = 41 ∨ r = 41))) : False := by
  obtain ⟨hx31,hx10⟩ := tens hx hxs hx5
  obtain ⟨_,hy10⟩ := tens hy hys hy5
  have hy41 : 41 ≤ y := by omega
  have hxb : x < 231 := by
    by_contra! h
    exact absurd (hu 231 231 19 (by decide) (by decide) (by decide) h (by omega) hrs) (by decide)
  have hrb : r < 181 := by
    by_contra! h
    exact absurd (hu 31 41 181 (by decide) (by decide) (by decide) hx31 hy41 h) (by decide)
  have h2 : 61*((x^2+x+1)*(r^2+r+1)) ≤ 65*(x^2*r^2) := by
    have hh := Nat.mul_le_mul_left (61*((x^2+x+1)*(r^2+r+1))) (show y^2 ≤ y^2+y+1 by omega)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hy.pos 2)
    linarith only [hh,hl]
  have hi := List.all_eq_true.mp small_rows (x/10) (List.mem_range.mpr (by omega))
  rw [show 10*(x/10)+1 = x by omega, if_pos ⟨hx31,small_coprime hx hxs⟩] at hi
  have hj := List.all_eq_true.mp hi r (List.mem_range.mpr hrb)
  rw [if_pos ⟨hrs, small_coprime hr (by omega), hxr, h2,
    hu x x r hx.one_lt hx.one_lt hr.one_lt le_rfl hxy.le le_rfl⟩, Bool.and_eq_true] at hj
  have hyb : y < 760 := by
    by_contra! h
    exact (not_lt_of_ge (of_decide_eq_true hj.1))
      (hu x 760 r hx.one_lt (by decide) hr.one_lt le_rfl h le_rfl)
  have ht := List.all_eq_true.mp hj.2 (y/10) (List.mem_range.mpr (by omega))
  rw [show 10*(y/10)+1 = y by omega] at ht
  exact (of_decide_eq_true ht) ⟨hxy,small_coprime hy hys,hyr,hl,
    hu x y r hx.one_lt hy.one_lt hr.one_lt le_rfl le_rfl le_rfl,hphi⟩

theorem support3 {p q r e f g t : ℕ} (ht : t.Prime)
    (hd : t ∣ p^e*(q^f*r^g)) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    t = p ∨ t = q ∨ t = r := by
  rcases ht.dvd_mul.mp hd with h | h
  · exact Or.inl ((Nat.dvd_prime hp).mp (ht.dvd_of_dvd_pow h) |>.resolve_left ht.ne_one)
  rcases ht.dvd_mul.mp h with h | h
  · exact Or.inr (Or.inl ((Nat.dvd_prime hq).mp (ht.dvd_of_dvd_pow h) |>.resolve_left ht.ne_one))
  · exact Or.inr (Or.inr ((Nat.dvd_prime hr).mp (ht.dvd_of_dvd_pow h) |>.resolve_left ht.ne_one))

theorem too_large_pair {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hps : 17 ≤ p) (hqs : 17 ≤ q) (hp5 : p % 5 = 1) (hq5 : q % 5 = 1) (hpq : p ≠ q)
    (hr : 181 ≤ r)
    (hu : ∀ a b c : ℕ, 1 < a → 1 < b → 1 < c → a ≤ p → b ≤ q → c ≤ r →
       180*((a-1)*(b-1)*(c-1)) < 169*(a*b*c)) : False := by
  obtain ⟨hp31,hp10⟩ := tens hp hps hp5
  obtain ⟨hq31,hq10⟩ := tens hq hqs hq5
  rcases lt_or_gt_of_ne hpq with h | h
  · exact absurd (hu 31 41 181 (by decide) (by decide) (by decide) hp31 (by omega) hr) (by decide)
  · exact absurd (hu 41 31 181 (by decide) (by decide) (by decide) (by omega) hq31 hr) (by decide)

theorem exclude_three {u b p q r e f g : ℕ}
    (hb : 1 ≤ b) (hu : 0 < u) (hu' : u = p^e*(q^f*r^g))
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g ∨ 181 ≤ r)
    (hps : 17 ≤ p) (hqs : 17 ≤ q) (hrs : 17 ≤ r)
    (hp5 : p % 5 = 1) (hq5 : q % 5 = 1) (hpq : p ≠ q)
    (hpw : ¬ p ∣ q^f*r^g) (hqr : ¬ q ∣ r^g)
    (hmin : ∀ t : ℕ, t.Prime → t ∣ u → 17 ≤ t)
    (heq : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2)
    (hedge : q ∣ p^4+p^3+p^2+p+1)
    (ht : ∀ t : ℕ, t.Prime → t ≠ 5 → t ∣ p^4+p^3+p^2+p+1 → t ∣ q^f*r^g) : False := by
  obtain ⟨hlo,hhi⟩ := ratio_window hb hu heq
  have hsig := split_sigma hp hpw hu'
  rw [split_sigma hq hqr (rfl : q^f*r^g = _), ← pow_mul, mul_comm g 2, ← mul_assoc] at hsig
  have hsq : u^2 = p^(2*e)*q^(2*f)*r^(2*g) := by
    rw [hu',mul_pow,mul_pow,← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm e 2, mul_comm f 2, mul_comm g 2, mul_assoc]
  rw [hsig,hsq] at hlo hhi
  have hbound : ∀ a b c : ℕ, 1 < a → 1 < b → 1 < c → a ≤ p → b ≤ q → c ≤ r →
       180*((a-1)*(b-1)*(c-1)) < 169*(a*b*c) :=
    fun _ _ _ => bound3 hp hq hr hlo
  rcases hg with hg | hg
  case inr => exact too_large_pair hp hq hps hqs hp5 hq5 hpq hg hbound
  have hpr : p ≠ r := fun h => hpw (dvd_mul_of_dvd_right (h ▸ dvd_pow_self _ hg.ne') _)
  have hqr' : q ≠ r := fun h => hqr (h ▸ dvd_pow_self _ hg.ne')
  by_cases h17 : r = 17
  · subst r
    have h17u : 17 ∣ u := by
      rw [hu']
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ hg.ne') _) _
    obtain ⟨a,b,ha,hb',hau,hbu,hab,ha1,hb1⟩ := forced_seventeen hu.ne' h17u hmin heq
    rw [hu'] at hau hbu
    have ha' := support3 ha hau hp hq hr
    have hb'' := support3 hb' hbu hp hq hr
    have hp17 : p % 17 = 1 := by omega
    have hq17 : q % 17 = 1 := by omega
    exact absurd (hbound 1021 1021 17 (by decide) (by decide) (by decide)
      (both_primes hp hps hp5 hp17) (both_primes hq hqs hq5 hq17) le_rfl) (by decide)
  have hr19 : 19 ≤ r := by
    have h18 : r ≠ 18 := by rintro rfl; norm_num at hr
    omega
  have h11 : ¬ 11 ∣ p^4+p^3+p^2+p+1 := by
    intro hd
    have h11p : Nat.Prime 11 := by norm_num
    have hd' := ht 11 h11p (by decide) hd
    have hle := hmin 11 h11p (by rw [hu']; exact dvd_mul_of_dvd_right hd' _)
    omega
  have h41 : 41 ∣ p^4+p^3+p^2+p+1 → q = 41 ∨ r = 41 := by
    intro hd
    have h41p : Nat.Prime 41 := by norm_num
    rcases h41p.dvd_mul.mp (ht 41 h41p (by decide) hd) with h | h
    · exact Or.inl ((hq.dvd_iff_eq (by decide : 41 ≠ 1)).mp (h41p.dvd_of_dvd_pow h))
    · exact Or.inr ((hr.dvd_iff_eq (by decide : 41 ≠ 1)).mp (h41p.dvd_of_dvd_pow h))
  have hl := floor3 hp hq hr he hf hg hhi
  rcases lt_or_gt_of_ne hpq with h | h
  · exact exclude_rows hp hq hr hps hqs hr19 hp5 hq5 h hpr hqr' hl hbound
      (Or.inl ⟨hedge,h11,h41⟩)
  · refine exclude_rows hq hp hr hqs hps hr19 hq5 hp5 h hqr' hpr ?_ ?_ (Or.inr ⟨hedge,h11,h41⟩)
    · rwa [mul_comm (q^2+q+1), mul_comm (q^2)]
    · intro a b c ha hb' hc ha' hb'' hc'
      rw [mul_comm (a-1) (b-1), mul_comm a b]
      exact hbound b a c hb' ha hc hb'' ha' hc'

theorem one_block_or_two {z : ℕ} (hz : z ≠ 0) :
    (∃ r g : ℕ, r.Prime ∧ z = r^g ∧ (0 < g ∨ 181 ≤ r) ∧ (0 < g → r ∣ z)) ∨
    (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ∣ z ∧ t ∣ z ∧ r ≠ t) := by
  by_cases hz1 : z = 1
  · exact Or.inl ⟨191,0,by norm_num,by simpa using hz1,Or.inr (by decide),by simp⟩
  obtain ⟨r,hr,hrz⟩ := Nat.exists_prime_and_dvd hz1
  obtain ⟨g,v,hrv,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz r hr.ne_one
  have hg : 0 < g := by
    by_contra! h
    rw [he,Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hrz
    exact hrv hrz
  by_cases hv : v = 1
  · exact Or.inl ⟨r,g,hr,by rwa [hv,mul_one] at he,Or.inl hg,fun _ => hrz⟩
  obtain ⟨t,ht,htv⟩ := Nat.exists_prime_and_dvd hv
  exact Or.inr ⟨r,t,hr,ht,hrz,by rw [he]; exact dvd_mul_of_dvd_right htv _,
    fun h => hrv (h ▸ htv)⟩

/-- Reduce the numerator of the ratio to a fixed factor times a power of 13. -/
theorem eliminate_b {S u b : ℕ} (hb : 1 ≤ b) (h3 : ¬ 3 ∣ u)
    (h5 : ¬ 5 ∣ u) (h13 : ¬ 13 ∣ u) (h5s : 5 ∣ S)
    (he : S * (13^(2*b+1)-1) = 180*13^(2*b-1)*u^2)
    (hlo : 180*u^2 < 169*S) :
    let g := S.gcd (u^2)
    let D := 169*S - 180*u^2
    D * 13^(2*b-1) = S ∧ S.factorization 13 = 2*b-1 ∧
      ((¬ 3 ∣ S ∧ D = 5*g) ∨ (3 ∣ S ∧ D = 15*g)) := by
  let g := S.gcd (u^2)
  let D := 169*S - 180*u^2
  have hD : D + 180*u^2 = 169*S := Nat.sub_add_cancel hlo.le
  have hD0 : 0 < D := Nat.sub_pos_of_lt hlo
  have hpow : 13^(2*b+1) = 169*13^(2*b-1) := by
    rw [show 2*b+1 = 2+(2*b-1) by omega, pow_add]
    rfl
  have hK : D * 13^(2*b-1) = S := by
    have hh := congrArg (fun x => x * 13^(2*b-1)) hD
    have hh' : S * (169 * 13^(2*b-1)) = 180*13^(2*b-1)*u^2 + S := by
      rw [← he, ← hpow, Nat.mul_sub, mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right S (by positivity)
    linarith only [hh,hh']
  have hds : D ∣ S := ⟨_,hK.symm⟩
  have h12 : 12 ∣ 13^(2*b+1)-1 := by
    have h := (show 13 ≡ 1 [MOD 12] by decide).pow (2*b+1)
    rw [one_pow] at h
    exact (Nat.modEq_iff_dvd' (show 1 ≤ 13^(2*b+1) from one_le_pow₀ (by decide))).mp h.symm
  have hd15 : D ∣ 15*u^2 := by
    obtain ⟨v,hv⟩ := h12
    rw [← hK,hv] at he
    exact ⟨v,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 12*13^(2*b-1)) (by
      linarith only [he])⟩
  have hgd : g ∣ D := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  have hdg : D ∣ 15*g := by
    unfold g
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right hds _) hd15
  have h5d : 5 ∣ D := Nat.dvd_sub (dvd_mul_of_dvd_right h5s _) (dvd_mul_of_dvd_left (by decide) _)
  have hc5 : Nat.Coprime 5 g := Nat.prime_five.coprime_iff_not_dvd.mpr
    (fun h => h5 (Nat.prime_five.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right _ _))))
  have h5g := hc5.mul_dvd_of_dvd_of_dvd h5d hgd
  have hp : Nat.Prime 13 := by norm_num
  have hn13 : ¬ 13 ∣ D := by
    intro hd
    rcases hp.dvd_mul.mp (hd.trans hd15) with h|h
    · exact (by decide : ¬ 13 ∣ 15) h
    · exact h13 (hp.dvd_of_dvd_pow h)
  refine ⟨hK,?_,?_⟩
  · rw [← hK,Nat.factorization_mul hD0.ne' (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn13, zero_add, hp.factorization_pow, Finsupp.single_eq_same]
  · by_cases hs : 3 ∣ S
    · have h3d : 3 ∣ D := Nat.dvd_sub (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_left (by decide) _)
      have hc : Nat.Coprime 3 g := Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right _ _))))
      have h3g : Nat.Coprime 3 (5*g) := (by decide : Nat.Coprime 3 5).mul_right hc
      exact Or.inr ⟨hs, Nat.dvd_antisymm hdg (by
        rw [show (15 : ℕ) = 3*5 from rfl, mul_assoc]
        exact h3g.mul_dvd_of_dvd_of_dvd h3d h5g)⟩
    · have hc : Nat.Coprime 3 D := Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun h => hs (h.trans hds))
      rw [show (15 : ℕ) = 3*5 from rfl, mul_assoc] at hdg
      exact Or.inl ⟨hs,Nat.dvd_antisymm (hc.symm.dvd_of_dvd_mul_left hdg) h5g⟩

theorem force_61 {u b : ℕ} (hs : ¬ 3 ∣ sigma 1 (u^2))
    (he : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2) :
    61^2 ∣ u := by
  have h9 : 9 ∣ 13^(2*b+1)-1 := by
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hs).pow_left 2
    apply hc.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3^2 ∣ 180) _) _
  have hm := (ZMod.natCast_eq_zero_iff _ 9).mpr h9
  rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (13 : ℕ))), Nat.cast_pow,
    Nat.cast_one, sub_eq_zero] at hm
  have h3 : 3 ∣ 2*b+1 := by
    have hc : (13 : ZMod 9)^3 = 1 := by decide
    have ho := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hc)
    have ho3 := ho.resolve_left (fun h => (by decide : (13 : ZMod 9) ≠ 1) (orderOf_eq_one_iff.mp h))
    have hd := orderOf_dvd_of_pow_eq_one hm
    norm_num at hd
    rwa [ho3] at hd
  have h61 : 61 ∣ 13^(2*b+1)-1 := by
    obtain ⟨n,hn⟩ := h3
    rw [hn,pow_mul]
    have hh := (show 13^3 ≡ 1 [MOD 61] by decide).pow n
    rw [one_pow] at hh
    exact (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (13 : ℕ)^3))).mp hh.symm
  have hr := dvd_mul_of_dvd_right h61 (sigma 1 (u^2))
  rw [he] at hr
  have hp : Nat.Prime 61 := by norm_num
  have hc := (by decide : Nat.Coprime 61 180).mul_right
    ((by decide : Nat.Coprime 61 13).pow_right (2*b-1))
  obtain ⟨v,hv⟩ := hp.dvd_of_dvd_pow (hc.dvd_of_dvd_mul_left hr)
  by_cases hv' : 61 ∣ v
  · rw [hv,sq]
    exact Nat.mul_dvd_mul_left 61 hv'
  exfalso
  apply hs
  have he' : u = 61^1*v := by simpa using hv
  rw [split_sigma hp hv' he', sigma_one_apply_prime_pow hp]
  exact dvd_mul_of_dvd_left (by decide) _

theorem exclude_pair {u p : ℕ} (hu : 0 < u) (hpu : p ∣ u) (h61 : 61 ∣ u)
    (hp : p.Prime) (hc : Nat.Coprime p 61)
    (hd : 65*(p^2*61^2) < 61*((p^2+p+1)*(61^2+61+1)))
    (hhi : 61*sigma 1 (u^2) ≤ 65*u^2)
    (lift_dvd : ∀ d c : ℕ, 0 < d → 0 < c → sigma 1 d * c ≤ sigma 1 (d*c)) : False := by
  obtain ⟨v,hv⟩ := hc.mul_dvd_of_dvd_of_dvd hpu h61
  have hv0 : 0 < v := by
    by_contra! h
    have : v = 0 := by omega
    rw [hv,this,mul_zero] at hu
    omega
  have hsig : sigma 1 (p^2*61^2) = (p^2+p+1)*(61^2+61+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2),
      sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61)]
    simp [Finset.sum_range_succ]
    ring
  have hl := lift_dvd (p^2*61^2) (v^2) (by have := hp.pos; positivity) (by positivity)
  rw [hsig] at hl
  rw [hv,mul_pow,mul_pow] at hhi
  have h := Nat.mul_lt_mul_of_pos_right hd (pow_pos hv0 2)
  linarith only [h,hl,hhi]

theorem large_support {u b p q e w : ℕ}
    (hu : 0 < u) (hb : 1 ≤ b) (huw : u = p^e*w)
    (hp : p.Prime) (hq : q.Prime) (he : 0 < e) (hpw : ¬ p ∣ w) (hqw : q ∣ w)
    (hp5 : p % 5 = 1) (hq5 : q % 5 = 1) (hpq : p ≠ q)
    (hmin : ∀ t : ℕ, t.Prime → t ∣ u → 17 ≤ t)
    (heq : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2)
    (hedge : q ∣ p^4+p^3+p^2+p+1)
    (ht : ∀ t : ℕ, t.Prime → t ≠ 5 → t ∣ p^4+p^3+p^2+p+1 → t ∣ w) :
    ∃ f z : ℕ, w = q^f*z ∧ 0 < f ∧ ¬ q ∣ z ∧
      ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ∣ z ∧ t ∣ z ∧ r ≠ t := by
  have hw : w ≠ 0 := fun h => hu.ne' (by rw [huw,h,mul_zero])
  obtain ⟨f,z,hqz,hwz⟩ := Nat.exists_eq_pow_mul_and_not_dvd hw q hq.ne_one
  have hf : 0 < f := by
    by_contra! h
    rw [hwz,Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at hqw
    exact hqz hqw
  have hz : z ≠ 0 := fun h => hw (by rw [hwz,h,mul_zero])
  refine ⟨f,z,hwz,hf,hqz,?_⟩
  rcases one_block_or_two hz with ⟨r,g,hr,hz',hg,hrz⟩ | h
  case inr => exact h
  have hps := hmin p hp (by rw [huw]; exact dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _)
  have hqs := hmin q hq (by rw [huw]; exact dvd_mul_of_dvd_right hqw _)
  have hrs : 17 ≤ r := by
    rcases hg with h|h
    · apply hmin r hr
      rw [huw,hwz]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hrz h) _) _
    · omega
  rw [hwz,hz'] at huw hpw ht
  rw [hz'] at hqz
  exact (exclude_three hb hu huw hp hq hr he hf hg hps hqs hrs hp5 hq5 hpq hpw hqz
    hmin heq hedge ht).elim

theorem three_donor {u : ℕ} (hu : u ≠ 0) (hs : 3 ∣ sigma 1 (u^2))
    (h9 : ¬ 9 ∣ sigma 1 (u^2)) :
    ∃ r a v : ℕ, r.Prime ∧ r % 3 = 1 ∧ 3 ∣ 2*a+1 ∧ u = r^a*v ∧ ¬ r ∣ v ∧
      ¬ 3 ∣ sigma 1 (v^2) := by
  obtain ⟨r,a,v,hr,_,hrv,huv,hd⟩ := source_block Nat.prime_three u hu hs
  obtain ⟨hr1,ha⟩ := fermat_source (k:=1) Nat.prime_three rfl hr hd
  refine ⟨r,a,v,hr,hr1,ha,huv,hrv,?_⟩
  intro h
  apply h9
  rw [split_sigma hr hrv huv]
  exact Nat.mul_dvd_mul hd h

theorem three_once {u b : ℕ} (h3 : ¬ 3 ∣ u)
    (he : sigma 1 (u ^ 2) * (13 ^ (2*b+1) - 1) = 180 * 13 ^ (2*b-1) * u ^ 2) :
    ¬ 9 ∣ sigma 1 (u^2) := by
  intro h9
  have h13 : 3 ∣ 13^(2*b+1)-1 := by
    have h := (show 13 ≡ 1 [MOD 3] by decide).pow (2*b+1)
    rw [one_pow] at h
    exact (Nat.modEq_iff_dvd' (show 1 ≤ 13^(2*b+1) from one_le_pow₀ (by decide))).mp h.symm
  have h27 := Nat.mul_dvd_mul h9 h13
  rw [he,show (180 : ℕ) = 9*20 from rfl,mul_assoc,mul_assoc] at h27
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) h27
  simp only [Nat.prime_three.dvd_mul] at h
  rcases h with h|h|h
  · exact (by decide : ¬ 3 ∣ 20) h
  · exact (by decide : ¬ 3 ∣ 13) (Nat.prime_three.dvd_of_dvd_pow h)
  · exact h3 (Nat.prime_three.dvd_of_dvd_pow h)

theorem main : H1 → H2 → OMA.R_oeis_a388012_R1_H1_R2.H1 := by
  intro h1 h2 u b hb _ h3 h5 h13 hmin _ heq
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h => h5 (h ▸ dvd_zero _))
  obtain ⟨p,e,w,q,hp,hp5,he5,hpw,huw,hw,hq,hq5,hpq,hqw,hedge,ht⟩ := forced_pair h5 heq
  have he : 0 < e := by omega
  obtain ⟨f,z,hwz,hf,hqz,hz⟩ := large_support hu hb huw hp hq he hpw hqw hp5 hq5 hpq
    hmin heq hedge ht
  have hT : sigma 1 (w^2) = (∑ j ∈ Finset.range (2*f+1), q^j) * sigma 1 (z^2) := by
    rw [split_sigma hq hqz hwz, sigma_one_apply_prime_pow hq]
  have hS : sigma 1 (u^2) = (∑ j ∈ Finset.range (2*e+1), p^j) * sigma 1 (w^2) := by
    rw [split_sigma hp hpw huw, sigma_one_apply_prime_pow hp]
  obtain ⟨hlo,hhi⟩ := ratio_window hb hu heq
  obtain ⟨hK,hv,hcases⟩ := eliminate_b hb h3 h5 h13 (five_exact h5 heq).1 heq hlo
  have ho : Odd ((sigma 1 (u^2)).factorization 13) := ⟨b-1, by omega⟩
  rcases hcases with ⟨hs,hd⟩ | ⟨hs,hd⟩
  · have h61 := force_61 hs heq
    have hd61 : 61 ∣ u := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h61
    have h23 : ∀ t : ℕ, t.Prime → t ∣ u → 23 ≤ t := by
      intro t htp htu
      have hts := hmin t htp htu
      have h17 : t ≠ 17 := by
        rintro rfl
        exact exclude_pair hu htu hd61 htp (by decide) (by decide) hhi
          OMA.R_oeis_a388012_R1.sigma_mul_le
      have h19 : t ≠ 19 := by
        rintro rfl
        exact exclude_pair hu htu hd61 htp (by decide) (by decide) hhi
          OMA.R_oeis_a388012_R1.sigma_mul_le
      have h21 : t ≠ 21 := by rintro rfl; norm_num at htp
      have := htp.eq_two_or_odd
      omega
    have ha := h1 p e q f z
    try dsimp only at ha
    rw [← hwz, ← huw, ← hT, ← hS] at ha
    apply ha hp hq hpq hp5 hq5 he5 hf hpw hqz hw hedge ht hz h23 h61 hs ho
    · rw [hv, ← hd]
      exact hK.symm
    · omega
  · have h9 := three_once h3 heq
    have ha := h2 p e q f z
    try dsimp only at ha
    rw [← hwz, ← huw, ← hT, ← hS] at ha
    apply ha hp hq hpq hp5 hq5 he5 hf hpw hqz hw hedge ht hz hmin hs h9
      (three_donor hu.ne' hs h9) (fun h => forced_seventeen hu.ne' h hmin heq) ho
    · rw [hv, ← hd]
      exact hK.symm
    · omega

end OMA.R_oeis_a388012_R1_H1_R2_H1_R2

