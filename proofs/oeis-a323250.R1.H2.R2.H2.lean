import OMAReductions.R_oeis_a323250_R1_H2_R2
import Mathlib

/-!
For each prime p in the support, the exponent plus one is a positive
power of three. Thus p²+p+1 divides the divisor sum. At p=3 the modulus
13 rules out the sixth power. For odd s we also use that -3 is a square
modulo p²+p+1, via (2p+1)².
-/
namespace Support323250

def phi3 (p : ℕ) := p^2+p+1

theorem thirds (p m : ℕ) : phi3 p ∣ ∑ i ∈ Finset.range (3*m), p^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    rw [show (∑ i ∈ Finset.range 3, p^(3*m+i)) = p^(3*m) * phi3 p by
      simp [Finset.sum_range_succ, pow_add, phi3]
      ring]
    exact dvd_mul_left _ _

theorem cyclotomic {k s p : ℕ} (hk : k ≠ 0) (ht : k.divisors.card = 3^s)
    (hp : p.Prime) (hd : p ∣ k) : phi3 p ∣ ∑ d ∈ k.divisors, d := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,hk⟩
  have hv : k.factorization p + 1 ∣ 3^s := by
    rw [← ht, Nat.card_divisors hk]
    exact Finset.dvd_prod_of_mem _ hmem
  have pos := hp.factorization_pos_of_dvd hk hd
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
  have ht3 : 3 ∣ k.factorization p + 1 := by
    cases u with
    | zero => simp at hu; omega
    | succ u => rw [hu, pow_succ]; exact dvd_mul_left _ _
  obtain ⟨m,hm⟩ := ht3
  have hsum := ((Nat.coprime_ordCompl hp hk).pow_left (k.factorization p)).sum_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self] at hsum
  rw [hsum]
  apply dvd_mul_of_dvd_left
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow hp, hm]
  exact thirds p m

theorem not_three {n s : ℕ} (hs : ¬ 3 ∣ s) (h : n^6 ≡ 3^s [MOD 13]) : False := by
  have red : 3^s ≡ 3^(s%3) [MOD 13] := by
    have step : 3^3 ≡ 1 [MOD 13] := by decide
    calc
      3^s = 3^(s%3) * (3^3)^(s/3) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 3^(s%3) [MOD 13] := by simpa using (step.pow (s/3)).mul_left (3^(s%3))
  have table : ∀ x : Fin 13, (x.val^6)%13 ≠ 3 ∧ (x.val^6)%13 ≠ 9 := by decide +kernel
  have r : n % 13 ≡ n [MOD 13] := Nat.mod_mod _ _
  have h' := (r.pow 6).trans (h.trans red)
  have hx := table ⟨n%13, Nat.mod_lt _ (by decide)⟩
  change (n%13)^6%13 ≠ 3 ∧ (n%13)^6%13 ≠ 9 at hx
  rcases (show s%3 = 1 ∨ s%3 = 2 by omega) with he|he
  · rw [he] at h'
    exact hx.1 h'
  · rw [he] at h'
    exact hx.2 h'

theorem factor4 (a : ℕ) (ha : a%4 = 3) : ∃ q : ℕ, q.Prime ∧ q ∣ a ∧ q%4 = 3 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a.Prime
    · exact ⟨a,h,dvd_refl _,ha⟩
    obtain ⟨b,hd,b2,ba⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ a) h
    obtain ⟨c,rfl⟩ := hd
    have bc : b%4 = 3 ∨ c%4 = 3 := by
      rw [Nat.mul_mod] at ha
      have hb := Nat.mod_lt b (by decide : 0 < 4)
      have hc := Nat.mod_lt c (by decide : 0 < 4)
      interval_cases b%4 <;> interval_cases c%4 <;> simp_all
    rcases bc with hb|hc
    · obtain ⟨q,hq,d,r⟩ := ih b ba hb
      exact ⟨q,hq,dvd_mul_of_dvd_left d _,r⟩
    · have ca : c < b*c := by nlinarith
      obtain ⟨q,hq,d,r⟩ := ih c ca hc
      exact ⟨q,hq,dvd_mul_of_dvd_right d _,r⟩

theorem odd_case {p n s : ℕ} (hs : Odd s) (hp : p%3 = 2)
    (h : n^6 ≡ 3^s [MOD phi3 p]) : p%4 ≠ 1 := by
  intro h1
  have m4 : phi3 p % 4 = 3 := by
    rw [phi3, sq, Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod, h1]
  have m3 : ¬ 3 ∣ phi3 p := by
    rw [Nat.dvd_iff_mod_eq_zero, phi3, sq, Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod, hp]
    decide
  obtain ⟨q,hq,dq,h4⟩ := factor4 _ m4
  have : Fact q.Prime := ⟨hq⟩
  have hnz : (3 : ZMod q) ≠ 0 := by
    have nq : ¬ q ∣ 3 := by
      intro hq3
      have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
      exact m3 (eq ▸ dq)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 q).mp nq
  have hh := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (h.of_dvd dq)
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr dq
  unfold phi3 at hz
  push_cast at hh hz
  have hy : (n : ZMod q)^3 ≠ 0 := by
    intro h0
    apply pow_ne_zero s hnz
    rw [← hh, show 6 = 3*2 by decide, pow_mul, h0, zero_pow (by decide : 2 ≠ 0)]
  have neg : (2*(p : ZMod q)+1)^2 = -3 := by linear_combination 4 * hz
  obtain ⟨t,rfl⟩ := hs
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (2*(p : ZMod q)+1)*3^t) hy _ h4
  rw [mul_pow, neg, ← pow_mul, ← pow_mul, show 3*2 = 6 by decide, hh, pow_succ (3 : ZMod q) (2*t)]
  ring

end Support323250

open Support323250

theorem OMA.solution : OMA.R_oeis_a323250_R1_H2_R2.H2 := by
  intro n s hn ho ht h hs
  have hn0 : n^2 ≠ 0 := pow_ne_zero _ hn.ne'
  rw [ht, ← pow_mul, show 2*3 = 6 by decide] at h
  have hd : ¬ 3 ∣ n^2 := by
    intro h3
    exact not_three hs (h.of_dvd (cyclotomic hn0 ht Nat.prime_three h3))
  refine ⟨hd, ?_⟩
  intro p hp dp
  have cy := cyclotomic hn0 ht hp dp
  have h3 : p%3 = 2 := by
    have nz : ¬ 3 ∣ p := fun hd' => hd (dvd_trans hd' dp)
    by_contra h2
    have h1 : p%3 = 1 := by omega
    have div : 3 ∣ phi3 p := by
      rw [Nat.dvd_iff_mod_eq_zero, phi3, sq, Nat.add_mod, Nat.add_mod (p*p), Nat.mul_mod, h1]
    have ds : 3 ∣ 3^s := dvd_pow_self 3 (by omega : s ≠ 0)
    have d6 := (h.dvd_iff (dvd_trans div cy)).mpr ds
    exact hd (dvd_pow (Nat.prime_three.dvd_of_dvd_pow d6) (by decide : 2 ≠ 0))
  refine ⟨h3, fun os => ?_⟩
  have h4 := odd_case os h3 (h.of_dvd cy)
  have op := Nat.odd_iff.mp (Odd.of_dvd_nat ho dp)
  omega
