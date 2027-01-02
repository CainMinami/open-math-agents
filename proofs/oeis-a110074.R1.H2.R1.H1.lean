import OMAReductions.R_oeis_a110074_R1_H2_R1
import Mathlib

/-!
After removing small prime factors the equation has coefficients a,b.
With k factors left and p the least of them, (a-b)p < ka. For the final
factor the equation fixes p exactly. Any integral candidate that remains
would force the last factor to be divisible by five.
-/
namespace Four110074

def cap (k a b : ℕ) := k*a/(a-b) + 1

theorem below {p k a b : ℕ} (h : b < a) (hh : (a-b)*p < k*a) : p < cap k a b := by
  apply Nat.lt_succ_of_le
  rw [Nat.le_div_iff_mul_le (by omega : 0 < a-b), Nat.mul_comm]
  exact hh.le

theorem previous {a b k p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h : b*p < a*(p-1)) (hh : (a*(p-1)-b*p)*q < k*(a*(p-1))) :
    b < a ∧ (a-b)*p < (k+1)*a := by
  have hap : a*(p-1)+a = a*p := by rw [← Nat.mul_succ, show (p-1).succ = p by omega]
  have hb : b < a := by
    by_contra! hn
    have := Nat.mul_le_mul_right p hn
    omega
  refine ⟨hb,?_⟩
  have eq : (a-b)*p = (a*(p-1)-b*p)+a := by rw [Nat.sub_mul]; omega
  have bd := lt_of_le_of_lt (Nat.mul_le_mul_left (a*(p-1)-b*p) hpq) hh
  have bd' := lt_of_lt_of_le bd (Nat.mul_le_mul_left k (show a*(p-1) ≤ a*p by omega))
  rw [← Nat.mul_assoc] at bd'
  have : a*(p-1)-b*p < k*a := Nat.lt_of_mul_lt_mul_right bd'
  rw [eq,Nat.succ_mul]
  omega

theorem last {a b s : ℕ} (ha : 1 < a) (hs : 1 ≤ s)
    (eq : a*(s-1)+1 = b*s) : b < a ∧ (a-b)*s = a-1 := by
  have has : a*(s-1)+a = a*s := by rw [← Nat.mul_succ, show (s-1).succ = s by omega]
  constructor
  · by_contra! hn
    have := Nat.mul_le_mul_right s hn
    omega
  · rw [Nat.sub_mul]
    omega


def sweep (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && sweep f n

theorem swept {f : ℕ → Bool} {n : ℕ} (h : sweep f n = true) {x : ℕ} (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep, Bool.and_eq_true] at h
    rcases (Nat.lt_succ_iff.mp hx).eq_or_lt with rfl|lt
    · exact h.1
    · exact ih h.2 lt

def checkR (p q : ℕ) : Bool :=
  let a := 6*(p-1)*(q-1)
  let b := 5*p*q
  sweep (fun r =>
    let c := a*(r-1)
    let d := b*r
    decide (r ≤ q) || decide (c ≤ d) || (c-1)%(c-d) != 0 ||
      decide ((c-1)/(c-d) ≤ r) || (c-1)/(c-d)%5 == 0) (cap 2 a b)

def checkQ (p : ℕ) : Bool :=
  sweep (fun q => decide (q ≤ p) || !decide q.Prime || checkR p q)
    (cap 3 (6*(p-1)) (5*p))

def checkP : Bool := sweep (fun p =>
  decide (p < 7) || !decide p.Prime || checkQ p) (cap 4 6 5)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem certified : checkP = true := by decide +kernel

theorem exclude {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp7 : 7 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hs5 : ¬ 5 ∣ s)
    (eq : 6*(p-1)*(q-1)*(r-1)*(s-1)+1 = 5*p*q*r*s) : False := by
  let a := 6*(p-1)
  let b := 5*p
  let c := a*(q-1)
  let d := b*q
  let u := c*(r-1)
  let v := d*r
  have big : 1 < u := by
    have pa : 1 < a := by dsimp [a]; omega
    have pc : 1 < c := lt_of_lt_of_le pa (Nat.le_mul_of_pos_right _ (by omega))
    exact lt_of_lt_of_le pc (Nat.le_mul_of_pos_right _ (by omega))
  have hl : v < u ∧ (u-v)*s = u-1 := last big (by omega) eq
  have hr : d < c ∧ (c-d)*r < 2*c :=
    previous (k := 1) (by omega) hrs.le hl.1 (by change (u-v)*s < 1*u; omega)
  have hq' : b < a ∧ (a-b)*q < 3*a :=
    previous (by omega) hqr.le hr.1 hr.2
  have hp' : 5 < 6 ∧ (6-5)*p < 4*6 :=
    previous (by omega) hpq.le hq'.1 hq'.2
  have chk := certified
  unfold checkP at chk
  have checkq := swept chk (below hp'.1 hp'.2)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    Nat.not_lt.mpr hp7, hp, not_true_eq_false, false_or] at checkq
  unfold checkQ at checkq
  have checkr := swept checkq (below hq'.1 hq'.2)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    Nat.not_le.mpr hpq, hq, not_true_eq_false, false_or] at checkr
  unfold checkR at checkr
  have test := swept checkr (below hr.1 hr.2)
  change (decide (r ≤ q) || decide (u ≤ v) || (u-1)%(u-v) != 0 ||
    decide ((u-1)/(u-v) ≤ r) || (u-1)/(u-v)%5 == 0) = true at test
  have hdiv : u-v ∣ u-1 := ⟨s,hl.2.symm⟩
  have quo : (u-1)/(u-v) = s := by
    rw [← hl.2, Nat.mul_div_cancel_left _ (by omega)]
  simp [Nat.not_le.mpr hqr, Nat.not_le.mpr hl.1, Nat.mod_eq_zero_of_dvd hdiv,
    quo, Nat.not_le.mpr hrs, ← Nat.dvd_iff_mod_eq_zero, hs5] at test

end Four110074

theorem OMA.solution : OMA.R_oeis_a110074_R1_H2_R1.H1 := by
  intro v ho hc h5 hs hlen he _
  have hprod := Nat.prod_primeFactorsList hs.ne_zero
  have small (p : ℕ) (hm : p ∈ v.primeFactorsList) : 7 ≤ p ∧ p.Prime := by
    have hp := Nat.prime_of_mem_primeFactorsList hm
    have hd := Nat.dvd_of_mem_primeFactorsList hm
    refine ⟨?_,hp⟩
    by_contra! hn
    have h2 := ho.not_two_dvd_nat
    have h3 := Nat.prime_three.coprime_iff_not_dvd.mp hc
    interval_cases p <;> norm_num at hp <;> contradiction
  obtain ⟨p,q,r,s,hl⟩ := List.length_eq_four.mp hlen
  obtain ⟨h7,hp⟩ := small p (by simp [hl])
  obtain ⟨_,hq⟩ := small q (by simp [hl])
  obtain ⟨_,hr⟩ := small r (by simp [hl])
  obtain ⟨_,hs'⟩ := small s (by simp [hl])
  have ds := Nat.dvd_of_mem_primeFactorsList (show s ∈ v.primeFactorsList by simp [hl])
  have hs5 : ¬ 5 ∣ s := fun hd => h5 (dvd_trans hd ds)
  have sorted := (Nat.primeFactorsList_sorted v).pairwise
  have nodup := hs.nodup_primeFactorsList
  simp [hl] at sorted nodup hprod
  have hpq : p < q := by grind
  have hqr : q < r := by grind
  have hrs : r < s := by grind
  have cr := (Nat.coprime_primes hr hs').mpr hrs.ne
  have cq := ((Nat.coprime_primes hq hr).mpr hqr.ne).mul_right
    ((Nat.coprime_primes hq hs').mpr (hqr.trans hrs).ne)
  have cp := ((Nat.coprime_primes hp hq).mpr hpq.ne).mul_right
    (((Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne).mul_right
      ((Nat.coprime_primes hp hs').mpr (hpq.trans (hqr.trans hrs)).ne))
  rw [← hprod, Nat.totient_mul cp, Nat.totient_mul cq, Nat.totient_mul cr,
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr, Nat.totient_prime hs'] at he
  exact Four110074.exclude hp hq h7 hpq hqr hrs hs5 (by simpa only [mul_assoc] using he)
