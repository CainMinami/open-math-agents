import OMAReductions.R_oeis_a302987_R2_H1_R1
import Mathlib

/-! Two prime divisors and their common odd exponent constraints.

Write n = t*q*r and e = gcd (n-2) (r-1). For fixed t and v = (r-1)/(4e),
the coprime numerator b = (t*q-2)/e is less than 4vt. Eliminating e
then confines the smaller exponent d to a finite divisor set independent
of either prime. The last hypothesis asks for uniformity in t and v.
-/

namespace OMA.R_oeis_a302987_R2_H1_R1_H1_R1

def H1 : Prop := ∀ m q : ℕ, Odd m → q.Prime → 3 < q → q ∣ 9^m+1 →
  let d := Nat.gcd m (q-1)
  4*d ∣ q-1 ∧ q ∣ 9^d+1

def H2 : Prop := ∀ t q r : ℕ, 5 ≤ t → 5 < q → q < r →
  let e := Nat.gcd (t*q*r-2) (r-1)
  4*e ∣ r-1 →
  ∃ v b : ℕ, 0 < v ∧ 0 < b ∧ b < 4*v*t ∧ b.Coprime (4*v) ∧
    r = 4*v*e+1 ∧ t*q = b*e+2

def H3 : Prop := ∀ t q r d e v b : ℕ, 5 ≤ t → 5 < q → q < r →
  r = 4*v*e+1 → t*q = b*e+2 →
  d ∣ q-1 → d ∣ t*q*r-2 → d ∣ (t-2)*(4*v*t+b)

def H4 : Prop := ∃ B : ℕ, ∀ t v b : ℕ, 5 ∣ t → ¬25 ∣ t → t%2 = 1 → ¬3 ∣ t →
  0 < v → 0 < b → b < 4*v*t → b.Coprime (4*v) →
  ∀ d : ℕ, d ∣ (t-2)*(4*v*t+b) →
  ∀ q : ℕ, q.Prime → 5 < q → 4*d ∣ q-1 → q ∣ 9^d+1 → b ∣ t*q-2 →
  let e := (t*q-2)/b
  let r := 4*v*e+1
  q < r → r.Prime → d ∣ t*q*r-2 → r ∣ 9^e+1 →
  ¬q ∣ t → ¬r ∣ t → (2*(t*q*r)-3).Prime → t ∣ 9^(t*q*r-2)+1 → q ≤ B

set_option maxHeartbeats 950000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a302987_R2_H1_R1.H1 := by
  intro extract param det small
  obtain ⟨B,hB⟩ := small
  refine ⟨max B 5,?_⟩
  intro n q r hprime hn ho h3 h5 h25 _ hit pq pr hqr hq hr sq sr
  by_cases hq5 : q ≤ 5
  · omega
  have hcop : q.Coprime r := pq.coprime_iff_not_dvd.mpr
    (fun h => hqr.ne ((Nat.prime_dvd_prime_iff_eq pq pr).mp h))
  obtain ⟨t,ht⟩ := hcop.mul_dvd_of_dvd_of_dvd hq hr
  have hn' : n = t*q*r := by rw [ht]; ring
  have htn : t ∣ n := ⟨q*r,by rw [hn']; ring⟩
  have h5t : 5 ∣ t := by
    rw [ht] at h5
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h5 with h|h
    · rcases (show Nat.Prime 5 by decide).dvd_mul.mp h with h|h
      · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pq).mp h
        omega
      · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp h
        omega
    exact h
  have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ht; omega)
  have ht5 := Nat.le_of_dvd ht0 h5t
  have hto : t%2 = 1 := by
    by_contra bad
    have h2 := dvd_trans (show 2 ∣ t by omega) htn
    omega
  have hit' : n ∣ 9^(n-2)+1 := by
    rw [show 9 = 3^2 by decide,← pow_mul,show 2*(n-2) = 2*n-4 by omega]
    exact hit
  have hodd : Odd (n-2) := Nat.odd_iff.mpr (by omega)
  let d := Nat.gcd (n-2) (q-1)
  let e := Nat.gcd (n-2) (r-1)
  obtain ⟨hd,hqd⟩ := extract (n-2) q hodd pq (by omega) (hq.trans hit')
  obtain ⟨he,hre⟩ := extract (n-2) r hodd pr (by omega) (hr.trans hit')
  have hpar := param t q r ht5 (by omega) hqr
  rw [← hn'] at hpar
  obtain ⟨v,b,hv,hb,hlt,hcop',hvr,hbt⟩ := hpar he
  have hdn : d ∣ t*q*r-2 := by rw [← hn']; exact Nat.gcd_dvd_left _ _
  have hdet := det t q r d e v b ht5 (by omega) hqr hvr hbt (Nat.gcd_dvd_right _ _) hdn
  have heq : t*q-2 = b*e := by rw [hbt,Nat.add_sub_cancel]
  have h := hB t v b h5t (fun h => h25 (h.trans htn)) hto
    (fun h => h3 (h.trans htn)) hv hb hlt hcop' d hdet q pq (by omega) hd hqd ⟨e,heq⟩
  dsimp only at h
  rw [heq,Nat.mul_div_cancel_left _ hb,← hvr] at h
  apply le_trans _ (le_max_left B 5)
  refine h hqr pr hdn hre ?_ ?_ (by rwa [← hn']) (by rw [← hn']; exact htn.trans hit')
  · intro htq
    apply sq
    rw [hn',pow_two]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul htq (dvd_refl q)) r
  · intro htr
    apply sr
    rw [hn',pow_two]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left htr q) (dvd_refl r)

end OMA.R_oeis_a302987_R2_H1_R1_H1_R1
