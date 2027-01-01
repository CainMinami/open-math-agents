import OMAReductions.R_oeis_a100570_R1

/-!
# A nonempty supply of odd square differences

-- Credit: @djinyus
-- Source: https://oeis.org/A100570
-- Credit: Vladimir Shevelev for the link to Goldbach

Given an even nonsquare n ≥ 1024 with no representation using the
prime 2, put s = floor(sqrt(n/4)). We find an odd prime p < 2s
such that n is a square modulo p. For multiples of four the two
adjacent square differences have opposite parity. Unit differences
require a separate argument. For n ≡ 2 mod 4 the excluded representation
ensures a suitable half-difference is composite.

Reduce a square root modulo p and reflect it if necessary. This
gives an odd k ≤ p with n - k² composite. Among all such k, remove
the least prime factor from each remainder. A lower bound for the
second moment of the new least factors suffices. That estimate and
the indicated Goldbach case remain conjectural.
-/

namespace OMA.R_oeis_a100570_R1_H1_R1
open Finset

lemma from_odd {s n r x b : ℕ} (big : 1 < r) (odd : Odd r) (small : r < 2*s)
    (diff : n = x^2 + b*r ∨ x^2 = n + b*r) :
    ∃ p x : ℕ, p.Prime ∧ Odd p ∧ p < 2*s ∧ n ≡ x^2 [MOD p] := by
  let p := r.minFac
  have dv : p ∣ r := Nat.minFac_dvd r
  have op : Odd p := by
    obtain ⟨z,hz⟩ := dv
    rw [hz] at odd
    exact (Nat.odd_mul.mp odd).1
  refine ⟨p,x,Nat.minFac_prime (by omega),op,
    (Nat.le_of_dvd (by omega) dv).trans_lt small,?_⟩
  have h := dvd_mul_of_dvd_right dv b
  rcases diff with eq|eq
  · rw [eq]
    exact Nat.add_modEq_left_iff.mpr h
  · rw [eq]
    exact Nat.left_modEq_add_iff.mpr h

lemma plus_one {s n : ℕ} (hs : 16 ≤ s) (h : n = 4*(s^2+1)) :
    ∃ p x : ℕ, p.Prime ∧ Odd p ∧ p < 2*s ∧ n ≡ x^2 [MOD p] := by
  by_cases e : 8 ∣ s
  · obtain ⟨z,hz⟩ := e
    refine from_odd (x := 2*(s+3)) (b := 32) (r := 6*z+1) (by omega)
      ⟨3*z,by omega⟩ (by omega) (Or.inr ?_)
    rw [h,hz]
    ring
  obtain ⟨z,hz⟩ : ∃ z, s = 2*z+1 ∨ s = 2*(2*z+1) ∨ s = 4*(2*z+1) := by
    by_cases h1 : s%2 = 1
    · exact ⟨s/2,by omega⟩
    by_cases h2 : s%4 = 2
    · exact ⟨s/4,by omega⟩
    exact ⟨s/8,by omega⟩
  have hr : 1 < 2*z+1 := by omega
  have ho : Odd (2*z+1) := ⟨z,rfl⟩
  have lt : 2*z+1 < 2*s := by omega
  rcases hz with hz|hz|hz
  · refine from_odd (x := 2*(s+1)) (b := 8) hr ho lt (Or.inr ?_)
    rw [h,hz]; ring
  · refine from_odd (x := 2*(s+1)) (b := 16) hr ho lt (Or.inr ?_)
    rw [h,hz]; ring
  · refine from_odd (x := 2*(s+1)) (b := 32) hr ho lt (Or.inr ?_)
    rw [h,hz]; ring

lemma minus_one {s n : ℕ} (hs : 16 ≤ s) (h : n = 4*(s^2+2*s)) :
    ∃ p x : ℕ, p.Prime ∧ Odd p ∧ p < 2*s ∧ n ≡ x^2 [MOD p] := by
  by_cases odd : s%2 = 1
  · refine from_odd (x := 2*s) (b := 8) (r := s) (by omega) ⟨s/2,by omega⟩
      (by omega) (Or.inl ?_)
    rw [h]; ring
  by_cases e : s%4 = 2
  · refine from_odd (x := 2*s) (b := 16) (r := s/2) (by omega) ⟨s/4,by omega⟩
      (by omega) (Or.inl ?_)
    rw [h]; nlinarith [show 2*(s/2) = s by omega]
  refine from_odd (x := 2*(s+2)) (b := 16) (r := s/2+1) (by omega) ⟨s/4,by omega⟩
    (by omega) (Or.inr ?_)
  rw [h]; nlinarith [show 2*(s/2) = s by omega]

theorem small_root {n : ℕ} (size : 1024 ≤ n) (ev : n%2 = 0)
    (ns : ¬∃ t : ℕ, n = t^2)
    (noTwo : n%4 = 0 ∨ ¬∃ k q : ℕ, q.Prime ∧ n = k^2+2*q) :
    ∃ p x : ℕ, p.Prime ∧ Odd p ∧ p < 2*(n/4).sqrt ∧ n ≡ x^2 [MOD p] := by
  let s := (n/4).sqrt
  have hs : 16 ≤ s := Nat.le_sqrt.mpr (by omega)
  have low : s*s ≤ n/4 := Nat.sqrt_le _
  have high : n/4 < (s+1)^2 := Nat.lt_succ_sqrt' _
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℕ, n/4 = s^2+a ∧ a ≤ 2*s := by
    refine ⟨n/4 - s*s,?_,?_⟩
    · rw [sq]; omega
    · nlinarith [Nat.sub_add_cancel low]
  by_cases four : n%4 = 0
  · have eq : n = 4*(s^2+a) := by omega
    have pos : 0 < a := by
      by_contra! h
      exact ns ⟨2*s,by rw [eq,show a = 0 by omega]; ring⟩
    by_cases one : a = 1
    · subst a
      exact plus_one hs eq
    by_cases last : a = 2*s
    · subst a
      exact minus_one hs eq
    by_cases odd : a%2 = 1
    · refine from_odd (s := s) (x := 2*s) (b := 4) (r := a) (by omega)
        ⟨a/2,by omega⟩ (by omega) (Or.inl ?_)
      rw [eq]; ring
    let r := 2*s+1-a
    have er : a+r = 2*s+1 := by dsimp [r]; omega
    refine from_odd (s := s) (x := 2*(s+1)) (b := 4) (r := r) (by omega)
      ⟨r/2,by omega⟩ (by omega) (Or.inr ?_)
    rw [eq]
    nlinarith
  have eq : n = 4*(s^2+a)+2 := by omega
  obtain ⟨x,r,big,odd,small,e⟩ :
      ∃ x r : ℕ, 1 < r ∧ Odd r ∧ r ≤ 4*s+1 ∧ n = x^2+2*r := by
    by_cases zero : a = 0
    · refine ⟨2*(s-1),4*s-1,by omega,⟨2*s-1,by omega⟩,by omega,?_⟩
      rw [eq,zero]
      have h : s-1+1 = s := by omega
      nlinarith [show 4*s-1+1 = 4*s by omega,congrArg (fun z : ℕ => z^2) h]
    exact ⟨2*s,2*a+1,by omega,⟨a,rfl⟩,by omega,by rw [eq]; ring⟩
  have bad : ¬r.Prime := fun pr => (noTwo.resolve_left four) ⟨x,r,pr,e⟩
  have bound := Nat.minFac_sq_le_self (by omega : 0 < r) bad
  have lt : r.minFac < 2*s := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have dvd := Nat.minFac_dvd r
  have op : Odd r.minFac := by
    obtain ⟨z,hz⟩ := dvd
    exact (Nat.odd_mul.mp (show Odd (r.minFac*z) by rwa [← hz])).1
  refine ⟨r.minFac,x,Nat.minFac_prime (by omega),op,lt,?_⟩
  rw [e]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right dvd 2)

lemma reflect_root {p x : ℕ} (hp : 0 < p) (odd : Odd p) :
    ∃ k : ℕ, Odd k ∧ k ≤ p ∧ k^2 ≡ x^2 [MOD p] := by
  let u := x%p
  have lt : u < p := Nat.mod_lt _ hp
  have mod : u^2 ≡ x^2 [MOD p] := (Nat.mod_modEq x p).pow 2
  by_cases h : u%2 = 1
  · exact ⟨u,⟨u/2,by omega⟩,lt.le,mod⟩
  obtain ⟨z,hz⟩ := odd
  refine ⟨p-u,⟨(p-u)/2,by omega⟩,by omega,Nat.ModEq.trans ?_ mod⟩
  rw [Nat.modEq_iff_dvd]
  refine ⟨2*(u : ℤ)-p,?_⟩
  push_cast [Nat.cast_sub lt.le]
  ring

theorem composite_exists {n : ℕ} (size : 1024 ≤ n) (ev : n%2 = 0)
    (ns : ¬∃ t : ℕ, n = t^2)
    (noTwo : n%4 = 0 ∨ ¬∃ k q : ℕ, q.Prime ∧ n = k^2+2*q) :
    ∃ k : ℕ, Odd k ∧ k^2 < n ∧ 1 < n-k^2 ∧ ¬(n-k^2).Prime := by
  obtain ⟨p,x,pr,op,bound,hx⟩ := small_root size ev ns noTwo
  obtain ⟨k,ok,le,hk⟩ := reflect_root (x := x) pr.pos op
  have hi : k^2+p < n := by
    have hh := Nat.pow_le_pow_left (show p+1 ≤ 2*(n/4).sqrt from bound) 2
    nlinarith [Nat.sqrt_le (n/4),show 4*(n/4) ≤ n by omega,Nat.pow_le_pow_left le 2]
  have dvd : p ∣ n-k^2 := (hk.trans hx.symm).dvd'
  have := pr.one_lt
  refine ⟨k,ok,by omega,by omega,fun prime => ?_⟩
  rcases prime.eq_one_or_self_of_dvd _ dvd with h|h <;> omega

lemma product_pair {a b p q : ℕ} (ha : 1 < a) (hb : 1 < b) (hp : p.Prime) (hq : q.Prime)
    (eq : a*b = p*q) : a+b = p+q := by
  have dv : p ∣ a*b := ⟨q,eq⟩
  rcases hp.dvd_mul.mp dv with h|h
  · obtain ⟨z,hz⟩ := h
    have e : q = z*b := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← eq,hz,mul_assoc])
    have db : b ∣ q := ⟨z,by rw [e,mul_comm]⟩
    have bq := (hq.eq_one_or_self_of_dvd _ db).resolve_left (by omega)
    rw [bq] at eq
    have := Nat.eq_of_mul_eq_mul_right hq.pos eq
    omega
  · obtain ⟨z,hz⟩ := h
    have e : q = a*z := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← eq,hz]; ring)
    have aq := (hq.eq_one_or_self_of_dvd a ⟨z,e⟩).resolve_left (by omega)
    rw [aq,mul_comm q] at eq
    have := Nat.eq_of_mul_eq_mul_right hq.pos eq
    omega

/-- In a square representation the smaller factor of the difference
of squares can be 1. Only the other case forces a Goldbach pair. -/
theorem square_iff {m : ℕ} (hm : 2 ≤ m) :
    (∃ k p q : ℕ, p.Prime ∧ q.Prime ∧ m^2 = k^2 + p*q) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2*m-1 = p*q ∨ 2*m = p+q) := by
  constructor
  · rintro ⟨k,p,q,hp,hq,eq⟩
    have lt : k < m := by
      by_contra! h
      nlinarith [Nat.pow_le_pow_left h 2,Nat.mul_pos hp.pos hq.pos]
    have fact : (m-k)*(m+k) = p*q := by
      nlinarith [congrArg (fun z : ℕ => z*(m+k)) (Nat.sub_add_cancel lt.le)]
    refine ⟨p,q,hp,hq,?_⟩
    by_cases one : m-k = 1
    · rw [one,one_mul] at fact
      left; omega
    · right
      have := product_pair (by omega : 1 < m-k) (by omega : 1 < m+k) hp hq fact
      omega
  · rintro ⟨p,q,hp,hq,h|h⟩
    · refine ⟨m-1,p,q,hp,hq,?_⟩
      have h1 : m-1+1 = m := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) h1,show p*q+1 = 2*m by omega]
    · rcases le_total p q with le|le
      · refine ⟨m-p,p,q,hp,hq,?_⟩
        have h1 : m-p+p = m := by omega
        nlinarith [congrArg (fun z : ℕ => z^2) h1,congrArg (fun z : ℕ => z*p) h,
          congrArg (fun z : ℕ => z*p) h1]
      · refine ⟨m-q,p,q,hp,hq,?_⟩
        have h1 : m-q+q = m := by omega
        nlinarith [congrArg (fun z : ℕ => z^2) h1,congrArg (fun z : ℕ => z*q) h,
          congrArg (fun z : ℕ => z*q) h1]

def H1 : Prop :=
  ∀ m : ℕ, 32 ≤ m → m%2 = 0 →
    (¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m-1 = p*q) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p+q

def H2 : Prop :=
  ∀ n : ℕ, 1024 ≤ n → n%2 = 0 → (¬∃ t : ℕ, n = t^2) →
    (¬∃ k q : ℕ, q.Prime ∧ n = k^2+2*q) →
    let T := (range n).filter fun k =>
      Odd k ∧ 1 < n-k^2 ∧ ¬(n-k^2).Prime
    let q := fun k : ℕ => (n-k^2) / (n-k^2).minFac
    2 * (∑ k ∈ T, q k) ≤ ∑ k ∈ T, (q k).minFac^2

theorem main : H1 → H2 → OMA.R_oeis_a100570_R1.H1 := by
  intro squares estimate n size ev noTwo
  by_cases ns : ∃ t : ℕ, n = t^2
  · obtain ⟨m,rfl⟩ := ns
    have hm : 32 ≤ m := by nlinarith
    have even : m%2 = 0 := by
      rw [sq,Nat.mul_mod] at ev
      by_contra h
      rw [show m%2 = 1 by omega] at ev
      omega
    apply (square_iff (by omega : 2 ≤ m)).mpr
    by_cases quick : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m-1 = p*q
    · obtain ⟨p,q,hp,hq,h⟩ := quick
      exact ⟨p,q,hp,hq,Or.inl h⟩
    obtain ⟨p,q,hp,hq,h⟩ := squares m hm even quick
    exact ⟨p,q,hp,hq,Or.inr h⟩
  let T := (range n).filter fun k => Odd k ∧ 1 < n-k^2 ∧ ¬(n-k^2).Prime
  let q := fun k : ℕ => (n-k^2) / (n-k^2).minFac
  have ne : T.Nonempty := by
    obtain ⟨k,ok,lt,big,bad⟩ := composite_exists size ev ns (Or.inr noTwo)
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by nlinarith),ok,big,bad⟩⟩
  have avg : 2 * (∑ k ∈ T, q k) ≤ ∑ k ∈ T, (q k).minFac^2 :=
    estimate n size ev ns noTwo
  rw [mul_sum] at avg
  have pick : ∃ k ∈ T, 2*q k ≤ (q k).minFac^2 := by
    by_contra! h
    exact (not_lt_of_ge avg) (sum_lt_sum_of_nonempty ne h)
  obtain ⟨k,hk,h⟩ := pick
  obtain ⟨_,_,big,_⟩ := mem_filter.mp hk
  let p := (n-k^2).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have e : p*q k = n-k^2 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have pos : 0 < q k := by
    by_contra! he
    rw [show q k = 0 by omega,mul_zero] at e
    omega
  refine ⟨k,p,q k,hp,?_,by omega⟩
  by_contra bad
  have := Nat.minFac_sq_le_self pos bad
  omega

end OMA.R_oeis_a100570_R1_H1_R1
