import OMAReductions.R_oeis_a100570_R1

/-!
# An even square with a composite odd remainder

-- Credit: @djinyus
-- Source: https://oeis.org/A100570
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/432338
-- Credit: @djinyus for the square criterion, reflection and moment method
-- Credit: Vladimir Shevelev for the link to Goldbach

For n ≡ 1 mod 4 between consecutive odd squares s² and (s+2)²,
write a,b for the distances divided by four. They sum to s+1.
Either they yield an odd modulus in [3,s] directly, or we use
(s-2)² or (s+4)². For n ≡ 3 mod 4 use the excluded factor-two
representation. Reflection gives an even shift below the modulus.

The composite remainder is unconditional under the stated input
conditions. The Goldbach case and the moment bound remain open.
-/

namespace OMA.R_oeis_a100570_R1_H2_R1
open Finset

lemma from_odd {s n r x b : ℕ} (big : 1 < r) (odd : Odd r) (small : r ≤ s)
    (diff : n = x^2 + b*r ∨ x^2 = n + b*r) :
    ∃ p x : ℕ, p.Prime ∧ Odd p ∧ p ≤ s ∧ n ≡ x^2 [MOD p] := by
  let p := r.minFac
  have dv : p ∣ r := Nat.minFac_dvd r
  have op : Odd p := by
    obtain ⟨z,hz⟩ := dv
    rw [hz] at odd
    exact (Nat.odd_mul.mp odd).1
  refine ⟨p,x,Nat.minFac_prime (by omega),op,
    (Nat.le_of_dvd (by omega) dv).trans small,?_⟩
  have h := dvd_mul_of_dvd_right dv b
  rcases diff with eq|eq
  · rw [eq]
    exact Nat.add_modEq_left_iff.mpr h
  · rw [eq]
    exact Nat.left_modEq_add_iff.mpr h

theorem four_squares {s n a b : ℕ} (hs : 31 ≤ s) (odd : s%2 = 1)
    (pa : 0 < a) (pb : 0 < b) (sum : a+b = s+1)
    (lo : n = s^2+4*a) (hi : (s+2)^2 = n+4*b) :
    ∃ p x : ℕ, p.Prime ∧ Odd p ∧ p ≤ s ∧ n ≡ x^2 [MOD p] := by
  by_cases oa : a%2 = 1
  · by_cases big : 1 < a
    · exact from_odd big ⟨a/2,by omega⟩ (by omega) (Or.inl lo)
    exact from_odd (by omega : 1 < b) ⟨b/2,by omega⟩ (by omega) (Or.inr hi)
  by_cases zero : b%4 = 0
  · let r := (a+s-1)/2
    have e : 2*r+1 = a+s := by dsimp [r]; omega
    refine from_odd (r := r) (x := s-2) (b := 8) (by omega) ⟨r/2,by omega⟩
      (by omega) (Or.inl ?_)
    have d : s-2+2 = s := by omega
    nlinarith [congrArg (fun z : ℕ => z^2) d]
  by_cases big : 2 < b
  · refine from_odd (r := b/2) (x := s+2) (b := 8) (by omega)
      ⟨b/4,by omega⟩ (by omega) (Or.inr ?_)
    omega
  by_cases two : a%4 = 2
  · refine from_odd (r := a/2) (x := s) (b := 8) (by omega)
      ⟨a/4,by omega⟩ (by omega) (Or.inl ?_)
    omega
  let r := (s+5)/2
  have e : 2*r = s+5 := by dsimp [r]; omega
  refine from_odd (r := r) (x := s+4) (b := 8) (by omega)
    ⟨r/2,by omega⟩ (by omega) (Or.inr ?_)
  nlinarith [show b = 2 by omega]

theorem small_root {n : ℕ} (size : 1024 ≤ n) (ev : n%2 = 1)
    (ns : ¬∃ t : ℕ, n = t^2)
    (noTwo : n%4 = 1 ∨ ¬∃ k q : ℕ, q.Prime ∧ n = k^2+2*q) :
    ∃ p x : ℕ, p.Prime ∧ Odd p ∧ p^2 < n ∧ n ≡ x^2 [MOD p] := by
  let s := 2*((n.sqrt-1)/2)+1
  have big : 32 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hs : 31 ≤ s := by dsimp [s]; omega
  have so : s%2 = 1 := by dsimp [s]; omega
  have low : s^2 < n := by
    have le := Nat.pow_le_pow_left (show s ≤ n.sqrt by dsimp [s]; omega) 2
    have le' : s^2 ≤ n := le.trans (by rw [sq]; exact Nat.sqrt_le _)
    exact lt_of_le_of_ne le' fun h => ns ⟨s,h.symm⟩
  have high : n < (s+2)^2 :=
    (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left (by dsimp [s]; omega) 2)
  have sm : s^2%4 = 1 := by
    let z := (n.sqrt-1)/2
    have e : s^2 = 4*(z*z+z)+1 := by change (2*z+1)^2 = _; ring
    omega
  suffices h : ∃ p x : ℕ, p.Prime ∧ Odd p ∧ p ≤ s ∧ n ≡ x^2 [MOD p] by
    obtain ⟨p,x,pr,op,le,mod⟩ := h
    exact ⟨p,x,pr,op,(Nat.pow_le_pow_left le 2).trans_lt low,mod⟩
  have sq : (s+2)^2 = s^2+4*(s+1) := by ring
  by_cases one : n%4 = 1
  · let a := (n-s^2)/4
    have h : n = s^2+4*a := by dsimp [a]; omega
    exact four_squares (a := a) (b := s+1-a) hs so (by omega) (by omega) (by omega) h (by omega)
  obtain ⟨x,r,hr,odd,upper,eq⟩ :
      ∃ x r : ℕ, 1 < r ∧ Odd r ∧ r ≤ 2*s+1 ∧ n = x^2+2*r := by
    by_cases unit : n = s^2+2
    · refine ⟨s-2,2*s-1,by omega,⟨s-1,by omega⟩,by omega,?_⟩
      have d : s-2+2 = s := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) d,show 2*s-1+1 = 2*s by omega]
    exact ⟨s,(n-s^2)/2,by omega,⟨(n-s^2)/4,by omega⟩,by omega,by omega⟩
  have bad : ¬r.Prime := fun pr => (noTwo.resolve_left one) ⟨x,r,pr,eq⟩
  have bound := Nat.minFac_sq_le_self (by omega : 0 < r) bad
  have le : r.minFac ≤ s := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left (show s+1 ≤ r.minFac from h) 2]
  have dvd := Nat.minFac_dvd r
  have op : Odd r.minFac := by
    obtain ⟨z,hz⟩ := dvd
    exact (Nat.odd_mul.mp (show Odd (r.minFac*z) by rwa [← hz])).1
  refine ⟨r.minFac,x,Nat.minFac_prime (by omega),op,le,?_⟩
  rw [eq]
  exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right dvd 2)

lemma reflect_root {p x : ℕ} (hp : 0 < p) (odd : Odd p) :
    ∃ k : ℕ, Even k ∧ k < p ∧ k^2 ≡ x^2 [MOD p] := by
  let u := x%p
  have lt : u < p := Nat.mod_lt _ hp
  have mod : u^2 ≡ x^2 [MOD p] := (Nat.mod_modEq x p).pow 2
  by_cases h : u%2 = 0
  · exact ⟨u,⟨u/2,by omega⟩,lt,mod⟩
  obtain ⟨z,hz⟩ := odd
  refine ⟨p-u,⟨(p-u)/2,by omega⟩,by omega,Nat.ModEq.trans ?_ mod⟩
  rw [Nat.modEq_iff_dvd]
  refine ⟨2*(u : ℤ)-p,?_⟩
  push_cast [Nat.cast_sub lt.le]
  ring

theorem composite_exists {n : ℕ} (size : 1024 ≤ n) (ev : n%2 = 1)
    (ns : ¬∃ t : ℕ, n = t^2)
    (noTwo : n%4 = 1 ∨ ¬∃ k q : ℕ, q.Prime ∧ n = k^2+2*q) :
    ∃ k : ℕ, Even k ∧ k^2 < n ∧ 1 < n-k^2 ∧ ¬(n-k^2).Prime := by
  obtain ⟨p,x,pr,op,bound,hx⟩ := small_root size ev ns noTwo
  obtain ⟨k,ok,le,hk⟩ := reflect_root (x := x) pr.pos op
  have hi : k^2+p < n := by
    nlinarith [Nat.pow_le_pow_left (show k+1 ≤ p from le) 2]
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
  ∀ m : ℕ, 32 ≤ m → m%2 = 1 →
    (¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m-1 = p*q) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p+q

def H2 : Prop :=
  ∀ n : ℕ, 1024 ≤ n → n%2 = 1 → (¬∃ t : ℕ, n = t^2) →
    (¬∃ k q : ℕ, q.Prime ∧ n = k^2+2*q) →
    let T := (range n).filter fun k =>
      Even k ∧ 1 < n-k^2 ∧ ¬(n-k^2).Prime
    let q := fun k : ℕ => (n-k^2) / (n-k^2).minFac
    2 * (∑ k ∈ T, q k) ≤ ∑ k ∈ T, (q k).minFac^2

theorem main : H1 → H2 → OMA.R_oeis_a100570_R1.H2 := by
  intro squares estimate n size ev noTwo
  by_cases ns : ∃ t : ℕ, n = t^2
  · obtain ⟨m,rfl⟩ := ns
    have hm : 32 ≤ m := by nlinarith
    have odd : m%2 = 1 := by
      rw [sq,Nat.mul_mod] at ev
      by_contra h
      rw [show m%2 = 0 by omega] at ev
      omega
    apply (square_iff (by omega : 2 ≤ m)).mpr
    by_cases quick : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m-1 = p*q
    · obtain ⟨p,q,hp,hq,h⟩ := quick
      exact ⟨p,q,hp,hq,Or.inl h⟩
    obtain ⟨p,q,hp,hq,h⟩ := squares m hm odd quick
    exact ⟨p,q,hp,hq,Or.inr h⟩
  let T := (range n).filter fun k => Even k ∧ 1 < n-k^2 ∧ ¬(n-k^2).Prime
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

end OMA.R_oeis_a100570_R1_H2_R1
