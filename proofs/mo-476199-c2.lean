import OMAStatements.S_mo_476199_c2
import Mathlib

namespace ExpSystem

lemma key {P Q d q r : ℕ} (hd : 2 ≤ d) (hq : 0 < q) (hr : 0 < r) (hP : 0 < P) (hqQ : q ≤ Q)
    (h : P ^ d + q = Q ^ d + r) (hr3 : r ^ 3 ≤ P ^ d + q) : P = Q := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he : 1 ≤ e := by omega
  rcases lt_trichotomy P Q with hlt | heq | hgt
  · exfalso
    have h1 : P ^ e ≤ Q ^ e := Nat.pow_le_pow_left hlt.le e
    have h2 : Q ≤ Q ^ e := Nat.le_self_pow (by omega) Q
    have h3 : (P + 1) * Q ^ e ≤ Q * Q ^ e := Nat.mul_le_mul_right _ hlt
    have h4 : P * P ^ e ≤ P * Q ^ e := Nat.mul_le_mul_left _ h1
    rw [pow_succ', pow_succ'] at h
    nlinarith
  · exact heq
  · exfalso
    have h1 : Q ^ e ≤ P ^ e := Nat.pow_le_pow_left hgt.le e
    have h3 : (Q + 1) * P ^ e ≤ P * P ^ e := Nat.mul_le_mul_right _ hgt
    have h4 : Q * Q ^ e ≤ Q * P ^ e := Nat.mul_le_mul_left _ h1
    have h5 : P ^ (e + 1) ≤ (P ^ e) ^ 2 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right hP (by omega)
    rw [pow_succ' Q, pow_succ'] at h
    have hA : 0 < P ^ e := pow_pos hP e
    have h6 : P ^ e + q ≤ r := by nlinarith
    have h7 : (P ^ e + q) ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left h6 3
    have h8 : (P ^ e + q) ^ 2 * 2 ≤ (P ^ e + q) ^ 3 := by
      rw [pow_succ (P ^ e + q) 2]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith

/-- two exponents with a common factor force equality of the two prime powers -/
lemma cop {p q r x y z : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hx : 2 < x) (hy : 2 < y)
    (hz : 2 < z) (h1 : p ^ x + q = q ^ y + r) (h2 : q ^ y + r = r ^ z + p)
    (hc : ¬ x.Coprime y) : p = q := by
  set d := x.gcd y with hd
  have hd0 : d ≠ 0 := by rw [hd]; exact Nat.gcd_ne_zero_left (by omega)
  have hd1 : d ≠ 1 := hc
  obtain ⟨a, ha⟩ : d ∣ x := Nat.gcd_dvd_left x y
  obtain ⟨b, hb⟩ : d ∣ y := Nat.gcd_dvd_right x y
  have hb0 : b ≠ 0 := by rintro rfl; omega
  have hr3 : r ^ 3 ≤ r ^ z := Nat.pow_le_pow_right hr.pos hz
  have e1 : p ^ x = (p ^ a) ^ d := by rw [← pow_mul, mul_comm a d, ← ha]
  have e2 : q ^ y = (q ^ b) ^ d := by rw [← pow_mul, mul_comm b d, ← hb]
  have := key (P := p ^ a) (Q := q ^ b) (d := d) (q := q) (r := r) (by omega) hq.pos hr.pos
    (pow_pos hp.pos a) (Nat.le_self_pow hb0 q) (by rw [← e1, ← e2]; exact h1) (by rw [← e1]; omega)
  have hpx : p ∣ q ^ y := by
    rw [e2, ← this, ← e1]; exact dvd_pow_self p (by omega)
  exact (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hpx)

lemma eqs {p q r x y z : ℕ} (hp : p.Prime) (hr : r.Prime) (hx : 2 < x)
    (h1 : p ^ x + q = q ^ y + r) (h2 : q ^ y + r = r ^ z + p) (h : p = q) :
    p = q ∧ q = r ∧ x = y ∧ y = z := by
  subst h
  have h3 : p ^ x = r ^ z := by omega
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).1
    (hp.dvd_of_dvd_pow (h3 ▸ dvd_pow_self p (by omega)))
  subst hpr
  exact ⟨rfl, rfl, Nat.pow_right_injective hp.two_le (by simpa using h1),
    Nat.pow_right_injective hp.two_le (by simpa using h2)⟩

lemma pow8 {a n : ℕ} (ha : Odd a) (hn : Odd n) : a ^ n ≡ a [MOD 8] := by
  obtain ⟨k, rfl⟩ := hn
  have h : a ^ 2 ≡ 1 [MOD 8] := by
    have := Nat.odd_iff.1 ha
    rw [Nat.ModEq, Nat.pow_mod]
    have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  have := (h.pow k).mul_right a
  rwa [one_pow, one_mul, ← pow_mul, ← pow_succ] at this

lemma pow3 {a n : ℕ} (hn : Odd n) : a ^ n ≡ a [MOD 3] := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have h : a ^ 3 ≡ a [MOD 3] := by
      rw [Nat.ModEq, Nat.pow_mod]
      have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [h]
    have h2 := ih.mul_right (a ^ 2)
    have e1 : a ^ (2 * k + 1) * a ^ 2 = a ^ (2 * (k + 1) + 1) := by rw [← pow_add]; congr 1
    have e2 : a * a ^ 2 = a ^ 3 := by ring
    rw [e1, e2] at h2
    exact h2.trans h

lemma big {p : ℕ} (hp : p.Prime) (ho : Odd p) (h3 : p ≠ 3) : 5 ≤ p := by
  have := hp.two_le
  have := Nat.odd_iff.1 ho
  omega

end ExpSystem

open ExpSystem in
theorem OMA.solution : type_of% @OMA.S_mo_476199_c2.main := by
  intro p q r x y z hp hq hr hx hy hz h1 h2
  by_cases hpq : p = q
  · exact Or.inl (eqs hp hr hx h1 h2 hpq)
  have hqr : q ≠ r := fun h => by
    obtain ⟨_, h', _⟩ := eqs hq hp hy h2 (by omega : r ^ z + p = p ^ x + q) h
    exact hpq (by omega)
  have hrp : r ≠ p := fun h => by
    obtain ⟨_, h', _⟩ := eqs hr hq hz (by omega : r ^ z + p = p ^ x + q) h1 h
    exact hpq h'
  right
  have parity : ∀ {a n : ℕ}, 2 < n → a ^ n % 2 = a % 2 := by
    intro a n hn
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [Nat.pow_mod, h]
    · rw [zero_pow (by omega), Nat.zero_mod]
    · simp
  have a1 := parity (a := p) hx
  have a2 := parity (a := q) hy
  have a3 := parity (a := r) hz
  have hodd : Odd p ∧ Odd q ∧ Odd r := by
    rw [Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]
    rcases hp.eq_two_or_odd with h | h
    · exact absurd (h.trans ((hq.eq_two_or_odd.resolve_right (by omega)).symm)) hpq
    · omega
  refine ⟨⟨hpq, hqr, hrp⟩, hodd, ⟨?_, ?_, ?_⟩, fun ox oy oz => ?_⟩
  · by_contra hc; exact hpq (cop hp hq hr hx hy hz h1 h2 hc)
  · by_contra hc; exact hqr (cop hq hr hp hy hz hx h2 (by omega) hc)
  · by_contra hc; exact hrp (cop hr hp hq hz hx hy (by omega) h1 hc)
  · have b1 := pow8 hodd.1 ox
    have b2 := pow8 hodd.2.1 oy
    have b3 := pow8 hodd.2.2 oz
    have c1 := pow3 (a := p) ox
    have c2 := pow3 (a := q) oy
    have c3 := pow3 (a := r) oz
    simp only [Nat.ModEq] at b1 b2 b3 c1 c2 c3 ⊢
    have t1 : p % 3 = q % 3 := by omega
    have t2 : q % 3 = r % 3 := by omega
    have three : ∀ {a : ℕ}, a.Prime → a % 3 = 0 → a = 3 := fun ha h =>
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).1 (Nat.dvd_of_mod_eq_zero h)).symm
    have f1 : p ≠ 3 := fun h => hpq (by
      have h' : q % 3 = 0 := by rw [← t1, h]
      rw [h, three hq h'])
    have f2 : q ≠ 3 := fun h => hpq (by
      have h' : p % 3 = 0 := by rw [t1, h]
      rw [h, three hp h'])
    have f3 : r ≠ 3 := fun h => hqr (by
      have h' : q % 3 = 0 := by rw [t2, h]
      rw [h, three hq h'])
    have t3 : p % 8 = q % 8 := by clear t1 t2 c1 c2 c3; omega
    have t4 : q % 8 = r % 8 := by clear t1 t2 c1 c2 c3; omega
    clear h1 h2 a1 a2 a3 b1 b2 b3 c1 c2 c3
    exact ⟨⟨big hp hodd.1 f1, big hq hodd.2.1 f2, big hr hodd.2.2 f3⟩, by omega, by omega⟩
