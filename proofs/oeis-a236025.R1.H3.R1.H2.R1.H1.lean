import OMAReductions.R_oeis_a236025_R1_H3_R1_H2_R1
import Mathlib

/-!
A small prime factor and an exact power for the sum of divisors
together force a prime divisor larger than the base.
-/

namespace Factor236
open ArithmeticFunction Finset

lemma geom (p i : ℕ) : (∑ j ∈ range (i+1), p^j) ≤ (p+1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, pow_succ (p+1), pow_succ p]
    have h := Nat.pow_le_pow_left (show p ≤ p+1 by omega) i
    nlinarith

lemma count {x : ℕ} (hx : 1 < x) : 2 ≤ x.divisors.card := by
  have hs : ({1,x} : Finset ℕ) ⊆ x.divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have h := card_le_card hs
  simpa [show 1 ≠ x by omega] using h

lemma smooth (Y : ℕ) (hy : 1 < Y) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p < Y) :
    sigma 1 n ≤ Y^(n.divisors.card-1) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p i hp hi =>
    have hb := h p hp (dvd_pow_self p hi.ne')
    rw [sigma_one_apply_prime_pow hp,Nat.divisors_prime_pow hp,card_map,card_range,
      Nat.add_sub_cancel]
    exact (geom p i).trans (Nat.pow_le_pow_left hb i)
  | coprime a b ha hb hab ia ib =>
    have ca := count ha
    have cb := count hb
    have hle : a.divisors.card-1+(b.divisors.card-1) ≤ a.divisors.card*b.divisors.card-1 := by
      have hx : a.divisors.card+b.divisors.card ≤ a.divisors.card*b.divisors.card := by
        nlinarith
      omega
    rw [isMultiplicative_sigma.map_mul_of_coprime hab,hab.card_divisors_mul]
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < Y) hle)
    rw [pow_add]
    exact Nat.mul_le_mul (ia fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))
      (ib fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))


lemma mix {a b x z Y : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hy : 1 < Y)
    (hx : x^2 < Y^a) (hz : z ≤ Y^(b-1)) :
    (x*z)^2 < Y^(a*b) := by
  have h : a+((b-1)*2) ≤ a*b := by
    have h1 : a + 2*b ≤ a*b+2 := by nlinarith
    omega
  calc
    _ = x^2*z^2 := mul_pow x z 2
    _ ≤ x^2*(Y^(b-1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 2)
    _ < Y^a*(Y^(b-1))^2 := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = Y^(a+(b-1)*2) := by rw [pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h

lemma small_factor (Y : ℕ) (hy : 1 < Y) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p < Y)
    (hl : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p+1)^2 ≤ Y) :
    (sigma 1 n)^2 < Y^n.divisors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one =>
    obtain ⟨p,hp,hd,_⟩ := hl
    exact (hp.not_dvd_one hd).elim
  | prime_pow p i hp hi =>
    obtain ⟨q,hq,hd,hb⟩ := hl
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [sigma_one_apply_prime_pow hp, Nat.divisors_prime_pow hp,card_map,card_range]
    calc
      _ ≤ ((p+1)^i)^2 := Nat.pow_le_pow_left (geom p i) 2
      _ = ((p+1)^2)^i := pow_right_comm _ _ _
      _ ≤ Y^i := Nat.pow_le_pow_left hb i
      _ < Y^(i+1) := Nat.pow_lt_pow_right hy (by omega)
  | coprime a b ha hb hab ia ib =>
    have fa : ∀ p : ℕ, p.Prime → p ∣ a → p < Y :=
      fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _)
    have fb : ∀ p : ℕ, p.Prime → p ∣ b → p < Y :=
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _)
    rw [isMultiplicative_sigma.map_mul_of_coprime hab,hab.card_divisors_mul]
    obtain ⟨p,hp,hd,he⟩ := hl
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact mix (count ha) (count hb) hy (ia fa ⟨p,hp,hd,he⟩) (smooth Y hy b fb)
    · rw [mul_comm (sigma 1 a),mul_comm a.divisors.card]
      exact mix (count hb) (count ha) hy (ib fb ⟨p,hp,hd,he⟩) (smooth Y hy a fa)

lemma large_prime {n k v a : ℕ} (hn : 1 < n) (hk : 0 < k)
    (hsmall : n.minFac < v) (hc : n.divisors.card = 2*a)
    (hs : sigma 1 n = (k*v^2)^a) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ k*v^2 < q := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have h2 := hp.two_le
  have hv : 2 ≤ v := by omega
  have hl : v^2 ≤ k*v^2 := Nat.le_mul_of_pos_left _ hk
  have hy : 1 < k*v^2 := by nlinarith
  by_contra! h
  have hall : ∀ q : ℕ, q.Prime → q ∣ n → q < k*v^2 := by
    intro q hq hd
    apply lt_of_le_of_ne (h q hq hd)
    intro he
    have hvd : v ∣ q := by rw [he]; exact dvd_mul_of_dvd_right (dvd_pow_self v (by decide)) _
    exact Nat.not_prime_of_dvd_of_lt hvd hv (by nlinarith) hq
  have hsml := small_factor _ hy n hall
    ⟨n.minFac,hp,Nat.minFac_dvd _,(Nat.pow_le_pow_left hsmall 2).trans hl⟩
  rw [hs,hc,pow_mul'] at hsml
  exact (lt_irrefl _ hsml)

end Factor236

theorem OMA.solution : OMA.R_oeis_a236025_R1_H3_R1_H2_R1.H1 := by
  intro n k v a
  exact Factor236.large_prime