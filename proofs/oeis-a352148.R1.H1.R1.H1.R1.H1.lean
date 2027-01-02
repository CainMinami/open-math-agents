import OMAReductions.R_oeis_a352148_R1_H1_R1_H1_R1
import Mathlib

namespace Suffix352E

private lemma comparable {a b k : ℕ} (ha : a ∣ 5 ^ k) (hb : b ∣ 5 ^ k) :
    a ∣ b ∨ b ∣ a := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp ha
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hb
  exact (le_total i j).imp (Nat.pow_dvd_pow 5) (Nat.pow_dvd_pow 5)

private lemma common {g x y k : ℕ} (hy : y < x) (hg : g ∣ 5 ^ k)
    (ha : g ∣ x + y) (hb : g ∣ x - y) : g ∣ Nat.gcd (5 ^ k) y := by
  have h : g ∣ 2 * y := by
    rw [show 2 * y = (x + y) - (x - y) by omega]
    exact Nat.dvd_sub ha hb
  have cop : Nat.Coprime g 2 :=
    Nat.Coprime.of_dvd_left hg ((by decide : Nat.Coprime 5 2).pow_left k)
  exact Nat.dvd_gcd hg (cop.dvd_of_dvd_mul_left h)

theorem bound {x y k : ℕ} (hy : y < x) (hd : 5 ^ k ∣ x ^ 2 - y ^ 2) :
    5 ^ k ≤ (2 * x) * Nat.gcd (5 ^ k) y := by
  rw [Nat.sq_sub_sq] at hd
  have ga := Nat.gcd_dvd_left (5 ^ k) (x + y)
  have gb := Nat.gcd_dvd_left (5 ^ k) (x - y)
  have ha := Nat.gcd_dvd_right (5 ^ k) (x + y)
  have hb := Nat.gcd_dvd_right (5 ^ k) (x - y)
  rcases comparable ga gb with h | h
  · have sub := common hy ga ha (h.trans hb)
    have w : 5 ^ k ∣ Nat.gcd (5 ^ k) (x + y) * (x - y) := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right _ _) hd
    have le := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by positivity))
      (by omega : 0 < x - y)) w
    rw [mul_comm] at le
    exact le.trans (Nat.mul_le_mul (by omega)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) sub))
  · have sub := common hy gb (h.trans ha) hb
    have w : 5 ^ k ∣ (x + y) * Nat.gcd (5 ^ k) (x - y) := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (dvd_mul_left _ _) hd
    have le := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < x + y)
      (Nat.gcd_pos_of_pos_left _ (by positivity))) w
    exact le.trans (Nat.mul_le_mul (by omega)
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) sub))

end Suffix352E

theorem OMA.solution : OMA.R_oeis_a352148_R1_H1_R1_H1_R1.H1 := by
  rintro n k hk ⟨x,hx⟩ ⟨y,hy⟩
  rw [← pow_two] at hx hy
  have lt := (Nat.mod_lt n (by positivity : 0 < 10 ^ k)).trans_le hk
  have hxy : y < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hd : 5 ^ k ∣ x ^ 2 - y ^ 2 := by
    rw [← hx, ← hy, show 8 * n + 1 - (8 * (n % 10 ^ k) + 1) =
      8 * (10 ^ k * (n / 10 ^ k)) by have := Nat.mod_add_div n (10 ^ k); omega]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) k) _) _
  have w := Nat.pow_le_pow_left (Suffix352E.bound hxy hd) 2
  have eq : (5 ^ k) ^ 2 = 25 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  rw [eq, mul_pow, mul_pow, ← hx] at w
  have g : Nat.gcd (5 ^ k) y ^ 2 ∣ Nat.gcd (25 ^ k) (8 * (n % 10 ^ k) + 1) := by
    rw [← eq, hy]
    exact Nat.dvd_gcd (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2)
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2)
  exact w.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) g))
