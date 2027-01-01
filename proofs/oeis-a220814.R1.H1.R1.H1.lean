import OMAReductions.R_oeis_a220814_R1_H1_R1
import Mathlib

private lemma avoidOddBase {y d : ℕ} (hy : 6 ≤ y) (hd : Odd d) (hd3 : 3 ≤ d) :
    (y^d+1).minFac^8 ≤ (y^d+1)^3 := by
  have hdv : y+1 ∣ y^d+1 := by simpa using Odd.nat_add_dvd_pow_add_pow y 1 hd
  have hm := Nat.minFac_le_of_dvd (by omega : 2 ≤ y+1) hdv
  have h8 : (y+1)^8 ≤ y^9 := by
    have h : (6*(y+1))^8 ≤ (7*y)^8 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow, mul_pow] at h
    have h' : 7^8 * y^8 ≤ 6^8 * y^9 := by
      rw [show y^9 = y*y^8 by ring, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact le_of_mul_le_mul_left (h.trans h') (by norm_num)
  calc
    _ ≤ (y+1)^8 := Nat.pow_le_pow_left hm _
    _ ≤ y^9 := h8
    _ = (y^3)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left
      ((Nat.pow_le_pow_right (by omega : 0 < y) hd3).trans (Nat.le_succ _)) _

private lemma noSharedOdd (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hr : let m := 2^a * 3^b + 1; m^3 < Nat.minFac m ^ 8) :
    ∀ d : ℕ, Odd d → d ∣ a → d ∣ b → d = 1 := by
  intro d hodd hd hd'
  by_contra hne
  have h3 : 3 ≤ d := by obtain ⟨k,h⟩ := hodd; omega
  obtain ⟨u,rfl⟩ := hd
  obtain ⟨v,rfl⟩ := hd'
  have hu : 1 ≤ u := Nat.pos_of_ne_zero (by intro h; simp [h] at ha)
  have hv : 1 ≤ v := Nat.pos_of_ne_zero (by intro h; simp [h] at hb)
  have hy : 6 ≤ 2^u*3^v := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    (Nat.pow_le_pow_right (by decide : 0 < 3) hv)
  have he : 2^(d*u)*3^(d*v) = (2^u*3^v)^d := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm d u,mul_comm d v]
  dsimp only at hr
  rw [he] at hr
  exact hr.not_ge (avoidOddBase hy hodd h3)

theorem OMA.solution : OMA.R_oeis_a220814_R1_H1_R1.H1 := noSharedOdd
