import OMAReductions.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# A nonresidue below the square-root bound

Write q = a*b + c where a is the floor of its square root,
b is either a or a+1, and 1 ≤ c ≤ a. If all three numbers
were quadratic residues then so would be -1.
-/

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro N q hq h8 hN
  by_contra! h
  have allsmall : ∀ t : ℕ, 0 < t → t ≤ N → t < q → legendreSym q t = 1 := by
    intro t
    induction t using Nat.recOnMul with
    | zero => omega
    | one =>
      intro _ _ _
      exact (legendreSym.eq_one_iff' q (by simp : ((1:ℕ) : ZMod q) ≠ 0)).mpr
        ⟨1, by simp⟩
    | prime p hp => exact fun _ hle hlt => h p hp hle hlt
    | mul a b ia ib =>
      intro hab hle hlt
      have ha := Nat.pos_of_mul_pos_right hab
      have hb := Nat.pos_of_mul_pos_left hab
      have la := Nat.le_mul_of_pos_right a hb
      have lb := Nat.le_mul_of_pos_left b ha
      rw [Nat.cast_mul, legendreSym.mul, ia ha (by omega) (by omega),
        ib hb (by omega) (by omega), one_mul]
  let a := q.sqrt
  have hlo : a * a < q := by
    refine lt_of_le_of_ne (Nat.sqrt_le q) ?_
    intro e
    rw [← e, Nat.mul_mod] at h8
    have hlt := Nat.mod_lt a (by decide : 0 < 8)
    interval_cases h : a % 8 <;> simp at h8
  have hhi : q < (a+1)*(a+1) := Nat.lt_succ_sqrt q
  have ha : 1 ≤ a := by nlinarith [show 7 ≤ q by omega]
  have haq : a + 1 < q := by nlinarith [show 7 ≤ q by omega]
  have haN : a + 1 ≤ N := by nlinarith
  have ex : ∃ b, a ≤ b ∧ b ≤ a+1 ∧ a*b < q ∧ q ≤ a*b + a := by
    by_cases he : q ≤ a*a+a
    · exact ⟨a, le_rfl, by omega, hlo, he⟩
    · exact ⟨a+1, by omega, le_rfl, by nlinarith, by nlinarith⟩
  obtain ⟨b,hl,hu,hb,hb'⟩ := ex
  let c := q-a*b
  have hc : 0 < c ∧ c ≤ a := by unfold c; omega
  have hsum : a*b+c=q := by unfold c; omega
  have sc := allsmall c hc.1 (by omega) (by omega)
  have sab : legendreSym q ((a*b : ℕ) : ℤ) = 1 := by
    rw [Nat.cast_mul, legendreSym.mul, allsmall a ha (by omega) (by omega),
      allsmall b (by omega) (by omega) (by omega), one_mul]
  have hneg : legendreSym q (-1) = -1 := by
    rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_eq_if_mod_four,
        if_neg (by omega), if_neg (by omega)]
  have heq : legendreSym q ((a*b : ℕ) : ℤ) = legendreSym q (-1 * (c:ℤ)) := by
    have hz : ((a*b : ℕ) : ZMod q) = -(c:ZMod q) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    unfold legendreSym
    rw [Int.cast_natCast, neg_one_mul, Int.cast_neg, Int.cast_natCast, hz]
  rw [sab, legendreSym.mul, hneg, sc] at heq
  norm_num at heq
