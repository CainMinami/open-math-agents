import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Parts of this file are adapted from the merged proof of BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1
-- by @s618392: https://github.com/lefttosolve2/open-math-agents/commit/d617d2c153689cfc365721315b2988198a4cfbb3

-- Adapted from the proof of BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @s618392 (step BealConjecture.beal_conjecture.R3.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1 has the same statement; proof copied from merged proofs/BealConjecture.beal_conjecture.R3.H3.R2.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.lean, credit lines of its authors kept below)

/-!
Here 75 < a <= 150, so from a = 5*x*y we get 15 < x*y <= 30 and hence |x|, |y| <= 30.
Then y % 30 = 1 leaves y in {1, -29}; with x % 2 = 1 and 15 < x*y <= 30 only x = -1 (with y = -29)
or y = 1 with x in {17, 19, 21, 23, 25, 27, 29} remain.
From y^5 = b^2 - 854296875*b*x^10 + 145964630126953125*x^20 we get
(2*b - 854296875*x^10)^2 = 4*y^5 + 145964630126953125*x^20.
For each of those 8 pairs the right side is a quadratic non-residue mod 11, which is impossible for a square.
So the hypotheses are contradictory.
-/

theorem oma_no_sq (p : Nat) (hp : 0 < p) (s c : Int) (h : s ^ 2 = c)
    (hc : ∀ r : Nat, r < p → ((r : Int) * r - c) % (p : Int) ≠ 0) : False := by
  have hpz : (0 : Int) < p := by exact_mod_cast hp
  have h1 : 0 ≤ s % (p : Int) := Int.emod_nonneg s (ne_of_gt hpz)
  have h2 : s % (p : Int) < p := Int.emod_lt_of_pos s hpz
  have hr : (((s % (p : Int)).toNat : Nat) : Int) = s % (p : Int) := Int.toNat_of_nonneg h1
  have hlt : (s % (p : Int)).toNat < p := by
    have : (((s % (p : Int)).toNat : Nat) : Int) < (p : Int) := by rw [hr]; exact h2
    exact_mod_cast this
  refine hc _ hlt ?_
  rw [hr]
  have hm : (s % (p : Int) * (s % (p : Int)) - c) % (p : Int) = (s * s - c) % (p : Int) :=
    ((Int.mod_modEq s (p : Int)).mul (Int.mod_modEq s (p : Int))).sub_right c
  rw [hm, show s * s - c = 0 by rw [← h]; ring]
  exact Int.zero_emod _

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro a b t hlo hhi u x y ha0 hb7 ht hab h3b hq6 haxy hxy0 hux hcxy h3u h5u h5y h11y hx2 hy30
    hy8 hm1 hm2 hm3 hu25 hb25 hb11 hb11a hb11b h2187 h625 hbx hyb
  have hloZ : (75 : Int) < (a : Int) := by exact_mod_cast hlo
  have hhiZ : (a : Int) ≤ 150 := by exact_mod_cast hhi
  have hP1 : 15 < x * y := by nlinarith
  have hP2 : x * y ≤ 30 := by nlinarith
  have hsq : (2 * (b : Int) - 854296875 * x ^ 10) ^ 2 =
      4 * y ^ 5 + 145964630126953125 * x ^ 20 := by
    linear_combination (-4) * hyb
  clear hyb hbx h2187 h625 hb11a hb11b hb11 hb25 hu25 hm1 hm2 hm3 hy8 haxy hq6 h11y h5y h5u
    h3u hcxy hux hxy0 ha0 hb7 ht hab h3b hlo hhi
  have hbd : (-30 ≤ x ∧ x ≤ 30) ∧ (-30 ≤ y ∧ y ≤ 30) := by
    rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hP1) with hxn | hxp
    · have hyn : y < 0 := by nlinarith
      have hyl : -30 ≤ y := by
        nlinarith [mul_nonneg (show (0:Int) ≤ -x - 1 by omega) (show (0:Int) ≤ -y by omega)]
      have hxl : -30 ≤ x := by
        nlinarith [mul_nonneg (show (0:Int) ≤ -y - 1 by omega) (show (0:Int) ≤ -x by omega)]
      exact ⟨⟨hxl, by omega⟩, ⟨hyl, by omega⟩⟩
    · have hyp : 0 < y := by nlinarith
      have hyu : y ≤ 30 := by
        nlinarith [mul_nonneg (show (0:Int) ≤ x - 1 by omega) (show (0:Int) ≤ y by omega)]
      have hxu : x ≤ 30 := by
        nlinarith [mul_nonneg (show (0:Int) ≤ y - 1 by omega) (show (0:Int) ≤ x by omega)]
      exact ⟨⟨by omega, hxu⟩, ⟨by omega, hyu⟩⟩
  obtain ⟨⟨hxl, hxu⟩, hyl, hyu⟩ := hbd
  interval_cases y <;> try omega
  all_goals (interval_cases x <;> try omega)
  all_goals exact (oma_no_sq 11 (by norm_num) _ _ hsq (by decide +kernel)).elim
