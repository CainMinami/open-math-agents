import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Extract a prime congruent to one modulo four from a nonsquare norm. -/

open Finset

private theorem factor_nonsquare (p n : ℕ) (h : ¬ IsSquare (n : ZMod p)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ IsSquare (r : ZMod p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hn1 : n ≠ 1 := by rintro rfl; simp at h
    have hp := Nat.minFac_prime hn1
    by_cases hs : IsSquare (n.minFac : ZMod p)
    · obtain ⟨t,ht⟩ := Nat.minFac_dvd n
      have hlt : t < n := by nlinarith [hp.two_le]
      have ht' : ¬ IsSquare (t : ZMod p) := by
        intro hsq
        apply h
        rw [ht, Nat.cast_mul]
        exact hs.mul hsq
      obtain ⟨r,hr,hd,hns⟩ := ih t hlt ht'
      exact ⟨r,hr,hd.trans ⟨n.minFac,ht.trans (mul_comm _ _)⟩,hns⟩
    · exact ⟨n.minFac,hp,Nat.minFac_dvd n,hs⟩

theorem OMA.solution : OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hp hp2 h8 x y h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,he,hb⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp
    (show ∃ u v : ℕ, x^2 + y^2 = u^2 + v^2 from ⟨x,y,rfl⟩)
  have hns : ¬ IsSquare (b : ZMod p) := by
    intro hsq
    apply h
    have hx := congrArg (Nat.cast : ℕ → ZMod p) he
    push_cast at hx
    rw [hx]
    exact (IsSquare.sq _).mul hsq
  obtain ⟨r,hr,hd,hn⟩ := factor_nonsquare p b hns
  let _ : Fact r.Prime := ⟨hr⟩
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hn (by simpa using (ZMod.exists_sq_eq_two_iff hp2).mpr h8)
  have hr4 : r % 4 = 1 := by
    have := ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd hd hb)
    have ho := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    omega
  have hpos : 0 < x^2 + y^2 := by
    by_contra! hle
    have hzero : x^2 + y^2 = 0 := by omega
    have hz := congrArg (Nat.cast : ℕ → ZMod p) hzero
    push_cast at hz
    exact h (by rw [hz]; simp)
  refine ⟨r,hr,hr4,Nat.le_of_dvd hpos ?_,?_⟩
  · rw [he]
    exact dvd_mul_of_dvd_right hd _
  · exact fun hs => hn ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hr4 hp2).mp hs)
