import OMAStatements.S_mo_244317_c2
import Mathlib

namespace ChowlaC2

lemma sq_of_lt (p y : ℕ) (hq : ∀ q : ℕ, q.Prime → q < y → IsSquare ((q : ℕ) : ZMod p)) :
    ∀ a : ℕ, a < y → IsSquare ((a : ℕ) : ZMod p) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro hay
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a
      · simp
      · simp
    · have hmp : a.minFac.Prime := Nat.minFac_prime (by omega)
      have hdec : a = a.minFac * (a / a.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd a)).symm
      have hlt : a / a.minFac < a := Nat.div_lt_self (by omega) hmp.one_lt
      have hle : a.minFac ≤ a := Nat.minFac_le (by omega)
      rw [hdec, Nat.cast_mul]
      exact IsSquare.mul (hq _ hmp (by omega)) (ih _ hlt (by omega))

end ChowlaC2

theorem OMA.solution : type_of% @OMA.S_mo_244317_c2.main := by
  intro y N
  have hk : 8 * y.factorial ≠ 0 := by positivity
  obtain ⟨p, hp, hNp, hmod⟩ := Nat.exists_prime_gt_modEq_one N hk
  refine ⟨p, hNp, hp, ?_⟩
  have := Fact.mk hp
  have h8 : p % 8 = 1 := by
    have := Nat.ModEq.of_dvd (Dvd.intro _ rfl) hmod
    exact this
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  apply ChowlaC2.sq_of_lt p y
  intro q hqp hqy
  have := Fact.mk hqp
  by_cases hq2 : q = 2
  · subst hq2
    have := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl h8)
    simpa using this
  · have h4 : p % 4 = 1 := by omega
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 hq2]
    have hdvd : q ∣ 8 * y.factorial :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hqp.pos hqy.le) _
    have hm := Nat.ModEq.of_dvd hdvd hmod
    have : ((p : ℕ) : ZMod q) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hm
    rw [this]; exact ⟨1, by simp⟩
