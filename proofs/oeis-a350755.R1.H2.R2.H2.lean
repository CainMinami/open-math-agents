import OMAReductions.R_oeis_a350755_R1_H2_R2
import Mathlib

-- Credit: @SultanovIlnur
-- Source: Shyam Sunder Gupta's conjecture in https://oeis.org/A350755
-- Related cubic case: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a350755.R1.lean
-- This fifth-power obstruction also covers split lengths divisible by 7, 11 or 13.

namespace FifthSplit350755

/-- Read off the constant term of a congruence with nonnegative coefficients. -/
private lemma extract {a y x P Q : ℕ} (ha : a < y) (he : a + y*P = x + y*Q) :
    ∃ h : ℕ, x = a + h*y := by
  have le : Q ≤ P := by
    by_contra! h
    have := Nat.mul_le_mul_left y h
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨h, ?_⟩
  rw [mul_add, mul_comm y h] at he
  omega

/-- A second comparison modulo y, backed by two-sided bounds for h²k. -/
private lemma obstruction (y h k : ℕ) (hy : 10000 ≤ y) (hy5 : y % 5 = 4) (hk : 0 < k)
    (eq : y^3 + 5*y^2 + 10*y + 10 = h + (5 + h*y)^2*k) : False := by
  have hp : 0 < h := by
    by_contra! e
    have zero : h = 0 := by omega
    rw [zero] at eq
    have E : y^3 + 5*(y^2+2*y+2) = 5*(5*k) := by nlinarith only [eq]
    have d : 5 ∣ y^3 := (Nat.dvd_add_left (dvd_mul_right 5 _)).mp
      (E.symm ▸ dvd_mul_right 5 (5*k))
    have := (show Nat.Prime 5 by decide).dvd_of_dvd_pow d
    omega
  have lowh : h ≤ h^2*k := by
    calc h ≤ h^2 := by nlinarith
         _ ≤ _ := Nat.le_mul_of_pos_right _ hk
  have high : h^2*k < y + 6 := by
    by_contra! bad
    have large := Nat.mul_le_mul_left (y^2) bad
    have hy2 : 10*y + 10 < y^2 := by nlinarith
    nlinarith only [large, hy2, eq, Nat.zero_le h, Nat.zero_le k, Nat.zero_le (h*y*k)]
  have low : y < h^2*k + 10 := by
    by_contra! bad
    have large := Nat.mul_le_mul_left (y^2) bad
    have hhk : h*k ≤ y := le_trans (Nat.mul_le_mul_right k (show h ≤ h^2 by nlinarith))
      (by omega)
    have kk : k ≤ y := (Nat.le_mul_of_pos_left k hp).trans hhk
    have hh : h ≤ y := by omega
    nlinarith only [large, Nat.mul_le_mul_left y hhk, kk, hh, eq, hy,
      show 20*y < 5*y^2 by nlinarith]
  have E : 10 + y*(y^2 + 5*y + 10) = (h + 25*k) + y*((10*h+h^2*y)*k) := by
    nlinarith only [eq]
  obtain ⟨l, hl⟩ := extract (by omega : 10 < y) E
  have hlp : 0 < l := by
    by_contra! e
    rw [show l = 0 by omega, zero_mul] at hl
    omega
  have small : h ≤ 5 := by
    by_contra! bad
    have t : 36*k ≤ h^2*k := Nat.mul_le_mul_right k (by nlinarith)
    have u : h^2 ≤ h^2*k := Nat.le_mul_of_pos_right _ hk
    have v : 10*h ≤ y := by nlinarith
    have := Nat.le_mul_of_pos_left y hlp
    omega
  have scale : h^2 * l * y + 10*h^2 = h^3 + 25*(h^2*k) := by
    linear_combination h^2 * hl.symm
  have b2 : h^2 ≤ 25 := by nlinarith
  have b3 : h^3 ≤ 125 := by nlinarith [Nat.mul_le_mul b2 small]
  have force : h^2*l = 25 := by
    rcases lt_trichotomy (h^2*l) 25 with lt | e | gt
    · have := Nat.mul_le_mul_right y (show h^2*l ≤ 24 by omega)
      omega
    · exact e
    · have := Nat.mul_le_mul_right y (show 26 ≤ h^2*l by omega)
      omega
  interval_cases h <;> norm_num at force <;> try omega
  all_goals rw [force] at hl; omega

/-- The obstruction uses only the fifth power and the last decimal digit. -/
lemma fifth_split (y p s k : ℕ) (hy : 10000 ≤ y) (hy5 : y % 5 = 4)
    (hp : p.Prime) (hk : 0 < k) (e : (y+1)^5 = 1 + p*s) (ek : p = 1 + s*k) :
    False := by
  let P := y^3 + 5*y^2 + 10*y + 10
  have prod : y * (5 + y*P) = p*s := by
    unfold P
    nlinarith only [e]
  have sp : s < p := by have := Nat.le_mul_of_pos_right s hk; omega
  have yp : y < p := by
    by_contra! h
    have t := Nat.mul_le_mul h (show s ≤ y by omega)
    have u : 1 ≤ P := by unfold P; omega
    have v := Nat.mul_le_mul_left (y*y) u
    nlinarith only [t, v, prod, hy]
  have dd : p ∣ y * (5 + y*P) := ⟨s, prod⟩
  have np : ¬ p ∣ y := fun h => yp.not_ge (Nat.le_of_dvd (by omega) h)
  obtain ⟨t, et⟩ := (hp.dvd_mul.mp dd).resolve_left np
  have st : s = y*t := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← prod, et]
    ring
  have expansion : 5 + y*P = t + y*(t^2*k) := by
    rw [et, ek, st]
    ring
  obtain ⟨h, rfl⟩ := extract (by omega : 5 < y) expansion
  apply obstruction y h k hy hy5 hk
  change P = h + (5 + h*y)^2*k
  apply Nat.eq_of_mul_eq_mul_left (show 0 < y by omega)
  linear_combination expansion

end FifthSplit350755

theorem OMA.solution : OMA.R_oeis_a350755_R1_H2_R2.H2 := by
  rintro m p s k hm hc h2 h3 ⟨d, rfl⟩ _ _ _ hp _ _ hk e ek _
  have hd : 5 ≤ d := by
    have d1 : d ≠ 1 := by
      rintro rfl
      exact hc (by decide)
    omega
  let y := 10^d - 1
  have big : 10^5 ≤ 10^d := Nat.pow_le_pow_right (by decide) hd
  have hy : 10000 ≤ y := by unfold y; omega
  have hy5 : y % 5 = 4 := by
    have : 5 ∣ 10^d := dvd_pow (by decide) (by omega)
    unfold y
    omega
  apply FifthSplit350755.fifth_split y p s k hy hy5 hp hk _ ek
  rw [show y + 1 = 10^d by unfold y; omega, ← pow_mul, mul_comm d]
  exact e
