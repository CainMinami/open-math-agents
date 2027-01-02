import OMAStatements.S_mo_212865_c2
import Mathlib

namespace Egypt212865

open OMA.S_mo_212865_c2

theorem base (d : ℕ) (h2 : 2 ≤ d) (h10 : d % 10 ≠ 1) : FourTerms d := by
  unfold FourTerms
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | hodd
  · -- d = 2m : 5/(2m) = 1/m + 1/m + 1/(4m) + 1/(4m)
    subst hm
    have hm0 : 0 < m := by omega
    refine ⟨m, m, 4 * m, 4 * m, hm0, hm0, by omega, by omega, ?_⟩
    have : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    field_simp
    ring
  · by_cases h5 : d % 5 = 0
    · obtain ⟨m, rfl⟩ : 5 ∣ d := Nat.dvd_of_mod_eq_zero h5
      have hm0 : 0 < m := by omega
      refine ⟨4 * m, 4 * m, 4 * m, 4 * m, by omega, by omega, by omega, by omega, ?_⟩
      have : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
      push_cast
      field_simp
      ring
    · obtain ⟨k, hk⟩ := hodd
      have hr : d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
      set q := d / 5 with hq
      have hd : d = 5 * q + d % 5 := (Nat.div_add_mod d 5).symm
      have hq1 : (0 : ℚ) < (q : ℚ) + 1 := by positivity
      have hdpos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
      rcases hr with hr | hr | hr
      · -- 5/d = 1/(q+1) + 3/(d(q+1))
        refine ⟨q + 1, d * (q + 1), d * (q + 1), d * (q + 1), by omega,
          by positivity, by positivity, by positivity, ?_⟩
        have hdq : (d : ℚ) = 5 * q + 2 := by rw [hr] at hd; exact_mod_cast hd
        push_cast
        rw [hdq]
        field_simp
        ring
      · refine ⟨2 * (q + 1), 2 * (q + 1), d * (q + 1), d * (q + 1), by omega,
          by omega, by positivity, by positivity, ?_⟩
        have hdq : (d : ℚ) = 5 * q + 3 := by rw [hr] at hd; exact_mod_cast hd
        push_cast
        rw [hdq]
        field_simp
        ring
      · refine ⟨2 * (q + 1), 2 * (q + 1), 2 * (d * (q + 1)), 2 * (d * (q + 1)), by omega,
          by omega, by positivity, by positivity, ?_⟩
        have hdq : (d : ℚ) = 5 * q + 4 := by rw [hr] at hd; exact_mod_cast hd
        push_cast
        rw [hdq]
        field_simp
        ring

theorem lift (d e : ℕ) (he : 0 < e) (h : FourTerms d) : FourTerms (d * e) := by
  obtain ⟨a, b, c, f, ha, hb, hc, hf, hsum⟩ := h
  refine ⟨a * e, b * e, c * e, f * e, Nat.mul_pos ha he, Nat.mul_pos hb he,
    Nat.mul_pos hc he, Nat.mul_pos hf he, ?_⟩
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  have : (5 : ℚ) / (d * e) = 5 / d * (1 / e) := by
    rw [div_mul_div_comm, mul_one]
  rw [this, hsum]
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  field_simp

end Egypt212865

theorem OMA.solution : type_of% @OMA.S_mo_212865_c2.main := by
  intro n ⟨d, hdn, h2, h10⟩ hn
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at hn
    · exact h
  exact Egypt212865.lift d e he (Egypt212865.base d h2 h10)
