import OMAStatements.S_arxiv_1807_11899
import Mathlib

open OMA.S_arxiv_1807_11899 PowerSeries

-- Lemma 9 of arXiv:1807.11899. Coefficientwise: in characteristic 2 the square of a series has
-- coefficients f_{n/2} at even n and 0 at odd n, and the period-doubling sequence satisfies
-- d_{2m} = 0, d_{2m+1} = d_m + 1.
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11899.main := by
  have p (n) : coeff n D = d n := coeff_mk ..
  have q (n) : coeff n (D ^ 2) = if n % 2 = 0 then d (n / 2) else 0 := by
    have h := congrArg (coeff n) (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := D))
    change coeff n (map (frobenius (ZMod 2) 2) (expand 2 (by decide) D)) = _ at h
    simpa only [coeff_map, frobenius_def, ZMod.pow_card, coeff_expand, Nat.dvd_iff_mod_eq_zero, p] using h.symm
  have e (m) : d (2 * m) = 0 := by
    simp [d, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * m + 1 by omega)]
  have o (m) : d (2 * m + 1) = d m + 1 := by
    simp [d, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
  trans X ^ 1 * D ^ 2 + X ^ 3 * D ^ 2 + D + X ^ 2 * D + X
  · ring
  ext n
  simp only [map_add, coeff_X_pow_mul', q, coeff_X, map_zero, p]
  obtain ⟨_ | m, rfl | rfl⟩ := n.even_or_odd'
  · simpa using e 0
  · simp [o 0, e 0]
    decide
  · have := e (m+1)
    have := e m
    grind
  · have := o (m + 1)
    simp [o, mul_add] at *
    have := CharTwo.add_self_eq_zero (R := ZMod 2)
    grind
