import OMAStatements.S_arxiv_1910_02271_c2
import Mathlib

namespace OMA.P_arxiv_1910_02271_c2

open OMA.S_arxiv_1910_02271_c2

/-- The Christoffel-Darboux type identity for the recurrence in `n`. -/
lemma key (ν : ℂ) (x : ℝ) (n : ℕ) :
    (R (n + 1) ν x * (starRingEnd ℂ) (R n ν x)).im =
      2 * ν.im / x * ∑ k ∈ Finset.range (n + 1), Complex.normSq (R k ν x) := by
  induction n with
  | zero =>
    have h0 : R 0 ν x = 1 := rfl
    have h1 : R 1 ν x = 2 * ν / x := rfl
    rw [h0, h1, map_one, mul_one, Finset.sum_range_one, h0, Complex.normSq_one, mul_one,
      Complex.div_ofReal_im]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have e : R (n + 1 + 1) ν x = 2 * (ν + (n + 1 : ℕ)) / x * R (n + 1) ν x - R n ν x := rfl
    rw [e]
    set a := R (n + 1) ν x
    set b := R n ν x
    have h1 : (2 * (ν + (n + 1 : ℕ)) / (x : ℂ)) =
        ((1 / x : ℝ) : ℂ) * (2 * (ν + (n + 1 : ℕ))) := by
      push_cast; ring
    rw [h1]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring

lemma sum_pos (ν : ℂ) (x : ℝ) (n : ℕ) :
    0 < ∑ k ∈ Finset.range (n + 1), Complex.normSq (R k ν x) := by
  rw [Finset.sum_range_succ']
  have h0 : R 0 ν x = 1 := rfl
  rw [h0, Complex.normSq_one]
  have : 0 ≤ ∑ k ∈ Finset.range n, Complex.normSq (R (k + 1) ν x) :=
    Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _)
  linarith

end OMA.P_arxiv_1910_02271_c2

open OMA.S_arxiv_1910_02271_c2 OMA.P_arxiv_1910_02271_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271_c2.main := by
  intro n x ν hx hR
  cases n with
  | zero =>
    have h0 : R 0 ν x = 1 := rfl
    rw [h0] at hR
    exact absurd hR one_ne_zero
  | succ n =>
    have hk := key ν x n
    rw [hR, zero_mul, Complex.zero_im] at hk
    have hs := sum_pos ν x n
    by_contra hν
    have : 2 * ν.im / x ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hν) hx
    exact this (by
      have := mul_eq_zero.mp hk.symm
      rcases this with h | h
      · exact h
      · exact absurd h hs.ne')
