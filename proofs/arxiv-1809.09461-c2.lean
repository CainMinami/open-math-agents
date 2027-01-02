import OMAStatements.S_arxiv_1809_09461_c2
import Mathlib

namespace W1809b

open OMA.S_arxiv_1809_09461_c2

theorem iter_cos (n : ℕ) (θ : ℝ) : (f^[n]) (2 * Real.cos θ) = 2 * Real.cos (2 ^ n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, f]
    have h := Real.cos_two_mul (2 ^ n * θ)
    rw [show (2:ℝ) ^ (n + 1) * θ = 2 * (2 ^ n * θ) by ring, h]
    ring

theorem iter_big (x : ℝ) (hx : 2 < |x|) : ∀ n : ℕ, 2 < |(f^[n]) x| := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', f]
    set y := (f^[n]) x
    have h4 : 4 < y ^ 2 := by
      have : (2:ℝ) ^ 2 < |y| ^ 2 := by
        apply pow_lt_pow_left₀ ih (by norm_num) (by norm_num)
      rw [sq_abs] at this; linarith
    rw [abs_of_pos (by linarith)]
    nlinarith

end W1809b

open W1809b OMA.S_arxiv_1809_09461_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_09461_c2.main := by
  intro n x
  have hpow : (0:ℝ) < 2 ^ n := by positivity
  constructor
  · intro h
    have hx : |x| ≤ 2 := by
      by_contra hc
      have := iter_big x (lt_of_not_ge hc) n
      rw [h] at this; norm_num at this
    have h1 : -1 ≤ x / 2 := by
      have := neg_abs_le x; linarith
    have h2 : x / 2 ≤ 1 := by
      have := le_abs_self x; linarith
    set θ := Real.arccos (x / 2)
    have hxθ : x = 2 * Real.cos θ := by
      rw [Real.cos_arccos h1 h2]; ring
    rw [hxθ, iter_cos] at h
    have hc : Real.cos (2 ^ n * θ) = 0 := by linarith
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
    refine ⟨k, ?_⟩
    rw [hxθ]
    congr 2
    rw [pow_succ]
    field_simp
    linarith
  · rintro ⟨k, rfl⟩
    rw [iter_cos]
    have : 2 ^ n * ((2 * (k:ℝ) + 1) * Real.pi / 2 ^ (n + 1)) = (2 * k + 1) * Real.pi / 2 := by
      rw [pow_succ]; field_simp
    rw [this, Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩]
    ring
