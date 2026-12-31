import OMAStatements.S_oeis_a153386
open Nat (fib fib_pos)
open Real
open Finset

namespace OMA.P_oeis_a153386

open OMA.S_oeis_a153386 Filter Topology

/-! ### Fibonacci identities for even indices -/

private lemma fib_add_two (k : ℕ) : fib (k + 2) = fib (k + 1) + fib k := by
  rw [Nat.fib_add_two, add_comm]

private lemma fib_pos_of_pos {k : ℕ} (hk : 0 < k) : (0 : ℝ) < (fib k : ℝ) := by
  exact_mod_cast fib_pos.mpr hk

private lemma fib_even_step (k : ℕ) :
    (fib (k + 4) : ℝ) = 3 * (fib (k + 2) : ℝ) - (fib k : ℝ) := by
  simp only [Nat.fib_add_two,Nat.cast_add]
  ring

/-- Cassini-type identity: `F(2n+3)*F(2n+4) - F(2n+5)*F(2n) = F(2n+2)*F(2n+4) + 3` for `n ≥ 1`.
More generally for all even `m = 2*k`: `F(m+3)*F(m+4) - F(m+5)*F(m) = F(m+2)*F(m+4) + 3`. -/
private lemma fib_cassini_even (k : ℕ) :
    (fib (2 * k + 3) : ℝ) * (fib (2 * k + 4) : ℝ) -
      (fib (2 * k + 5) : ℝ) * (fib (2 * k) : ℝ) =
    (fib (2 * k + 2) : ℝ) * (fib (2 * k + 4) : ℝ) + 3 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((2*k+1 : ℕ) : ℤ)
  rw [show ((2*k+1 : ℕ) : ℤ) + 1 = ((2*k+2 : ℕ) : ℤ) by omega,
    show ((2*k+1 : ℕ) : ℤ) - 1 = ((2*k : ℕ) : ℤ) by omega] at h
  simp only [Int.fib_natCast, Int.natAbs_natCast, pow_add, pow_mul] at h
  norm_num at h
  have hR : (fib (2*k+2) : ℝ) * fib (2*k) - (fib (2*k+1) : ℝ)^2 = -1 :=
    mod_cast h
  simp only [Nat.fib_add_two, Nat.cast_add] at hR ⊢
  nlinarith

/-- Telescoping potential `T(n) = F(2n+5)/(F(2n+2)*F(2n+4)) - 9/(4*F(2n+2)*F(2n+4)*F(2n+6))`. -/
private noncomputable def teleTerm (n : ℕ) : ℝ :=
  (fib (2 * n + 5) : ℝ) / ((fib (2 * n + 2) : ℝ) * (fib (2 * n + 4) : ℝ)) -
    (9 : ℝ) / (4 * (fib (2 * n + 2) : ℝ) * (fib (2 * n + 4) : ℝ) * (fib (2 * n + 6) : ℝ))

private lemma teleTerm_zero : teleTerm 0 = (151 : ℝ) / 96 := by
  unfold teleTerm
  have hf2 : fib 2 = 1 := rfl
  have hf4 : fib 4 = 3 := rfl
  have hf5 : fib 5 = 5 := rfl
  have hf6 : fib 6 = 8 := rfl
  simp only [Nat.mul_zero, zero_add, hf2, hf4, hf5, hf6]
  norm_num

/-- Exact one-step telescoping identity:
`teleTerm n - teleTerm (n + 1) = 1 / F(2n+2) + 6 / (F(2n+2) * F(2n+6) * F(2n+8))`. -/
private lemma teleTerm_diff (n : ℕ) :
    teleTerm n - teleTerm (n + 1) =
      (1 : ℝ) / (fib (2 * (n + 1)) : ℝ) +
        6 * ((1 : ℝ) /
          ((fib (2 * (n + 1)) : ℝ) *
           (fib (2 * (n + 1) + 4) : ℝ) *
           (fib (2 * (n + 1) + 6) : ℝ))) := by
  unfold teleTerm
  have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
  have h2 : 2 * (n + 1) + 2 = 2 * n + 4 := by omega
  have h3 : 2 * (n + 1) + 4 = 2 * n + 6 := by omega
  have h4 : 2 * (n + 1) + 5 = 2 * n + 7 := by omega
  have h5 : 2 * (n + 1) + 6 = 2 * n + 8 := by omega
  rw [h2, h3, h4, h5, h1]
  have hp2 : (fib (2 * n + 2) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
  have hp4 : (fib (2 * n + 4) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
  have hp6 : (fib (2 * n + 6) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
  have hp8 : (fib (2 * n + 8) : ℝ) ≠ 0 := (fib_pos_of_pos (by omega)).ne'
  have hcas := fib_cassini_even (n + 1)
  rw [show 2 * (n + 1) + 3 = 2 * n + 5 by omega,
      show 2 * (n + 1) + 4 = 2 * n + 6 by omega,
      show 2 * (n + 1) + 5 = 2 * n + 7 by omega,
      show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
      show 2 * (n + 1) = 2 * n + 2 by omega] at hcas
  have hstep1 := fib_even_step (2 * n + 2)
  have hstep2 := fib_even_step (2 * n + 4)
  rw [show 2 * n + 2 + 4 = 2 * n + 6 by omega, show 2 * n + 2 + 2 = 2 * n + 4 by omega] at hstep1
  rw [show 2 * n + 4 + 4 = 2 * n + 8 by omega, show 2 * n + 4 + 2 = 2 * n + 6 by omega] at hstep2
  field_simp [hp2, hp4, hp6, hp8]
  nlinarith

/-! ### Growth bound and summability -/

-- A linear lower bound on the Fibonacci denominator is enough. By the
-- recurrence the numerator of the first fraction is at most twice its
-- second denominator factor. The correction stays below the first term.
private lemma tendsto_teleTerm : Tendsto teleTerm atTop (nhds 0) := by
  have hf : Tendsto (fun n : ℕ => (fib (2*n+2) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ (show Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop)
    intro n
    have h : n ≤ fib (2*n+2) := by
      have := Nat.le_fib_add_one (2*n+2)
      omega
    exact_mod_cast h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf.const_div_atTop 2) ?_ ?_
  · intro n
    have hp2 : (0 : ℝ) < fib (2*n+2) := fib_pos_of_pos (by omega)
    have hp4 : (0 : ℝ) < fib (2*n+4) := fib_pos_of_pos (by omega)
    have hp6 : (0 : ℝ) < fib (2*n+6) := fib_pos_of_pos (by omega)
    have large (k : ℕ) (hk : 5 ≤ k) : (5 : ℝ) ≤ fib k := by
      exact_mod_cast hk.trans (Nat.le_fib_self hk)
    have h : (9 : ℝ) ≤ 4 * (fib (2*n+5) : ℝ) * fib (2*n+6) := by
      nlinarith [large (2*n+5) (by omega), large (2*n+6) (by omega)]
    unfold teleTerm
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right h (mul_nonneg hp2.le hp4.le) using 1 <;> ring
  · intro n
    have hp2 : (0 : ℝ) < fib (2*n+2) := fib_pos_of_pos (by omega)
    have hp4 : (0 : ℝ) < fib (2*n+4) := fib_pos_of_pos (by omega)
    have h : (fib (2*n+5) : ℝ) ≤ 2 * fib (2*n+4) := by
      have ht : fib (2*n+5) ≤ 2 * fib (2*n+4) := by
        have h1 : fib (2*n+5) = fib (2*n+4) + fib (2*n+3) := fib_add_two (2*n+3)
        have h2 : fib (2*n+3) ≤ fib (2*n+4) := Nat.fib_mono (by omega)
        omega
      exact_mod_cast ht
    unfold teleTerm
    refine le_trans (sub_le_self _ (by positivity)) ?_
    rw [div_le_div_iff₀ (by positivity) hp2]
    nlinarith [mul_le_mul_of_nonneg_right h hp2.le]

-- The summability of both pieces follows from the one telescoping sum.
theorem solution :
    (∑' n : ℕ, (1 : ℝ) / (fib (2 * (n + 1)) : ℝ)) =
      (151 : ℝ) / 96 -
        6 * ∑' n : ℕ,
          (1 : ℝ) /
            ((fib (2 * (n + 1)) : ℝ) *
             (fib (2 * (n + 1) + 4) : ℝ) *
             (fib (2 * (n + 1) + 6) : ℝ)) := by
  let f (n : ℕ) := (1 : ℝ) / fib (2*(n+1))
  let g (n : ℕ) := (1 : ℝ) /
    ((fib (2*(n+1)) : ℝ) * fib (2*(n+1)+4) * fib (2*(n+1)+6))
  have pos (n : ℕ) : 0 ≤ f n ∧ 0 ≤ g n := by
    unfold f g
    constructor <;> positivity
  have h : HasSum (fun n => teleTerm n - teleTerm (n+1)) (teleTerm 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp_rw [Finset.sum_range_sub']
      simpa using tendsto_const_nhds.sub tendsto_teleTerm
    · intro n
      rw [teleTerm_diff]
      positivity
  have H : HasSum (fun n => f n + 6 * g n) ((151:ℝ)/96) := by
    simpa only [teleTerm_diff,teleTerm_zero,f,g] using h
  have L : Summable f := Summable.of_nonneg_of_le (fun n => (pos n).1)
    (fun n => le_add_of_nonneg_right (mul_nonneg (by norm_num) (pos n).2)) H.summable
  have R : Summable (fun n => 6*g n) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by norm_num) (pos n).2)
    (fun n => le_add_of_nonneg_left (pos n).1) H.summable
  have e := H.tsum_eq
  rw [L.tsum_add R,tsum_mul_left] at e
  exact eq_sub_of_add_eq e

end OMA.P_oeis_a153386

theorem OMA.solution : type_of% @OMA.S_oeis_a153386.main :=
  OMA.P_oeis_a153386.solution
