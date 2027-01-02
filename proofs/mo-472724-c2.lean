import OMAStatements.S_mo_472724_c2
import Mathlib

namespace X4_472724
open OMA.S_mo_472724_c2 Complex
open scoped ArithmeticFunction.zeta

theorem sin_shift (x : ℂ) (m : ℕ) : sin (x + m * Real.pi) = (-1) ^ m * sin x := by
  have := (sin_antiperiodic.add_nat_mul_eq m (x := x))
  simpa using this

theorem cos_shift (x : ℂ) (m : ℕ) : cos (x + m * Real.pi) = (-1) ^ m * cos x := by
  have := (cos_antiperiodic.add_nat_mul_eq m (x := x))
  simpa using this

theorem sin_shift' (x : ℂ) (m : ℕ) : sin (x - m * Real.pi) = (-1) ^ m * sin x := by
  have := (sin_antiperiodic.sub_nat_mul_eq m (x := x))
  simpa using this

theorem dir {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) :
    LSeriesHasSum (fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ)) s (riemannZeta s * riemannZeta (s - (k - 1))) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := ArithmeticFunction.LSeriesHasSum_zeta (s := s) (by linarith)
  have hre : 1 < (s - (k - 1)).re := by simp; linarith
  have h2 : LSeriesHasSum (fun n => (n : ℂ) ^ (k - 1)) s (riemannZeta (s - (k - 1))) := by
    have h3 := ArithmeticFunction.LSeriesHasSum_zeta hre
    unfold LSeriesHasSum at *
    convert h3 using 1
    ext n
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      rw [LSeries.term_of_ne_zero h.ne', LSeries.term_of_ne_zero h.ne', cpow_sub _ _ hn]
      have h5 : (n : ℂ) ^ ((k : ℂ) - 1) = (n : ℂ) ^ (k - 1) := by
        rw [← cpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
      have h6 : (n : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, hn]
      rw [h5]
      simp [ArithmeticFunction.zeta_apply, h.ne']
  have h3 := h1.convolution h2
  convert h3 using 1
  ext n
  rw [LSeries.convolution_def, ArithmeticFunction.sigma_apply]
  push_cast
  rw [← Nat.sum_divisorsAntidiagonal' (fun _ d => ((d : ℂ)) ^ (k - 1))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 := (Nat.mem_divisorsAntidiagonal.1 hp)
  have : p.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hp1; exact hp1.2 hp1.1.symm
  simp [ArithmeticFunction.zeta_apply, this]

theorem mel {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) : mellin (seed k) s = Λ k s := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hd := dir hk hs
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum (fun n : ℕ => (ArithmeticFunction.sigma (k - 1) n : ℂ) *
      (Real.exp (-(2 * Real.pi * n) * t) : ℂ)) (seed k t) := by
    intro t ht
    refine Summable.hasSum (Summable.of_norm_bounded
      (Real.summable_pow_mul_exp_neg_nat_mul k (r := 2 * Real.pi * t) (mul_pos (by positivity) ht)) fun n => ?_)
    have h1 : ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
      have := ArithmeticFunction.sigma_le_pow_succ (k - 1) n
      rw [show k - 1 + 1 = k by omega] at this
      exact_mod_cast this
    rw [norm_mul, norm_natCast, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -(2 * Real.pi * n) * t = -(2 * Real.pi * t) * n by ring]
    gcongr
  have h := hasSum_mellin (a := fun n : ℕ => (ArithmeticFunction.sigma (k - 1) n : ℂ))
    (p := fun n : ℕ => 2 * Real.pi * n) (F := seed k) (s := s) (fun n => by
      rcases Nat.eq_zero_or_pos n with h | h
      · left; simp [h]
      · right; positivity) (by linarith) hF (by
      have h1 := (hd.LSeriesSummable.norm).mul_left (((2 * Real.pi) ^ s.re)⁻¹)
      refine h1.congr fun n => ?_
      rw [LSeries.norm_term_eq]
      split_ifs with h0
      · simp [h0]
      · rw [Real.mul_rpow (x := 2 * Real.pi) (y := n) (by positivity) (by positivity)]; field_simp)
  have h2 : HasSum (fun n : ℕ => (2 * Real.pi : ℂ) ^ (-s) * Gamma s *
      LSeries.term (fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ)) s n) (Λ k s) := by
    have := hd.mul_left ((2 * Real.pi : ℂ) ^ (-s) * Gamma s)
    rwa [← mul_assoc] at this
  refine h.unique (h2.congr_fun ?_)
  intro n
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · rw [LSeries.term_of_ne_zero h0.ne']
    have e : ((2 * Real.pi * n : ℝ) : ℂ) ^ s = (2 * Real.pi : ℂ) ^ s * (n : ℂ) ^ s := by
      have := mul_cpow_ofReal_nonneg (a := 2 * Real.pi) (b := n) (by positivity) (by positivity) s
      push_cast at this ⊢
      exact this
    rw [e, cpow_neg]
    field_simp

/-- the functional equation for all weights -/
theorem fe (k : ℕ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    sin (Real.pi * (s - (k - 1)) / 2) * Λ k (k - s) = cos (Real.pi * s / 2) * Λ k s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set w : ℂ := s - (k - 1) with hw
  have hwn : ∀ n : ℤ, w ≠ n := by
    intro n h
    refine hs (n + (k - 1)) ?_
    push_cast
    rw [← h, hw]; ring
  have h1 := riemannZeta_one_sub (s := s) (fun n h => hs (-n) (by rw [h]; push_cast; rfl)) (fun h => hs 1 (by rw [h]; simp))
  have h2 := riemannZeta_one_sub (s := w) (fun n h => hwn (-n) (by rw [h]; push_cast; rfl)) (fun h => hwn 1 (by rw [h]; simp))
  have h3 := Gamma_mul_Gamma_one_sub w
  have hsin : sin (Real.pi * w) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
    refine hwn n (mul_left_cancel₀ hpi ?_)
    rw [hn]; ring
  have h4 : sin (Real.pi * w) = 2 * sin (Real.pi * w / 2) * cos (Real.pi * w / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have e1 : (k : ℂ) - s = 1 - w := by rw [hw]; ring
  have e2 : (k : ℂ) - s - (k - 1) = 1 - s := by ring
  have h5 : (2 * Real.pi : ℂ) ^ (-(1 - w)) * (2 * Real.pi : ℂ) ^ (-w) * (2 * Real.pi) = 1 := by
    have hb : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hpi
    nth_rewrite 3 [← cpow_one (2 * Real.pi : ℂ)]
    rw [← cpow_add _ _ hb, ← cpow_add _ _ hb, show -(1 - w) + -w + 1 = 0 by ring, cpow_zero]
  have h6 : Gamma w * Gamma (1 - w) * (2 * sin (Real.pi * w / 2) * cos (Real.pi * w / 2)) = Real.pi := by
    rw [h3, ← h4, div_mul_cancel₀ _ hsin]
  rw [Λ, Λ, e2, e1, h1, h2, ← hw]
  have h7 : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hpi
  refine mul_left_cancel₀ h7 ?_
  linear_combination (2 * Gamma w * Gamma (1 - w) * (2 * sin (Real.pi * w / 2) * cos (Real.pi * w / 2)) *
    riemannZeta w * (2 * Real.pi : ℂ) ^ (-s) * Gamma s * cos (Real.pi * s / 2) * riemannZeta s) * h5 +
    (2 * riemannZeta w * (2 * Real.pi : ℂ) ^ (-s) * Gamma s * cos (Real.pi * s / 2) * riemannZeta s) * h6

theorem feOdd (m : ℕ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    sin (Real.pi * s / 2) * Λ (2 * m + 1) ((2 * m + 1 : ℕ) - s) = (-1) ^ m * cos (Real.pi * s / 2) * Λ (2 * m + 1) s := by
  have h := fe (2 * m + 1) hs
  have h1 : sin (Real.pi * (s - ((2 * m + 1 : ℕ) - 1)) / 2) = (-1) ^ m * sin (Real.pi * s / 2) := by
    rw [show (Real.pi * (s - ((2 * m + 1 : ℕ) - 1)) / 2 : ℂ) = Real.pi * s / 2 - m * Real.pi by push_cast; ring,
      sin_shift']
  rw [h1] at h
  have h2 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : ℂ) ^ m * h - (sin (Real.pi * s / 2) * Λ (2 * m + 1) ((2 * m + 1 : ℕ) - s)) * h2

theorem feEven (m : ℕ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    Λ (2 * m) ((2 * m : ℕ) - s) = (-1) ^ m * Λ (2 * m) s := by
  have h := fe (2 * m) hs
  have h1 : sin (Real.pi * (s - ((2 * m : ℕ) - 1)) / 2) = (-1) ^ m * cos (Real.pi * s / 2) := by
    rw [show (Real.pi * (s - ((2 * m : ℕ) - 1)) / 2 : ℂ) = (Real.pi * s / 2 + Real.pi / 2) - m * Real.pi by push_cast; ring,
      sin_shift', sin_add_pi_div_two]
  have h0 : cos (Real.pi * s / 2) ≠ 0 := by
    intro hc
    obtain ⟨n, hn⟩ := cos_eq_zero_iff.1 hc
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    refine hs (2 * n + 1) (mul_left_cancel₀ hpi ?_)
    push_cast
    linear_combination 2 * hn
  rw [h1] at h
  have h2 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  refine mul_left_cancel₀ h0 ?_
  linear_combination (-1 : ℂ) ^ m * h - (cos (Real.pi * s / 2) * Λ (2 * m) ((2 * m : ℕ) - s)) * h2

theorem nz {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : (k : ℝ) < s.re) : Λ k s ≠ 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hb : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hpi
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos (by linarith)))
    (riemannZeta_ne_zero_of_one_lt_re (by linarith))) (riemannZeta_ne_zero_of_one_lt_re ?_)
  · simp [cpow_eq_zero_iff, hpi]
  · simp; linarith

end X4_472724

open X4_472724 OMA.S_mo_472724_c2 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_472724_c2.main := by
  intro k hk
  refine ⟨fun s hs => mel hk hs, ?_, ?_, ?_⟩
  · rintro he s hs
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.1 he
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact feEven m hs
  · rintro ⟨m, rfl⟩ s hs
    rw [show (2 * m + 1 - 1) / 2 = m by omega]
    exact feOdd m hs
  · rintro ⟨m, rfl⟩ ⟨ε, hε⟩
    have key : ∀ r : ℕ, r < 2 → (((-1 : ℂ) ^ m * cos (Real.pi * ((2 * m + 1 + r : ℕ) + 1 / 2) / 2)) =
        ε * sin (Real.pi * ((2 * m + 1 + r : ℕ) + 1 / 2) / 2)) := by
      intro r _
      set s : ℂ := ((2 * m + 1 + r : ℕ) + 1 / 2 : ℂ) with hs
      have hsn : ∀ n : ℤ, s ≠ n := by
        intro n h
        have h1 : ((2 * (2 * m + 1 + r : ℕ) + 1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by
          push_cast; rw [← h, hs]; push_cast; ring
        have h2 : (2 * (2 * m + 1 + r : ℕ) + 1 : ℤ) = 2 * n := by exact_mod_cast h1
        omega
      have hre : ((2 * m + 1 : ℕ) : ℝ) < s.re := by
        have : s = (((2 * m + 1 + r : ℕ) + 1 / 2 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
        rw [this, ofReal_re]; push_cast
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        linarith
      have h1 := feOdd m hsn
      rw [hε s hsn] at h1
      refine mul_right_cancel₀ (nz hk hre) ?_
      linear_combination -h1
    have a0 := key 0 (by norm_num)
    have a1 := key 1 (by norm_num)
    have q0 : (Real.pi * ((2 * m + 1 + 0 : ℕ) + 1 / 2) / 2 : ℂ) = (Real.pi / 2 + Real.pi / 4) + m * Real.pi := by
      push_cast; ring
    have q1 : (Real.pi * ((2 * m + 1 + 1 : ℕ) + 1 / 2) / 2 : ℂ) = (Real.pi / 4 + Real.pi) + m * Real.pi := by
      push_cast; ring
    have c4 : cos (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by rw [← Real.cos_pi_div_four]; push_cast; rfl
    have s4 : sin (Real.pi / 4 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by rw [← Real.sin_pi_div_four]; push_cast; rfl
    have hr : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have hm : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    have hm0 : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [q0, cos_shift, sin_shift, cos_add, sin_add, c4, s4, cos_pi_div_two, sin_pi_div_two] at a0
    rw [q1, cos_shift, sin_shift, cos_add_pi, sin_add_pi, c4, s4] at a1
    have h3 : (2 : ℂ) * (((-1) ^ m) * (-1) ^ m) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 0 := by
      linear_combination -a0 - a1
    rw [hm] at h3
    exact hr (by linear_combination (1 / 2 : ℂ) * h3)
