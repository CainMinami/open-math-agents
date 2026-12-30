import OMAStatements.S_oeis_a002485_c2
import Mathlib

-- Credit: @TataSatyaPratheek
-- Proof (own Lean; the choice of l = 0, m = 4t follows the proof outline in review issue #187160).
-- (1) Sign. π is irrational, so its continued fraction never terminates, and the error formula
--     π - p_n/q_n = (-1)^n / (B_n (B_n / fr + B_{n-1})) with B_n > 0, fr ∈ (0, 1) gives
--     T := (-1)^n (π - p_n/q_n) > 0.
-- (2) Integrals. With J_t = ∫₀¹ (1-x)^{4t}/(1+x²) dx, the identity
--     (1-x)^4 = (1+x²)((1-x)² + 2(1-x) + 2) - 4 gives J_{t+1} = 1/(4t+3) + 2/(4t+2) + 2/(4t+1) - 4 J_t,
--     J_0 = π/4, so J_t = (-4)^t π/4 + ρ_t with ρ_t rational; also 0 ≤ J_t ≤ 1/(4t+1). Since
--     k + (k+i)x² = (k+i)(1+x²) - i, the integral with l = 0, m = 4t is (k+i)/(4t+1) - i J_t.
-- (3) Choice. Take s with 4^s T ≥ 1, t = s + 1, j = 2s, σ = (-1)^(n+s), N = den ρ_t · den r and
--     i = σ N, k + i = (4t+1) N (σ ρ_t - (-1)^n 4^s r) = (4t+1) N (σ J_t + 4^s T). The π-terms match
--     because σ (-1)^s = (-1)^n, and k ≥ 0, k + i ≥ 0 follow from 0 ≤ J_t ≤ 1/(4t+1) ≤ 1 ≤ 4^s T.

namespace W83a002485

open Real

/-! ### The sign of the error of the convergents -/

theorem sign_pos (n : ℕ) : 0 < (-1 : ℝ) ^ n * (π - (GenContFract.of π).convs n) := by
  have hnt : ∀ m, ¬ (GenContFract.of π).TerminatedAt m := by
    intro m hm
    obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat π).1 ⟨m, hm⟩
    exact irrational_pi.ne_rat q hq
  have h1 := hnt n
  rw [GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none] at h1
  obtain ⟨ifp1, hs1⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨ifp, hs, hfr, -⟩ := GenContFract.IntFractPair.succ_nth_stream_eq_some_iff.1 hs1
  have hsub : π - (GenContFract.of π).convs n = if ifp.fr = 0 then 0 else
      (-1) ^ n / (((GenContFract.of π).contsAux (n + 1)).b *
        (ifp.fr⁻¹ * ((GenContFract.of π).contsAux (n + 1)).b +
          ((GenContFract.of π).contsAux n).b)) :=
    GenContFract.sub_convs_eq hs
  rw [hsub, if_neg hfr]
  have hB : (0 : ℝ) < ((GenContFract.of π).contsAux (n + 1)).b := by
    have h2 : ((Nat.fib (n + 1) : ℕ) : ℝ) ≤ ((GenContFract.of π).contsAux (n + 1)).b :=
      GenContFract.fib_le_of_contsAux_b (Or.inr (hnt _))
    have hf : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.2 n.succ_pos
    linarith
  have hpB : (0 : ℝ) ≤ ((GenContFract.of π).contsAux n).b := GenContFract.zero_le_of_contsAux_b
  have hfr0 : 0 ≤ ifp.fr := GenContFract.IntFractPair.nth_stream_fr_nonneg hs
  have hfrpos : 0 < ifp.fr⁻¹ := inv_pos.2 (lt_of_le_of_ne hfr0 (Ne.symm hfr))
  have hD : 0 < ((GenContFract.of π).contsAux (n + 1)).b *
      (ifp.fr⁻¹ * ((GenContFract.of π).contsAux (n + 1)).b +
        ((GenContFract.of π).contsAux n).b) :=
    mul_pos hB (by nlinarith)
  have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [mul_div_assoc', hsq]
  exact one_div_pos.2 hD

/-! ### The integrals -/

theorem int_one_sub_pow (p : ℕ) : ∫ x in (0 : ℝ)..1, (1 - x) ^ p = 1 / ((p : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ p) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at h
  rw [h, integral_pow]
  simp

theorem den_ne (x : ℝ) : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity

theorem cont_q (p : ℕ) : Continuous fun x : ℝ => (1 - x) ^ p / (1 + x ^ 2) :=
  Continuous.div (by fun_prop) (by fun_prop) den_ne

theorem ii_pow (p : ℕ) : IntervalIntegrable (fun x : ℝ => (1 - x) ^ p) MeasureTheory.volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ => (1 - x) ^ p).intervalIntegrable _ _

theorem ii_q (p : ℕ) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ p / (1 + x ^ 2)) MeasureTheory.volume 0 1 :=
  (cont_q p).intervalIntegrable _ _

noncomputable def J (t : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, (1 - x) ^ (4 * t) / (1 + x ^ 2)

theorem J_rec (t : ℕ) :
    J (t + 1) = 1 / (4 * (t : ℝ) + 3) + 2 / (4 * (t : ℝ) + 2) + 2 / (4 * (t : ℝ) + 1) - 4 * J t := by
  have hpt : ∀ x : ℝ, (1 - x) ^ (4 * (t + 1)) / (1 + x ^ 2) =
      ((1 - x) ^ (4 * t + 2) + 2 * (1 - x) ^ (4 * t + 1) + 2 * (1 - x) ^ (4 * t)) -
        4 * ((1 - x) ^ (4 * t) / (1 + x ^ 2)) := by
    intro x
    have := den_ne x
    field_simp
    ring
  unfold J
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub
      (((ii_pow _).add ((ii_pow _).const_mul 2)).add ((ii_pow _).const_mul 2))
      ((ii_q _).const_mul 4),
    intervalIntegral.integral_add ((ii_pow _).add ((ii_pow _).const_mul 2)) ((ii_pow _).const_mul 2),
    intervalIntegral.integral_add (ii_pow _) ((ii_pow _).const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_one_sub_pow, int_one_sub_pow, int_one_sub_pow]
  push_cast
  ring

theorem J_zero : J 0 = π / 4 := by
  unfold J
  simp only [mul_zero, pow_zero]
  rw [integral_one_div_one_add_sq, arctan_one, arctan_zero, sub_zero]

def ρ : ℕ → ℚ
  | 0 => 0
  | t + 1 => 1 / (4 * t + 3) + 2 / (4 * t + 2) + 2 / (4 * t + 1) - 4 * ρ t

theorem J_eq (t : ℕ) : J t = (-4 : ℝ) ^ t * π / 4 + (ρ t : ℝ) := by
  induction t with
  | zero => rw [J_zero]; simp [ρ]
  | succ t ih =>
    rw [J_rec, ih]
    simp only [ρ]
    push_cast
    ring

theorem J_nonneg (t : ℕ) : 0 ≤ J t :=
  intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
    div_nonneg (pow_nonneg (by linarith [hx.2]) _) (by positivity)

theorem J_le (t : ℕ) : J t ≤ 1 / (4 * (t : ℝ) + 1) := by
  calc J t ≤ ∫ x in (0 : ℝ)..1, (1 - x) ^ (4 * t) :=
        intervalIntegral.integral_mono_on (by norm_num) (ii_q _) (ii_pow _) fun x hx =>
          div_le_self (pow_nonneg (by linarith [hx.2]) _) (le_add_of_nonneg_right (sq_nonneg x))
    _ = 1 / (4 * (t : ℝ) + 1) := by rw [int_one_sub_pow]; push_cast; ring

theorem integral_rep (t : ℕ) (k i : ℤ) :
    ∫ x in (0 : ℝ)..1,
        x ^ 0 * (1 - x) ^ (4 * t) * ((k : ℝ) + ((k + i : ℤ) : ℝ) * x ^ 2) / (1 + x ^ 2) =
      ((k + i : ℤ) : ℝ) / (4 * (t : ℝ) + 1) - (i : ℝ) * J t := by
  have hpt : ∀ x : ℝ,
      x ^ 0 * (1 - x) ^ (4 * t) * ((k : ℝ) + ((k + i : ℤ) : ℝ) * x ^ 2) / (1 + x ^ 2) =
        ((k + i : ℤ) : ℝ) * (1 - x) ^ (4 * t) - (i : ℝ) * ((1 - x) ^ (4 * t) / (1 + x ^ 2)) := by
    intro x
    have := den_ne x
    push_cast
    field_simp
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub ((ii_pow _).const_mul _) ((ii_q _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_one_sub_pow]
  unfold J
  push_cast
  ring

/-! ### The representation -/

theorem solution_main : ∀ n : ℕ, ∃ (i k : ℤ) (j l m : ℕ), i ≠ 0 ∧ 0 ≤ k ∧ 0 ≤ k + i ∧
      ((-1 : ℝ) ^ n) * (Real.pi - (GenContFract.of Real.pi).convs n) =
        (1 / (|(i : ℝ)| * (2 : ℝ) ^ j)) *
          ∫ x in (0 : ℝ)..1,
            x ^ l * (1 - x) ^ m * ((k : ℝ) + ((k + i : ℤ) : ℝ) * x ^ 2) / (1 + x ^ 2) := by
  intro n
  obtain ⟨q, hq⟩ := GenContFract.exists_rat_eq_nth_conv π n
  have hT := sign_pos n
  rw [hq] at hT
  rw [hq]
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (-1 : ℝ) ^ n * (π - q) := ⟨_, rfl⟩
  rw [← hTdef] at hT
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 1 / T < (4 : ℝ) ^ s := pow_unbounded_of_one_lt _ (by norm_num)
  have h4T : 1 ≤ (4 : ℝ) ^ s * T := by
    rw [div_lt_iff₀ hT] at hs
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, σ = (-1) ^ (n + s) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (ρ (s + 1)).den * q.den := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = σ * (q.den * (ρ (s + 1)).num) -
      (-1) ^ n * 4 ^ s * ((ρ (s + 1)).den * q.num) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = (4 * ((s + 1 : ℕ) : ℤ) + 1) * A := ⟨_, rfl⟩
  -- real-valued facts
  have hu2 : (-1 : ℝ) ^ s * (-1) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hσR : (σ : ℝ) = (-1) ^ n * (-1) ^ s := by rw [hσ]; push_cast; rw [pow_add]
  have hσabs : |(σ : ℝ)| = 1 := by rw [hσ]; push_cast; exact abs_neg_one_pow _
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; push_cast
    exact mul_pos (by exact_mod_cast (ρ (s + 1)).den_pos) (by exact_mod_cast q.den_pos)
  have hAR : (A : ℝ) = N * ((σ : ℝ) * (ρ (s + 1) : ℝ) - (-1) ^ n * 4 ^ s * (q : ℝ)) := by
    have hd1 : ((ρ (s + 1)).den : ℝ) ≠ 0 := by exact_mod_cast (ρ (s + 1)).den_pos.ne'
    have hd2 : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    rw [hA, hN, Rat.cast_def (ρ (s + 1)), Rat.cast_def q]
    push_cast
    field_simp
  have h4 : (-4 : ℝ) ^ (s + 1) = -4 * ((-1) ^ s * 4 ^ s) := by
    rw [pow_succ, show (-4 : ℝ) = -1 * 4 by norm_num, mul_pow]
    ring
  have hJ := J_eq (s + 1)
  have hAJ : (A : ℝ) = N * ((σ : ℝ) * J (s + 1) + 4 ^ s * T) := by
    rw [hAR, hJ, h4, hσR, hTdef]
    linear_combination ((N : ℝ) * 4 ^ s * (-1) ^ n * π) * hu2
  have hZR : (Z : ℝ) = (4 * ((s + 1 : ℕ) : ℝ) + 1) * A := by rw [hZ]; push_cast; ring
  have hJ0 := J_nonneg (s + 1)
  have hJ1 := J_le (s + 1)
  have ht1 : (1 : ℝ) ≤ 4 * ((s + 1 : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hJ2 : J (s + 1) ≤ 1 := hJ1.trans (by rw [div_le_one (by linarith)]; exact ht1)
  have hσ1 : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
    rw [hσ]; push_cast; exact neg_one_pow_eq_or ℝ _
  refine ⟨σ * N, Z - σ * N, 2 * s, 0, 4 * (s + 1), ?_, ?_, ?_, ?_⟩
  · intro h
    have : (σ : ℝ) * N = 0 := by exact_mod_cast h
    rcases mul_eq_zero.1 this with h' | h'
    · rw [h'] at hσabs; simp at hσabs
    · linarith
  · have : (0 : ℝ) ≤ ((Z - σ * N : ℤ) : ℝ) := by
      push_cast
      rw [hZR, hAJ]
      rcases hσ1 with h | h <;> rw [h]
      · have hY : (1 : ℝ) ≤ 1 * J (s + 1) + 4 ^ s * T := by linarith
        have : (1 : ℝ) ≤ (4 * ((s + 1 : ℕ) : ℝ) + 1) * (1 * J (s + 1) + 4 ^ s * T) := by
          nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hY)]
        nlinarith
      · have : (0 : ℝ) ≤ (4 * ((s + 1 : ℕ) : ℝ) + 1) * (-1 * J (s + 1) + 4 ^ s * T) := by
          apply mul_nonneg (by linarith)
          linarith
        nlinarith
    exact_mod_cast this
  · have : (0 : ℝ) ≤ ((Z - σ * N + σ * N : ℤ) : ℝ) := by
      push_cast
      rw [sub_add_cancel, hZR, hAJ]
      apply mul_nonneg (by linarith)
      apply mul_nonneg hNpos.le
      rcases hσ1 with h | h <;> rw [h] <;> linarith
    exact_mod_cast this
  · rw [integral_rep, sub_add_cancel, hZR, hJ]
    have habs : |(((σ * N : ℤ)) : ℝ)| = N := by
      push_cast
      rw [abs_mul, hσabs, one_mul, abs_of_pos hNpos]
    have h2 : (2 : ℝ) ^ (2 * s) = 4 ^ s := by rw [pow_mul]; norm_num
    have hne : (N : ℝ) * 4 ^ s ≠ 0 := by positivity
    have hinner : (4 * ((s + 1 : ℕ) : ℝ) + 1) * (A : ℝ) / (4 * ((s + 1 : ℕ) : ℝ) + 1) -
        (((σ * N : ℤ)) : ℝ) * ((-4 : ℝ) ^ (s + 1) * π / 4 + (ρ (s + 1) : ℝ)) =
        (N * 4 ^ s) * ((-1 : ℝ) ^ n * (π - q)) := by
      rw [mul_div_cancel_left₀ _ (by positivity), hAR, h4]
      push_cast
      rw [hσR]
      linear_combination ((N : ℝ) * 4 ^ s * (-1) ^ n * π) * hu2
    rw [habs, h2, hinner, ← mul_assoc, one_div_mul_cancel hne, one_mul]

end W83a002485

theorem OMA.solution : type_of% @OMA.S_oeis_a002485_c2.main := W83a002485.solution_main
