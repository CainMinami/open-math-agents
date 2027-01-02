import OMAStatements.S_oeis_a242433
import Mathlib

/-! First reduction (second split) of A242433 (Stevenhagen's conjecture, the negative Pell equation).

Write `D n = #{1 <= d <= n : d squarefree and every prime factor of d is 1 or 2 mod 4}` (the squarefree
sums of two squares) and `B n = #{1 <= m <= n : m = x^2 + y^2}`.

* `H1` is Theorem 1.1 of Koymans and Pagano, "On Stevenhagen's conjecture" (2022): there is a real
  `alpha`, the limit of the partial products `prod_{k < N} (1 - 2 ^ -(2k+1))`, such that
  `f n / D n -> 1 - alpha`.  So `P = 1 - alpha` is the Pell constant of the statement.
* `H2` is Landau's theorem (1908) for the sums of two squares: there is a real `K`, the limit of the
  partial products `1/sqrt 2 * prod_{p < N, p = 3 mod 4} (1 - 1/p^2)^(-1/2)` of the statement, with
  `B n ~ K * n / sqrt (log n)`.
* `H3` is the Mobius transfer: `D n = sum_m mu(m) B (n / m^2)` and `sum_m mu(m) / m^2 = 6 / pi^2`,
  so `B n ~ K n / sqrt (log n)` gives `D n ~ (6 / pi^2) K n / sqrt (log n)`.

The glue is short: `f n = (f n / D n) * D n` and `D n >= 1` for `n >= 1`, so multiplying the
convergent quotient of H1 by the equivalent of H2 + H3 gives the asymptotic of the statement, and
`1 - alpha >= 1/2` because the partial products are at most `1/2`.
-/

namespace OMA.R_oeis_a242433_R2
open OMA.S_oeis_a242433
open Filter Topology

/-- Koymans-Pagano: the partial products converge to some `alpha`, and `f n / D n` tends to `1 - alpha`. -/
def H1 : Prop :=
  ∃ α : ℝ,
    Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1))) atTop (𝓝 α) ∧
    Tendsto (fun n : ℕ => (f n : ℝ) /
      (((Finset.Icc 1 n).filter (fun d : ℕ => Squarefree d ∧
        ∀ p ∈ d.primeFactors, p % 4 = 1 ∨ p = 2)).card : ℝ)) atTop (𝓝 (1 - α))

/-- Landau's theorem for the sums of two squares: the prime product converges to some `K`, and
`B n = #{1 <= m <= n : m = x^2 + y^2} ~ K * n / sqrt (log n)`. -/
def H2 : Prop :=
  ∃ K : ℝ,
    Tendsto (fun N : ℕ => 1 / Real.sqrt 2 *
      ∏ p ∈ (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3),
        (1 - 1 / (p : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) atTop (𝓝 K) ∧
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (((Finset.Icc 1 n).filter (fun m : ℕ => ∃ x y : ℕ, m = x ^ 2 + y ^ 2)).card : ℝ))
      (fun n : ℕ => K * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))

/-- The Mobius transfer of a count: if the sums of two squares satisfy `B n ~ K n / sqrt (log n)`,
then the squarefree ones `D n` satisfy `D n ~ (6 / pi^2) K n / sqrt (log n)`
(Mobius inversion `D n = sum_m mu(m) B (n / m^2)` and `sum_m mu(m) / m^2 = 6 / pi^2`). -/
def H3 : Prop :=
  ∀ K : ℝ, Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (((Finset.Icc 1 n).filter (fun m : ℕ => ∃ x y : ℕ, m = x ^ 2 + y ^ 2)).card : ℝ))
      (fun n : ℕ => K * (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) →
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (((Finset.Icc 1 n).filter (fun d : ℕ => Squarefree d ∧
        ∀ p ∈ d.primeFactors, p % 4 = 1 ∨ p = 2)).card : ℝ))
      (fun n : ℕ => 6 / Real.pi ^ 2 * K * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))

lemma prod_le_half : ∀ N : ℕ, 1 ≤ N →
    ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1)) ≤ 1 / 2 := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro _
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      norm_num [Finset.prod_range_succ]
    · have h1 : ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1)) ≤ 1 / 2 := ih hpos
      have hnn : (0 : ℝ) ≤ ∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1)) := by
        apply Finset.prod_nonneg
        intro k _
        have hle : 1 / (2 : ℝ) ^ (2 * k + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have h0' : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * k + 1) := by positivity
        linarith
      have hle1 : 1 / (2 : ℝ) ^ (2 * N + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hle0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * N + 1) := by positivity
      have h2 : (1 - 1 / (2 : ℝ) ^ (2 * N + 1)) ≤ 1 := by linarith
      have h3 : (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (2 * N + 1) := by linarith
      calc ∏ k ∈ Finset.range (N + 1), (1 - 1 / (2 : ℝ) ^ (2 * k + 1))
          = (∏ k ∈ Finset.range N, (1 - 1 / (2 : ℝ) ^ (2 * k + 1))) *
              (1 - 1 / (2 : ℝ) ^ (2 * N + 1)) := Finset.prod_range_succ _ _
        _ ≤ (1 / 2) * 1 := mul_le_mul h1 h2 h3 (by norm_num)
        _ = 1 / 2 := by norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a242433.main := by
  rintro ⟨α, hα, hratio⟩ ⟨K, hK, hB⟩ h3
  have hD := h3 K hB
  refine ⟨1 - α, K, ?_, hK, ?_⟩
  · have h := tendsto_const_nhds (x := (1 : ℝ)).sub hα
    exact h
  · have hαle : α ≤ 1 / 2 := by
      refine le_of_tendsto hα ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact prod_le_half N hN
    have hαne : 1 - α ≠ 0 := by
      intro h
      have : α = 1 := by linarith
      linarith
    let D : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter (fun d : ℕ => Squarefree d ∧
      ∀ p ∈ d.primeFactors, p % 4 = 1 ∨ p = 2)).card
    have hDne : ∀ᶠ n : ℕ in atTop, (D n : ℝ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < D n := by
        change 0 < ((Finset.Icc 1 n).filter (fun d : ℕ => Squarefree d ∧
          ∀ p ∈ d.primeFactors, p % 4 = 1 ∨ p = 2)).card
        apply Finset.card_pos.mpr
        refine ⟨1, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, squarefree_one, ?_⟩
        simp
      have hposR : (0 : ℝ) < (D n : ℝ) := by exact_mod_cast hpos
      exact hposR.ne'
    have hr : Asymptotics.IsEquivalent atTop (fun n : ℕ => (f n : ℝ) / (D n : ℝ))
        (fun _ : ℕ => (1 - α)) :=
      (Asymptotics.isEquivalent_const_iff_tendsto hαne).mpr hratio
    have hmul := hr.mul hD
    have heq : (fun n : ℕ => (f n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => ((f n : ℝ) / (D n : ℝ)) * (D n : ℝ)) := by
      filter_upwards [hDne] with n hn
      rw [div_mul_cancel₀ _ hn]
    have hfinal : Asymptotics.IsEquivalent atTop (fun n : ℕ => (f n : ℝ))
        (fun n : ℕ => (1 - α) * (6 / Real.pi ^ 2 * K * (n : ℝ) / Real.sqrt (Real.log (n : ℝ)))) :=
      hmul.congr_left heq.symm
    have hform : (fun n : ℕ => (1 - α) * (6 / Real.pi ^ 2 * K * (n : ℝ) /
        Real.sqrt (Real.log (n : ℝ)))) =
        (fun n : ℕ => 6 / Real.pi ^ 2 * (1 - α) * K * (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
      funext n
      ring
    rw [hform] at hfinal
    exact hfinal

end OMA.R_oeis_a242433_R2
