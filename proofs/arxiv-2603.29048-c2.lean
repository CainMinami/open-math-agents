import OMAStatements.S_arxiv_2603_29048_c2
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_29048_c2.main := by
  intro X _ _ x e L a K ha hK hL hdis hloj
  set ρ := K / (a + K) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  -- geometric decay of the energy gap
  have hstep : ∀ n, e (n + 1) - L ≤ ρ * (e n - L) := by
    intro n
    have h1 := hdis n
    have h2 := hloj n
    have h3 : a * (e (n + 1) - L) ≤ K * (e n - e (n + 1)) := by
      nlinarith [sq_nonneg (dist (x n) (x (n + 1)))]
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hgap : ∀ n, e n - L ≤ (e 0 - L) * ρ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc e (n + 1) - L ≤ ρ * (e n - L) := hstep n
        _ ≤ ρ * ((e 0 - L) * ρ ^ n) := mul_le_mul_of_nonneg_left ih hρ0
        _ = (e 0 - L) * ρ ^ (n + 1) := by ring
  set s := Real.sqrt ρ
  set C := Real.sqrt ((e 0 - L) / a)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hρ0 hρ1
  have hd : ∀ n, dist (x n) (x (n + 1)) ≤ C * s ^ n := by
    intro n
    have h1 := hdis n
    have h2 := hL (n + 1)
    have hsq : dist (x n) (x (n + 1)) ^ 2 ≤ (e 0 - L) / a * ρ ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [hgap n]
    have h2' : (C * s ^ n) ^ 2 = (e 0 - L) / a * ρ ^ n := by
      have e1 : 0 ≤ (e 0 - L) / a := div_nonneg (by linarith [hL 0]) ha.le
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt e1, Real.sq_sqrt hρ0]
    have hC : 0 ≤ C := Real.sqrt_nonneg _
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h2' ▸ hsq)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric s C hs1 hd)
  refine ⟨y, C / (1 - s), s, hs0, hs1, hy, fun n => ?_⟩
  calc dist (x n) y ≤ C * s ^ n / (1 - s) := dist_le_of_le_geometric_of_tendsto s C hs1 hd hy n
    _ = C / (1 - s) * s ^ n := by ring
