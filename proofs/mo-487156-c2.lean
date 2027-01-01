import OMAStatements.S_mo_487156_c2

namespace OMA.P_mo_487156_c2

open OMA.S_mo_487156_c2
open Filter Topology

private lemma sig6Coeff_pos (n : ℕ) : 0 < sig6Coeff n := by
  induction n with
  | zero => simp [sig6Coeff]
  | succ n ih =>
    simp only [sig6Coeff]
    positivity

private lemma sig6Coeff_le (n : ℕ) : sig6Coeff n ≤ 2 * (n + 1) := by
  induction n with
  | zero => norm_num [sig6Coeff]
  | succ n ih =>
    cases n with
    | zero => norm_num [sig6Coeff]
    | succ m =>
      conv_lhs => rw [sig6Coeff]
      have hden : (0 : ℝ) < (6 * ((m + 1 : ℕ) : ℝ) + 1) * (6 * ((m + 1 : ℕ) : ℝ) + 5) := by positivity
      rw [div_le_iff₀ hden]
      have h1 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg m
      have h2 : sig6Coeff (m + 1) ≤ 2 * (((m + 1 : ℕ) : ℝ) + 1) := ih
      have hpos : 0 < sig6Coeff (m + 1) := sig6Coeff_pos (m + 1)
      push_cast at h2 ⊢
      have hfac : 0 ≤ (18 : ℝ) * ((m : ℝ) + 1 + 1) * (2 * ((m : ℝ) + 1) + 1) := by positivity
      have hdiff : (2 : ℝ) * ((m : ℝ) + 1 + 1 + 1) * ((6 * ((m : ℝ) + 1) + 1) * (6 * ((m : ℝ) + 1) + 5)) -
          (2 : ℝ) * ((m : ℝ) + 1 + 1) * (18 * ((m : ℝ) + 1 + 1) * (2 * ((m : ℝ) + 1) + 1)) =
          36 * (m : ℝ) ^ 2 + 82 * (m : ℝ) + 30 := by ring
      have hge : 0 ≤ 36 * (m : ℝ) ^ 2 + 82 * (m : ℝ) + 30 := by positivity
      calc sig6Coeff (m + 1) * (18 * ((m : ℝ) + 1 + 1) * (2 * ((m : ℝ) + 1) + 1))
          ≤ (2 * ((m : ℝ) + 1 + 1)) * (18 * ((m : ℝ) + 1 + 1) * (2 * ((m : ℝ) + 1) + 1)) :=
            mul_le_mul_of_nonneg_right h2 hfac
        _ ≤ 2 * ((m : ℝ) + 1 + 1 + 1) * ((6 * ((m : ℝ) + 1) + 1) * (6 * ((m : ℝ) + 1) + 5)) := by
            linarith

private lemma sig6Coeff_eq_pochhammer (n : ℕ) :
    sig6Coeff n =
      ((ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval (1 / 2)) /
        ((ascPochhammer ℝ n).eval (1 / 6) * (ascPochhammer ℝ n).eval (5 / 6)) := by
  induction n with
  | zero => norm_num [sig6Coeff]
  | succ n ih =>
    rw [sig6Coeff, ih]
    simp only [ascPochhammer_succ_eval]
    have h1 : ((ascPochhammer ℝ n).eval (1 / 6)) ≠ 0 := by
      have : ∀ k : ℕ, (0 : ℝ) < (ascPochhammer ℝ k).eval (1 / 6) := by
        intro k; induction k with
        | zero => norm_num
        | succ k ihk => rw [ascPochhammer_succ_eval]; positivity
      exact (this n).ne'
    have h2 : ((ascPochhammer ℝ n).eval (5 / 6)) ≠ 0 := by
      have : ∀ k : ℕ, (0 : ℝ) < (ascPochhammer ℝ k).eval (5 / 6) := by
        intro k; induction k with
        | zero => norm_num
        | succ k ihk => rw [ascPochhammer_succ_eval]; positivity
      exact (this n).ne'
    have h3 : (1 / 6 : ℝ) + ↑n ≠ 0 := by positivity
    have h4 : (5 / 6 : ℝ) + ↑n ≠ 0 := by positivity
    have h5 : (6 : ℝ) * ↑n + 1 ≠ 0 := by positivity
    have h6 : (6 : ℝ) * ↑n + 5 ≠ 0 := by positivity
    field_simp
    ring

private noncomputable def S0 (ρ : ℝ) : ℝ := ∑' n : ℕ, sig6Coeff n * ρ ^ n
private noncomputable def S1 (ρ : ℝ) : ℝ := ∑' n : ℕ, (sig6Coeff (n + 1) / (n + 1)) * ρ ^ (n + 1)
private noncomputable def S2 (ρ : ℝ) : ℝ :=
  ∑' n : ℕ, (sig6Coeff (n + 1) / ((n + 1) * (2 * n + 1))) * ρ ^ (n + 1)
private noncomputable def S1' (ρ : ℝ) : ℝ := ∑' n : ℕ, sig6Coeff (n + 1) * ρ ^ n
private noncomputable def S2' (ρ : ℝ) : ℝ := ∑' n : ℕ, (sig6Coeff (n + 1) / (2 * n + 1)) * ρ ^ n

private lemma summable_bound_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (2 : ℝ) * ((n : ℝ) + 2) * r ^ n) := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm
  have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have h := (h1.add (h2.mul_left 2)).mul_left 2
  refine h.congr (fun n => ?_)
  ring

private lemma summable_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (2 : ℝ) * (n + 1) * r ^ n) := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm
  have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have h := (h1.add h2).mul_left 2
  refine h.congr (fun n => ?_)
  ring

private lemma summable_S0 {ρ : ℝ} (hρ : |ρ| < 1) :
    Summable (fun n : ℕ => sig6Coeff n * ρ ^ n) := by
  refine Summable.of_norm_bounded (summable_bound (abs_nonneg ρ) hρ) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (sig6Coeff_pos n)]
  exact mul_le_mul_of_nonneg_right (sig6Coeff_le n) (pow_nonneg (abs_nonneg ρ) n)

private lemma summable_S1 {ρ : ℝ} (hρ : |ρ| < 1) :
    Summable (fun n : ℕ => (sig6Coeff (n + 1) / (n + 1)) * ρ ^ (n + 1)) := by
  refine Summable.of_norm_bounded (summable_bound_succ (abs_nonneg ρ) hρ) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div,
      abs_of_pos (sig6Coeff_pos (n + 1)), abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  have hle : sig6Coeff (n + 1) / ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 2) := by
    have h1 : sig6Coeff (n + 1) ≤ 2 * ((n : ℝ) + 2) := by
      have := sig6Coeff_le (n + 1); push_cast at this; linarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc sig6Coeff (n + 1) / ((n : ℝ) + 1) ≤ sig6Coeff (n + 1) / 1 :=
          div_le_div_of_nonneg_left (sig6Coeff_pos (n + 1)).le (by positivity) h2
      _ = sig6Coeff (n + 1) := div_one _
      _ ≤ 2 * ((n : ℝ) + 2) := h1
  calc sig6Coeff (n + 1) / ((n : ℝ) + 1) * |ρ| ^ (n + 1)
      ≤ 2 * ((n : ℝ) + 2) * |ρ| ^ (n + 1) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 * ((n : ℝ) + 2) * |ρ| ^ n * |ρ| := by ring
    _ ≤ 2 * ((n : ℝ) + 2) * |ρ| ^ n * 1 := mul_le_mul_of_nonneg_left hρ.le (by positivity)
    _ = 2 * ((n : ℝ) + 2) * |ρ| ^ n := mul_one _

private lemma summable_S2 {ρ : ℝ} (hρ : |ρ| < 1) :
    Summable (fun n : ℕ => (sig6Coeff (n + 1) / ((n + 1) * (2 * n + 1))) * ρ ^ (n + 1)) := by
  refine Summable.of_norm_bounded (summable_bound_succ (abs_nonneg ρ) hρ) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div,
      abs_of_pos (sig6Coeff_pos (n + 1)), abs_of_pos (by positivity : (0 : ℝ) < (n + 1) * (2 * n + 1))]
  have hle : sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1)) ≤ 2 * ((n : ℝ) + 2) := by
    have h1 : sig6Coeff (n + 1) ≤ 2 * ((n : ℝ) + 2) := by
      have := sig6Coeff_le (n + 1); push_cast at this; linarith
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (2 * n + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1))
        ≤ sig6Coeff (n + 1) / 1 :=
          div_le_div_of_nonneg_left (sig6Coeff_pos (n + 1)).le (by positivity) h2
      _ = sig6Coeff (n + 1) := div_one _
      _ ≤ 2 * ((n : ℝ) + 2) := h1
  calc sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1)) * |ρ| ^ (n + 1)
      ≤ 2 * ((n : ℝ) + 2) * |ρ| ^ (n + 1) := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 * ((n : ℝ) + 2) * |ρ| ^ n * |ρ| := by ring
    _ ≤ 2 * ((n : ℝ) + 2) * |ρ| ^ n * 1 := mul_le_mul_of_nonneg_left hρ.le (by positivity)
    _ = 2 * ((n : ℝ) + 2) * |ρ| ^ n := mul_one _

private lemma hasDerivAt_S1 {ρ : ℝ} (hρ : |ρ| < 1) : HasDerivAt S1 (S1' ρ) ρ := by
  let r : ℝ := (|ρ| + 1) / 2
  have hr_gt : |ρ| < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := le_trans (abs_nonneg ρ) hr_gt.le
  have hmem : ρ ∈ Set.Ioo (-r) r := abs_lt.mp hr_gt
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (t : ℝ) => (sig6Coeff (n + 1) / ((n : ℝ) + 1)) * t ^ (n + 1))
    (g' := fun (n : ℕ) (t : ℝ) => sig6Coeff (n + 1) * t ^ n)
    (u := fun (n : ℕ) => (2 : ℝ) * ((n : ℝ) + 2) * r ^ n)
    (t := Set.Ioo (-r) r) (y₀ := ρ) (y := ρ)
    (summable_bound_succ hr0 hr_lt) isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
    (fun n y _ => by
      have hp : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
        simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) y
      refine (hp.const_mul (sig6Coeff (n + 1) / ((n : ℝ) + 1))).congr_deriv ?_
      have hn : (n : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      push_cast; field_simp [hn])
    (fun n y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (sig6Coeff_pos (n + 1))]
      have hyr : |y| ≤ r := (abs_lt.mpr hy).le
      have hle : sig6Coeff (n + 1) ≤ 2 * ((n : ℝ) + 2) := by
        have := sig6Coeff_le (n + 1); push_cast at this; linarith
      exact mul_le_mul hle (pow_le_pow_left₀ (abs_nonneg y) hyr n) (by positivity) (by positivity))
    hmem (summable_S1 hρ) hmem

private lemma hasDerivAt_S2 {ρ : ℝ} (hρ : |ρ| < 1) : HasDerivAt S2 (S2' ρ) ρ := by
  let r : ℝ := (|ρ| + 1) / 2
  have hr_gt : |ρ| < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := le_trans (abs_nonneg ρ) hr_gt.le
  have hmem : ρ ∈ Set.Ioo (-r) r := abs_lt.mp hr_gt
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (t : ℝ) => (sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1))) * t ^ (n + 1))
    (g' := fun (n : ℕ) (t : ℝ) => (sig6Coeff (n + 1) / (2 * n + 1)) * t ^ n)
    (u := fun (n : ℕ) => (2 : ℝ) * ((n : ℝ) + 2) * r ^ n)
    (t := Set.Ioo (-r) r) (y₀ := ρ) (y := ρ)
    (summable_bound_succ hr0 hr_lt) isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
    (fun n y _ => by
      have hp : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
        simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (n + 1) y
      refine (hp.const_mul (sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1)))).congr_deriv ?_
      have hn : (n : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2n : (2 : ℝ) * n + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      push_cast; field_simp [hn, h2n])
    (fun n y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_div,
          abs_of_pos (sig6Coeff_pos (n + 1)), abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) < 2 * n + 1)]
      have hyr : |y| ≤ r := (abs_lt.mpr hy).le
      have hle : sig6Coeff (n + 1) / (2 * (n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 2) := by
        have h1 : sig6Coeff (n + 1) ≤ 2 * ((n : ℝ) + 2) := by
          have := sig6Coeff_le (n + 1); push_cast at this; linarith
        have h2 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        calc sig6Coeff (n + 1) / (2 * (n : ℝ) + 1) ≤ sig6Coeff (n + 1) / 1 :=
              div_le_div_of_nonneg_left (sig6Coeff_pos (n + 1)).le (by norm_num) h2
          _ = sig6Coeff (n + 1) := div_one _
          _ ≤ 2 * ((n : ℝ) + 2) := h1
      exact mul_le_mul hle (pow_le_pow_left₀ (abs_nonneg y) hyr n) (by positivity) (by positivity))
    hmem (summable_S2 hρ) hmem

private lemma mul_S1'_eq {ρ : ℝ} (hρ : |ρ| < 1) : ρ * S1' ρ = S0 ρ - 1 := by
  have hs := summable_S0 hρ
  have hsplit : S0 ρ = sig6Coeff 0 * ρ ^ 0 + ∑' n : ℕ, sig6Coeff (n + 1) * ρ ^ (n + 1) :=
    hs.tsum_eq_zero_add
  have h0 : sig6Coeff 0 * ρ ^ 0 = 1 := by simp [sig6Coeff]
  rw [hsplit, h0, add_sub_cancel_left]
  unfold S1'
  rw [← tsum_mul_left]
  congr 1; ext n; ring

private lemma mul_S2'_eq {ρ : ℝ} (hρ : |ρ| < 1) : ρ * S2' ρ = (S1 ρ + S2 ρ) / 2 := by
  have h1 := summable_S1 hρ
  have h2 := summable_S2 hρ
  unfold S2' S1 S2
  rw [← tsum_mul_left, ← h1.tsum_add h2, ← tsum_div_const]
  congr 1; ext n
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma ode_S {ρ : ℝ} (hρ : |ρ| < 1) :
    18 * (1 - ρ) * (S0 ρ - 1) - 9 * S1 ρ - 4 * S2 ρ = 18 * ρ := by
  have hs0 := summable_S0 hρ
  have hs0_tail : Summable (fun n : ℕ => sig6Coeff (n + 1) * ρ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hS0_sub : S0 ρ - 1 = ∑' n : ℕ, sig6Coeff (n + 1) * ρ ^ (n + 1) := by
    have hsplit : S0 ρ = sig6Coeff 0 * ρ ^ 0 + ∑' n : ℕ, sig6Coeff (n + 1) * ρ ^ (n + 1) :=
      hs0.tsum_eq_zero_add
    have h0 : sig6Coeff 0 * ρ ^ 0 = 1 := by simp [sig6Coeff]
    linarith
  have hs1 := summable_S1 hρ
  have hs2 := summable_S2 hρ
  have hLHS : 18 * (S0 ρ - 1) - 9 * S1 ρ - 4 * S2 ρ = 18 * ρ * S0 ρ := by
    rw [hS0_sub]
    unfold S1 S2 S0
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hs0_tail.mul_left 18).tsum_sub (hs1.mul_left 9),
        ← ((hs0_tail.mul_left 18).sub (hs1.mul_left 9)).tsum_sub (hs2.mul_left 4)]
    congr 1; ext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
    have hd1 : (6 : ℝ) * n + 1 ≠ 0 := by positivity
    have hd2 : (6 : ℝ) * n + 5 ≠ 0 := by positivity
    have hrec : ((6 : ℝ) * n + 1) * (6 * n + 5) * sig6Coeff (n + 1) =
        18 * (n + 1) * (2 * n + 1) * sig6Coeff n := by
      simp only [sig6Coeff]
      field_simp
    field_simp
    have hstep : sig6Coeff (n + 1) * ((18 * ((n : ℝ) + 1) - 9) * ((n : ℝ) * 2 + 1) - 4) =
        18 * ((n : ℝ) + 1) * ((n : ℝ) * 2 + 1) * sig6Coeff n := by
      have : (18 * ((n : ℝ) + 1) - 9) * ((n : ℝ) * 2 + 1) - 4 = (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 5) := by ring
      rw [this]; linarith [hrec]
    calc sig6Coeff (n + 1) * ρ ^ (n + 1) * ((18 * ((n : ℝ) + 1) - 9) * ((n : ℝ) * 2 + 1) - 4)
        = ρ ^ (n + 1) * (sig6Coeff (n + 1) * ((18 * ((n : ℝ) + 1) - 9) * ((n : ℝ) * 2 + 1) - 4)) := by ring
      _ = ρ ^ (n + 1) * (18 * ((n : ℝ) + 1) * ((n : ℝ) * 2 + 1) * sig6Coeff n) := by rw [hstep]
      _ = 18 * ((n : ℝ) + 1) * ((n : ℝ) * 2 + 1) * ρ * sig6Coeff n * ρ ^ n := by ring
  linarith

private noncomputable def rhoU (u : ℝ) : ℝ := 4 * u ^ 6 / (27 * (1 - u ^ 2) ^ 2)
private noncomputable def A1 (w : ℝ) : ℝ := (3 - 4 * w) * (3 - w) / 4
private noncomputable def A2 (w : ℝ) : ℝ := (1 - w) * (3 - 2 * w) / 2

private lemma rhoU_nonneg (u : ℝ) : 0 ≤ rhoU u := by
  unfold rhoU; positivity

private lemma rhoU_lt_one {u : ℝ} (hu : 4 * u ^ 2 < 3) : rhoU u < 1 := by
  unfold rhoU
  have hw1 : 0 < 1 - u ^ 2 := by nlinarith
  have hw2 : 0 < 3 - 4 * u ^ 2 := by linarith
  have hw3 : 0 < 3 - u ^ 2 := by nlinarith
  have hden : 0 < 27 * (1 - u ^ 2) ^ 2 := by positivity
  have hdiff : 1 - 4 * u ^ 6 / (27 * (1 - u ^ 2) ^ 2) =
      (3 - 4 * u ^ 2) * (3 - u ^ 2) ^ 2 / (27 * (1 - u ^ 2) ^ 2) := by
    field_simp; ring
  have hpos : 0 < (3 - 4 * u ^ 2) * (3 - u ^ 2) ^ 2 / (27 * (1 - u ^ 2) ^ 2) := by positivity
  linarith

private lemma abs_rhoU_lt_one {u : ℝ} (hu : 4 * u ^ 2 < 3) : |rhoU u| < 1 := by
  rw [abs_of_nonneg (rhoU_nonneg u)]; exact rhoU_lt_one hu

private lemma hasDerivAt_rhoU {u : ℝ} (hu : 4 * u ^ 2 < 3) :
    HasDerivAt rhoU (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3)) u := by
  have hw1 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun t : ℝ => 4 * t ^ 6) (4 * (↑6 * u ^ (6 - 1))) u :=
    (hasDerivAt_pow 6 u).const_mul 4
  have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - ↑2 * u ^ (2 - 1)) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
  have hden : HasDerivAt (fun t : ℝ => 27 * (1 - t ^ 2) ^ 2)
      (27 * (↑2 * (1 - u ^ 2) ^ (2 - 1) * (0 - ↑2 * u ^ (2 - 1)))) u :=
    (hsub.pow 2).const_mul 27
  have hdiv := hnum.div hden (by positivity : 27 * (1 - u ^ 2) ^ 2 ≠ 0)
  refine hdiv.congr_deriv ?_
  norm_num
  field_simp [hw1]
  ring

private noncomputable def Phi (u : ℝ) : ℝ :=
  A1 (u ^ 2) * S1 (rhoU u) + A2 (u ^ 2) * S2 (rhoU u) - u ^ 5 * Real.log ((1 + u) / (1 - u))

private lemma hasDerivAt_Phi_ode {u : ℝ} (hu : 4 * u ^ 2 < 3) :
    ∃ d : ℝ, HasDerivAt Phi d u ∧ u * d = 5 * Phi u := by
  have hρ := abs_rhoU_lt_one hu
  have hw1 : 0 < 1 - u ^ 2 := by nlinarith
  have hpos1 : 0 < 1 + u := by nlinarith [sq_nonneg (u + 1)]
  have hpos2 : 0 < 1 - u := by nlinarith [sq_nonneg (u - 1)]
  have h1ρ : 1 - rhoU u ≠ 0 := by linarith [rhoU_lt_one hu]
  have hd_A1 : HasDerivAt (fun t : ℝ => A1 (t ^ 2)) (u * (4 * u ^ 2 - 15 / 2)) u := by
    have heq : (fun t : ℝ => A1 (t ^ 2)) = fun t : ℝ => (9 - 15 * t ^ 2 + 4 * t ^ 4) / 4 := by
      ext t; unfold A1; ring
    rw [heq]
    have h1 := (((hasDerivAt_const u (9 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 15)).add
      ((hasDerivAt_pow 4 u).const_mul 4)).div_const 4
    refine h1.congr_deriv ?_; norm_num; ring
  have hd_A2 : HasDerivAt (fun t : ℝ => A2 (t ^ 2)) (u * (4 * u ^ 2 - 5)) u := by
    have heq : (fun t : ℝ => A2 (t ^ 2)) = fun t : ℝ => (3 - 5 * t ^ 2 + 2 * t ^ 4) / 2 := by
      ext t; unfold A2; ring
    rw [heq]
    have h1 := (((hasDerivAt_const u (3 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 5)).add
      ((hasDerivAt_pow 4 u).const_mul 2)).div_const 2
    refine h1.congr_deriv ?_; norm_num; ring
  have hd_rho := hasDerivAt_rhoU hu
  have hd_S1 := (hasDerivAt_S1 hρ).comp u hd_rho
  have hd_S2 := (hasDerivAt_S2 hρ).comp u hd_rho
  have hd_frac : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - u) ^ 2) u := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u :=
      (hasDerivAt_id u).const_sub (1 : ℝ)
    refine (h1.div h2 hpos2.ne').congr_deriv ?_; ring
  have hd_log : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
    refine (hd_frac.log (div_pos hpos1 hpos2).ne').congr_deriv ?_
    have hne1 : 1 + u ≠ 0 := hpos1.ne'
    have hne2 : 1 - u ≠ 0 := hpos2.ne'
    have hfac : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
    rw [hfac]; field_simp [hne1, hne2]
  have hd_t1 := hd_A1.mul hd_S1
  have hd_t2 := hd_A2.mul hd_S2
  have hd_t3 := (hasDerivAt_pow 5 u).mul hd_log
  refine ⟨_, (hd_t1.add hd_t2).sub hd_t3, ?_⟩
  have hrho_mul : u * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3)) =
      2 * (3 - u ^ 2) / (1 - u ^ 2) * rhoU u := by
    unfold rhoU; field_simp; ring
  have hS1_chain : u * (S1' (rhoU u) * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3))) =
      2 * (3 - u ^ 2) / (1 - u ^ 2) * (S0 (rhoU u) - 1) := by
    calc u * (S1' (rhoU u) * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3)))
        = S1' (rhoU u) * (u * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3))) := by ring
      _ = S1' (rhoU u) * (2 * (3 - u ^ 2) / (1 - u ^ 2) * rhoU u) := by rw [hrho_mul]
      _ = 2 * (3 - u ^ 2) / (1 - u ^ 2) * (rhoU u * S1' (rhoU u)) := by ring
      _ = 2 * (3 - u ^ 2) / (1 - u ^ 2) * (S0 (rhoU u) - 1) := by rw [mul_S1'_eq hρ]
  have hS2_chain : u * (S2' (rhoU u) * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3))) =
      (3 - u ^ 2) / (1 - u ^ 2) * (S1 (rhoU u) + S2 (rhoU u)) := by
    calc u * (S2' (rhoU u) * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3)))
        = S2' (rhoU u) * (u * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3))) := by ring
      _ = S2' (rhoU u) * (2 * (3 - u ^ 2) / (1 - u ^ 2) * rhoU u) := by rw [hrho_mul]
      _ = 2 * (3 - u ^ 2) / (1 - u ^ 2) * (rhoU u * S2' (rhoU u)) := by ring
      _ = 2 * (3 - u ^ 2) / (1 - u ^ 2) * ((S1 (rhoU u) + S2 (rhoU u)) / 2) := by
          rw [mul_S2'_eq hρ]
      _ = (3 - u ^ 2) / (1 - u ^ 2) * (S1 (rhoU u) + S2 (rhoU u)) := by ring
  have hS0_eq : S0 (rhoU u) - 1 = (18 * rhoU u + 9 * S1 (rhoU u) + 4 * S2 (rhoU u)) /
      (18 * (1 - rhoU u)) := by
    have hode := ode_S hρ
    field_simp; linarith
  have hw1ne : 1 - u ^ 2 ≠ 0 := hw1.ne'
  have hK : A1 (u ^ 2) * (3 - u ^ 2) / ((1 - u ^ 2) * (1 - rhoU u)) = (27 / 4) * (1 - u ^ 2) := by
    have hw2 : 3 - 4 * u ^ 2 ≠ 0 := by linarith
    have hw3 : 3 - u ^ 2 ≠ 0 := by nlinarith
    have hdiff : 1 - rhoU u = (3 - 4 * u ^ 2) * (3 - u ^ 2) ^ 2 / (27 * (1 - u ^ 2) ^ 2) := by
      unfold rhoU; field_simp [hw1ne]; ring
    rw [hdiff]; unfold A1
    field_simp [hw1ne, hw2, hw3]
  have h1 : A1 (u ^ 2) * (2 * (3 - u ^ 2) / (1 - u ^ 2) * (S0 (rhoU u) - 1)) =
      (27 / 4) * (1 - u ^ 2) * (S1 (rhoU u) + 4 / 9 * S2 (rhoU u) + 2 * rhoU u) := by
    rw [hS0_eq]
    have hlin : 2 * ((18 * rhoU u + 9 * S1 (rhoU u) + 4 * S2 (rhoU u)) / 18) =
        S1 (rhoU u) + 4 / 9 * S2 (rhoU u) + 2 * rhoU u := by ring
    calc A1 (u ^ 2) * (2 * (3 - u ^ 2) / (1 - u ^ 2) *
            ((18 * rhoU u + 9 * S1 (rhoU u) + 4 * S2 (rhoU u)) / (18 * (1 - rhoU u))))
        = (A1 (u ^ 2) * (3 - u ^ 2) / ((1 - u ^ 2) * (1 - rhoU u))) *
            (2 * ((18 * rhoU u + 9 * S1 (rhoU u) + 4 * S2 (rhoU u)) / 18)) := by
              field_simp [hw1ne, h1ρ]
      _ = (27 / 4) * (1 - u ^ 2) * (S1 (rhoU u) + 4 / 9 * S2 (rhoU u) + 2 * rhoU u) := by
              rw [hK, hlin]
  unfold Phi
  simp only [Function.comp_apply]
  have hcalc : u * (u * (4 * u ^ 2 - 15 / 2) * S1 (rhoU u) +
      A1 (u ^ 2) * (S1' (rhoU u) * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3))) +
      (u * (4 * u ^ 2 - 5) * S2 (rhoU u) +
        A2 (u ^ 2) * (S2' (rhoU u) * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3)))) -
      ((↑5 : ℝ) * u ^ (5 - 1) * Real.log ((1 + u) / (1 - u)) + u ^ 5 * (2 / (1 - u ^ 2)))) =
      u ^ 2 * (4 * u ^ 2 - 15 / 2) * S1 (rhoU u) +
      A1 (u ^ 2) * (u * (S1' (rhoU u) * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3)))) +
      u ^ 2 * (4 * u ^ 2 - 5) * S2 (rhoU u) +
      A2 (u ^ 2) * (u * (S2' (rhoU u) * (8 * u ^ 5 * (3 - u ^ 2) / (27 * (1 - u ^ 2) ^ 3)))) -
      5 * u ^ 5 * Real.log ((1 + u) / (1 - u)) - 2 * u ^ 6 / (1 - u ^ 2) := by
    norm_num; ring
  push_cast at ⊢; rw [hcalc, hS1_chain, hS2_chain, h1]
  unfold A1 A2 rhoU
  field_simp [hw1ne]; ring

private lemma abs_S1_le4 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    |S1 ρ| ≤ 4 * ρ / (1 - ρ) := by
  have hs1 : Summable (fun n : ℕ => (sig6Coeff (n + 1) / (n + 1)) * ρ ^ (n + 1)) :=
    summable_S1 (by rwa [abs_of_nonneg hρ0])
  have hg : Summable (fun n : ℕ => 4 * ρ ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (4 * ρ)
    exact this.congr (fun n => by ring)
  have hbound : ∀ n : ℕ, ‖(sig6Coeff (n + 1) / ((n : ℝ) + 1)) * ρ ^ (n + 1)‖ ≤ 4 * ρ ^ (n + 1) := by
    intro n
    have hpos : 0 ≤ sig6Coeff (n + 1) / ((n : ℝ) + 1) * ρ ^ (n + 1) := by
      have := sig6Coeff_pos (n + 1); positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hle : sig6Coeff (n + 1) / ((n : ℝ) + 1) ≤ 4 := by
      have h1 : sig6Coeff (n + 1) ≤ 2 * ((n : ℝ) + 2) := by
        have := sig6Coeff_le (n + 1); push_cast at this; linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hsum : ∑' n : ℕ, (4 : ℝ) * ρ ^ (n + 1) = 4 * ρ / (1 - ρ) := by
    have := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (4 * ρ)
    have heq : (fun n : ℕ => 4 * ρ * ρ ^ n) = fun n : ℕ => 4 * ρ ^ (n + 1) := by ext n; ring
    rw [heq] at this
    rw [this.tsum_eq]; ring
  calc |S1 ρ| = ‖S1 ρ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖(sig6Coeff (n + 1) / ((n : ℝ) + 1)) * ρ ^ (n + 1)‖ := norm_tsum_le_tsum_norm hs1.norm
    _ ≤ ∑' n : ℕ, 4 * ρ ^ (n + 1) := (hs1.norm).tsum_le_tsum hbound hg
    _ = 4 * ρ / (1 - ρ) := hsum

private lemma abs_S2_le_S1 {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    |S2 ρ| ≤ 4 * ρ / (1 - ρ) := by
  have hs2 : Summable (fun n : ℕ => (sig6Coeff (n + 1) / ((n + 1) * (2 * n + 1))) * ρ ^ (n + 1)) :=
    summable_S2 (by rwa [abs_of_nonneg hρ0])
  have hg : Summable (fun n : ℕ => 4 * ρ ^ (n + 1)) := by
    have := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (4 * ρ)
    exact this.congr (fun n => by ring)
  have hbound : ∀ n : ℕ,
      ‖(sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1))) * ρ ^ (n + 1)‖ ≤ 4 * ρ ^ (n + 1) := by
    intro n
    have hpos : 0 ≤ sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1)) * ρ ^ (n + 1) := by
      have := sig6Coeff_pos (n + 1); positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hle : sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1)) ≤ 4 := by
      have h1 : sig6Coeff (n + 1) ≤ 2 * ((n : ℝ) + 2) := by
        have := sig6Coeff_le (n + 1); push_cast at this; linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (2 * n + 1))]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hsum : ∑' n : ℕ, (4 : ℝ) * ρ ^ (n + 1) = 4 * ρ / (1 - ρ) := by
    have := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (4 * ρ)
    have heq : (fun n : ℕ => 4 * ρ * ρ ^ n) = fun n : ℕ => 4 * ρ ^ (n + 1) := by ext n; ring
    rw [heq] at this
    rw [this.tsum_eq]; ring
  calc |S2 ρ| = ‖S2 ρ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖(sig6Coeff (n + 1) / (((n : ℝ) + 1) * (2 * n + 1))) * ρ ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm hs2.norm
    _ ≤ ∑' n : ℕ, 4 * ρ ^ (n + 1) := (hs2.norm).tsum_le_tsum hbound hg
    _ = 4 * ρ / (1 - ρ) := hsum

private lemma Phi_eq_zero {u : ℝ} (hu0 : u ≠ 0) (hu : 4 * u ^ 2 < 3) : Phi u = 0 := by
  have hpos_case : ∀ v : ℝ, 0 < v → 4 * v ^ 2 < 3 → Phi v = 0 := by
    intro v hv0 hv
    let R : ℝ := Real.sqrt 3 / 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hRsq : 4 * R ^ 2 = 3 := by dsimp [R]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hvR : v < R := by nlinarith
    have hconst : ∀ x ∈ Set.Ioo (0 : ℝ) R, ∀ y ∈ Set.Ioo (0 : ℝ) R,
        Phi x / x ^ 5 = Phi y / y ^ 5 := by
      have hd : ∀ x ∈ Set.Ioo (0 : ℝ) R, HasDerivAt (fun t : ℝ => Phi t / t ^ 5) 0 x := by
        intro x hx
        have hx4 : 4 * x ^ 2 < 3 := by nlinarith [hx.1, hx.2, hRsq]
        obtain ⟨d, hdPhi, hode⟩ := hasDerivAt_Phi_ode hx4
        have hdiv := hdPhi.div (hasDerivAt_pow 5 x) (pow_ne_zero 5 hx.1.ne')
        refine hdiv.congr_deriv ?_
        have hxne : x ≠ 0 := hx.1.ne'
        field_simp [hxne]
        norm_num
        calc d * x ^ 5 - Phi x * 5 * x ^ 4 = x ^ 4 * (x * d - 5 * Phi x) := by ring
          _ = x ^ 4 * 0 := by rw [hode, sub_self]
          _ = 0 := mul_zero _
      intro x hx y hy
      exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 R).isPreconnected
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd t ht).deriv) hx hy
    have hlim_zero : Tendsto (fun t : ℝ => Phi t / t ^ 5) (𝓝[>] 0) (𝓝 0) := by
      have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, |Phi t / t ^ 5| ≤
          40 * t + |Real.log ((1 + t) / (1 - t))| := by
        have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] 0 :=
          Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
        filter_upwards [hmem] with t ht
        have ht0 : 0 < t := ht.1
        have ht1 : t < 1 / 2 := ht.2
        have h1w : 3 / 4 < 1 - t ^ 2 := by nlinarith
        have hrho_le : rhoU t ≤ t ^ 6 := by
          unfold rhoU
          have hden : 27 * (1 - t ^ 2) ^ 2 ≥ 4 := by nlinarith
          have hposd : 0 < 27 * (1 - t ^ 2) ^ 2 := by linarith
          rw [div_le_iff₀ hposd]
          nlinarith [pow_nonneg ht0.le 6]
        have hrho_lt : rhoU t < 1 / 2 := by nlinarith [pow_le_one₀ ht0.le (by linarith : t ≤ 1) (n := 6),
          show t ^ 6 ≤ (1 / 2 : ℝ) ^ 6 from pow_le_pow_left₀ ht0.le ht1.le 6]
        have h1rho : 1 / 2 < 1 - rhoU t := by linarith
        have hS1_b : |S1 (rhoU t)| ≤ 8 * t ^ 6 := by
          calc |S1 (rhoU t)| ≤ 4 * rhoU t / (1 - rhoU t) :=
                abs_S1_le4 (rhoU_nonneg t) (by linarith)
            _ ≤ 4 * t ^ 6 / (1 / 2) := by
                have h1 : 4 * rhoU t ≤ 4 * t ^ 6 := by linarith
                calc 4 * rhoU t / (1 - rhoU t) ≤ 4 * t ^ 6 / (1 - rhoU t) :=
                      div_le_div_of_nonneg_right h1 (by linarith)
                  _ ≤ 4 * t ^ 6 / (1 / 2) :=
                      div_le_div_of_nonneg_left (by positivity) (by norm_num) h1rho.le
            _ = 8 * t ^ 6 := by ring
        have hS2_b : |S2 (rhoU t)| ≤ 8 * t ^ 6 := by
          calc |S2 (rhoU t)| ≤ 4 * rhoU t / (1 - rhoU t) :=
                abs_S2_le_S1 (rhoU_nonneg t) (by linarith)
            _ ≤ 4 * t ^ 6 / (1 / 2) := by
                have h1 : 4 * rhoU t ≤ 4 * t ^ 6 := by linarith
                calc 4 * rhoU t / (1 - rhoU t) ≤ 4 * t ^ 6 / (1 - rhoU t) :=
                      div_le_div_of_nonneg_right h1 (by linarith)
                  _ ≤ 4 * t ^ 6 / (1 / 2) :=
                      div_le_div_of_nonneg_left (by positivity) (by norm_num) h1rho.le
            _ = 8 * t ^ 6 := by ring
        have hA1_b : |A1 (t ^ 2)| ≤ 3 := by
          unfold A1; rw [abs_le]; constructor <;> nlinarith
        have hA2_b : |A2 (t ^ 2)| ≤ 2 := by
          unfold A2; rw [abs_le]; constructor <;> nlinarith
        have hPhi_eq : Phi t / t ^ 5 = (A1 (t ^ 2) * S1 (rhoU t) + A2 (t ^ 2) * S2 (rhoU t)) / t ^ 5 -
            Real.log ((1 + t) / (1 - t)) := by
          unfold Phi; field_simp
        rw [hPhi_eq]
        have hfrac_b : |(A1 (t ^ 2) * S1 (rhoU t) + A2 (t ^ 2) * S2 (rhoU t)) / t ^ 5| ≤ 40 * t := by
          rw [abs_div, abs_of_pos (pow_pos ht0 5), div_le_iff₀ (pow_pos ht0 5)]
          calc |A1 (t ^ 2) * S1 (rhoU t) + A2 (t ^ 2) * S2 (rhoU t)|
              ≤ |A1 (t ^ 2)| * |S1 (rhoU t)| + |A2 (t ^ 2)| * |S2 (rhoU t)| := by
                calc _ ≤ |A1 (t ^ 2) * S1 (rhoU t)| + |A2 (t ^ 2) * S2 (rhoU t)| := abs_add_le _ _
                  _ = _ := by rw [abs_mul, abs_mul]
            _ ≤ 3 * (8 * t ^ 6) + 2 * (8 * t ^ 6) := by
                have h1 := mul_le_mul hA1_b hS1_b (abs_nonneg _) (by norm_num)
                have h2 := mul_le_mul hA2_b hS2_b (abs_nonneg _) (by norm_num)
                linarith
            _ = 40 * t * t ^ 5 := by ring
        calc |(A1 (t ^ 2) * S1 (rhoU t) + A2 (t ^ 2) * S2 (rhoU t)) / t ^ 5 -
                Real.log ((1 + t) / (1 - t))|
            ≤ |(A1 (t ^ 2) * S1 (rhoU t) + A2 (t ^ 2) * S2 (rhoU t)) / t ^ 5| +
                |Real.log ((1 + t) / (1 - t))| := abs_sub _ _
          _ ≤ 40 * t + |Real.log ((1 + t) / (1 - t))| := by linarith
      have hsmall' : ∀ᶠ t : ℝ in 𝓝[>] 0, |Phi t / t ^ 5| ≤
          40 * t + |Real.log ((1 + t) / (1 - t))| := by
        exact hsmall
      have hlog0 : Tendsto (fun t : ℝ => |Real.log ((1 + t) / (1 - t))|) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => |Real.log ((1 + t) / (1 - t))|) 0 := by
          apply ContinuousAt.abs
          apply (Real.continuousAt_log (by norm_num)).comp
          exact ((continuousAt_const.add continuousAt_id).div
            (continuousAt_const.sub continuousAt_id) (by norm_num))
        have h1 : Tendsto (fun t : ℝ => |Real.log ((1 + t) / (1 - t))|) (𝓝[>] (0 : ℝ))
            (𝓝 |Real.log ((1 + (0 : ℝ)) / (1 - 0))|) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1
      have hlin0 : Tendsto (fun t : ℝ => 40 * t) (𝓝[>] 0) (𝓝 0) := by
        have h : Tendsto (fun t : ℝ => (40 : ℝ) * t) (𝓝 0) (𝓝 ((40 : ℝ) * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        simpa using h.mono_left nhdsWithin_le_nhds
      have hmaj : Tendsto (fun t : ℝ => 40 * t + |Real.log ((1 + t) / (1 - t))|) (𝓝[>] 0) (𝓝 0) := by
        simpa using hlin0.add hlog0
      exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hsmall') hmaj
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, Phi t / t ^ 5 = Phi v / v ^ 5 := by
      filter_upwards [Ioo_mem_nhdsGT hR] with t ht
      exact hconst t ht v ⟨hv0, hvR⟩
    have hval0 : Phi v / v ^ 5 = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ ht => ht.symm)) hlim_zero
    exact (div_eq_zero_iff.mp hval0).resolve_right (pow_ne_zero 5 hv0.ne')
  rcases lt_or_gt_of_ne hu0 with hlt | hgt
  · have hpos := hpos_case (-u) (by linarith) (by nlinarith)
    have heven : Phi u = Phi (-u) := by
      unfold Phi rhoU A1 A2
      have h1 : (-u) ^ 2 = u ^ 2 := by ring
      have h2 : (-u) ^ 6 = u ^ 6 := by ring
      have h3 : (-u) ^ 5 = -u ^ 5 := by ring
      have hlog : Real.log ((1 + -u) / (1 - -u)) = -Real.log ((1 + u) / (1 - u)) := by
        rw [show (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ by
          rw [inv_div]; ring, Real.log_inv]
      rw [h1, h2, h3, hlog]; ring
    linarith
  · exact hpos_case u hgt hu

private lemma master_identity (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (hAB : A ≠ B)
    (hcond : 4 * (A - B) ^ 2 < 3 * (A + B) ^ 2) :
    let d := A - B
    let s := A + B
    let ab := A * B
    let ρ := d ^ 6 / (108 * ab ^ 2 * s ^ 2)
    let α := s * (72 * ab ^ 2 + 6 * ab * d ^ 2 - d ^ 4) / d ^ 5
    let β := s ^ 3 * (d ^ 2 - 6 * ab) / (2 * d ^ 5)
    0 < ρ ∧ ρ < 1 ∧ HasSum (sig6Series α β 1 ρ) (Real.log (A / B)) := by
  dsimp only
  set d : ℝ := A - B
  set s : ℝ := A + B
  set ab : ℝ := A * B
  set u : ℝ := d / s
  have hs : 0 < s := by linarith
  have hd : d ≠ 0 := sub_ne_zero.mpr hAB
  have hu0 : u ≠ 0 := div_ne_zero hd hs.ne'
  have hu4 : 4 * u ^ 2 < 3 := by
    dsimp [u]
    rw [div_pow, mul_div_assoc', div_lt_iff₀ (pow_pos hs 2)]
    linarith
  have hrho_eq : rhoU u = d ^ 6 / (108 * ab ^ 2 * s ^ 2) := by
    unfold rhoU; dsimp [u, d, s, ab]
    have h1 : A + B ≠ 0 := hs.ne'
    have h2 : A ≠ 0 := hA.ne'
    have h3 : B ≠ 0 := hB.ne'
    have hsub : 1 - ((A - B) / (A + B)) ^ 2 = 4 * A * B / (A + B) ^ 2 := by
      field_simp [h1]; ring
    rw [hsub]; field_simp [h1, h2, h3]; ring
  have hρ_pos : 0 < d ^ 6 / (108 * ab ^ 2 * s ^ 2) := by
    have : 0 < d ^ 6 := by
      have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      have : d ^ 6 = (d ^ 2) ^ 3 := by ring
      positivity
    positivity
  have hρ_lt : d ^ 6 / (108 * ab ^ 2 * s ^ 2) < 1 := by
    rw [← hrho_eq]; exact rhoU_lt_one hu4
  refine ⟨hρ_pos, hρ_lt, ?_⟩
  set ρ : ℝ := d ^ 6 / (108 * ab ^ 2 * s ^ 2)
  set α : ℝ := s * (72 * ab ^ 2 + 6 * ab * d ^ 2 - d ^ 4) / d ^ 5
  set β : ℝ := s ^ 3 * (d ^ 2 - 6 * ab) / (2 * d ^ 5)
  have hρ_abs : |ρ| < 1 := by rw [abs_of_pos hρ_pos]; exact hρ_lt
  have hphi := Phi_eq_zero hu0 hu4
  have hlog_eq : Real.log ((1 + u) / (1 - u)) = Real.log (A / B) := by
    congr 1; dsimp [u, d, s]
    have h1 : A + B ≠ 0 := hs.ne'
    have h2 : B ≠ 0 := hB.ne'
    have hnum : 1 + (A - B) / (A + B) = 2 * A / (A + B) := by field_simp [h1]; ring
    have hden : 1 - (A - B) / (A + B) = 2 * B / (A + B) := by field_simp [h1]; ring
    rw [hnum, hden]; field_simp [h1, h2]
  have hA1_eq : A1 (u ^ 2) / u ^ 5 = α / 2 := by
    unfold A1; dsimp [u, d, s, ab, α]
    have h1 : A + B ≠ 0 := hs.ne'
    have h2 : A - B ≠ 0 := hd
    field_simp; ring
  have hA2_eq : A2 (u ^ 2) / u ^ 5 = (α + 2 * β) / 2 := by
    unfold A2; dsimp [u, d, s, ab, α, β]
    have h1 : A + B ≠ 0 := hs.ne'
    have h2 : A - B ≠ 0 := hd
    field_simp; ring
  have hsum_val : (α / 2) * S1 ρ + ((α + 2 * β) / 2) * S2 ρ = Real.log (A / B) := by
    rw [← hA1_eq, ← hA2_eq, ← hlog_eq, ← hrho_eq]
    unfold Phi at hphi
    have hu5 : u ^ 5 ≠ 0 := pow_ne_zero 5 hu0
    field_simp at hphi ⊢
    linarith
  have hs1 := (summable_S1 hρ_abs).hasSum.mul_left (α / 2)
  have hs2 := (summable_S2 hρ_abs).hasSum.mul_left ((α + 2 * β) / 2)
  have hadd := hs1.add hs2
  change HasSum _ ((α / 2) * S1 ρ + ((α + 2 * β) / 2) * S2 ρ) at hadd
  rw [hsum_val] at hadd
  refine hadd.congr_fun (fun n => ?_)
  unfold sig6Series
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma hasSum_scale {α β γ ρ L : ℝ} (hγ : γ ≠ 0)
    (h : HasSum (sig6Series (α / γ) (β / γ) 1 ρ) L) :
    HasSum (sig6Series α β γ ρ) L := by
  refine h.congr_fun (fun n => ?_)
  unfold sig6Series
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n : (2 : ℝ) * n + 1 ≠ 0 := by positivity
  field_simp

private lemma row_of_AB (A B : ℝ) (p : ℕ) (al be ga rn rd M N : ℤ)
    (hA : 0 < A) (hB : 0 < B) (hAB : A ≠ B) (hcond : 4 * (A - B) ^ 2 < 3 * (A + B) ^ 2)
    (hga : 0 < ga) (hrn : 0 < rn) (hrd : 0 < rd)
    (hrho : (A - B) ^ 6 * (rd : ℝ) = (rn : ℝ) * (108 * (A * B) ^ 2 * (A + B) ^ 2))
    (hal : (A + B) * (72 * (A * B) ^ 2 + 6 * (A * B) * (A - B) ^ 2 - (A - B) ^ 4) * (ga : ℝ) =
      (al : ℝ) * (A - B) ^ 5)
    (hbe : (A + B) ^ 3 * ((A - B) ^ 2 - 6 * (A * B)) * (ga : ℝ) =
      2 * (be : ℝ) * (A - B) ^ 5)
    (hlog : Real.log (A / B) = (M : ℝ) * Real.log 2 + (N : ℝ) * Real.log (p : ℝ)) :
    0 < ga ∧ 0 < rn ∧ 0 < rd ∧ (rn : ℝ) < (rd : ℝ) ∧
      HasSum (sig6Series (al : ℝ) (be : ℝ) (ga : ℝ) ((rn : ℝ) / (rd : ℝ)))
        ((M : ℝ) * Real.log 2 + (N : ℝ) * Real.log (p : ℝ)) := by
  obtain ⟨_, hρ_lt, hsum⟩ := master_identity A B hA hB hAB hcond
  have hd : A - B ≠ 0 := sub_ne_zero.mpr hAB
  have hs : A + B ≠ 0 := by linarith
  have hρ_eq : (A - B) ^ 6 / (108 * (A * B) ^ 2 * (A + B) ^ 2) = (rn : ℝ) / (rd : ℝ) := by
    have hden1 : 108 * (A * B) ^ 2 * (A + B) ^ 2 ≠ 0 := by positivity
    have hden2 : (rd : ℝ) ≠ 0 := by exact_mod_cast hrd.ne'
    field_simp; linarith
  have hα_eq : (A + B) * (72 * (A * B) ^ 2 + 6 * (A * B) * (A - B) ^ 2 - (A - B) ^ 4) / (A - B) ^ 5 =
      (al : ℝ) / (ga : ℝ) := by
    have hg : (ga : ℝ) ≠ 0 := by exact_mod_cast hga.ne'
    have hd5 : (A - B) ^ 5 ≠ 0 := pow_ne_zero 5 hd
    field_simp; linarith
  have hβ_eq : (A + B) ^ 3 * ((A - B) ^ 2 - 6 * (A * B)) / (2 * (A - B) ^ 5) =
      (be : ℝ) / (ga : ℝ) := by
    have hg : (ga : ℝ) ≠ 0 := by exact_mod_cast hga.ne'
    have hd5 : (A - B) ^ 5 ≠ 0 := pow_ne_zero 5 hd
    field_simp; linarith
  have hrlt : (rn : ℝ) < (rd : ℝ) := by
    rw [hρ_eq, div_lt_one (by exact_mod_cast hrd)] at hρ_lt; exact hρ_lt
  refine ⟨hga, hrn, hrd, hrlt, ?_⟩
  rw [hρ_eq, hα_eq, hβ_eq, hlog] at hsum
  exact hasSum_scale (by exact_mod_cast hga.ne') hsum

private lemma log_eq_pos (a b p : ℕ) (hp : 0 < p) :
    Real.log (((2 ^ a : ℕ) : ℝ) / ((p ^ b : ℕ) : ℝ)) =
      ((a : ℤ) : ℝ) * Real.log 2 + ((-(b : ℤ) : ℤ) : ℝ) * Real.log (p : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast; ring

private lemma log_eq_neg (a b p : ℕ) (hp : 0 < p) :
    Real.log (((p ^ b : ℕ) : ℝ) / ((2 ^ a : ℕ) : ℝ)) =
      ((-(a : ℤ) : ℤ) : ℝ) * Real.log 2 + ((b : ℤ) : ℝ) * Real.log (p : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast; ring

end OMA.P_mo_487156_c2

theorem OMA.solution : type_of% @OMA.S_mo_487156_c2.main := by
  open OMA.S_mo_487156_c2 OMA.P_mo_487156_c2 in
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ⟨by decide, ?_⟩⟩
  · intro x hx
    exact Real.hasSum_pow_div_log_of_abs_lt_one hx
  · exact sig6Coeff_eq_pochhammer
  · exact master_identity
  · have h := (row_of_AB (256 : ℝ) (243 : ℝ) 3 278133806980282 (-46355624995421) 742586
      4826809 104068027861696512 8 (-5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using log_eq_pos 8 5 3 (by norm_num))).2.2.2.2
    have hval : ((4826809 : ℤ) : ℝ) / ((104068027861696512 : ℤ) : ℝ) =
        (13 : ℝ) ^ 6 / (2 ^ 18 * 3 ^ 13 * 499 ^ 2) := by norm_num
    rw [hval] at h
    convert h using 1 <;> (norm_num; try ring)
  · have h := (row_of_AB (128 : ℝ) (125 : ℝ) 5 3109009714338 (-518168281169) 162
      27 65545216000000 7 (-3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using log_eq_pos 7 3 5 (by norm_num))).2.2.2.2
    have hval : ((27 : ℤ) : ℝ) / ((65545216000000 : ℤ) : ℝ) =
        (3 : ℝ) ^ 3 / (2 ^ 16 * 5 ^ 6 * 11 ^ 2 * 23 ^ 2) := by norm_num
    rw [hval] at h
    convert h using 1 <;> (norm_num; try ring)
  · have h := (row_of_AB (128 : ℝ) (125 : ℝ) 5 3109009714338 (-518168281169) 162
      27 65545216000000 7 (-3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa using log_eq_pos 7 3 5 (by norm_num))).2.2.2.2
    have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hval : ((27 : ℤ) : ℝ) / ((65545216000000 : ℤ) : ℝ) =
        (3 : ℝ) ^ 3 / (2 ^ 16 * 5 ^ 6 * 11 ^ 2 * 23 ^ 2) := by norm_num
    rw [hval] at h
    rw [show 10 * Real.log 2 - 3 * Real.log 10 = 7 * Real.log 2 - 3 * Real.log 5 by linarith]
    convert h using 1 <;> (norm_num; try ring)
  · intro m hm
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    constructor
    · have hA : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hB : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by linarith
      have hcond : 4 * ((2 : ℝ) ^ m - ((2 : ℝ) ^ m - 1)) ^ 2 <
          3 * ((2 : ℝ) ^ m + ((2 : ℝ) ^ m - 1)) ^ 2 := by nlinarith
      obtain ⟨_, _, hsum⟩ := master_identity ((2 : ℝ) ^ m) ((2 : ℝ) ^ m - 1) hA hB (by linarith) hcond
      have hlog : Real.log ((2 : ℝ) ^ m / ((2 : ℝ) ^ m - 1)) =
          (m : ℝ) * Real.log 2 - Real.log ((2 : ℝ) ^ m - 1) := by
        rw [Real.log_div hA.ne' hB.ne', Real.log_pow]
      rw [hlog] at hsum
      refine (hasSum_scale (by norm_num : (2 : ℝ) ≠ 0) ?_)
      convert hsum using 2 <;> ring
    · have hA : (0 : ℝ) < (2 : ℝ) ^ m + 1 := by positivity
      have hB : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hcond : 4 * (((2 : ℝ) ^ m + 1) - (2 : ℝ) ^ m) ^ 2 <
          3 * (((2 : ℝ) ^ m + 1) + (2 : ℝ) ^ m) ^ 2 := by nlinarith
      obtain ⟨_, _, hsum⟩ := master_identity ((2 : ℝ) ^ m + 1) ((2 : ℝ) ^ m) hA hB (by linarith) hcond
      have hlog : Real.log (((2 : ℝ) ^ m + 1) / (2 : ℝ) ^ m) =
          Real.log ((2 : ℝ) ^ m + 1) - (m : ℝ) * Real.log 2 := by
        rw [Real.log_div hA.ne' hB.ne', Real.log_pow]
      rw [hlog] at hsum
      refine (hasSum_scale (by norm_num : (2 : ℝ) ≠ 0) ?_)
      convert hsum using 2 <;> ring
  · intro row hrow
    simp only [mo487156Table, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

    · exact row_of_AB 256 243 3 (278133806980282) (-46355624995421) (742586) 4826809 104068027861696512 (8) (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 8 5 3 (by norm_num))
    · exact row_of_AB 128 125 5 (3109009714338) (-518168281169) (162) 27 65545216000000 (7) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 7 3 5 (by norm_num))
    · exact row_of_AB 8 7 7 (6783810) (-1130625) (2) 1 76204800 (3) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 3 1 7 (by norm_num))
    · exact row_of_AB 128 121 11 (8603337164622) (-1433889128871) (33614) 117649 1606249959063552 (7) (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 7 2 11 (by norm_num))
    · exact row_of_AB 16 13 13 (60439074) (-10072657) (162) 27 145540096 (4) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 4 1 13 (by norm_num))
    · exact row_of_AB 16 15 15 (257215618) (-42869249) (2) 1 5978188800 (4) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 4 1 15 (by norm_num))
    · exact row_of_AB 17 16 17 (351679614) (-58613247) (2) 1 8701406208 (-4) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 4 1 17 (by norm_num))
    · exact row_of_AB 19 16 19 (155640030) (-25939375) (162) 27 452838400 (-4) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 4 1 19 (by norm_num))
    · exact row_of_AB 512 441 21 (7009333785839054) (-1168206152751847) (3608458702) 128100283921 5000652287936299008 (9) (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 9 2 21 (by norm_num))
    · exact row_of_AB 529 512 23 (10997731074554718) (-1832955121128879) (2839714) 24137569 8585715245349076992 (-9) (2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 9 2 23 (by norm_num))
    · exact row_of_AB 32 29 29 (2523581346) (-420595793) (162) 27 12817862656 (5) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 5 1 29 (by norm_num))
    · exact row_of_AB 32 31 31 (8928178434) (-1488029697) (2) 1 421821001728 (5) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 5 1 31 (by norm_num))
    · exact row_of_AB 33 32 33 (10438496510) (-1739749375) (2) 1 508836556800 (-5) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 5 1 33 (by norm_num))
    · exact row_of_AB 35 32 35 (4036848222) (-672806831) (162) 27 22524006400 (-5) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 5 1 35 (by norm_num))
    · exact row_of_AB 37 32 37 (13953263766) (-2325515211) (6250) 15625 720817532928 (-5) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 5 1 37 (by norm_num))
    · exact row_of_AB 39 32 39 (15975681458) (-2662499929) (33614) 117649 847948787712 (-5) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 5 1 39 (by norm_num))
    · exact row_of_AB 41 32 41 (6062301498) (-1010277149) (39366) 19683 36692168704 (-5) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 5 1 41 (by norm_num))
    · exact row_of_AB 43 32 43 (20596111050) (-3431953125) (322102) 1771561 1150225920000 (-5) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 5 1 43 (by norm_num))
    · exact row_of_AB 45 32 45 (23212543046) (-3867291043) (742586) 4826809 1327792435200 (-5) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 5 1 45 (by norm_num))
    · exact row_of_AB 47 32 47 (8681832822) (-1446083387) (506250) 421875 56468967424 (-5) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 5 1 47 (by norm_num))
    · exact row_of_AB 64 51 51 (177179866810) (-29527788125) (742586) 4826809 15216673996800 (6) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 6 1 51 (by norm_num))
    · exact row_of_AB 64 53 53 (194420247606) (-32402232603) (322102) 1771561 17010111725568 (6) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 6 1 53 (by norm_num))
    · exact row_of_AB 64 55 55 (70909161414) (-11818020067) (39366) 19683 701841817600 (6) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 6 1 55 (by norm_num))
    · exact row_of_AB 64 57 57 (232135886158) (-38689120679) (33614) 117649 21042830426112 (6) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 6 1 57 (by norm_num))
    · exact row_of_AB 64 59 59 (252679993962) (-42113281077) (6250) 15625 23296890028032 (6) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 6 1 59 (by norm_num))
    · exact row_of_AB 64 61 61 (91464857250) (-15244140625) (162) 27 952576000000 (6) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 6 1 61 (by norm_num))
    · exact row_of_AB 64 63 63 (297314599426) (-49552433153) (2) 1 28318630330368 (6) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 6 1 63 (by norm_num))
    · exact row_of_AB 65 64 65 (321475265022) (-53579210751) (2) 1 31102108876800 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 65 (by norm_num))
    · exact row_of_AB 67 64 67 (115637319006) (-19272884143) (162) 27 1262153383936 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 67 (by norm_num))
    · exact row_of_AB 69 64 69 (373660256662) (-62276654027) (6250) 15625 37255051395072 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 69 (by norm_num))
    · exact row_of_AB 71 64 71 (401755930290) (-66959105625) (33614) 117649 40641332428800 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 71 (by norm_num))
    · exact row_of_AB 73 64 73 (143744973882) (-23957295901) (39366) 19683 1638727696384 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 73 (by norm_num))
    · exact row_of_AB 75 64 75 (462133344202) (-77020867301) (322102) 1771561 48076830720000 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 75 (by norm_num))
    · exact row_of_AB 77 64 77 (494487473478) (-82411894179) (742586) 4826809 52143884255232 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 77 (by norm_num))
    · exact row_of_AB 79 64 79 (176111246454) (-29350265659) (506250) 421875 2090962272256 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 79 (by norm_num))
    · exact row_of_AB 83 64 83 (600649126266) (-100095416253) (4952198) 47045881 65852847341568 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 83 (by norm_num))
    · exact row_of_AB 85 64 85 (213063936594) (-35504216617) (2722734) 3176523 2628030054400 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 85 (by norm_num))
    · exact row_of_AB 87 64 87 (679373739538) (-113200785929) (12872686) 148035889 76344209620992 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 87 (by norm_num))
    · exact row_of_AB 89 64 89 (721232002062) (-120165489927) (19531250) 244140625 82025064087552 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 89 (by norm_num))
    · exact row_of_AB 91 64 91 (254934597390) (-42470794375) (9565938) 14348907 3259613593600 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 91 (by norm_num))
    · exact row_of_AB 93 64 93 (810126405286) (-134947038803) (41022298) 594823321 94308080467968 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 93 (by norm_num))
    · exact row_of_AB 95 64 95 (857237229762) (-142774978401) (57258302) 887503681 100931136307200 (-6) (1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_neg 6 1 95 (by norm_num))
    · exact row_of_AB 128 97 97 (5026488825150) (-837609609375) (57258302) 887503681 842853703680000 (7) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 7 1 97 (by norm_num))
    · exact row_of_AB 128 99 99 (5277734418266) (-879515367853) (41022298) 594823321 893646581465088 (7) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using log_eq_pos 7 1 99 (by norm_num))
