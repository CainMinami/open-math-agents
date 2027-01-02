import OMAStatements.S_mo_271076_c2

namespace OMA_mo_271076_c2_proof

open OMA.S_mo_271076_c2
open scoped BigOperators
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

/-! ### Section 1: Catalan power series and ballot numbers -/

private lemma catalanPS_coeff (n : ℕ) :
    PowerSeries.coeff n catalanPS = (catalan n : ℤ) := by
  simp [catalanPS]

private lemma catalanPS_eq :
    catalanPS = 1 + PowerSeries.X * catalanPS ^ 2 := by
  ext n
  cases n with
  | zero =>
    simp [catalanPS_coeff, catalan_zero]
  | succ n =>
    rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul, catalanPS_coeff, catalan_succ]
    push_cast
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i catalanPS * PowerSeries.coeff j catalanPS) n]
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1; ext i
    simp [catalanPS_coeff]

private lemma choose_le_choose_succ_of_two_mul_le {N k : ℕ} (h : 2 * k + 1 ≤ N) :
    N.choose k ≤ N.choose (k + 1) := by
  have h1 := Nat.choose_succ_right_eq N k
  have h2 : N.choose k * (k + 1) ≤ N.choose k * (N - k) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [← h1] at h2
  exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos k)

private def ballotExt (m r : ℕ) : ℕ :=
  match r with
  | 0 => if m = 0 then 1 else 0
  | r + 1 => ballot m (r + 1)

private lemma catalan_eq_ballot_one (m : ℕ) : catalan m = ballot m 1 := by
  cases m with
  | zero => simp [ballot, catalan_zero]
  | succ m =>
    unfold ballot
    rw [if_neg (Nat.succ_ne_zero m), catalan_eq_centralBinom_div, Nat.centralBinom]
    have hrel : (m + 2) * ((2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m) =
        (2 * (m + 1)).choose (m + 1) := by
      have h1 := Nat.choose_succ_right_eq (2 * (m + 1)) m
      have hsub : 2 * (m + 1) - m = m + 2 := by omega
      rw [hsub] at h1
      have h2 : (m + 2) * (2 * (m + 1)).choose m = (m + 1) * (2 * (m + 1)).choose (m + 1) := by
        linarith
      rw [Nat.mul_sub_left_distrib, h2]
      have h3 : (m + 2) * (2 * (m + 1)).choose (m + 1) =
          (m + 1) * (2 * (m + 1)).choose (m + 1) + (2 * (m + 1)).choose (m + 1) := by ring
      omega
    have hd : (2 * (m + 1)).choose (m + 1) / (m + 2) =
        (2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m := by
      calc (2 * (m + 1)).choose (m + 1) / (m + 2)
          = (m + 2) * ((2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m) / (m + 2) := by rw [hrel]
        _ = (2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m := Nat.mul_div_right _ (by omega)
    have heq1 : 2 * (m + 1) + 1 - 1 = 2 * (m + 1) := by omega
    have heq2 : m + 1 - 1 = m := by omega
    rw [heq1, heq2, hd]

private lemma ballotExt_int_eq (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (ballotExt m r : ℤ) =
      ((2 * m + r - 1).choose m : ℤ) - ((2 * m + r - 1).choose (m - 1) : ℤ) := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [ballotExt, ballot, show m ≠ 0 by omega, if_false]
    have hle : (2 * m + (r + 1) - 1).choose (m - 1) ≤ (2 * m + (r + 1) - 1).choose m := by
      have := choose_le_choose_succ_of_two_mul_le (N := 2 * m + (r + 1) - 1) (k := m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this
    exact_mod_cast Int.ofNat_sub hle

private lemma ballotExt_rec (m r : ℕ) :
    (ballotExt m (r + 2) : ℤ) = (ballotExt (m + 1) (r + 1) : ℤ) - (ballotExt (m + 1) r : ℤ) := by
  cases r with
  | zero =>
    cases m with
    | zero => simp [ballotExt, ballot]
    | succ m =>
      have hL := ballotExt_int_eq (m + 1) 2 (by omega) (by omega)
      have hR := ballotExt_int_eq (m + 2) 1 (by omega) (by omega)
      have hz0 : (ballotExt (m + 2) 0 : ℤ) = 0 := by simp [ballotExt]
      rw [hL, hR, hz0, sub_zero]
      have h1 : 2 * (m + 1) + 2 - 1 = 2 * m + 3 := by omega
      have h2 : 2 * (m + 2) + 1 - 1 = 2 * m + 4 := by omega
      have h3 : m + 1 - 1 = m := by omega
      have h4 : m + 2 - 1 = m + 1 := by omega
      rw [h1, h2, h3, h4]
      have p1 : (2 * m + 4).choose (m + 2) =
          (2 * m + 3).choose (m + 1) + (2 * m + 3).choose (m + 2) := by
        rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega, show m + 2 = (m + 1) + 1 by omega]
        exact Nat.choose_succ_succ (2 * m + 3) (m + 1)
      have p2 : (2 * m + 4).choose (m + 1) =
          (2 * m + 3).choose m + (2 * m + 3).choose (m + 1) := by
        rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega, show m + 1 = m + 1 from rfl]
        exact Nat.choose_succ_succ (2 * m + 3) m
      have hsym : (2 * m + 3).choose (m + 2) = (2 * m + 3).choose (m + 1) := by
        rw [← Nat.choose_symm (show m + 2 ≤ 2 * m + 3 by omega)]
        congr 1; omega
      have p1' : ((2 * m + 4).choose (m + 2) : ℤ) =
          ((2 * m + 3).choose (m + 1) : ℤ) + ((2 * m + 3).choose (m + 2) : ℤ) := by
        exact_mod_cast p1
      have p2' : ((2 * m + 4).choose (m + 1) : ℤ) =
          ((2 * m + 3).choose m : ℤ) + ((2 * m + 3).choose (m + 1) : ℤ) := by
        exact_mod_cast p2
      have hsym' : ((2 * m + 3).choose (m + 2) : ℤ) = ((2 * m + 3).choose (m + 1) : ℤ) := by
        exact_mod_cast hsym
      linarith
  | succ r =>
    cases m with
    | zero =>
      have h1 := ballotExt_int_eq 1 (r + 2) (by omega) (by omega)
      have h2 := ballotExt_int_eq 1 (r + 1) (by omega) (by omega)
      rw [h1, h2]
      simp [ballotExt, ballot]
    | succ m =>
      have hL := ballotExt_int_eq (m + 1) (r + 3) (by omega) (by omega)
      have hR1 := ballotExt_int_eq (m + 2) (r + 2) (by omega) (by omega)
      have hR2 := ballotExt_int_eq (m + 2) (r + 1) (by omega) (by omega)
      rw [hL, hR1, hR2]
      set N := 2 * m + r + 4
      have e1 : 2 * (m + 1) + (r + 3) - 1 = N := by omega
      have e2 : 2 * (m + 2) + (r + 2) - 1 = N + 1 := by omega
      have e3 : 2 * (m + 2) + (r + 1) - 1 = N := by omega
      rw [e1, e2, e3, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
      have p1 : ((N + 1).choose (m + 2) : ℤ) = (N.choose (m + 1) : ℤ) + (N.choose (m + 2) : ℤ) := by
        exact_mod_cast (by rw [show m + 2 = (m + 1) + 1 by omega]; exact Nat.choose_succ_succ N (m + 1))
      have p2 : ((N + 1).choose (m + 1) : ℤ) = (N.choose m : ℤ) + (N.choose (m + 1) : ℤ) := by
        exact_mod_cast (Nat.choose_succ_succ N m)
      linarith

private lemma coeff_catalanPS_pow (r : ℕ) :
    ∀ m : ℕ, PowerSeries.coeff m (catalanPS ^ r) = (ballotExt m r : ℤ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    match r with
    | 0 =>
      intro m
      simp [pow_zero, PowerSeries.coeff_one, ballotExt]
    | 1 =>
      intro m
      rw [pow_one, catalanPS_coeff, ballotExt, catalan_eq_ballot_one]
    | r + 2 =>
      intro m
      have hpow : catalanPS ^ (r + 1) = catalanPS ^ r + PowerSeries.X * catalanPS ^ (r + 2) := by
        calc catalanPS ^ (r + 1)
            = catalanPS ^ r * catalanPS := by ring
          _ = catalanPS ^ r * (1 + PowerSeries.X * catalanPS ^ 2) := by rw [← catalanPS_eq]
          _ = catalanPS ^ r + PowerSeries.X * catalanPS ^ (r + 2) := by ring
      have hc := congrArg (PowerSeries.coeff (m + 1)) hpow
      rw [map_add, PowerSeries.coeff_succ_X_mul, ih (r + 1) (by omega) (m + 1),
        ih r (by omega) (m + 1)] at hc
      have hrec := ballotExt_rec m r
      linarith

/-! ### Section 2: Real analytic Catalan generating function -/

private lemma catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  rw [catalan_eq_centralBinom_div]
  calc Nat.centralBinom n / (n + 1)
      ≤ Nat.centralBinom n := Nat.div_le_self _ _
    _ ≤ 2 ^ (2 * n) := by
        rw [Nat.centralBinom, ← Nat.sum_range_choose (2 * n)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
    _ = 4 ^ n := by rw [pow_mul]; norm_num

private lemma summable_catalan_real {x : ℝ} (hx : |x| < (1 : ℝ) / 4) :
    Summable (fun n : ℕ => (catalan n : ℝ) * x ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (4 * |x|) ^ n) ?_ ?_
  · exact summable_geometric_of_lt_one (by positivity) (by linarith)
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast catalan_le_four_pow n) (by positivity)

private lemma tsum_catalan_sq {x : ℝ} (hx : |x| < (1 : ℝ) / 4) :
    let S := ∑' n : ℕ, (catalan n : ℝ) * x ^ n
    S = 1 + x * S ^ 2 := by
  intro S
  have hs := summable_catalan_real hx
  have hsn : Summable (fun n : ℕ => ‖(catalan n : ℝ) * x ^ n‖) := hs.norm
  have hprod : S * S = ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ n := by
    rw [show S * S = (∑' i, (catalan i : ℝ) * x ^ i) * (∑' j, (catalan j : ℝ) * x ^ j) from rfl]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn]
    congr 1; ext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (catalan i : ℝ) * x ^ i * ((catalan j : ℝ) * x ^ j)) n]
    rw [catalan_succ]
    push_cast
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    congr 1; ext i
    have hi : i.val + (n - i.val) = n := by omega
    rw [show (catalan i.val : ℝ) * x ^ i.val * ((catalan (n - i.val) : ℝ) * x ^ (n - i.val)) =
      (catalan i.val : ℝ) * (catalan (n - i.val) : ℝ) * (x ^ i.val * x ^ (n - i.val)) by ring,
      ← pow_add, hi]
  calc S = (catalan 0 : ℝ) * x ^ 0 + ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ (n + 1) :=
        hs.tsum_eq_zero_add
    _ = 1 + x * ∑' n : ℕ, (catalan (n + 1) : ℝ) * x ^ n := by
        simp only [catalan_zero, Nat.cast_one, pow_zero, mul_one]
        congr 1
        rw [← tsum_mul_left]
        congr 1; ext n; rw [pow_succ]; ring
    _ = 1 + x * (S * S) := by rw [← hprod]
    _ = 1 + x * S ^ 2 := by ring

private lemma catalan_tsum_closed {x : ℝ} (hx : |x| < (1 : ℝ) / 4) :
    (x = 0 → (∑' n : ℕ, (catalan n : ℝ) * x ^ n) = 1) ∧
    (x ≠ 0 → (∑' n : ℕ, (catalan n : ℝ) * x ^ n) = (1 - Real.sqrt (1 - 4 * x)) / (2 * x)) := by
  constructor
  · intro hx0
    subst hx0
    rw [tsum_eq_single 0]
    · simp [catalan_zero]
    · intro n hn; simp [zero_pow hn]
  · intro hx0
    set r : ℝ := (|x| + 1 / 4) / 2
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 / 4 := by dsimp [r]; linarith
    have hx_mem : x ∈ Set.Icc (-r) r := by
      dsimp [r]; rw [Set.mem_Icc]; constructor <;> linarith [neg_abs_le x, le_abs_self x]
    let S : ℝ → ℝ := fun y => ∑' n : ℕ, (catalan n : ℝ) * y ^ n
    have hcontS : ContinuousOn S (Set.Icc (-r) r) := by
      refine continuousOn_tsum (u := fun n : ℕ => (4 * r) ^ n) ?_ ?_ ?_
      · intro n; exact (continuous_const.mul (continuous_pow n)).continuousOn
      · exact summable_geometric_of_lt_one (by positivity) (by linarith)
      · intro n y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_pow]
        have hyabs : |y| ≤ r := abs_le.mpr hy
        exact mul_le_mul (by exact_mod_cast catalan_le_four_pow n)
          (pow_le_pow_left₀ (abs_nonneg y) hyabs n) (by positivity) (by positivity)
    let g : ℝ → ℝ := fun y => 2 * y * S y - 1
    have hcontg : ContinuousOn g (Set.Icc (-r) r) :=
      ((continuousOn_const.mul continuousOn_id).mul hcontS).sub continuousOn_const
    have hgsq : ∀ y ∈ Set.Icc (-r) r, g y ^ 2 = 1 - 4 * y := by
      intro y hy
      have hyabs : |y| < 1 / 4 := by linarith [abs_le.mpr hy]
      have heq := tsum_catalan_sq hyabs
      dsimp only [g, S]
      nlinarith
    have hgnz : ∀ y ∈ Set.Icc (-r) r, g y ≠ 0 := by
      intro y hy h0
      have hsq := hgsq y hy
      rw [h0, zero_pow (by omega)] at hsq
      linarith [hy.2]
    have hg0 : g 0 < 0 := by
      simp [g, S]
    have hgneg : g x < 0 := by
      by_contra hnot
      push_neg at hnot
      have hgx_pos : 0 < g x := lt_of_le_of_ne hnot (hgnz x hx_mem).symm
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨by linarith, by linarith⟩
      rcases le_or_gt 0 x with h0x | hx0'
      · have hmem : (0 : ℝ) ∈ g '' Set.Icc 0 x :=
          intermediate_value_Icc h0x (hcontg.mono (Set.Icc_subset_Icc h0_mem.1 hx_mem.2))
            ⟨hg0.le, hgx_pos.le⟩
        rcases hmem with ⟨y, hy, hgy⟩
        exact hgnz y ⟨by linarith [hy.1], by linarith [hy.2, hx_mem.2]⟩ hgy
      · have hmem : (0 : ℝ) ∈ g '' Set.Icc x 0 :=
          intermediate_value_Icc' hx0'.le (hcontg.mono (Set.Icc_subset_Icc hx_mem.1 h0_mem.2))
            ⟨hg0.le, hgx_pos.le⟩
        rcases hmem with ⟨y, hy, hgy⟩
        exact hgnz y ⟨by linarith [hy.1, hx_mem.1], by linarith [hy.2]⟩ hgy
    have hsqrt : g x = -Real.sqrt (1 - 4 * x) := by
      have hsq := hgsq x hx_mem
      have h1 : Real.sqrt (1 - 4 * x) = |g x| := by
        rw [← hsq, Real.sqrt_sq_eq_abs]
      rw [h1, abs_of_neg hgneg, neg_neg]
    have : 2 * x * S x = 1 - Real.sqrt (1 - 4 * x) := by
      dsimp only [g] at hsqrt
      linarith
    exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hx0) (by linarith)

/-! ### Section 3: Multivariate generating function and k = 2 divided difference -/

private lemma catalanMv_coeff {k : ℕ} (j : Fin k) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (catalanMv j) =
      if ∀ i, i ≠ j → e i = 0 then (catalan (e j) : ℤ) else 0 := rfl

private lemma coeff_X_mul_catalanMv {k : ℕ} (j : Fin k) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X j * catalanMv j) =
      if 1 ≤ e j ∧ ∀ i, i ≠ j → e i = 0 then (catalan (e j - 1) : ℤ) else 0 := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hcond : 1 ≤ e j ∧ ∀ i, i ≠ j → e i = 0
  · rw [if_pos hcond]
    have hmem : (Finsupp.single j 1, e - Finsupp.single j 1) ∈ antidiagonal e := by
      rw [mem_antidiagonal]
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp; omega
      · simp [hij, Ne.symm hij]
    rw [Finset.sum_eq_single (Finsupp.single j 1, e - Finsupp.single j 1)]
    · rw [MvPowerSeries.coeff_X, if_pos rfl, one_mul, catalanMv_coeff, if_pos]
      · simp [Finsupp.tsub_apply, Finsupp.single_apply]
      · intro i hij
        simp [Finsupp.tsub_apply, Finsupp.single_apply, hij, Ne.symm hij, hcond.2 i hij]
    · intro p hp hne
      rw [MvPowerSeries.coeff_X]
      split_ifs with hp1
      · exfalso; apply hne
        rw [mem_antidiagonal] at hp
        ext i
        · simp [hp1]
        · have hi := congrArg (fun f : Fin k →₀ ℕ => f i) hp
          simp only [Finsupp.add_apply, hp1, Finsupp.tsub_apply] at hi ⊢
          omega
      · simp
    · intro hnot; exact absurd hmem hnot
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPowerSeries.coeff_X]
    split_ifs with hp1
    · rw [one_mul, catalanMv_coeff, if_neg]
      intro hall
      apply hcond
      rw [mem_antidiagonal] at hp
      constructor
      · have hj := congrArg (fun f : Fin k →₀ ℕ => f j) hp
        simp [hp1] at hj; omega
      · intro i hij
        have hi := congrArg (fun f : Fin k →₀ ℕ => f i) hp
        have : p.1 i + p.2 i = e i := hi
        rw [hp1, Finsupp.single_apply, if_neg (Ne.symm hij), hall i hij, add_zero] at this
        exact this.symm
    · simp

private lemma coeff_mul_X_catalanMv {k : ℕ} (F : MvPowerSeries (Fin k) ℤ) (j : Fin k)
    (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (F * (MvPowerSeries.X j * catalanMv j)) =
      ∑ m : Fin (e j),
        MvPowerSeries.coeff (e.update j m.val) F * (catalan (e j - 1 - m.val) : ℤ) := by
  rw [MvPowerSeries.coeff_mul]
  let φ : Fin (e j) → (Fin k →₀ ℕ) × (Fin k →₀ ℕ) :=
    fun m => (e.update j m.val, Finsupp.single j (e j - m.val))
  have hsub : Finset.univ.image φ ⊆ antidiagonal e := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, _, rfl⟩
    rw [mem_antidiagonal]
    ext i
    simp only [φ, Finsupp.add_apply, Finsupp.coe_update, Function.update, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [coeff_X_mul_catalanMv, if_pos]
      · dsimp only [φ]
        rw [Finsupp.single_eq_same, Nat.sub_right_comm]
      · constructor
        · dsimp only [φ]
          rw [Finsupp.single_eq_same]
          have := m.isLt; omega
        · intro i hij; simp [φ, Ne.symm hij]
    · intro m₁ _ m₂ _ h
      have h1 := congrArg (fun p => p.1 j) h
      simp [φ] at h1
      exact Fin.ext h1
  · intro p hp hnot
    rw [coeff_X_mul_catalanMv]
    split_ifs with hcond
    · exfalso; apply hnot
      rw [mem_antidiagonal] at hp
      have hj : p.1 j + p.2 j = e j := by
        simpa using congrArg (fun f : Fin k →₀ ℕ => f j) hp
      refine Finset.mem_image.mpr ⟨⟨p.1 j, by omega⟩, Finset.mem_univ _, ?_⟩
      ext i
      · simp only [φ, Finsupp.coe_update, Function.update]
        split_ifs with hij
        · subst hij; rfl
        · have hi := congrArg (fun f : Fin k →₀ ℕ => f i) hp
          rw [Finsupp.add_apply, hcond.2 i hij, add_zero] at hi; exact hi.symm
      · simp only [φ, Finsupp.single_apply]
        split_ifs with hij
        · subst hij; omega
        · exact (hcond.2 i (Ne.symm hij)).symm
    · simp

private lemma coeff_prod_catalanMv {k : ℕ} (s : Finset (Fin k)) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (∏ j ∈ s, catalanMv j) =
      if ∀ i, i ∉ s → e i = 0 then ∏ j ∈ s, (catalan (e j) : ℤ) else 0 := by
  induction s using Finset.induction_on generalizing e with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const,
      MvPowerSeries.coeff_one]
    by_cases h : e = 0
    · simp [h]
    · rw [if_neg h, if_neg]
      intro hall; apply h; ext i; exact hall i
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, MvPowerSeries.coeff_mul]
    by_cases hcond : ∀ i, i ∉ insert j s → e i = 0
    · rw [if_pos hcond, Finset.prod_insert hj]
      let p₀ := (Finsupp.single j (e j), e.update j 0)
      have hp₀ : p₀ ∈ antidiagonal e := by
        rw [mem_antidiagonal]
        ext i
        simp only [p₀, Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_update, Function.update]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [Finset.sum_eq_single p₀]
      · rw [catalanMv_coeff, if_pos, ih, if_pos]
        · simp only [p₀, Finsupp.single_eq_same]
          congr 1; refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp [hij]
        · intro i hi
          simp only [p₀, Finsupp.coe_update, Function.update]
          by_cases hij : i = j
          · simp [hij]
          · simp [hij, hcond i (by simp [hij, hi])]
        · intro i hij; simp [p₀, Ne.symm hij]
      · intro p hp hne
        rw [catalanMv_coeff, ih]
        split_ifs with h1 h2
        · exfalso; apply hne
          rw [mem_antidiagonal] at hp
          ext i
          · simp only [p₀, Finsupp.single_apply]
            split_ifs with hij
            · subst hij
              have hval := congrArg (fun f : Fin k →₀ ℕ => f j) hp
              simp only [Finsupp.add_apply, h2 j hj, add_zero] at hval
              exact hval
            · exact h1 i (Ne.symm hij)
          · simp only [p₀, Finsupp.coe_update, Function.update]
            split_ifs with hij
            · subst hij; exact h2 i hj
            · have := congrArg (fun f : Fin k →₀ ℕ => f i) hp
              simp [h1 i hij] at this; exact this
        · simp
        · simp
        · simp
      · intro hnot; exact absurd hp₀ hnot
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [catalanMv_coeff, ih]
      split_ifs with h1 h2
      · exfalso; apply hcond
        intro i hi
        rw [mem_antidiagonal] at hp
        have hne1 : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j s)
        have hns : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        have := congrArg (fun f : Fin k →₀ ℕ => f i) hp
        simp only [Finsupp.add_apply, h1 i hne1, h2 i hns, add_zero] at this
        exact this.symm
      · simp
      · simp
      · simp

private lemma coeff_numPS {k : ℕ} (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (numPS k) = ∏ j : Fin k, (catalan (e j) : ℤ) := by
  simpa [numPS] using coeff_prod_catalanMv (Finset.univ : Finset (Fin k)) e

private lemma isUnit_denomPS (k : ℕ) : IsUnit (denomPS k) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  have h : MvPowerSeries.constantCoeff (denomPS k) = 1 := by
    simp [denomPS, MvPowerSeries.constantCoeff_X]
  rw [h]; exact isUnit_one

private lemma spiderPS_mul_denomPS (k : ℕ) : spiderPS k * denomPS k = numPS k := by
  ext e
  rw [denomPS, mul_sub, mul_one, map_sub, Finset.mul_sum, map_sum, coeff_numPS]
  change (spiderCat (fun j => e j) : ℤ) -
    ∑ j : Fin k, MvPowerSeries.coeff e (spiderPS k * (MvPowerSeries.X j * catalanMv j)) =
    ∏ j : Fin k, (catalan (e j) : ℤ)
  have hsum :
      ∑ j : Fin k, MvPowerSeries.coeff e (spiderPS k * (MvPowerSeries.X j * catalanMv j)) =
      ∑ j : Fin k, ∑ m : Fin (e j),
        (catalan (e j - 1 - m.val) : ℤ) * (spiderCat (Function.update (fun i => e i) j m.val) : ℤ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_mul_X_catalanMv]
    refine Finset.sum_congr rfl fun m _ => ?_
    change (spiderCat (fun i => e.update j m.val i) : ℤ) * (catalan (e j - 1 - m.val) : ℤ) = _
    have hfun : (fun i => e.update j m.val i) = Function.update (fun i => e i) j m.val := by
      ext i; simp [Function.update]
    rw [hfun, mul_comm]
  rw [hsum]
  conv_lhs => rw [spiderCat]
  push_cast
  ring

private lemma spiderPS_unique (k : ℕ) (F : MvPowerSeries (Fin k) ℤ)
    (hF : F * denomPS k = numPS k) : F = spiderPS k := by
  rcases isUnit_denomPS k with ⟨u, hu⟩
  have heq : F * (u : MvPowerSeries (Fin k) ℤ) = spiderPS k * (u : MvPowerSeries (Fin k) ℤ) := by
    rw [hu, hF, spiderPS_mul_denomPS]
  calc F = F * (u : MvPowerSeries (Fin k) ℤ) * (↑u⁻¹ : MvPowerSeries (Fin k) ℤ) := by
        simp [mul_assoc]
    _ = spiderPS k * (u : MvPowerSeries (Fin k) ℤ) * (↑u⁻¹ : MvPowerSeries (Fin k) ℤ) := by
        rw [heq]
    _ = spiderPS k := by simp [mul_assoc]

private lemma catalanMv_sq {k : ℕ} (j : Fin k) :
    MvPowerSeries.X j * catalanMv j ^ 2 = catalanMv j - 1 := by
  ext e
  rw [map_sub, catalanMv_coeff, MvPowerSeries.coeff_one]
  by_cases hother : ∀ i, i ≠ j → e i = 0
  · rw [if_pos hother]
    cases hj : e j with
    | zero =>
      have he0 : e = 0 := by ext i; by_cases hij : i = j <;> simp [hij, hj, hother]
      rw [if_pos he0, catalan_zero, show MvPowerSeries.X j * catalanMv j ^ 2 = catalanMv j * (MvPowerSeries.X j * catalanMv j) by rw [sq, mul_left_comm], coeff_mul_X_catalanMv, hj]
      simp
    | succ n =>
      have hne0 : e ≠ 0 := by
        intro h; have := congrArg (fun f : Fin k →₀ ℕ => f j) h; simp [hj] at this
      rw [if_neg hne0, sub_zero]
      have hmul : MvPowerSeries.coeff e (MvPowerSeries.X j * catalanMv j ^ 2) =
          MvPowerSeries.coeff e (catalanMv j * (MvPowerSeries.X j * catalanMv j)) := by
        congr 1; rw [sq, mul_left_comm]
      rw [hmul, coeff_mul_X_catalanMv, hj, catalan_succ]
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [catalanMv_coeff, if_pos]
      · simp [Function.update]
      · intro i hij; simp [Function.update, hij, hother i hij]
  · rw [if_neg hother]
    have hne0 : e ≠ 0 := by
      intro h; apply hother; intro i _; simp [h]
    rw [if_neg hne0, sub_zero]
    have hmul : MvPowerSeries.coeff e (MvPowerSeries.X j * catalanMv j ^ 2) =
        MvPowerSeries.coeff e (catalanMv j * (MvPowerSeries.X j * catalanMv j)) := by
      congr 1; ring
    rw [hmul, coeff_mul_X_catalanMv]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [catalanMv_coeff, if_neg]
    · simp
    · intro hall; apply hother; intro i hij; simpa [Function.update, hij] using hall i hij

private lemma coeff_X_mul {k : ℕ} (j : Fin k) (F : MvPowerSeries (Fin k) ℤ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X j * F) =
      if 1 ≤ e j then MvPowerSeries.coeff (e - Finsupp.single j 1) F else 0 := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hj : 1 ≤ e j
  · rw [if_pos hj]
    let p₀ := (Finsupp.single j 1, e - Finsupp.single j 1)
    have hp₀ : p₀ ∈ antidiagonal e := by
      rw [mem_antidiagonal]; ext i
      simp only [p₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij; omega
      · simp
    rw [Finset.sum_eq_single p₀]
    · rw [MvPowerSeries.coeff_X, if_pos rfl, one_mul]
    · intro p hp hne
      rw [MvPowerSeries.coeff_X]
      split_ifs with hp1
      · exfalso; apply hne
        rw [mem_antidiagonal] at hp
        ext i
        · simp [p₀, hp1]
        · have := congrArg (fun f : Fin k →₀ ℕ => f i) hp
          simp [p₀, hp1] at this ⊢; omega
      · simp
    · intro hnot; exact absurd hp₀ hnot
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPowerSeries.coeff_X]
    split_ifs with hp1
    · exfalso; rw [mem_antidiagonal] at hp
      have := congrArg (fun f : Fin k →₀ ℕ => f j) hp
      simp [hp1] at this; omega
    · simp

private lemma spiderPS_two_eq_divDiff :
    let divDiff : MvPowerSeries (Fin 2) ℤ := fun e => (catalan (e 0 + e 1 + 1) : ℤ)
    spiderPS 2 = divDiff ∧
    (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * spiderPS 2 =
      catalanMv 0 - catalanMv 1 := by
  intro divDiff
  have hdd : (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * divDiff =
      catalanMv 0 - catalanMv 1 := by
    ext e
    rw [sub_mul, map_sub, map_sub, coeff_X_mul, coeff_X_mul, catalanMv_coeff, catalanMv_coeff]
    have h01 : (∀ i : Fin 2, i ≠ 0 → e i = 0) ↔ e 1 = 0 := by
      constructor
      · intro h; exact h 1 (by decide)
      · intro h i hi; fin_cases i
        · exact absurd rfl hi
        · exact h
    have h10 : (∀ i : Fin 2, i ≠ 1 → e i = 0) ↔ e 0 = 0 := by
      constructor
      · intro h; exact h 0 (by decide)
      · intro h i hi; fin_cases i
        · exact h
        · exact absurd rfl hi
    have hc0 : (if ∀ i : Fin 2, i ≠ 0 → e i = 0 then (catalan (e 0) : ℤ) else 0) =
        if e 1 = 0 then (catalan (e 0) : ℤ) else 0 := by
      congr 1; exact propext h01
    have hc1 : (if ∀ i : Fin 2, i ≠ 1 → e i = 0 then (catalan (e 1) : ℤ) else 0) =
        if e 0 = 0 then (catalan (e 1) : ℤ) else 0 := by
      congr 1; exact propext h10
    rw [hc0, hc1]
    cases h0 : e 0 with
    | zero =>
      cases h1 : e 1 with
      | zero => simp [catalan_zero]
      | succ b =>
        simp only [Nat.zero_le, Nat.not_lt_zero, show ¬ (1 ≤ 0) by omega, if_false,
          show 1 ≤ b + 1 by omega, if_true, Nat.succ_ne_zero, zero_sub]
        change -(catalan ((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 + (e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 + 1) : ℤ) =
          -(catalan (b + 1) : ℤ)
        simp [Finsupp.tsub_apply, Finsupp.single_apply, h0, h1]
    | succ a =>
      cases h1 : e 1 with
      | zero =>
        simp only [show 1 ≤ a + 1 by omega, if_true, show ¬ (1 ≤ 0) by omega, if_false,
          Nat.succ_ne_zero, sub_zero]
        change (catalan ((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 + (e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 + 1) : ℤ) =
          (catalan (a + 1) : ℤ)
        simp [Finsupp.tsub_apply, Finsupp.single_apply, h0, h1]
      | succ b =>
        simp only [show 1 ≤ a + 1 by omega, show 1 ≤ b + 1 by omega, if_true, Nat.succ_ne_zero,
          if_false, sub_self]
        change (catalan ((e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 + (e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 + 1) : ℤ) -
          (catalan ((e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 + (e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 + 1) : ℤ) = 0
        have ha : (e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 + (e - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 + 1 = a + b + 2 := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, h0, h1]; omega
        have hb : (e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 + (e - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 + 1 = a + b + 2 := by
          simp [Finsupp.tsub_apply, Finsupp.single_apply, h0, h1]; omega
        rw [ha, hb, sub_self]
  have hnum : (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * numPS 2 =
      (catalanMv 0 - catalanMv 1) * denomPS 2 := by
    have h0 := catalanMv_sq (0 : Fin 2)
    have h1 := catalanMv_sq (1 : Fin 2)
    simp only [numPS, denomPS, Fin.prod_univ_two, Fin.sum_univ_two]
    linear_combination h0 - h1
  have hzero : (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * (spiderPS 2 - divDiff) = 0 := by
    have h1 : (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * divDiff * denomPS 2 =
        (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * numPS 2 := by
      rw [hdd, hnum]
    have h2 : (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * spiderPS 2 * denomPS 2 =
        (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * numPS 2 := by
      rw [mul_assoc, spiderPS_mul_denomPS]
    rcases isUnit_denomPS 2 with ⟨u, hu⟩
    have h3 : (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * (spiderPS 2 - divDiff) *
        (u : MvPowerSeries (Fin 2) ℤ) = 0 := by
      rw [hu]; linear_combination h2 - h1
    calc (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * (spiderPS 2 - divDiff)
        = (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1) * (spiderPS 2 - divDiff) *
            (u : MvPowerSeries (Fin 2) ℤ) * (↑u⁻¹ : MvPowerSeries (Fin 2) ℤ) := by
          simp [mul_assoc]
      _ = 0 := by rw [h3, zero_mul]
  have hxne : (MvPowerSeries.X (0 : Fin 2) - MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℤ) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h
    rw [map_sub, map_zero, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_pos rfl, if_neg] at h0
    · omega
    · intro heq
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      simp at this
  have heq : spiderPS 2 = divDiff := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hxne)
  exact ⟨heq, heq ▸ hdd⟩

/-! ### Section 4: Closed-form ballot-multinomial formula and specializations -/

private lemma coeff_prod_X_pow_catalan_pow {k : ℕ} (d : Fin k → ℕ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e
      (∏ j : Fin k, (MvPowerSeries.X j ^ d j * catalanMv j ^ (d j + 1))) =
      if ∀ j : Fin k, d j ≤ e j then
        ∏ j : Fin k, (ballot (e j - d j) (d j + 1) : ℤ)
      else 0 := by
  -- Prove for general s : Finset (Fin k)
  suffices ∀ (s : Finset (Fin k)) (e : Fin k →₀ ℕ),
      MvPowerSeries.coeff e (∏ j ∈ s, (MvPowerSeries.X j ^ d j * catalanMv j ^ (d j + 1))) =
        if (∀ i, i ∉ s → e i = 0) ∧ (∀ j ∈ s, d j ≤ e j) then
          ∏ j ∈ s, (ballot (e j - d j) (d j + 1) : ℤ)
        else 0 by
    simpa using this Finset.univ e
  have hsingle : ∀ (j : Fin k) (f : Fin k →₀ ℕ),
      MvPowerSeries.coeff f (MvPowerSeries.X j ^ d j * catalanMv j ^ (d j + 1)) =
        if (∀ i, i ≠ j → f i = 0) ∧ d j ≤ f j then
          (ballot (f j - d j) (d j + 1) : ℤ)
        else 0 := by
    intro j f
    -- First show coeff f (catalanMv j ^ r) = if ∀ i ≠ j, f i = 0 then ballotExt (f j) r else 0
    have hpow : ∀ (r : ℕ) (g : Fin k →₀ ℕ),
        MvPowerSeries.coeff g (catalanMv j ^ r) =
          if ∀ i, i ≠ j → g i = 0 then PowerSeries.coeff (g j) (catalanPS ^ r) else 0 := by
      intro r
      induction r with
      | zero =>
        intro g
        simp only [pow_zero, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
        by_cases h0 : g = 0
        · simp [h0]
        · rw [if_neg h0]
          split_ifs with ho hj
          · exfalso; apply h0; ext i
            by_cases hij : i = j <;> simp [hij, hj, ho]
          · rfl
          · rfl
      | succ r ih =>
        intro g
        rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul]
        by_cases ho : ∀ i, i ≠ j → g i = 0
        · rw [if_pos ho, PowerSeries.coeff_mul]
          let ψ : ℕ × ℕ → (Fin k →₀ ℕ) × (Fin k →₀ ℕ) :=
            fun p => (Finsupp.single j p.1, Finsupp.single j p.2)
          have hsub : (antidiagonal (g j)).image ψ ⊆ antidiagonal g := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
            rw [mem_antidiagonal] at hab ⊢
            ext i
            simp only [ψ, Finsupp.add_apply, Finsupp.single_apply]
            split_ifs with hij
            · subst hij; exact hab
            · exact (ho i (Ne.symm hij)).symm
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun p _ => ?_
              rw [ih, if_pos, catalanMv_coeff, if_pos]
              · simp [ψ, catalanPS_coeff]
              · intro i hij; simp [ψ, Ne.symm hij]
              · intro i hij; simp [ψ, Ne.symm hij]
            · intro p₁ _ p₂ _ h
              exact Prod.ext
                (by simpa [ψ] using congrArg (fun q => q.1 j) h)
                (by simpa [ψ] using congrArg (fun q => q.2 j) h)
          · intro p hp hnot
            rw [ih, catalanMv_coeff]
            split_ifs with h1 h2
            · exfalso; apply hnot
              rw [mem_antidiagonal] at hp
              refine Finset.mem_image.mpr ⟨(p.1 j, p.2 j), ?_, ?_⟩
              · rw [mem_antidiagonal]; simpa using congrArg (fun f : Fin k →₀ ℕ => f j) hp
              · ext i
                · simp only [ψ, Finsupp.single_apply]; split_ifs with hij
                  · subst hij; rfl
                  · exact (h1 i (Ne.symm hij)).symm
                · simp only [ψ, Finsupp.single_apply]; split_ifs with hij
                  · subst hij; rfl
                  · exact (h2 i (Ne.symm hij)).symm
            · simp
            · simp
            · simp
        · rw [if_neg ho]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [ih, catalanMv_coeff]
          split_ifs with h1 h2
          · exfalso; apply ho; intro i hij
            rw [mem_antidiagonal] at hp
            have := congrArg (fun f : Fin k →₀ ℕ => f i) hp
            simp only [Finsupp.add_apply, h1 i hij, h2 i hij, add_zero] at this
            exact this.symm
          · simp
          · simp
          · simp
    rw [MvPowerSeries.coeff_mul]
    by_cases hcond : (∀ i, i ≠ j → f i = 0) ∧ d j ≤ f j
    · rw [if_pos hcond]
      let p₀ := (Finsupp.single j (d j), f - Finsupp.single j (d j))
      have hp₀ : p₀ ∈ antidiagonal f := by
        rw [mem_antidiagonal]; ext i
        simp only [p₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hij
        · subst hij; omega
        · simp
      rw [Finset.sum_eq_single p₀]
      · rw [MvPowerSeries.coeff_X_pow, if_pos rfl, one_mul, hpow, if_pos]
        · simp [p₀, coeff_catalanPS_pow, ballotExt]
        · intro i hij; simp [p₀, Ne.symm hij, hcond.1 i hij]
      · intro p hp hne
        rw [MvPowerSeries.coeff_X_pow]
        split_ifs with hp1
        · exfalso; apply hne
          rw [mem_antidiagonal] at hp
          ext i
          · simp [p₀, hp1]
          · have := congrArg (fun g : Fin k →₀ ℕ => g i) hp
            simp [p₀, hp1] at this ⊢; omega
        · simp
      · intro hnot; exact absurd hp₀ hnot
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [MvPowerSeries.coeff_X_pow]
      split_ifs with hp1
      · rw [one_mul, hpow, if_neg]
        intro h2; apply hcond
        rw [mem_antidiagonal] at hp
        refine ⟨fun i hij => ?_, ?_⟩
        · have := congrArg (fun g : Fin k →₀ ℕ => g i) hp
          rw [Finsupp.add_apply, hp1, Finsupp.single_apply, if_neg (Ne.symm hij), h2 i hij, add_zero] at this
          exact this.symm
        · have := congrArg (fun g : Fin k →₀ ℕ => g j) hp
          simp [hp1] at this; omega
      · simp
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro e
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const,
      false_implies, and_true, MvPowerSeries.coeff_one]
    by_cases h : e = 0
    · simp [h]
    · rw [if_neg h, if_neg]; intro hall; apply h; ext i; exact hall.1 i
  | @insert j s hj ih =>
    intro e
    rw [Finset.prod_insert hj, MvPowerSeries.coeff_mul]
    by_cases hcond : (∀ i, i ∉ insert j s → e i = 0) ∧ (∀ l ∈ insert j s, d l ≤ e l)
    · rw [if_pos hcond, Finset.prod_insert hj]
      let p₀ := (Finsupp.single j (e j), e.update j 0)
      have hp₀ : p₀ ∈ antidiagonal e := by
        rw [mem_antidiagonal]; ext i
        simp only [p₀, Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_update, Function.update]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [Finset.sum_eq_single p₀]
      · rw [hsingle, if_pos, ih, if_pos]
        · simp only [p₀, Finsupp.single_eq_same]
          congr 1; refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp [hij]
        · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
          · simp only [p₀, Finsupp.coe_update, Function.update]
            by_cases hij : i = j
            · simp [hij]
            · simp [hij, hcond.1 i (by simp [hij, hi])]
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp [p₀, hij, hcond.2 i (Finset.mem_insert_of_mem hi)]
        · exact ⟨fun i hij => by simp [p₀, Ne.symm hij],
            by simpa [p₀] using hcond.2 j (Finset.mem_insert_self j s)⟩
      · intro p hp hne
        rw [hsingle, ih]
        split_ifs with h1 h2
        · exfalso; apply hne
          rw [mem_antidiagonal] at hp
          ext i
          · simp only [p₀, Finsupp.single_apply]; split_ifs with hij
            · subst hij
              have hval := congrArg (fun f : Fin k →₀ ℕ => f j) hp
              simp only [Finsupp.add_apply, h2.1 j hj, add_zero] at hval
              exact hval
            · exact h1.1 i (Ne.symm hij)
          · simp only [p₀, Finsupp.coe_update, Function.update]; split_ifs with hij
            · subst hij; exact h2.1 i hj
            · have := congrArg (fun f : Fin k →₀ ℕ => f i) hp
              simp [h1.1 i hij] at this; exact this
        · simp
        · simp
        · simp
      · intro hnot; exact absurd hp₀ hnot
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hsingle, ih]
      split_ifs with h1 h2
      · exfalso; apply hcond
        rw [mem_antidiagonal] at hp
        refine ⟨fun i hi => ?_, fun l hl => ?_⟩
        · have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self j s)
          have hns : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
          have := congrArg (fun f : Fin k →₀ ℕ => f i) hp
          simp only [Finsupp.add_apply, h1.1 i hij, h2.1 i hns, add_zero] at this
          exact this.symm
        · rcases Finset.mem_insert.mp hl with rfl | hls
          · have := congrArg (fun f : Fin k →₀ ℕ => f l) hp
            simp [h2.1 l hj] at this; omega
          · have hij : l ≠ j := fun h => hj (h ▸ hls)
            have := congrArg (fun f : Fin k →₀ ℕ => f l) hp
            simp [h1.1 l hij] at this; have := h2.2 l hls; omega
      · simp
      · simp
      · simp

private lemma card_fiber_eq_multinomial {k r : ℕ} (d : Fin k → ℕ) (hsum : ∑ j : Fin k, d j = r) :
    (Finset.univ.filter (fun f : Fin r → Fin k =>
      ∀ j : Fin k, (Finset.univ.filter (fun t => f t = j)).card = d j)).card =
      Nat.multinomial Finset.univ d := by
  have hspec := Nat.multinomial_spec Finset.univ d
  rw [hsum] at hspec
  have hpos : 0 < ∏ j : Fin k, (d j).factorial :=
    Finset.prod_pos fun j _ => Nat.factorial_pos (d j)
  suffices (∏ j : Fin k, (d j).factorial) *
      (Finset.univ.filter (fun f : Fin r → Fin k =>
        ∀ j : Fin k, (Finset.univ.filter (fun t => f t = j)).card = d j)).card = r.factorial by
    exact Nat.eq_of_mul_eq_mul_left hpos (this.trans hspec.symm)
  let S := Finset.univ.filter (fun f : Fin r → Fin k =>
    ∀ j : Fin k, (Finset.univ.filter (fun t => f t = j)).card = d j)
  have hex : ∀ (m : ℕ) (c : Fin k → ℕ), ∑ j : Fin k, c j = m →
      ∃ f : Fin m → Fin k, ∀ j : Fin k, (Finset.univ.filter (fun t => f t = j)).card = c j := by
    intro m
    induction m with
    | zero =>
      intro c hc
      refine ⟨Fin.elim0, fun j => ?_⟩
      have : c j = 0 := by
        have hle := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      simp [this]
    | succ m ih =>
      intro c hc
      have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, 0 < c j₀ := by
        by_contra h; push Not at h
        have : ∑ j : Fin k, c j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (h j)
        omega
      let c' := Function.update c j₀ (c j₀ - 1)
      have hsum' : ∑ j : Fin k, c' j = m := by
        have h1 := Finset.sum_update_of_mem (Finset.mem_univ j₀) (f := c) (b := c j₀ - 1)
        rw [Finset.sdiff_singleton_eq_erase] at h1
        have h2 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ j₀)
        change ∑ j : Fin k, Function.update c j₀ (c j₀ - 1) j = m
        omega
      rcases ih c' hsum' with ⟨f', hf'⟩
      refine ⟨Fin.cons (α := fun _ => Fin k) j₀ f', fun j => ?_⟩
      have hcard : (Finset.univ.filter (fun t : Fin (m + 1) =>
          Fin.cons (α := fun _ => Fin k) j₀ f' t = j)).card =
          (if j₀ = j then 1 else 0) + (Finset.univ.filter (fun t : Fin m => f' t = j)).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
        simp
      rw [hcard, hf' j]
      by_cases hj : j = j₀
      · subst hj; simp [c']; omega
      · simp [c', hj, Ne.symm hj]
  rcases hex r d hsum with ⟨f₀, hf₀'⟩
  have hfiber : ∀ f ∈ S,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => f₀ ∘ σ = f)).card =
        ∏ j : Fin k, (d j).factorial := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    let e_base : ∀ j : Fin k, { t : Fin r // f t = j } ≃ { t : Fin r // f₀ t = j } :=
      fun j => Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype, hf' j, hf₀' j])
    let toPerm (g : ∀ j : Fin k, Equiv.Perm { t : Fin r // f t = j }) : Equiv.Perm (Fin r) :=
      { toFun := fun t => (e_base (f t) (g (f t) ⟨t, rfl⟩)).1
        invFun := fun t => ((g (f₀ t)).symm ((e_base (f₀ t)).symm ⟨t, rfl⟩)).1
        left_inv := fun t => by
          have h1 : f₀ (e_base (f t) (g (f t) ⟨t, rfl⟩)).1 = f t :=
            (e_base (f t) (g (f t) ⟨t, rfl⟩)).2
          have hgen : ∀ (j₁ j₂ : Fin k) (hj : j₁ = j₂) (u : { x // f₀ x = j₁ }),
              ((g j₁).symm ((e_base j₁).symm u)).1 =
              ((g j₂).symm ((e_base j₂).symm ⟨u.1, hj ▸ u.2⟩)).1 := by
            rintro j _ rfl u; rfl
          dsimp only
          rw [hgen _ (f t) h1]
          change ((g (f t)).symm ((e_base (f t)).symm (e_base (f t) (g (f t) ⟨t, rfl⟩)))).1 = t
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        right_inv := fun t => by
          have h1 : f ((g (f₀ t)).symm ((e_base (f₀ t)).symm ⟨t, rfl⟩)).1 = f₀ t :=
            ((g (f₀ t)).symm ((e_base (f₀ t)).symm ⟨t, rfl⟩)).2
          have hgen : ∀ (j₁ j₂ : Fin k) (hj : j₁ = j₂) (u : { x // f x = j₁ }),
              (e_base j₁ (g j₁ u)).1 = (e_base j₂ (g j₂ ⟨u.1, hj ▸ u.2⟩)).1 := by
            rintro j _ rfl u; rfl
          dsimp only
          rw [hgen _ (f₀ t) h1]
          change (e_base (f₀ t) (g (f₀ t) ((g (f₀ t)).symm ((e_base (f₀ t)).symm ⟨t, rfl⟩)))).1 = t
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
    have e_bij :
        (∀ j : Fin k, Equiv.Perm { t : Fin r // f t = j }) ≃
        { σ : Equiv.Perm (Fin r) // f₀ ∘ σ = f } :=
      { toFun := fun g => ⟨toPerm g, funext fun t => (e_base (f t) (g (f t) ⟨t, rfl⟩)).2⟩
        invFun := fun ⟨σ, hσ⟩ j =>
          ({ toFun := fun x : { t : Fin r // f t = j } =>
               ⟨σ x.1, (congrFun hσ x.1).trans x.2⟩
             invFun := fun y : { t : Fin r // f₀ t = j } =>
               ⟨σ.symm y.1, by
                 have := congrFun hσ (σ.symm y.1)
                 simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
                 exact this.symm.trans y.2⟩
             left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
             right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) } :
            { t : Fin r // f t = j } ≃ { t : Fin r // f₀ t = j }).trans (e_base j).symm
        left_inv := fun g => funext fun j => Equiv.ext fun ⟨t, ht⟩ => Subtype.ext <| by
          subst ht; simp [toPerm]
        right_inv := fun ⟨σ, hσ⟩ => Subtype.ext <| Equiv.ext fun t => by
          have : ∀ (j : Fin k) (u : { x : Fin r // f₀ x = j }),
              (e_base j ((e_base j).symm u)).1 = u.1 := fun j u => by simp
          exact this (f t) ⟨σ t, (congrFun hσ t).trans rfl⟩ }
    have hc := Fintype.card_congr e_bij
    rw [Fintype.card_subtype, Fintype.card_pi] at hc
    rw [← hc]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype, hf' j]
  have hpart :
      ∑ f ∈ S, (Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => f₀ ∘ σ = f)).card =
        Fintype.card (Equiv.Perm (Fin r)) := by
    rw [← Finset.card_biUnion]
    · have huniv : S.biUnion (fun f => Finset.univ.filter (fun σ : Equiv.Perm (Fin r) => f₀ ∘ σ = f)) =
          Finset.univ := by
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨f₀ ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, rfl⟩
        rw [← hf₀' j]
        refine Finset.card_bij (fun t _ => σ t) ?_ ?_ ?_
        · intro t ht; simpa using (Finset.mem_filter.mp ht).2
        · intro t₁ _ t₂ _ h; exact σ.injective h
        · intro u hu; exact ⟨σ.symm u, by simpa using hu, σ.apply_symm_apply u⟩
      rw [huniv, Finset.card_univ]
    · intro f₁ _ f₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    Fintype.card_perm, Fintype.card_fin] at hpart
  rw [mul_comm]
  exact hpart

private lemma spiderCat_ballot_formula (k : ℕ) (a : Fin k → ℕ) :
    spiderCat a =
      ∑ d ∈ Fintype.piFinset (fun j : Fin k => Finset.range (a j + 1)),
        Nat.multinomial Finset.univ d *
          ∏ j : Fin k, ballot (a j - d j) (d j + 1) := by
  let U : MvPowerSeries (Fin k) ℤ := ∑ j : Fin k, MvPowerSeries.X j * catalanMv j
  let ballotPS : MvPowerSeries (Fin k) ℤ := fun e =>
    ∑ d ∈ Fintype.piFinset (fun j : Fin k => Finset.range (e j + 1)),
      (Nat.multinomial Finset.univ d : ℤ) * ∏ j : Fin k, (ballot (e j - d j) (d j + 1) : ℤ)
  -- Key: for any r and e, coeff e (numPS k * U^r) sums the multinomial terms with ∑ d = r
  have hUr : ∀ (r : ℕ) (e : Fin k →₀ ℕ),
      MvPowerSeries.coeff e (numPS k * U ^ r) =
        ∑ d ∈ (Fintype.piFinset (fun j : Fin k => Finset.range (e j + 1))).filter
          (fun d => ∑ j : Fin k, d j = r),
          (Nat.multinomial Finset.univ d : ℤ) *
            ∏ j : Fin k, (ballot (e j - d j) (d j + 1) : ℤ) := by
    intro r e
    have hpow : U ^ r =
        ∑ f : Fin r → Fin k, ∏ t : Fin r, (MvPowerSeries.X (f t) * catalanMv (f t)) := by
      calc U ^ r
          = ∏ _ : Fin r, ∑ j : Fin k, MvPowerSeries.X j * catalanMv j := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ f : Fin r → Fin k, ∏ t : Fin r, (MvPowerSeries.X (f t) * catalanMv (f t)) :=
              Fintype.prod_sum (fun (_ : Fin r) (j : Fin k) => MvPowerSeries.X j * catalanMv j)
    rw [hpow, Finset.mul_sum, map_sum]
    have hterm : ∀ f : Fin r → Fin k,
        let d : Fin k → ℕ := fun j => (Finset.univ.filter (fun t => f t = j)).card
        numPS k * ∏ t : Fin r, (MvPowerSeries.X (f t) * catalanMv (f t)) =
          ∏ j : Fin k, (MvPowerSeries.X j ^ d j * catalanMv j ^ (d j + 1)) := by
      intro f d
      have hgroup : ∏ t : Fin r, (MvPowerSeries.X (f t) * catalanMv (f t)) =
          ∏ j : Fin k, (MvPowerSeries.X j * catalanMv j) ^ d j := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have : ∏ t ∈ Finset.univ.filter (fun t => f t = j),
            (MvPowerSeries.X (f t) * catalanMv (f t)) =
            ∏ _ ∈ Finset.univ.filter (fun t => f t = j),
              (MvPowerSeries.X j * catalanMv j) :=
          Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        rw [this, Finset.prod_const]
      rw [hgroup, numPS, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    let countOf : (Fin r → Fin k) → (Fin k → ℕ) :=
      fun f j => (Finset.univ.filter (fun t => f t = j)).card
    let D : Finset (Fin k → ℕ) :=
      (Fintype.piFinset (fun _ : Fin k => Finset.range (r + 1))).filter (fun d => ∑ j : Fin k, d j = r)
    have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin r → Fin k)), countOf f ∈ D := by
      intro f _
      have hsum_f : ∑ j : Fin k, countOf f j = r := by
        simp only [countOf]
        rw [show ∑ j : Fin k, (Finset.univ.filter (fun t => f t = j)).card =
          ∑ j : Fin k, ∑ t : Fin r, if f t = j then 1 else 0 from
            Finset.sum_congr rfl fun j _ => Finset.card_filter _ _]
        rw [Finset.sum_comm]
        simp
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_, hsum_f⟩
      have hle : countOf f j ≤ ∑ j' : Fin k, countOf f j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin r → Fin k))) (t := D) hmaps]
    -- Each fiber has equal terms
    have hsum_eq :
        ∑ d ∈ D,
          ∑ f ∈ Finset.univ.filter (fun f : Fin r → Fin k => countOf f = d),
            MvPowerSeries.coeff e (numPS k * ∏ t : Fin r, (MvPowerSeries.X (f t) * catalanMv (f t))) =
        ∑ d ∈ D,
          (Nat.multinomial Finset.univ d : ℤ) *
            (if ∀ j : Fin k, d j ≤ e j then
              ∏ j : Fin k, (ballot (e j - d j) (d j + 1) : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hds : ∑ j : Fin k, d j = r := (Finset.mem_filter.mp hd).2
      have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin r → Fin k => countOf f = d),
          MvPowerSeries.coeff e (numPS k * ∏ t : Fin r, (MvPowerSeries.X (f t) * catalanMv (f t))) =
            if ∀ j : Fin k, d j ≤ e j then
              ∏ j : Fin k, (ballot (e j - d j) (d j + 1) : ℤ) else 0 := by
        intro f hf
        have hfd : countOf f = d := (Finset.mem_filter.mp hf).2
        rw [hterm f, show (fun j => (Finset.univ.filter (fun t => f t = j)).card) = d from hfd,
          coeff_prod_X_pow_catalan_pow]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun f : Fin r → Fin k => countOf f = d)).card =
          Nat.multinomial Finset.univ d := by
        have heq_f : Finset.univ.filter (fun f : Fin r → Fin k => countOf f = d) =
            Finset.univ.filter (fun f : Fin r → Fin k =>
              ∀ j : Fin k, (Finset.univ.filter (fun t => f t = j)).card = d j) := by
          ext f; simp [countOf, funext_iff]
        rw [heq_f, card_fiber_eq_multinomial d hds]
      rw [hcard]
    rw [hsum_eq]
    have hfilt :
        ∑ d ∈ D,
          (Nat.multinomial Finset.univ d : ℤ) *
            (if ∀ j : Fin k, d j ≤ e j then
              ∏ j : Fin k, (ballot (e j - d j) (d j + 1) : ℤ) else 0) =
        ∑ d ∈ D,
          if ∀ j : Fin k, d j ≤ e j then
            (Nat.multinomial Finset.univ d : ℤ) *
              ∏ j : Fin k, (ballot (e j - d j) (d j + 1) : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hfilt, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [D, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨_, hsum⟩, hle⟩; exact ⟨hle, hsum⟩
    · rintro ⟨hle, hsum⟩
      refine ⟨⟨fun j => ?_, hsum⟩, hle⟩
      have hj : d j ≤ ∑ j' : Fin k, d j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
  have hballot_eq : ballotPS = spiderPS k := by
    refine spiderPS_unique k ballotPS ?_
    ext e
    set N := ∑ j : Fin k, e j
    let P := numPS k * ∑ r ∈ Finset.range (N + 1), U ^ r
    have hagree : ∀ e' : Fin k →₀ ℕ, (∀ j : Fin k, e' j ≤ e j) →
        MvPowerSeries.coeff e' ballotPS = MvPowerSeries.coeff e' P := by
      intro e' he'
      have hN' : ∑ j : Fin k, e' j ≤ N := Finset.sum_le_sum fun j _ => he' j
      dsimp only [P]
      rw [Finset.mul_sum, map_sum, Finset.sum_congr rfl fun r _ => hUr r e']
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (s := Fintype.piFinset (fun j : Fin k => Finset.range (e' j + 1)))
        (t := Finset.range (N + 1))
        (g := fun d => ∑ j : Fin k, d j) (fun d hd => by
          rw [Finset.mem_range]
          have : ∑ j : Fin k, d j ≤ ∑ j : Fin k, e' j :=
            Finset.sum_le_sum fun j _ => by
              have := Fintype.mem_piFinset.mp hd j
              exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
          omega) _
    have hmul_eq : MvPowerSeries.coeff e (ballotPS * denomPS k) =
        MvPowerSeries.coeff e (P * denomPS k) := by
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hagree p.1 fun j => ?_]
      rw [mem_antidiagonal] at hp
      have := congrArg (fun f : Fin k →₀ ℕ => f j) hp
      simp at this; omega
    have hP : P * denomPS k = numPS k - numPS k * U ^ (N + 1) := by
      dsimp only [P, denomPS]
      have hg := geom_sum_mul U (N + 1)
      change numPS k * (∑ r ∈ Finset.range (N + 1), U ^ r) * (1 - U) = _
      linear_combination -numPS k * hg
    have hvan : MvPowerSeries.coeff e (numPS k * U ^ (N + 1)) = 0 := by
      rw [hUr (N + 1) e]
      refine Finset.sum_eq_zero fun d hd => ?_
      rcases Finset.mem_filter.mp hd with ⟨hpi, hds⟩
      have : ∑ j : Fin k, d j ≤ N := Finset.sum_le_sum fun j _ =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hpi j))
      omega
    rw [hmul_eq, hP, map_sub, hvan, sub_zero]
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm a)) hballot_eq
  have hcast :
      (spiderCat a : ℤ) =
        (∑ d ∈ Fintype.piFinset (fun j : Fin k => Finset.range (a j + 1)),
          Nat.multinomial Finset.univ d *
            ∏ j : Fin k, ballot (a j - d j) (d j + 1) : ℕ) := by
    have h1 := hc.symm
    change (spiderCat a : ℤ) =
      ∑ d ∈ Fintype.piFinset (fun j : Fin k => Finset.range (a j + 1)),
        (Nat.multinomial Finset.univ d : ℤ) *
          ∏ j : Fin k, (ballot (a j - d j) (d j + 1) : ℤ) at h1
    push_cast
    exact h1
  exact_mod_cast hcast

/-! ### Specializations, symmetries, and concrete values -/

private lemma spiderCat_zero_cons {k : ℕ} (a : Fin k → ℕ) :
    spiderCat (Fin.cons (α := fun _ => ℕ) 0 a) = spiderCat a := by
  induction hn : ∑ j : Fin k, a j using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rw [spiderCat, spiderCat]
    have hprod : ∏ j : Fin (k + 1), catalan (Fin.cons (α := fun _ => ℕ) 0 a j) = ∏ j : Fin k, catalan (a j) := by
      rw [Fin.prod_univ_succ]; simp [Fin.cons, catalan_zero]
    rw [hprod]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    haveI : IsEmpty (Fin (Fin.cons (α := fun _ => ℕ) 0 a 0)) := by rw [Fin.cons_zero]; infer_instance
    rw [Fintype.sum_empty, zero_add]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hupd : Function.update (Fin.cons (α := fun _ => ℕ) 0 a) j.succ m.val =
        Fin.cons (α := fun _ => ℕ) 0 (Function.update a j m.val) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [Function.update, (Fin.succ_ne_zero j).symm]
      · intro i'
        by_cases hi : i' = j
        · subst hi; simp
        · simp [hi, Fin.succ_inj]
    rw [hupd]
    refine ih (∑ i, Function.update a j m.val i) ?_ (Function.update a j m.val) rfl
    have hm : m.val < a j := m.isLt
    have h1 := Finset.sum_update_of_mem (Finset.mem_univ j) (f := a) (b := m.val)
    rw [Finset.sdiff_singleton_eq_erase] at h1
    have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
    omega

private lemma spiderCat_perm {k : ℕ} (a : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    spiderCat (a ∘ σ) = spiderCat a := by
  induction hn : ∑ j : Fin k, a j using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rw [spiderCat, spiderCat]
    have hprod : ∏ j : Fin k, catalan (a (σ j)) = ∏ j : Fin k, catalan (a j) :=
      Equiv.prod_comp σ (fun j => catalan (a j))
    rw [show ∏ j : Fin k, catalan ((a ∘ σ) j) = ∏ j : Fin k, catalan (a (σ j)) from rfl, hprod]
    congr 1
    rw [← Equiv.sum_comp σ (fun j =>
      ∑ m : Fin (a j), catalan (a j - 1 - m.val) * spiderCat (Function.update a j m.val))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ m : Fin (a (σ j)), catalan (a (σ j) - 1 - m.val) *
        spiderCat (Function.update (a ∘ σ) j m.val) =
      ∑ m : Fin (a (σ j)), catalan (a (σ j) - 1 - m.val) *
        spiderCat (Function.update a (σ j) m.val)
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hupd : Function.update (a ∘ σ) j m.val = (Function.update a (σ j) m.val) ∘ σ := by
      ext i
      by_cases hi : i = j
      · subst hi; simp
      · have hσ : σ i ≠ σ j := fun h => hi (σ.injective h)
        simp [hi, hσ]
    rw [hupd]
    refine ih (∑ i, Function.update a (σ j) m.val i) ?_ (Function.update a (σ j) m.val) rfl
    have hm : m.val < a (σ j) := m.isLt
    have h1 := Finset.sum_update_of_mem (Finset.mem_univ (σ j)) (f := a) (b := m.val)
    rw [Finset.sdiff_singleton_eq_erase] at h1
    have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ (σ j))
    omega

private lemma spiderCat_pair (a b : ℕ) : spiderCat ![a, b] = catalan (a + b + 1) := by
  have heq := spiderPS_two_eq_divDiff.1
  let e : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b]
  have hc := congrArg (MvPowerSeries.coeff e) heq
  have : (spiderCat ![a, b] : ℤ) = (catalan (a + b + 1) : ℤ) := hc
  exact_mod_cast this

private lemma spiderCat_single (a : ℕ) : spiderCat ![a] = catalan (a + 1) := by
  have hcons : Fin.cons (α := fun _ => ℕ) 0 ![a] = ![0, a] := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
  rw [← spiderCat_zero_cons ![a], hcons, spiderCat_pair, zero_add]

private lemma spiderCat_star (k : ℕ) :
    spiderCat (fun _ : Fin k => 1) = ∑ r ∈ Finset.range (k + 1), k.descFactorial r := by
  rw [spiderCat_ballot_formula]
  have hterm : ∀ d ∈ Fintype.piFinset (fun _ : Fin k => Finset.range 2),
      Nat.multinomial Finset.univ d * ∏ j : Fin k, ballot (1 - d j) (d j + 1) =
        (Finset.univ.filter (fun j : Fin k => d j = 1)).card.factorial := by
    intro d hd
    have hprod : ∏ j : Fin k, ballot (1 - d j) (d j + 1) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have hj : d j < 2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hd j)
      have : d j = 0 ∨ d j = 1 := by omega
      rcases this with h0 | h1
      · simp [h0, ballot]
      · simp [h1, ballot]
    rw [hprod, mul_one]
    have hspec := Nat.multinomial_spec Finset.univ d
    have hfact1 : ∏ j : Fin k, (d j).factorial = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have hj : d j < 2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hd j)
      have : d j = 0 ∨ d j = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsum : ∑ j : Fin k, d j = (Finset.univ.filter (fun j : Fin k => d j = 1)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : d j < 2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hd j)
      have : d j = 0 ∨ d j = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hfact1, one_mul, hsum] at hspec
    exact hspec
  rw [Finset.sum_congr rfl hterm]
  have hbij :
      ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Finset.range 2),
        (Finset.univ.filter (fun j : Fin k => d j = 1)).card.factorial =
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset, s.card.factorial := by
    refine Finset.sum_bij (fun d _ => Finset.univ.filter (fun j : Fin k => d j = 1)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro d₁ hd₁ d₂ hd₂ h
      ext j
      have h1 : d₁ j < 2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hd₁ j)
      have h2 : d₂ j < 2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hd₂ j)
      have hm := Finset.ext_iff.mp h j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      omega
    · intro s _
      refine ⟨fun j => if j ∈ s then 1 else 0, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]; intro j; simp only [Finset.mem_range]; split_ifs <;> omega
      · ext j; simp
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin k)).powerset)
    (t := Finset.range (k + 1))
    (g := Finset.card) (fun s _ => by
      rw [Finset.mem_range]
      have : s.card ≤ k := by simpa using Finset.card_le_univ s
      omega)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hconst : ∀ s ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun s => s.card = r),
      s.card.factorial = r.factorial := fun s hs => by rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hcard : ((Finset.univ : Finset (Fin k)).powerset.filter (fun s => s.card = r)).card =
      k.choose r := by
    rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private lemma spiderCat_triple (a b c : ℕ) :
    spiderCat ![a, b, c] =
      catalan a * catalan b * catalan c +
        (∑ m : Fin a, catalan (a - 1 - m.val) * spiderCat ![m.val, b, c]) +
        (∑ m : Fin b, catalan (b - 1 - m.val) * spiderCat ![a, m.val, c]) +
        (∑ m : Fin c, catalan (c - 1 - m.val) * spiderCat ![a, b, m.val]) := by
  conv_lhs => rw [spiderCat]
  rw [Fin.prod_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  have h0 : ∀ m : ℕ, Function.update ![a, b, c] (0 : Fin 3) m = ![m, b, c] := by
    intro m; ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
  have h1 : ∀ m : ℕ, Function.update ![a, b, c] (1 : Fin 3) m = ![a, m, c] := by
    intro m; ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
  have h2 : ∀ m : ℕ, Function.update ![a, b, c] (2 : Fin 3) m = ![a, b, m] := by
    intro m; ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
  simp only [h0, h1, h2]; ac_rfl

private lemma spiderCat_values :
    spiderCat ![1, 1, 1] = 16 ∧
    spiderCat ![2, 1, 1] = 51 ∧
    spiderCat ![2, 2, 1] = 176 ∧
    spiderCat ![2, 2, 2] = 662 := by
  have c0 : catalan 0 = 1 := catalan_zero
  have c1 : catalan 1 = 1 := by rw [catalan_succ, Fin.sum_univ_one]; simp [c0]
  have c2 : catalan 2 = 2 := by rw [catalan_succ, Fin.sum_univ_two]; simp [c0, c1]
  have c3 : catalan 3 = 5 := by rw [catalan_succ, Fin.sum_univ_three]; simp [c0, c1, c2]
  have c4 : catalan 4 = 14 := by rw [catalan_succ, Fin.sum_univ_four]; simp [c0, c1, c2, c3]
  have c5 : catalan 5 = 42 := by rw [catalan_succ, Fin.sum_univ_five]; simp [c0, c1, c2, c3, c4]
  have h0bc : ∀ b c, spiderCat ![0, b, c] = catalan (b + c + 1) := by
    intro b c
    have : ![0, b, c] = Fin.cons (α := fun _ => ℕ) 0 ![b, c] := by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
    rw [this, spiderCat_zero_cons, spiderCat_pair]
  have ha0c : ∀ a c, spiderCat ![a, 0, c] = catalan (a + c + 1) := by
    intro a c
    have : ![a, 0, c] = ![0, a, c] ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
    rw [this, spiderCat_perm, h0bc]
  have hab0 : ∀ a b, spiderCat ![a, b, 0] = catalan (a + b + 1) := by
    intro a b
    have : ![a, b, 0] = ![0, a, b] ∘ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) := by
      ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
    rw [this, spiderCat_perm, h0bc]
  have h111 : spiderCat ![1, 1, 1] = 16 := by
    rw [spiderCat_triple]; simp [Fin.sum_univ_one, h0bc, ha0c, hab0, c1, c0, c3]
  have h211 : spiderCat ![2, 1, 1] = 51 := by
    rw [spiderCat_triple]; simp [Fin.sum_univ_two, Fin.sum_univ_one, h0bc, ha0c, hab0, h111, c0, c1, c2, c3, c4, c5]
  have h121 : spiderCat ![1, 2, 1] = 51 := by
    have : ![1, 2, 1] = ![2, 1, 1] ∘ Equiv.swap (0 : Fin 3) 1 := by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
    rw [this, spiderCat_perm, h211]
  have h112 : spiderCat ![1, 1, 2] = 51 := by
    have : ![1, 1, 2] = ![2, 1, 1] ∘ Equiv.swap (0 : Fin 3) 2 := by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
    rw [this, spiderCat_perm, h211]
  have h221 : spiderCat ![2, 2, 1] = 176 := by
    rw [spiderCat_triple]
    simp [Fin.sum_univ_two, Fin.sum_univ_one, h0bc, ha0c, hab0, h121, h211, c0, c1, c2, c3, c4, c5]
  have h212 : spiderCat ![2, 1, 2] = 176 := by
    have : ![2, 1, 2] = ![2, 2, 1] ∘ Equiv.swap (1 : Fin 3) 2 := by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
    rw [this, spiderCat_perm, h221]
  have h122 : spiderCat ![1, 2, 2] = 176 := by
    have : ![1, 2, 2] = ![2, 2, 1] ∘ Equiv.swap (0 : Fin 3) 2 := by ext i; fin_cases i <;> simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply]
    rw [this, spiderCat_perm, h221]
  have h222 : spiderCat ![2, 2, 2] = 662 := by
    rw [spiderCat_triple]
    simp [Fin.sum_univ_two, h0bc, ha0c, hab0, h122, h212, h221, c0, c1, c2, c3, c4, c5]
  exact ⟨h111, h211, h221, h222⟩

/-! ### Section 5: Maximal tubings of finite connected graphs, paths, and spiders -/

section Tubings

private lemma connected_of_iso {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (e : G ≃g H) (h : G.Connected) : H.Connected := by
  haveI : Nonempty B := h.nonempty.map e
  refine ⟨fun a b => ?_⟩
  rcases h.preconnected (e.symm a) (e.symm b) with ⟨p⟩
  exact ⟨(p.map e.toHom).copy (e.apply_symm_apply a) (e.apply_symm_apply b)⟩

open Classical

variable {V W : Type*} [Fintype V] [Fintype W]

private def IsSubTubing (G : SimpleGraph V) (s : Finset V) (T : Finset (Finset V)) : Prop :=
  (∀ t ∈ T, t.Nonempty ∧ t ⊂ s ∧ (G.induce (t : Set V)).Connected) ∧
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, TubesCompatible G t₁ t₂)

private def IsMaxSubTubing (G : SimpleGraph V) (s : Finset V) (T : Finset (Finset V)) : Prop :=
  IsSubTubing G s T ∧ ∀ T', IsSubTubing G s T' → T ⊆ T' → T' = T

private lemma isTubing_iff_isSubTubing_univ (G : SimpleGraph V) (T : Finset (Finset V)) :
    IsTubing G T ↔ IsSubTubing G Finset.univ T := by
  simp only [IsTubing, IsSubTubing, Finset.ssubset_univ_iff]

private lemma isMaxTubing_iff_isMaxSubTubing_univ (G : SimpleGraph V) (T : Finset (Finset V)) :
    IsMaxTubing G T ↔ IsMaxSubTubing G Finset.univ T := by
  simp only [IsMaxTubing, IsMaxSubTubing, isTubing_iff_isSubTubing_univ]

private noncomputable def compOf (G : SimpleGraph V) (s : Finset V) (u : V) : Finset V :=
  if hu : u ∈ s then
    s.filter (fun v => ∃ hv : v ∈ s, (G.induce (s : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
  else ∅

private lemma mem_compOf_iff {G : SimpleGraph V} {s : Finset V} {u v : V} (hu : u ∈ s) :
    v ∈ compOf G s u ↔ ∃ hv : v ∈ s, (G.induce (s : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [compOf, dif_pos hu, Finset.mem_filter]
  constructor
  · exact fun ⟨_, h⟩ => h
  · exact fun ⟨hv, hr⟩ => ⟨hv, hv, hr⟩

private lemma mem_compOf_self {G : SimpleGraph V} {s : Finset V} {u : V} (hu : u ∈ s) :
    u ∈ compOf G s u :=
  (mem_compOf_iff hu).mpr ⟨hu, SimpleGraph.Reachable.refl _⟩

private lemma compOf_subset {G : SimpleGraph V} {s : Finset V} {u : V} :
    compOf G s u ⊆ s := by
  intro v hv
  by_cases hu : u ∈ s
  · exact ((mem_compOf_iff hu).mp hv).1
  · simp [compOf, hu] at hv

private lemma compOf_eq_of_mem {G : SimpleGraph V} {s : Finset V} {u v : V}
    (hu : u ∈ s) (hv : v ∈ compOf G s u) :
    compOf G s v = compOf G s u := by
  rcases (mem_compOf_iff hu).mp hv with ⟨hvs, hreach⟩
  ext w
  rw [mem_compOf_iff hvs, mem_compOf_iff hu]
  constructor
  · rintro ⟨hw, hr⟩; exact ⟨hw, hreach.trans hr⟩
  · rintro ⟨hw, hr⟩; exact ⟨hw, hreach.symm.trans hr⟩

private lemma compOf_connected {G : SimpleGraph V} {s : Finset V} {u : V} (hu : u ∈ s) :
    (G.induce (compOf G s u : Set V)).Connected := by
  haveI : Nonempty (compOf G s u : Set V) := ⟨⟨u, mem_compOf_self hu⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  have hlift : ∀ {x y : (s : Set V)} (p : (G.induce (s : Set V)).Walk x y)
      (hx : x.1 ∈ compOf G s u),
      ∃ (hy : y.1 ∈ compOf G s u),
        (G.induce (compOf G s u : Set V)).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y p
    induction p with
    | nil =>
      intro hx; exact ⟨hx, SimpleGraph.Reachable.refl _⟩
    | @cons x y z hadj p ih =>
      intro hx
      rcases (mem_compOf_iff hu).mp hx with ⟨_, hrx⟩
      have hy : y.1 ∈ compOf G s u :=
        (mem_compOf_iff hu).mpr ⟨y.2, hrx.trans (SimpleGraph.Adj.reachable hadj)⟩
      rcases ih hy with ⟨hz, hrz⟩
      have hxy : (G.induce (compOf G s u : Set V)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := hadj
      exact ⟨hz, (SimpleGraph.Adj.reachable hxy).trans hrz⟩
  rcases (mem_compOf_iff hu).mp ha with ⟨has, hra⟩
  rcases (mem_compOf_iff hu).mp hb with ⟨hbs, hrb⟩
  rcases (hra.symm.trans hrb) with ⟨p⟩
  rcases hlift p ha with ⟨_, hr⟩
  exact hr

private lemma subset_compOf_of_connected {G : SimpleGraph V} {s t : Finset V} {u : V}
    (hts : t ⊆ s) (hu : u ∈ t) (hc : (G.induce (t : Set V)).Connected) :
    t ⊆ compOf G s u := by
  intro v hv
  rw [mem_compOf_iff (hts hu)]
  refine ⟨hts hv, ?_⟩
  rcases hc ⟨u, hu⟩ ⟨v, hv⟩ with ⟨p⟩
  let φ : G.induce (t : Set V) →g G.induce (s : Set V) :=
    ⟨fun x => ⟨x.1, hts x.2⟩, fun h => h⟩
  exact ⟨p.map φ⟩

private lemma compOf_disjoint_nonadj_of_ne {G : SimpleGraph V} {s : Finset V} {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) (hne : compOf G s u ≠ compOf G s v) :
    Disjoint (compOf G s u) (compOf G s v) ∧
      ∀ x ∈ compOf G s u, ∀ y ∈ compOf G s v, ¬ G.Adj x y := by
  constructor
  · rw [Finset.disjoint_left]
    intro x hxu hxv
    exact hne ((compOf_eq_of_mem hu hxu).symm.trans (compOf_eq_of_mem hv hxv))
  · intro x hxu y hyv hadj
    rcases (mem_compOf_iff hu).mp hxu with ⟨hxs, hrx⟩
    rcases (mem_compOf_iff hv).mp hyv with ⟨hys, hry⟩
    have hreach : (G.induce (s : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
      hrx.trans ((SimpleGraph.Adj.reachable (show (G.induce (s : Set V)).Adj ⟨x, hxs⟩ ⟨y, hys⟩ from hadj)).trans hry.symm)
    have hmem : v ∈ compOf G s u := (mem_compOf_iff hu).mpr ⟨hv, hreach⟩
    exact hne (compOf_eq_of_mem hu hmem).symm

private noncomputable def subComps (G : SimpleGraph V) (s : Finset V) : Finset (Finset V) :=
  s.image (compOf G s)

private lemma mem_subComps_props {G : SimpleGraph V} {s c : Finset V} (hc : c ∈ subComps G s) :
    c.Nonempty ∧ c ⊆ s ∧ (G.induce (c : Set V)).Connected := by
  rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
  exact ⟨⟨u, mem_compOf_self hu⟩, compOf_subset, compOf_connected hu⟩

private lemma subComps_disjoint_nonadj {G : SimpleGraph V} {s c₁ c₂ : Finset V}
    (h1 : c₁ ∈ subComps G s) (h2 : c₂ ∈ subComps G s) (hne : c₁ ≠ c₂) :
    Disjoint c₁ c₂ ∧ ∀ x ∈ c₁, ∀ y ∈ c₂, ¬ G.Adj x y := by
  rcases Finset.mem_image.mp h1 with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
  exact compOf_disjoint_nonadj_of_ne hu hv hne

private lemma exists_unique_comp_superset {G : SimpleGraph V} {s t : Finset V}
    (ht_ne : t.Nonempty) (hts : t ⊆ s) (htc : (G.induce (t : Set V)).Connected) :
    ∃! c, c ∈ subComps G s ∧ t ⊆ c := by
  rcases ht_ne with ⟨u, hu⟩
  refine ⟨compOf G s u, ⟨Finset.mem_image_of_mem _ (hts hu), subset_compOf_of_connected hts hu htc⟩, ?_⟩
  rintro c ⟨hc, htc'⟩
  by_contra hne
  have hdisj := (subComps_disjoint_nonadj hc (Finset.mem_image_of_mem _ (hts hu)) hne).1
  exact Finset.disjoint_left.mp hdisj (htc' hu) (mem_compOf_self (hts hu))

private lemma exists_adj_to_removed {G : SimpleGraph V} {s c : Finset V} {r : V}
    (hs : (G.induce (s : Set V)).Connected) (hr : r ∈ s)
    (hc : c ∈ subComps G (s.erase r)) :
    ∃ u ∈ c, G.Adj u r := by
  rcases Finset.mem_image.mp hc with ⟨w, hw, rfl⟩
  have hws : w ∈ s := Finset.mem_of_mem_erase hw
  rcases hs ⟨w, hws⟩ ⟨r, hr⟩ with ⟨p⟩
  have hstep : ∀ {x y : (s : Set V)} (q : (G.induce (s : Set V)).Walk x y),
      x.1 ∈ compOf G (s.erase r) w → y.1 ∉ compOf G (s.erase r) w →
      ∃ u ∈ compOf G (s.erase r) w, G.Adj u r := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx hy
    | @cons x y z hadj q ih =>
      intro hx hz
      by_cases hy : y.1 ∈ compOf G (s.erase r) w
      · exact ih hy hz
      · by_cases hyr : y.1 = r
        · exact ⟨x.1, hx, hyr ▸ hadj⟩
        · exfalso; apply hy
          have hxe : x.1 ∈ s.erase r := compOf_subset hx
          have hye : y.1 ∈ s.erase r := Finset.mem_erase.mpr ⟨hyr, y.2⟩
          rcases (mem_compOf_iff hw).mp hx with ⟨_, hrx⟩
          exact (mem_compOf_iff hw).mpr ⟨hye,
            hrx.trans (SimpleGraph.Adj.reachable (show (G.induce (s.erase r : Set V)).Adj ⟨x.1, hxe⟩ ⟨y.1, hye⟩ from hadj))⟩
  have hrnot : r ∉ compOf G (s.erase r) w := fun h =>
    (Finset.mem_erase.mp (compOf_subset h)).1 rfl
  exact hstep p (mem_compOf_self hw) hrnot

private lemma maxSubTubing_exists_unique_root {G : SimpleGraph V} {s : Finset V}
    {T : Finset (Finset V)} (hs_ne : s.Nonempty) (hs_card : 2 ≤ s.card)
    (hs_conn : (G.induce (s : Set V)).Connected) (hT : IsMaxSubTubing G s T) :
    ∃! r, r ∈ s ∧ ∀ t ∈ T, r ∉ t := by
  let R : Finset V := s.filter (fun v => ∀ t ∈ T, v ∉ t)
  -- First show R is nonempty
  have hR_ne : R.Nonempty := by
    by_contra hR_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hR_empty
    have hcov : ∀ v ∈ s, ∃ t ∈ T, v ∈ t := by
      intro v hv
      by_contra hno; push Not at hno
      have : v ∈ R := Finset.mem_filter.mpr ⟨hv, hno⟩
      rw [hR_empty] at this; exact Finset.notMem_empty v this
    -- Pick a tube in T of maximum cardinality
    have hT_ne : T.Nonempty := by
      rcases hs_ne with ⟨v, hv⟩
      rcases hcov v hv with ⟨t, ht, _⟩
      exact ⟨t, ht⟩
    obtain ⟨m, hmT, hm_max⟩ := T.exists_max_image Finset.card hT_ne
    have ⟨hm_ne, hm_ss, _⟩ := hT.1.1 m hmT
    rcases hm_ne with ⟨u₀, hu₀⟩
    rcases Finset.exists_of_ssubset hm_ss with ⟨v₀, hv₀s, hv₀m⟩
    rcases hs_conn ⟨u₀, hm_ss.1 hu₀⟩ ⟨v₀, hv₀s⟩ with ⟨p⟩
    have hleave : ∀ {x y : (s : Set V)} (q : (G.induce (s : Set V)).Walk x y),
        x.1 ∈ m → y.1 ∉ m → ∃ u ∈ m, ∃ w ∈ s, w ∉ m ∧ G.Adj u w := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact absurd hx hy
      | @cons x y z hadj q ih =>
        intro hx hz
        by_cases hy : y.1 ∈ m
        · exact ih hy hz
        · exact ⟨x.1, hx, y.1, y.2, hy, hadj⟩
    rcases hleave p hu₀ hv₀m with ⟨u, hum, w, hws, hwm, hadj⟩
    rcases hcov w hws with ⟨t, htT, hwt⟩
    -- m and t cannot be nested (if t ⊆ m then w ∈ m; if m ⊆ t then by maximality of |m|, t = m, so w ∈ m)
    -- and cannot be disjoint non-adjacent (since G.Adj u w)!
    rcases hT.1.2 m hmT t htT with hmt | htm | ⟨_, hna⟩
    · have : m = t := Finset.eq_of_subset_of_card_le hmt (hm_max t htT)
      exact hwm (this.symm ▸ hwt)
    · exact hwm (htm hwt)
    · exact hna u hum w hwt hadj
  -- Next show any two elements of R are equal
  have hR_uniq : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂
    by_contra hne
    have hr₁s : r₁ ∈ s := (Finset.mem_filter.mp hr₁).1
    have hr₁not : ∀ t ∈ T, r₁ ∉ t := (Finset.mem_filter.mp hr₁).2
    have hr₂s : r₂ ∈ s := (Finset.mem_filter.mp hr₂).1
    have hr₂not : ∀ t ∈ T, r₂ ∉ t := (Finset.mem_filter.mp hr₂).2
    have hr₂e : r₂ ∈ s.erase r₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hr₂s⟩
    let c := compOf G (s.erase r₁) r₂
    have hc_not : c ∉ T := fun h => hr₂not c h (mem_compOf_self hr₂e)
    have hc_sub : IsSubTubing G s (insert c T) := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htT
        · refine ⟨⟨r₂, mem_compOf_self hr₂e⟩, ?_, compOf_connected hr₂e⟩
          exact Finset.ssubset_iff_subset_ne.mpr
            ⟨compOf_subset.trans (Finset.erase_subset _ _),
             fun h => (Finset.mem_erase.mp (compOf_subset (h ▸ hr₁s))).1 rfl⟩
        · exact hT.1.1 t htT
      · have hcompat : ∀ t ∈ T, TubesCompatible G c t := by
          intro t htT
          have ⟨ht_ne, ht_ss, ht_c⟩ := hT.1.1 t htT
          have ht_er : t ⊆ s.erase r₁ := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hr₁not t htT (h ▸ hx), ht_ss.1 hx⟩
          rcases ht_ne with ⟨v, hv⟩
          have ht_in : t ⊆ compOf G (s.erase r₁) v := subset_compOf_of_connected ht_er hv ht_c
          by_cases heq : compOf G (s.erase r₁) v = c
          · exact Or.inr (Or.inl (heq ▸ ht_in))
          · have ⟨hd, hna⟩ := compOf_disjoint_nonadj_of_ne hr₂e (ht_er hv) (Ne.symm heq)
            exact Or.inr (Or.inr ⟨hd.mono_right ht_in,
              fun x hx y hy => hna x hx y (ht_in hy)⟩)
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_insert.mp ht₁ with rfl | h1
        · rcases Finset.mem_insert.mp ht₂ with rfl | h2
          · exact Or.inl Finset.Subset.rfl
          · exact hcompat t₂ h2
        · rcases Finset.mem_insert.mp ht₂ with rfl | h2
          · rcases hcompat t₁ h1 with h | h | ⟨hd, hna⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨hd.symm, fun x hx y hy hadj => hna y hy x hx hadj.symm⟩)
          · exact hT.1.2 t₁ h1 t₂ h2
    have heq := hT.2 (insert c T) hc_sub (Finset.subset_insert c T)
    exact hc_not (heq ▸ Finset.mem_insert_self c T)
  rcases hR_ne with ⟨r, hr⟩
  exact ⟨r, Finset.mem_filter.mp hr, fun r' hr' => hR_uniq r' (Finset.mem_filter.mpr hr') r hr⟩

private noncomputable def maxSubTubingEquiv {G : SimpleGraph V} {s : Finset V}
    (hs_ne : s.Nonempty) (hs_card : 2 ≤ s.card) (hs_conn : (G.induce (s : Set V)).Connected) :
    { T : Finset (Finset V) // IsMaxSubTubing G s T } ≃
      Σ r : s, ∀ c : subComps G (s.erase r.1),
        { U : Finset (Finset V) // IsMaxSubTubing G c.1 U } :=
  let getRoot (T : { T : Finset (Finset V) // IsMaxSubTubing G s T }) : s :=
    let hex := maxSubTubing_exists_unique_root hs_ne hs_card hs_conn T.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1.1⟩
  have hroot_spec : ∀ T, (∀ t ∈ T.1, (getRoot T).1 ∉ t) ∧
      (∀ r' ∈ s, (∀ t ∈ T.1, r' ∉ t) → r' = (getRoot T).1) := fun T => by
    have h := Classical.choose_spec (maxSubTubing_exists_unique_root hs_ne hs_card hs_conn T.2)
    exact ⟨h.1.2, fun r' hr' hnt => h.2 r' ⟨hr', hnt⟩⟩
  { toFun := fun T =>
      let r := getRoot T
      ⟨r, fun c =>
        ⟨T.1.filter (fun t => t ⊂ c.1), by
          have ⟨hc_ne, hc_er, hc_conn⟩ := mem_subComps_props c.2
          have hc_ss : c.1 ⊂ s := Finset.ssubset_iff_subset_ne.mpr
            ⟨hc_er.trans (Finset.erase_subset _ _),
             fun h => (Finset.mem_erase.mp (hc_er (by rw [h]; exact r.2))).1 rfl⟩
          -- First note every t ∈ T.1 lies in a unique component of s.erase r.1
          have ht_in_comp : ∀ t ∈ T.1, ∃ c' ∈ subComps G (s.erase r.1), t ⊆ c' := by
            intro t htT
            have ⟨ht_ne, ht_ss, ht_c⟩ := T.2.1.1 t htT
            have ht_er : t ⊆ s.erase r.1 := fun x hx =>
              Finset.mem_erase.mpr ⟨fun h => (hroot_spec T).1 t htT (h ▸ hx), ht_ss.1 hx⟩
            rcases exists_unique_comp_superset ht_ne ht_er ht_c with ⟨c', ⟨hc', htc'⟩, _⟩
            exact ⟨c', hc', htc'⟩
          -- Helper: any subset t of c.1 that is connected and nonempty is compatible with every t' ∈ T.1 \ U_c
          have hcompat_outside : ∀ (t : Finset V), t ⊆ c.1 → ∀ t' ∈ T.1, ¬ t' ⊂ c.1 →
              TubesCompatible G t t' := by
            intro t htc t' ht' hnot
            rcases ht_in_comp t' ht' with ⟨c', hc', ht'c'⟩
            by_cases heq : c' = c.1
            · subst heq
              have : t' = c.1 := by
                by_contra hne'
                exact hnot (Finset.ssubset_iff_subset_ne.mpr ⟨ht'c', hne'⟩)
              exact Or.inl (this ▸ htc)
            · have ⟨hd, hna⟩ := subComps_disjoint_nonadj c.2 hc' (Ne.symm heq)
              exact Or.inr (Or.inr ⟨hd.mono htc ht'c',
                fun x hx y hy => hna x (htc hx) y (ht'c' hy)⟩)
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htT, htss⟩
            exact ⟨(T.2.1.1 t htT).1, htss, (T.2.1.1 t htT).2.2⟩
          · intro t₁ h1 t₂ h2
            exact T.2.1.2 t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1
          · intro U' hU' hsub
            -- Show U' ∪ T.1 is a tubing of s
            have hUT : IsSubTubing G s (U' ∪ T.1) := by
              refine ⟨?_, ?_⟩
              · intro t ht
                rcases Finset.mem_union.mp ht with htU | htT
                · have ⟨hne, hss, hconn⟩ := hU'.1 t htU
                  exact ⟨hne, hss.trans hc_ss, hconn⟩
                · exact T.2.1.1 t htT
              · intro t₁ h1 t₂ h2
                rcases Finset.mem_union.mp h1 with hu1 | ht1 <;>
                rcases Finset.mem_union.mp h2 with hu2 | ht2
                · exact hU'.2 t₁ hu1 t₂ hu2
                · by_cases hss : t₂ ⊂ c.1
                  · exact hU'.2 t₁ hu1 t₂ (hsub (Finset.mem_filter.mpr ⟨ht2, hss⟩))
                  · exact hcompat_outside t₁ (hU'.1 t₁ hu1).2.1.1 t₂ ht2 hss
                · by_cases hss : t₁ ⊂ c.1
                  · exact hU'.2 t₁ (hsub (Finset.mem_filter.mpr ⟨ht1, hss⟩)) t₂ hu2
                  · rcases hcompat_outside t₂ (hU'.1 t₂ hu2).2.1.1 t₁ ht1 hss with h | h | ⟨hd, hna⟩
                    · exact Or.inr (Or.inl h)
                    · exact Or.inl h
                    · exact Or.inr (Or.inr ⟨hd.symm, fun x hx y hy hadj => hna y hy x hx hadj.symm⟩)
                · exact T.2.1.2 t₁ ht1 t₂ ht2
            have heq := T.2.2 (U' ∪ T.1) hUT Finset.subset_union_right
            refine Finset.Subset.antisymm (fun t htU => ?_) hsub
            have htT : t ∈ T.1 := by
              rw [← heq]; exact Finset.mem_union_left _ htU
            exact Finset.mem_filter.mpr ⟨htT, (hU'.1 t htU).2.1⟩⟩⟩
    invFun := fun ⟨r, U⟩ =>
      let Cs := subComps G (s.erase r.1)
      let T : Finset (Finset V) := Cs ∪ Cs.attach.biUnion (fun c => (U c).1)
      ⟨T, by
        have hT_sub : IsSubTubing G s T := by
          refine ⟨?_, ?_⟩
          · intro t ht
            rcases Finset.mem_union.mp ht with hc | hb
            · have ⟨hne, her, hconn⟩ := mem_subComps_props hc
              exact ⟨hne, Finset.ssubset_iff_subset_ne.mpr
                ⟨her.trans (Finset.erase_subset _ _),
                 fun h => (Finset.mem_erase.mp (her (by rw [h]; exact r.2))).1 rfl⟩, hconn⟩
            · rcases Finset.mem_biUnion.mp hb with ⟨c, _, htU⟩
              have ⟨_, her, _⟩ := mem_subComps_props c.2
              have ⟨hne, hss, hconn⟩ := (U c).2.1.1 t htU
              exact ⟨hne, hss.trans (Finset.ssubset_iff_subset_ne.mpr
                ⟨her.trans (Finset.erase_subset _ _),
                 fun h => (Finset.mem_erase.mp (her (by rw [h]; exact r.2))).1 rfl⟩), hconn⟩
          · have hcomp_of : ∀ t ∈ T, ∃ c : Cs, t ⊆ c.1 ∧ (t = c.1 ∨ t ∈ (U c).1) := by
              intro t ht
              rcases Finset.mem_union.mp ht with hc | hb
              · exact ⟨⟨t, hc⟩, Finset.Subset.rfl, Or.inl rfl⟩
              · rcases Finset.mem_biUnion.mp hb with ⟨c, _, htU⟩
                exact ⟨c, ((U c).2.1.1 t htU).2.1.1, Or.inr htU⟩
            intro t₁ h1 t₂ h2
            rcases hcomp_of t₁ h1 with ⟨c₁, hs1, hcase1⟩
            rcases hcomp_of t₂ h2 with ⟨c₂, hs2, hcase2⟩
            by_cases heq : c₁ = c₂
            · subst heq
              rcases hcase1 with rfl | hu1
              · exact Or.inr (Or.inl hs2)
              · rcases hcase2 with rfl | hu2
                · exact Or.inl hs1
                · exact (U c₁).2.1.2 t₁ hu1 t₂ hu2
            · have ⟨hd, hna⟩ := subComps_disjoint_nonadj c₁.2 c₂.2 (fun h => heq (Subtype.ext h))
              exact Or.inr (Or.inr ⟨hd.mono hs1 hs2,
                fun x hx y hy => hna x (hs1 hx) y (hs2 hy)⟩)
        refine ⟨hT_sub, fun T' hT' hsub => ?_⟩
        refine Finset.Subset.antisymm (fun t ht' => ?_) hsub
        have ⟨ht_ne, ht_ss, ht_conn⟩ := hT'.1 t ht'
        -- Show r.1 ∉ t
        have hrnot : r.1 ∉ t := by
          intro hrt
          rcases Finset.exists_of_ssubset ht_ss with ⟨v, hvs, hvt⟩
          have hvr : v ≠ r.1 := fun h => hvt (h ▸ hrt)
          have hve : v ∈ s.erase r.1 := Finset.mem_erase.mpr ⟨hvr, hvs⟩
          let c := compOf G (s.erase r.1) v
          have hc_mem : c ∈ Cs := Finset.mem_image_of_mem _ hve
          have hc_T' : c ∈ T' := hsub (Finset.mem_union_left _ hc_mem)
          rcases hT'.2 t ht' c hc_T' with htc | hct | ⟨_, hna⟩
          · exact (Finset.mem_erase.mp (compOf_subset (htc hrt))).1 rfl
          · exact hvt (hct (mem_compOf_self hve))
          · rcases exists_adj_to_removed hs_conn r.2 hc_mem with ⟨u, hu, hadj⟩
            exact hna r.1 hrt u hu hadj.symm
        have ht_er : t ⊆ s.erase r.1 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hrnot (h ▸ hx), ht_ss.1 hx⟩
        rcases exists_unique_comp_superset ht_ne ht_er ht_conn with ⟨c, ⟨hc, htc⟩, _⟩
        by_cases heq : t = c
        · subst heq; exact Finset.mem_union_left _ hc
        · have htss : t ⊂ c := Finset.ssubset_iff_subset_ne.mpr ⟨htc, heq⟩
          have hins : IsSubTubing G c (insert t (U ⟨c, hc⟩).1) := by
            refine ⟨?_, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxU
              · exact ⟨ht_ne, htss, ht_conn⟩
              · exact (U ⟨c, hc⟩).2.1.1 x hxU
            · intro x hx y hy
              have hxT' : x ∈ T' := by
                rcases Finset.mem_insert.mp hx with rfl | hxU
                · exact ht'
                · exact hsub (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, hxU⟩))
              have hyT' : y ∈ T' := by
                rcases Finset.mem_insert.mp hy with rfl | hyU
                · exact ht'
                · exact hsub (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, hyU⟩))
              exact hT'.2 x hxT' y hyT'
          have hmem : t ∈ (U ⟨c, hc⟩).1 := by
            have := (U ⟨c, hc⟩).2.2 (insert t (U ⟨c, hc⟩).1) hins (Finset.subset_insert _ _)
            rw [← this]; exact Finset.mem_insert_self _ _
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, hmem⟩)⟩
    left_inv := fun T => by
      apply Subtype.ext
      set r := getRoot T
      set Cs := subComps G (s.erase r.1)
      have hCs_in_T : ∀ c ∈ Cs, c ∈ T.1 := by
        intro c hc
        have ⟨hc_ne, hc_er, hc_conn⟩ := mem_subComps_props hc
        have hc_ss : c ⊂ s := Finset.ssubset_iff_subset_ne.mpr
          ⟨hc_er.trans (Finset.erase_subset _ _),
           fun h => (Finset.mem_erase.mp (hc_er (by rw [h]; exact r.2))).1 rfl⟩
        have hins : IsSubTubing G s (insert c T.1) := by
          refine ⟨?_, ?_⟩
          · intro t ht
            rcases Finset.mem_insert.mp ht with rfl | htT
            · exact ⟨hc_ne, hc_ss, hc_conn⟩
            · exact T.2.1.1 t htT
          · have hcompat : ∀ t ∈ T.1, TubesCompatible G c t := by
              intro t htT
              have ⟨ht_ne, ht_ss, ht_c⟩ := T.2.1.1 t htT
              have ht_er : t ⊆ s.erase r.1 := fun x hx =>
                Finset.mem_erase.mpr ⟨fun h => (hroot_spec T).1 t htT (h ▸ hx), ht_ss.1 hx⟩
              rcases exists_unique_comp_superset ht_ne ht_er ht_c with ⟨c', ⟨hc', htc'⟩, _⟩
              by_cases heq : c' = c
              · exact Or.inr (Or.inl (heq ▸ htc'))
              · have ⟨hd, hna⟩ := subComps_disjoint_nonadj hc hc' (Ne.symm heq)
                exact Or.inr (Or.inr ⟨hd.mono_right htc',
                  fun x hx y hy => hna x hx y (htc' hy)⟩)
            intro t₁ h1 t₂ h2
            rcases Finset.mem_insert.mp h1 with rfl | ht1 <;>
            rcases Finset.mem_insert.mp h2 with rfl | ht2
            · exact Or.inl Finset.Subset.rfl
            · exact hcompat t₂ ht2
            · rcases hcompat t₁ ht1 with h | h | ⟨hd, hna⟩
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr ⟨hd.symm, fun x hx y hy hadj => hna y hy x hx hadj.symm⟩)
            · exact T.2.1.2 t₁ ht1 t₂ ht2
        have heq := T.2.2 (insert c T.1) hins (Finset.subset_insert _ _)
        rw [← heq]; exact Finset.mem_insert_self _ _
      ext t
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_filter]
      constructor
      · rintro (hc | ⟨c, htT, _⟩)
        · exact hCs_in_T t hc
        · exact htT
      · intro htT
        have ⟨ht_ne, ht_ss, ht_c⟩ := T.2.1.1 t htT
        have ht_er : t ⊆ s.erase r.1 := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => (hroot_spec T).1 t htT (h ▸ hx), ht_ss.1 hx⟩
        rcases exists_unique_comp_superset ht_ne ht_er ht_c with ⟨c, ⟨hc, htc⟩, _⟩
        by_cases heq : t = c
        · exact Or.inl (heq ▸ hc)
        · exact Or.inr ⟨⟨c, hc⟩, htT, Finset.ssubset_iff_subset_ne.mpr ⟨htc, heq⟩⟩
    right_inv := fun ⟨r, U⟩ => by
      let Cs := subComps G (s.erase r.1)
      let T : Finset (Finset V) := Cs ∪ Cs.attach.biUnion (fun c => (U c).1)
      have hr_not : ∀ t ∈ T, r.1 ∉ t := by
        intro t ht hrt
        rcases Finset.mem_union.mp ht with hc | hb
        · exact (Finset.mem_erase.mp ((mem_subComps_props hc).2.1 hrt)).1 rfl
        · rcases Finset.mem_biUnion.mp hb with ⟨c, _, htU⟩
          have htc : t ⊆ c.1 := ((U c).2.1.1 t htU).2.1.1
          exact (Finset.mem_erase.mp ((mem_subComps_props c.2).2.1 (htc hrt))).1 rfl
      have hr_eq : ∀ (T' : { T : Finset (Finset V) // IsMaxSubTubing G s T }),
          T'.1 = T → getRoot T' = r := by
        intro T' hT'
        exact Subtype.ext (((hroot_spec T').2 r.1 r.2 (hT' ▸ hr_not)).symm)
      refine Sigma.ext (hr_eq _ rfl) ?_
      have hheq : ∀ (r' : s) (hr' : r' = r)
          (f : ∀ c : subComps G (s.erase r'.1), { U : Finset (Finset V) // IsMaxSubTubing G c.1 U }),
          (∀ c : subComps G (s.erase r.1),
            (f ⟨c.1, hr' ▸ c.2⟩).1 = (U c).1) →
          HEq f U := by
        rintro _ rfl f hf
        exact heq_of_eq (funext fun c => Subtype.ext (hf c))
      refine hheq _ (hr_eq _ rfl) _ fun c => ?_
      ext t
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
        true_and]
      constructor
      · rintro ⟨hc' | ⟨c', htU⟩, htss⟩
        · by_cases heq : t = c.1
          · exact absurd (heq ▸ htss) (lt_irrefl _)
          · exfalso
            have ⟨hd, _⟩ := subComps_disjoint_nonadj hc' c.2 heq
            rcases (mem_subComps_props hc').1 with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hd hx (htss.1 hx)
        · by_cases heq : c' = c
          · subst heq; exact htU
          · exfalso
            have ⟨hd, _⟩ := subComps_disjoint_nonadj c'.2 c.2 (fun h => heq (Subtype.ext h))
            rcases ((U c').2.1.1 t htU).1 with ⟨x, hx⟩
            exact Finset.disjoint_left.mp hd (((U c').2.1.1 t htU).2.1.1 hx) (htss.1 hx)
      · intro htU
        exact ⟨Or.inr ⟨c, htU⟩, ((U c).2.1.1 t htU).2.1⟩ }

private lemma maxSubTubing_card_eq {G : SimpleGraph V} {s : Finset V}
    (hs_ne : s.Nonempty) (hs_conn : (G.induce (s : Set V)).Connected) :
    ∀ T : Finset (Finset V), IsMaxSubTubing G s T → T.card = s.card - 1 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    intro T hT
    by_cases h1 : s.card ≤ 1
    · have hempty : T = ∅ := by
        by_contra hne
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨t, ht⟩
        have ⟨ht_ne, ht_ss, _⟩ := hT.1.1 t ht
        have := Finset.card_lt_card ht_ss
        have := ht_ne.card_pos
        omega
      rw [hempty, Finset.card_empty]; omega
    · push Not at h1
      let he := maxSubTubingEquiv hs_ne h1 hs_conn
      let x := he ⟨T, hT⟩
      have hback : (he.symm x).1 = T := congrArg Subtype.val (he.left_inv ⟨T, hT⟩)
      rw [← hback]
      let r := x.1
      let U := x.2
      let Cs := subComps G (s.erase r.1)
      have hval : (he.symm x).1 = Cs ∪ Cs.attach.biUnion (fun c => (U c).1) := by
        simp only [he, maxSubTubingEquiv, Equiv.coe_fn_symm_mk, Cs, r, U]
      rw [hval, ← hn]
      have hdisj1 : Disjoint Cs (Cs.attach.biUnion (fun c => (U c).1)) := by
        rw [Finset.disjoint_left]
        intro t htC htB
        rcases Finset.mem_biUnion.mp htB with ⟨c, _, htU⟩
        have htss : t ⊂ c.1 := ((U c).2.1.1 t htU).2.1
        by_cases heq : t = c.1
        · exact absurd (heq ▸ htss) (lt_irrefl _)
        · have ⟨hd, _⟩ := subComps_disjoint_nonadj htC c.2 heq
          rcases (mem_subComps_props htC).1 with ⟨v, hv⟩
          exact Finset.disjoint_left.mp hd hv (htss.1 hv)
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion]
      · have hsum_U : ∑ c ∈ Cs.attach, (U c).1.card = ∑ c ∈ Cs, (c.card - 1) := by
          rw [← Finset.sum_attach Cs (fun c => c.card - 1)]
          refine Finset.sum_congr rfl fun c _ => ?_
          have ⟨hc_ne, hc_er, hc_conn⟩ := mem_subComps_props c.2
          have hlt : c.1.card < n := by
            rw [← hn]
            exact lt_of_le_of_lt (Finset.card_le_card hc_er) (Finset.card_erase_lt_of_mem r.2)
          exact ih c.1.card hlt hc_ne hc_conn rfl (U c).1 (U c).2
        rw [hsum_U]
        have hpart_card : ∑ c ∈ Cs, c.card = (s.erase r.1).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext v
            simp only [Finset.mem_biUnion, Cs]
            constructor
            · rintro ⟨c, hc, hv⟩; exact (mem_subComps_props hc).2.1 hv
            · intro hv; exact ⟨compOf G (s.erase r.1) v, Finset.mem_image_of_mem _ hv, mem_compOf_self hv⟩
          · intro c₁ h1 c₂ h2 hne
            exact (subComps_disjoint_nonadj h1 h2 hne).1
        have hpos : ∀ c ∈ Cs, 1 ≤ c.card := fun c hc => (mem_subComps_props hc).1.card_pos
        have hadd : Cs.card + ∑ c ∈ Cs, (c.card - 1) = ∑ c ∈ Cs, c.card := by
          rw [show Cs.card = ∑ _ ∈ Cs, 1 by simp, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c hc => by have := hpos c hc; omega
        rw [hadd, hpart_card, Finset.card_erase_of_mem r.2]
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht1 ht2
        have ⟨hd, _⟩ := subComps_disjoint_nonadj c₁.2 c₂.2 (fun h => hne (Subtype.ext h))
        rcases ((U c₁).2.1.1 t ht1).1 with ⟨v, hv⟩
        exact Finset.disjoint_left.mp hd (((U c₁).2.1.1 t ht1).2.1.1 hv) (((U c₂).2.1.1 t ht2).2.1.1 hv)

private lemma maxSubTubing_card_eq_sum {G : SimpleGraph V} {s : Finset V}
    (hs_ne : s.Nonempty) (hs_card : 2 ≤ s.card) (hs_conn : (G.induce (s : Set V)).Connected) :
    Nat.card { T : Finset (Finset V) // IsMaxSubTubing G s T } =
      ∑ r ∈ s, ∏ c ∈ subComps G (s.erase r),
        Nat.card { U : Finset (Finset V) // IsMaxSubTubing G c U } := by
  rw [Nat.card_congr (maxSubTubingEquiv hs_ne hs_card hs_conn)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_pi]
  rw [← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.prod_coe_sort (subComps G (s.erase r.1))]

private lemma maxSubTubing_card_of_card_one {G : SimpleGraph V} {s : Finset V}
    (hs : s.card = 1) :
    Nat.card { T : Finset (Finset V) // IsMaxSubTubing G s T } = 1 := by
  have hunique : ∀ T, IsMaxSubTubing G s T ↔ T = ∅ := by
    intro T
    constructor
    · intro hT
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨t, ht⟩
      have ⟨ht_ne, ht_ss, _⟩ := hT.1.1 t ht
      have := Finset.card_lt_card ht_ss
      have := ht_ne.card_pos
      omega
    · rintro rfl
      refine ⟨⟨by simp, by simp⟩, fun T' hT' _ => ?_⟩
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨t, ht⟩
      have ⟨ht_ne, ht_ss, _⟩ := hT'.1 t ht
      have := Finset.card_lt_card ht_ss
      have := ht_ne.card_pos
      omega
  have he : { T : Finset (Finset V) // IsMaxSubTubing G s T } ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨∅, (hunique ∅).mpr rfl⟩
      left_inv := fun ⟨T, hT⟩ => Subtype.ext ((hunique T).mp hT).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr he, Nat.card_unique]

private lemma maxSubTubing_card_congr {G : SimpleGraph V} {H : SimpleGraph W}
    {s : Finset V} {s' : Finset W}
    (e : G.induce (s : Set V) ≃g H.induce (s' : Set W)) :
    Nat.card { T : Finset (Finset V) // IsMaxSubTubing G s T } =
      Nat.card { T : Finset (Finset W) // IsMaxSubTubing H s' T } := by
  let fV : (s : Set V) ↪ W := ⟨fun x => (e x).1, fun a b h => e.injective (Subtype.ext h)⟩
  let fW : (s' : Set W) ↪ V := ⟨fun y => (e.symm y).1, fun a b h => e.symm.injective (Subtype.ext h)⟩
  let liftT (t : Finset V) : Finset W := (s.attach.filter (fun x => x.1 ∈ t)).map fV
  let unliftT (t : Finset W) : Finset V := (s'.attach.filter (fun y => y.1 ∈ t)).map fW
  have hmem_lift : ∀ t w, w ∈ liftT t ↔ ∃ hw : w ∈ s', (e.symm ⟨w, hw⟩).1 ∈ t := by
    intro t w
    constructor
    · intro hw_in
      rw [Finset.mem_map] at hw_in
      rcases hw_in with ⟨x, hx, hxw⟩
      have hxt : x.1 ∈ t := (Finset.mem_filter.mp hx).2
      have hxw' : (e x).1 = w := hxw
      have hw : w ∈ s' := hxw' ▸ (e x).2
      refine ⟨hw, ?_⟩
      have heq : e.symm ⟨w, hw⟩ = x := e.injective (Subtype.ext (by simp [hxw']))
      rw [heq]; exact hxt
    · rintro ⟨hw, ht⟩
      rw [Finset.mem_map]
      exact ⟨e.symm ⟨w, hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ht⟩, by simp [fV]⟩
  have hmem_unlift : ∀ t v, v ∈ unliftT t ↔ ∃ hv : v ∈ s, (e ⟨v, hv⟩).1 ∈ t := by
    intro t v
    constructor
    · intro hv_in
      rw [Finset.mem_map] at hv_in
      rcases hv_in with ⟨y, hy, hyv⟩
      have hyt : y.1 ∈ t := (Finset.mem_filter.mp hy).2
      have hyv' : (e.symm y).1 = v := hyv
      have hv : v ∈ s := hyv' ▸ (e.symm y).2
      refine ⟨hv, ?_⟩
      have heq : e ⟨v, hv⟩ = y := e.symm.injective (Subtype.ext (by simp [hyv']))
      rw [heq]; exact hyt
    · rintro ⟨hv, ht⟩
      rw [Finset.mem_map]
      exact ⟨e ⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ht⟩, by simp [fW]⟩
  have hl_ul : ∀ t ⊆ s', liftT (unliftT t) = t := by
    intro t ht; ext w; rw [hmem_lift]
    constructor
    · rintro ⟨hw, hu⟩; rcases (hmem_unlift t _).mp hu with ⟨_, he'⟩; simpa using he'
    · intro hw; exact ⟨ht hw, (hmem_unlift t _).mpr ⟨(e.symm ⟨w, ht hw⟩).2, by simpa using hw⟩⟩
  have hul_l : ∀ t ⊆ s, unliftT (liftT t) = t := by
    intro t ht; ext v; rw [hmem_unlift]
    constructor
    · rintro ⟨hv, hl⟩; rcases (hmem_lift t _).mp hl with ⟨_, he'⟩; simpa using he'
    · intro hv; exact ⟨ht hv, (hmem_lift t _).mpr ⟨(e ⟨v, ht hv⟩).2, by simpa using hv⟩⟩
  have hsub_lift : ∀ t, liftT t ⊆ s' := fun t w hw => ((hmem_lift t w).mp hw).1
  have hsub_unlift : ∀ t, unliftT t ⊆ s := fun t v hv => ((hmem_unlift t v).mp hv).1
  have hmono_lift : ∀ {t₁ t₂}, t₁ ⊆ t₂ → liftT t₁ ⊆ liftT t₂ := fun h w hw => by
    rcases (hmem_lift _ w).mp hw with ⟨hs', hm⟩; exact (hmem_lift _ w).mpr ⟨hs', h hm⟩
  have hmono_unlift : ∀ {t₁ t₂}, t₁ ⊆ t₂ → unliftT t₁ ⊆ unliftT t₂ := fun h v hv => by
    rcases (hmem_unlift _ v).mp hv with ⟨hs, hm⟩; exact (hmem_unlift _ v).mpr ⟨hs, h hm⟩
  have hpreserve_sub : ∀ T : Finset (Finset V), IsSubTubing G s T → IsSubTubing H s' (T.image liftT) := by
    intro T hT
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
      have ⟨hne, hss, hconn⟩ := hT.1 u hu
      refine ⟨?_, ?_, ?_⟩
      · rcases hne with ⟨v, hv⟩
        exact ⟨(e ⟨v, hss.1 hv⟩).1, (hmem_lift u _).mpr ⟨(e ⟨v, hss.1 hv⟩).2, by simpa using hv⟩⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_lift u, fun heq => ?_⟩
        apply hss.ne
        have := congrArg unliftT heq
        rw [hul_l u hss.1] at this
        ext v; rw [this, hmem_unlift]; exact ⟨fun ⟨hv, _⟩ => hv, fun hv => ⟨hv, (e ⟨v, hv⟩).2⟩⟩
      · let φ : G.induce (u : Set V) ≃g H.induce (liftT u : Set W) :=
          { toFun := fun x => ⟨(e ⟨x.1, hss.1 x.2⟩).1,
              (hmem_lift u _).mpr ⟨(e ⟨x.1, hss.1 x.2⟩).2, by simpa using x.2⟩⟩
            invFun := fun y => ⟨(e.symm ⟨y.1, hsub_lift u y.2⟩).1,
              ((hmem_lift u y.1).mp y.2).2⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun y => Subtype.ext (by simp)
            map_rel_iff' := fun {a b} => e.map_rel_iff (a := ⟨a.1, hss.1 a.2⟩) (b := ⟨b.1, hss.1 b.2⟩) }
        exact connected_of_iso φ hconn
    · intro t₁ h1 t₂ h2
      rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, hu₂, rfl⟩
      rcases hT.2 u₁ hu₁ u₂ hu₂ with h | h | ⟨hd, hna⟩
      · exact Or.inl (hmono_lift h)
      · exact Or.inr (Or.inl (hmono_lift h))
      · refine Or.inr (Or.inr ⟨Finset.disjoint_left.mpr fun w hw1 hw2 => ?_, fun w₁ hw1 w₂ hw2 hadj => ?_⟩)
        · rcases (hmem_lift u₁ w).mp hw1 with ⟨hw, m1⟩
          rcases (hmem_lift u₂ w).mp hw2 with ⟨_, m2⟩
          exact Finset.disjoint_left.mp hd m1 m2
        · rcases (hmem_lift u₁ w₁).mp hw1 with ⟨h1', m1⟩
          rcases (hmem_lift u₂ w₂).mp hw2 with ⟨h2', m2⟩
          have hadj' : G.Adj (e.symm ⟨w₁, h1'⟩).1 (e.symm ⟨w₂, h2'⟩).1 :=
            e.symm.map_rel_iff.mpr hadj
          exact hna _ m1 _ m2 hadj'
  have hpreserve_sub' : ∀ T : Finset (Finset W), IsSubTubing H s' T → IsSubTubing G s (T.image unliftT) := by
    intro T hT
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
      have ⟨hne, hss, hconn⟩ := hT.1 u hu
      refine ⟨?_, ?_, ?_⟩
      · rcases hne with ⟨w, hw⟩
        exact ⟨(e.symm ⟨w, hss.1 hw⟩).1, (hmem_unlift u _).mpr ⟨(e.symm ⟨w, hss.1 hw⟩).2, by simpa using hw⟩⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_unlift u, fun heq => ?_⟩
        apply hss.ne
        have := congrArg liftT heq
        rw [hl_ul u hss.1] at this
        ext w; rw [this, hmem_lift]; exact ⟨fun ⟨hw, _⟩ => hw, fun hw => ⟨hw, (e.symm ⟨w, hw⟩).2⟩⟩
      · let φ : H.induce (u : Set W) ≃g G.induce (unliftT u : Set V) :=
          { toFun := fun y => ⟨(e.symm ⟨y.1, hss.1 y.2⟩).1,
              (hmem_unlift u _).mpr ⟨(e.symm ⟨y.1, hss.1 y.2⟩).2, by simpa using y.2⟩⟩
            invFun := fun x => ⟨(e ⟨x.1, hsub_unlift u x.2⟩).1,
              ((hmem_unlift u x.1).mp x.2).2⟩
            left_inv := fun y => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp)
            map_rel_iff' := fun {a b} => e.symm.map_rel_iff (a := ⟨a.1, hss.1 a.2⟩) (b := ⟨b.1, hss.1 b.2⟩) }
        exact connected_of_iso φ hconn
    · intro t₁ h1 t₂ h2
      rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, hu₂, rfl⟩
      rcases hT.2 u₁ hu₁ u₂ hu₂ with h | h | ⟨hd, hna⟩
      · exact Or.inl (hmono_unlift h)
      · exact Or.inr (Or.inl (hmono_unlift h))
      · refine Or.inr (Or.inr ⟨Finset.disjoint_left.mpr fun v hv1 hv2 => ?_, fun v₁ hv1 v₂ hv2 hadj => ?_⟩)
        · rcases (hmem_unlift u₁ v).mp hv1 with ⟨hv, m1⟩
          rcases (hmem_unlift u₂ v).mp hv2 with ⟨_, m2⟩
          exact Finset.disjoint_left.mp hd m1 m2
        · rcases (hmem_unlift u₁ v₁).mp hv1 with ⟨h1', m1⟩
          rcases (hmem_unlift u₂ v₂).mp hv2 with ⟨h2', m2⟩
          have hadj' : H.Adj (e ⟨v₁, h1'⟩).1 (e ⟨v₂, h2'⟩).1 :=
            e.map_rel_iff.mpr hadj
          exact hna _ m1 _ m2 hadj'
  have himg_l_ul : ∀ T : Finset (Finset W), (∀ t ∈ T, t ⊆ s') → (T.image unliftT).image liftT = T := by
    intro T hT; ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hl_ul u (hT u hu)]
    · intro hw; exact ⟨unliftT w, ⟨w, hw, rfl⟩, hl_ul w (hT w hw)⟩
  have himg_ul_l : ∀ T : Finset (Finset V), (∀ t ∈ T, t ⊆ s) → (T.image liftT).image unliftT = T := by
    intro T hT; ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hul_l u (hT u hu)]
    · intro hv; exact ⟨liftT v, ⟨v, hv, rfl⟩, hul_l v (hT v hv)⟩
  refine Nat.card_congr
    { toFun := fun ⟨T, hT⟩ =>
        ⟨T.image liftT, ⟨hpreserve_sub T hT.1, fun T' hT' hsub => by
          have h1 : T' = (T'.image unliftT).image liftT :=
            (himg_l_ul T' fun t ht => (hT'.1 t ht).2.1.1).symm
          have h2 : T ⊆ T'.image unliftT := by
            intro u hu
            have hmem : liftT u ∈ T' := hsub (Finset.mem_image_of_mem _ hu)
            have := Finset.mem_image_of_mem unliftT hmem
            rwa [hul_l u (hT.1.1 u hu).2.1.1] at this
          rw [h1, hT.2 (T'.image unliftT) (hpreserve_sub' T' hT') h2]⟩⟩
      invFun := fun ⟨T, hT⟩ =>
        ⟨T.image unliftT, ⟨hpreserve_sub' T hT.1, fun T' hT' hsub => by
          have h1 : T' = (T'.image liftT).image unliftT :=
            (himg_ul_l T' fun t ht => (hT'.1 t ht).2.1.1).symm
          have h2 : T ⊆ T'.image liftT := by
            intro u hu
            have hmem : unliftT u ∈ T' := hsub (Finset.mem_image_of_mem _ hu)
            have := Finset.mem_image_of_mem liftT hmem
            rwa [hl_ul u (hT.1.1 u hu).2.1.1] at this
          rw [h1, hT.2 (T'.image liftT) (hpreserve_sub T' hT') h2]⟩⟩
      left_inv := fun ⟨T, hT⟩ => Subtype.ext (himg_ul_l T fun t ht => (hT.1.1 t ht).2.1.1)
      right_inv := fun ⟨T, hT⟩ => Subtype.ext (himg_l_ul T fun t ht => (hT.1.1 t ht).2.1.1) }

private lemma pathGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).Connected := by
  have hreach0 : ∀ i : Fin n, (SimpleGraph.pathGraph n).Reachable ⟨0, hn⟩ i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      have hadj : (SimpleGraph.pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        simp [SimpleGraph.pathGraph_adj]
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hadj)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨fun a b => (hreach0 a).symm.trans (hreach0 b)⟩

private lemma pathGraph_maxTubingCard :
    ∀ n : ℕ, 1 ≤ n →
      Nat.card { T : Finset (Finset (Fin n)) //
        IsMaxSubTubing (SimpleGraph.pathGraph n) Finset.univ T } = catalan n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      rw [maxSubTubing_card_of_card_one (by simp)]
      simp [catalan_succ, catalan_zero]
    | n + 2 =>
      have huniv_conn : ((SimpleGraph.pathGraph (n + 2)).induce ((Finset.univ : Finset (Fin (n + 2))) : Set (Fin (n + 2)))).Connected := by
        let φ : SimpleGraph.pathGraph (n + 2) ≃g
            (SimpleGraph.pathGraph (n + 2)).induce ((Finset.univ : Finset (Fin (n + 2))) : Set (Fin (n + 2))) :=
          ⟨⟨fun x => ⟨x, Finset.mem_univ _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
        exact connected_of_iso φ (pathGraph_connected (by omega))
      rw [maxSubTubing_card_eq_sum Finset.univ_nonempty (by simp) huniv_conn,
        catalan_succ (n + 1)]
      refine Finset.sum_congr rfl fun m _ => ?_
      let L : Finset (Fin (n + 2)) := Finset.univ.filter (fun i => i.val < m.val)
      let R : Finset (Fin (n + 2)) := Finset.univ.filter (fun i => m.val < i.val)
      have hL_iso : ((SimpleGraph.pathGraph (n + 2)).induce (L : Set (Fin (n + 2)))) ≃g
          (SimpleGraph.pathGraph m.val).induce ((Finset.univ : Finset (Fin m.val)) : Set (Fin m.val)) :=
        { toFun := fun ⟨i, hi⟩ => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _⟩
          invFun := fun ⟨i, _⟩ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
          left_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
          right_inv := fun ⟨_, _⟩ => Subtype.ext (Fin.ext rfl)
          map_rel_iff' := fun {a b} => by simp [SimpleGraph.pathGraph_adj] }
      have hR_iso : ((SimpleGraph.pathGraph (n + 2)).induce (R : Set (Fin (n + 2)))) ≃g
          (SimpleGraph.pathGraph (n + 1 - m.val)).induce ((Finset.univ : Finset (Fin (n + 1 - m.val))) : Set (Fin (n + 1 - m.val))) :=
        { toFun := fun ⟨i, hi⟩ =>
            have hmi : m.val < i.val := (Finset.mem_filter.mp hi).2
            ⟨⟨i.val - (m.val + 1), by omega⟩, Finset.mem_univ _⟩
          invFun := fun ⟨i, _⟩ =>
            ⟨⟨m.val + 1 + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
          left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by
            have hmi : m.val < i.val := (Finset.mem_filter.mp hi).2; dsimp only; omega))
          right_inv := fun ⟨i, _⟩ => Subtype.ext (Fin.ext (by dsimp only; omega))
          map_rel_iff' := fun {a b} => by
            have ha : m.val < a.1.val := (Finset.mem_filter.mp a.2).2
            have hb : m.val < b.1.val := (Finset.mem_filter.mp b.2).2
            simp [SimpleGraph.pathGraph_adj]; omega }
      have _hm_lt := m.isLt
      have hL_card : 0 < m.val →
          Nat.card { U // IsMaxSubTubing (SimpleGraph.pathGraph (n + 2)) L U } = catalan m.val := by
        intro hm; rw [maxSubTubing_card_congr hL_iso, ih m.val (by omega) hm]
      have hR_card : m.val < n + 1 →
          Nat.card { U // IsMaxSubTubing (SimpleGraph.pathGraph (n + 2)) R U } = catalan (n + 1 - m.val) := by
        intro hm; rw [maxSubTubing_card_congr hR_iso, ih (n + 1 - m.val) (by omega) (by omega)]
      -- Characterize subComps (pathGraph (n+2)) (univ.erase m)
      have hcomp_L : ∀ i ∈ Finset.univ.erase m, i.val < m.val →
          compOf (SimpleGraph.pathGraph (n + 2)) (Finset.univ.erase m) i = L := by
        intro i hi hlt
        have hLc : ((SimpleGraph.pathGraph (n + 2)).induce (L : Set (Fin (n + 2)))).Connected := by
          let φ0 : SimpleGraph.pathGraph m.val ≃g
              (SimpleGraph.pathGraph m.val).induce ((Finset.univ : Finset (Fin m.val)) : Set (Fin m.val)) :=
            ⟨⟨fun x => ⟨x, Finset.mem_univ _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
          let φ := φ0.trans hL_iso.symm
          exact connected_of_iso φ (pathGraph_connected (by omega))
        have hLsub : L ⊆ Finset.univ.erase m := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_filter.mp hx).2; subst h; omega, Finset.mem_univ _⟩
        have _ := m.isLt
        have _ := m.isLt
        have h1 : L ⊆ compOf (SimpleGraph.pathGraph (n + 2)) (Finset.univ.erase m) i :=
          subset_compOf_of_connected hLsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hLc
        refine Finset.Subset.antisymm ?_ h1
        intro j hj
        rcases (mem_compOf_iff hi).mp hj with ⟨hje, ⟨p⟩⟩
        have hstay : ∀ {x y : ((Finset.univ.erase m : Finset (Fin (n + 2))) : Set (Fin (n + 2)))}
            (q : ((SimpleGraph.pathGraph (n + 2)).induce ((Finset.univ.erase m : Finset (Fin (n + 2))) : Set (Fin (n + 2)))).Walk x y),
            x.1.val < m.val → y.1.val < m.val := by
          intro x y q
          induction q with
          | nil => exact id
          | @cons x y z hadj q ihq =>
            intro hx; apply ihq
            have hyne : y.1 ≠ m := (Finset.mem_erase.mp y.2).1
            have : y.1.val ≠ m.val := fun h => hyne (Fin.ext h)
            have hstep : x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val := by
              simpa [SimpleGraph.pathGraph_adj] using hadj
            omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstay p hlt⟩
      have hcomp_R : ∀ i ∈ Finset.univ.erase m, m.val < i.val →
          compOf (SimpleGraph.pathGraph (n + 2)) (Finset.univ.erase m) i = R := by
        intro i hi hgt
        have hRc : ((SimpleGraph.pathGraph (n + 2)).induce (R : Set (Fin (n + 2)))).Connected := by
          let φ0 : SimpleGraph.pathGraph (n + 1 - m.val) ≃g
              (SimpleGraph.pathGraph (n + 1 - m.val)).induce ((Finset.univ : Finset (Fin (n + 1 - m.val))) : Set (Fin (n + 1 - m.val))) :=
            ⟨⟨fun x => ⟨x, Finset.mem_univ _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
          let φ := φ0.trans hR_iso.symm
          exact connected_of_iso φ (pathGraph_connected (by omega))
        have hRsub : R ⊆ Finset.univ.erase m := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => by have := (Finset.mem_filter.mp hx).2; subst h; omega, Finset.mem_univ _⟩
        have h1 : R ⊆ compOf (SimpleGraph.pathGraph (n + 2)) (Finset.univ.erase m) i :=
          subset_compOf_of_connected hRsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) hRc
        refine Finset.Subset.antisymm ?_ h1
        intro j hj
        rcases (mem_compOf_iff hi).mp hj with ⟨hje, ⟨p⟩⟩
        have hstay : ∀ {x y : ((Finset.univ.erase m : Finset (Fin (n + 2))) : Set (Fin (n + 2)))}
            (q : ((SimpleGraph.pathGraph (n + 2)).induce ((Finset.univ.erase m : Finset (Fin (n + 2))) : Set (Fin (n + 2)))).Walk x y),
            m.val < x.1.val → m.val < y.1.val := by
          intro x y q
          induction q with
          | nil => exact id
          | @cons x y z hadj q ihq =>
            intro hx; apply ihq
            have hyne : y.1 ≠ m := (Finset.mem_erase.mp y.2).1
            have : y.1.val ≠ m.val := fun h => hyne (Fin.ext h)
            have hstep : x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val := by
              simpa [SimpleGraph.pathGraph_adj] using hadj
            omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstay p hgt⟩
      have hm_lt : m.val < n + 2 := m.isLt
      by_cases hL0 : m.val = 0
      · have hCs : subComps (SimpleGraph.pathGraph (n + 2)) (Finset.univ.erase m) = {R} := by
          ext c; simp only [subComps, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hne : i.val ≠ m.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            exact hcomp_R i hi (by omega)
          · rintro rfl
            have hmem : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ Finset.univ.erase m :=
              Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
            exact ⟨⟨n + 1, by omega⟩, hmem, hcomp_R _ hmem (by dsimp only; omega)⟩
        refine (Finset.prod_congr (s₂ := {R}) (by convert hCs) fun _ _ => rfl).trans ?_
        rw [Finset.prod_singleton, hR_card (by omega), hL0, catalan_zero, one_mul]
      · by_cases hR0 : m.val = n + 1
        · have hCs : subComps (SimpleGraph.pathGraph (n + 2)) (Finset.univ.erase m) = {L} := by
            ext c; simp only [subComps, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hne : i.val ≠ m.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              exact hcomp_L i hi (by omega)
            · rintro rfl
              have hmem : (⟨0, by omega⟩ : Fin (n + 2)) ∈ Finset.univ.erase m :=
                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
              exact ⟨⟨0, by omega⟩, hmem, hcomp_L _ hmem (by dsimp only; omega)⟩
          refine (Finset.prod_congr (s₂ := {L}) (by convert hCs) fun _ _ => rfl).trans ?_
          rw [Finset.prod_singleton, hL_card (by omega), hR0, Nat.sub_self, catalan_zero, mul_one]
        · have hCs : subComps (SimpleGraph.pathGraph (n + 2)) (Finset.univ.erase m) = {L, R} := by
            ext c; simp only [subComps, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨i, hi, rfl⟩
              have hne : i.val ≠ m.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inl (hcomp_L i hi hlt)
              · exact Or.inr (hcomp_R i hi hgt)
            · rintro (rfl | rfl)
              · have hmem : (⟨0, by omega⟩ : Fin (n + 2)) ∈ Finset.univ.erase m :=
                  Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
                exact ⟨⟨0, by omega⟩, hmem, hcomp_L _ hmem (by dsimp only; omega)⟩
              · have hmem : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ Finset.univ.erase m :=
                  Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩
                exact ⟨⟨n + 1, by omega⟩, hmem, hcomp_R _ hmem (by dsimp only; omega)⟩
          have hLR : L ≠ R := by
            intro h
            have h0L : (⟨0, by omega⟩ : Fin (n + 2)) ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
            have h0R : (⟨0, by omega⟩ : Fin (n + 2)) ∈ R := h ▸ h0L
            have h0m : m.val < 0 := (Finset.mem_filter.mp h0R).2; exact Nat.not_lt_zero _ h0m
          have hmlt : m.val < n + 1 := by have := m.isLt; omega
          refine (Finset.prod_congr (s₂ := {L, R}) (by convert hCs) fun _ _ => rfl).trans ?_
          rw [Finset.prod_pair hLR, hL_card (by omega), hR_card hmlt]

private lemma spiderGraph_connected {k : ℕ} (a : Fin k → ℕ) :
    (spiderGraph a).Connected := by
  have hreach0 : ∀ v : SpiderVert a, (spiderGraph a).Reachable none v := by
    intro v
    cases v with
    | none => exact SimpleGraph.Reachable.refl _
    | some p =>
      rcases p with ⟨j, ⟨i, hi⟩⟩
      induction i with
      | zero =>
        exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, j, ⟨0, hi⟩, rfl, rfl⟩)
      | succ i ih =>
        have hadj : (spiderGraph a).Adj (some ⟨j, ⟨i, by omega⟩⟩) (some ⟨j, ⟨i + 1, hi⟩⟩) :=
          Or.inr (Or.inr ⟨j, ⟨i, by omega⟩, ⟨i + 1, hi⟩, rfl, rfl, Or.inl rfl⟩)
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hadj)
  haveI : Nonempty (SpiderVert a) := ⟨none⟩
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

private lemma spider_adj_some_iff {k : ℕ} {b : Fin k → ℕ}
    (j₁ j₂ : Fin k) (x₁ : Fin (b j₁)) (x₂ : Fin (b j₂)) :
    (spiderGraph b).Adj (some ⟨j₁, x₁⟩) (some ⟨j₂, x₂⟩) ↔
      ∃ _ : j₁ = j₂, x₁.val + 1 = x₂.val ∨ x₂.val + 1 = x₁.val := by
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨j', a1, a2, h1, h2, hs⟩)
    · cases h
    · cases h
    · have p1 := Option.some.inj h1; have p2 := Option.some.inj h2
      cases p1; cases p2; exact ⟨rfl, hs⟩
  · rintro ⟨rfl, hs⟩
    exact Or.inr (Or.inr ⟨j₁, x₁, x₂, rfl, rfl, hs⟩)

private lemma spiderGraph_maxTubingCard :
    ∀ {k : ℕ} (a : Fin k → ℕ),
      Nat.card { T : Finset (Finset (SpiderVert a)) //
        IsMaxSubTubing (spiderGraph a) Finset.univ T } = spiderCat a := by
  intro k a
  induction hn : ∑ j : Fin k, a j using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h0 : ∑ j : Fin k, a j = 0
    · have hzero : ∀ j : Fin k, a j = 0 := fun j =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans h0.le)
      have hcard1 : (Finset.univ : Finset (SpiderVert a)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_option, Fintype.card_sigma]
        simp [hzero]
      rw [maxSubTubing_card_of_card_one hcard1, spiderCat]
      have hp1 : ∏ j : Fin k, catalan (a j) = 1 := by simp [hzero, catalan_zero]
      have hs0 : ∑ j : Fin k, ∑ m : Fin (a j), catalan (a j - 1 - m.val) * spiderCat (Function.update a j m.val) = 0 :=
        Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => by have h1 := m.isLt; have h2 := hzero j; omega
      rw [hp1, hs0]
    · have hcard2 : 2 ≤ (Finset.univ : Finset (SpiderVert a)).card := by
        rw [Finset.card_univ, Fintype.card_option, Fintype.card_sigma]
        have : ∑ j : Fin k, Fintype.card (Fin (a j)) = ∑ j : Fin k, a j := by simp
        omega
      have hconn : ((spiderGraph a).induce ((Finset.univ : Finset (SpiderVert a)) : Set (SpiderVert a))).Connected := by
        let φ : spiderGraph a ≃g (spiderGraph a).induce ((Finset.univ : Finset (SpiderVert a)) : Set (SpiderVert a)) :=
          ⟨⟨fun x => ⟨x, Finset.mem_univ _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
        exact connected_of_iso φ (spiderGraph_connected a)
      rw [maxSubTubing_card_eq_sum Finset.univ_nonempty hcard2 hconn, Fintype.sum_option]
      conv_rhs => rw [spiderCat]
      congr 1
      · -- Case r = none
        let leg (j : Fin k) : Finset (SpiderVert a) :=
          Finset.univ.filter (fun v => ∃ i : Fin (a j), v = some ⟨j, i⟩)
        have hleg_iso : ∀ j : Fin k,
            ((spiderGraph a).induce (leg j : Set (SpiderVert a))) ≃g
              (SimpleGraph.pathGraph (a j)).induce ((Finset.univ : Finset (Fin (a j))) : Set (Fin (a j))) := fun j =>
          { toFun := fun ⟨v, hv⟩ =>
              ⟨Classical.choose (Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩
            invFun := fun ⟨i, _⟩ =>
              ⟨some ⟨j, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩⟩
            left_inv := fun ⟨v, hv⟩ => Subtype.ext (Classical.choose_spec (Finset.mem_filter.mp hv).2).symm
            right_inv := fun ⟨i, _⟩ => by
              have h := Classical.choose_spec (Finset.mem_filter.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩ : some ⟨j, i⟩ ∈ leg j)).2
              have hp := Option.some.inj h
              exact Subtype.ext (Fin.ext (congrArg (fun p : Σ j, Fin (a j) => p.2.val) hp).symm)
            map_rel_iff' := fun {u v} => by
              have hu := Classical.choose_spec (Finset.mem_filter.mp u.2).2
              have hv := Classical.choose_spec (Finset.mem_filter.mp v.2).2
              constructor
              · intro hadj
                have hstep : (Classical.choose (Finset.mem_filter.mp u.2).2).val + 1 =
                    (Classical.choose (Finset.mem_filter.mp v.2).2).val ∨
                    (Classical.choose (Finset.mem_filter.mp v.2).2).val + 1 =
                    (Classical.choose (Finset.mem_filter.mp u.2).2).val := by
                  simpa [SimpleGraph.pathGraph_adj] using hadj
                exact Or.inr (Or.inr ⟨j, _, _, hu, hv, hstep⟩)
              · intro hadj
                rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j', i₁, i₂, h1, h2, hstep⟩
                · change u.1 = none at h; rw [hu] at h; cases h
                · change v.1 = none at h; rw [hv] at h; cases h
                · change u.1 = _ at h1; change v.1 = _ at h2; rw [hu] at h1; rw [hv] at h2
                  have p1 := Option.some.inj h1; have p2 := Option.some.inj h2
                  cases p1; cases p2
                  simpa [SimpleGraph.pathGraph_adj] using hstep }
        have hcomp_leg : ∀ (j : Fin k) (i : Fin (a j)),
            compOf (spiderGraph a) (Finset.univ.erase none) (some ⟨j, i⟩) = leg j := by
          intro j i
          have hmem : (some ⟨j, i⟩ : SpiderVert a) ∈ Finset.univ.erase none :=
            Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
          have hlc : ((spiderGraph a).induce (leg j : Set (SpiderVert a))).Connected := by
            let φ0 : SimpleGraph.pathGraph (a j) ≃g
                (SimpleGraph.pathGraph (a j)).induce ((Finset.univ : Finset (Fin (a j))) : Set (Fin (a j))) :=
              ⟨⟨fun x => ⟨x, Finset.mem_univ _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
            let φ := φ0.trans (hleg_iso j).symm
            exact connected_of_iso φ (pathGraph_connected (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)))
          have hsub : leg j ⊆ Finset.univ.erase none := fun v hv =>
            Finset.mem_erase.mpr ⟨by rcases (Finset.mem_filter.mp hv).2 with ⟨_, rfl⟩; simp, Finset.mem_univ _⟩
          have h1 := subset_compOf_of_connected hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩) hlc
          refine Finset.Subset.antisymm ?_ h1
          intro w hw
          rcases (mem_compOf_iff hmem).mp hw with ⟨_, ⟨p⟩⟩
          have hstay : ∀ {x y : ((Finset.univ.erase none : Finset (SpiderVert a)) : Set (SpiderVert a))}
              (q : ((spiderGraph a).induce ((Finset.univ.erase none : Finset (SpiderVert a)) : Set (SpiderVert a))).Walk x y),
              (∃ i₁ : Fin (a j), x.1 = some ⟨j, i₁⟩) → ∃ i₂ : Fin (a j), y.1 = some ⟨j, i₂⟩ := by
            intro x y q
            induction q with
            | nil => exact id
            | @cons x y z hadj q ihq =>
              rintro ⟨i₁, hx⟩; apply ihq
              have hyne : y.1 ≠ none := (Finset.mem_erase.mp y.2).1
              rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j', a1, a2, h1', h2', _⟩
              · change x.1 = none at h; rw [hx] at h; cases h
              · exact absurd h hyne
              · change x.1 = _ at h1'; change y.1 = _ at h2'; rw [hx] at h1'; have hp := Option.some.inj h1'; cases hp; exact ⟨a2, h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstay p ⟨i, rfl⟩⟩
        let posLegs : Finset (Fin k) := Finset.univ.filter (fun j => 0 < a j)
        have hCs : subComps (spiderGraph a) (Finset.univ.erase none) = posLegs.image leg := by
          ext c; simp only [subComps, Finset.mem_image, posLegs, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, hv, rfl⟩
            cases v with
            | none => exact absurd rfl (Finset.mem_erase.mp hv).1
            | some p =>
              rcases p with ⟨j, i⟩
              exact ⟨j, Nat.zero_lt_of_lt i.isLt, (hcomp_leg j i).symm⟩
          · rintro ⟨j, hj, rfl⟩
            exact ⟨some ⟨j, ⟨0, hj⟩⟩, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, hcomp_leg j ⟨0, hj⟩⟩
        refine (Finset.prod_congr (s₂ := posLegs.image leg) (by convert hCs) fun _ _ => rfl).trans ?_
        rw [Finset.prod_image]
        · rw [show ∏ j ∈ posLegs, Nat.card { U // IsMaxSubTubing (spiderGraph a) (leg j) U } =
            ∏ j ∈ posLegs, catalan (a j) from Finset.prod_congr rfl fun j hj => by
              rw [maxSubTubing_card_congr (hleg_iso j), pathGraph_maxTubingCard (a j) (Finset.mem_filter.mp hj).2]]
          refine Finset.prod_subset (Finset.subset_univ posLegs) fun j _ hnot => ?_
          have : a j = 0 := by simp [posLegs] at hnot; exact hnot
          simp [this, catalan_zero]
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 : some ⟨j₁, ⟨0, (Finset.mem_filter.mp hj₁).2⟩⟩ ∈ leg j₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, _⟩, rfl⟩
          have h2 := h ▸ h1
          rcases (Finset.mem_filter.mp h2).2 with ⟨i, hi⟩
          have hp := Option.some.inj hi
          exact (Sigma.mk.inj hp).1
      · -- Case r = some ⟨j, m⟩
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        let a' := Function.update a j m.val
        let S_in : Finset (SpiderVert a) := Finset.univ.filter (fun v =>
          match v with
          | none => True
          | some p => p.1 ≠ j ∨ p.2.val < m.val)
        let S_out : Finset (SpiderVert a) := Finset.univ.filter (fun v =>
          ∃ i : Fin (a j), m.val < i.val ∧ v = some ⟨j, i⟩)
        let toIn (v : SpiderVert a) (hv : v ∈ S_in) : SpiderVert a' :=
          match v, hv with
          | none, _ => none
          | some ⟨j', i⟩, hv =>
            if hj' : j' = j then
              have hlt : i.val < m.val := by
                rcases (Finset.mem_filter.mp hv).2 with hne | hlt
                · exact absurd hj' hne
                · exact hlt
              some ⟨j', ⟨i.val, by simp [a', hj', hlt]⟩⟩
            else
              some ⟨j', ⟨i.val, by simp [a', hj', i.isLt]⟩⟩
        let invIn (v : SpiderVert a') : SpiderVert a :=
          match v with
          | none => none
          | some ⟨j', i⟩ =>
            if hj' : j' = j then
              have hlt : i.val < m.val := by simpa [a', hj'] using i.isLt
              some ⟨j', ⟨i.val, by subst hj'; exact lt_trans hlt m.isLt⟩⟩
            else
              some ⟨j', ⟨i.val, by simpa [a', hj'] using i.isLt⟩⟩
        have hinvIn_mem : ∀ v : SpiderVert a', invIn v ∈ S_in := by
          intro v
          cases v with
          | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
          | some p =>
            rcases p with ⟨j', i⟩
            dsimp only [invIn]
            by_cases hj' : j' = j
            · rw [dif_pos hj']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simpa [a', hj'] using i.isLt)⟩
            · rw [dif_neg hj']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hj'⟩
        have hIn_iso : ((spiderGraph a).induce (S_in : Set (SpiderVert a))) ≃g
            (spiderGraph a').induce ((Finset.univ : Finset (SpiderVert a')) : Set (SpiderVert a')) :=
          { toFun := fun ⟨v, hv⟩ => ⟨toIn v hv, Finset.mem_univ _⟩
            invFun := fun ⟨v, _⟩ => ⟨invIn v, hinvIn_mem v⟩
            left_inv := fun ⟨v, hv⟩ => by
              apply Subtype.ext; dsimp only
              cases v with
              | none => rfl
              | some p =>
                rcases p with ⟨j', i⟩
                dsimp only [toIn]
                by_cases hj' : j' = j
                · rw [dif_pos hj']; dsimp only [invIn]; rw [dif_pos hj']
                · rw [dif_neg hj']; dsimp only [invIn]; rw [dif_neg hj']
            right_inv := fun ⟨v, _⟩ => by
              apply Subtype.ext; dsimp only
              cases v with
              | none => rfl
              | some p =>
                rcases p with ⟨j', i⟩
                by_cases hj' : j' = j
                · have hlt : i.val < m.val := by simpa [a', hj'] using i.isLt
                  have hlt' : i.val < a j' := by subst hj'; exact lt_trans hlt m.isLt
                  have hEq : invIn (some ⟨j', i⟩) = some ⟨j', ⟨i.val, hlt'⟩⟩ := by
                    dsimp only [invIn]; rw [dif_pos hj']
                  have hcon : ∀ (x : SpiderVert a) (hx : x ∈ S_in),
                      x = some ⟨j', ⟨i.val, hlt'⟩⟩ →
                      toIn x hx = some ⟨j', i⟩ := by
                    rintro _ hx rfl; dsimp only [toIn]; rw [dif_pos hj']
                  exact hcon _ _ hEq
                · have hEq : invIn (some ⟨j', i⟩) = some ⟨j', ⟨i.val, by simpa [a', hj'] using i.isLt⟩⟩ := by
                    dsimp only [invIn]; rw [dif_neg hj']
                  have hcon : ∀ (x : SpiderVert a) (hx : x ∈ S_in),
                      x = some ⟨j', ⟨i.val, by simpa [a', hj'] using i.isLt⟩⟩ →
                      toIn x hx = some ⟨j', i⟩ := by
                    intro x hx h; subst x; dsimp only [toIn]; rw [dif_neg hj']
                  exact hcon _ _ hEq
            map_rel_iff' := fun {u v} => by
              rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
              change (spiderGraph a').Adj (toIn u hu) (toIn v hv) ↔ (spiderGraph a).Adj u v
              cases u <;> cases v
              · simp only [toIn, spiderGraph]
                constructor <;> (rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩) <;> cases h)
              · rename_i p; rcases p with ⟨j', i⟩
                dsimp only [toIn]
                by_cases hj' : j' = j
                · rw [dif_pos hj']; simp only [spiderGraph]
                  constructor <;>
                    (rintro (⟨_, _, _, h, hi0⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩)
                     · have hp := Option.some.inj h; cases hp; exact Or.inl ⟨trivial, _, _, rfl, hi0⟩
                     · cases h
                     · cases h)
                · rw [dif_neg hj']; simp only [spiderGraph]
                  constructor <;>
                    (rintro (⟨_, _, _, h, hi0⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩)
                     · have hp := Option.some.inj h; cases hp; exact Or.inl ⟨trivial, _, _, rfl, hi0⟩
                     · cases h
                     · cases h)
              · rename_i p; rcases p with ⟨j', i⟩
                dsimp only [toIn]
                by_cases hj' : j' = j
                · rw [dif_pos hj']; simp only [spiderGraph]
                  constructor <;>
                    (rintro (⟨h, _⟩ | ⟨_, _, _, h, hi0⟩ | ⟨_, _, _, _, h, _⟩)
                     · cases h
                     · have hp := Option.some.inj h; cases hp; exact Or.inr (Or.inl ⟨trivial, _, _, rfl, hi0⟩)
                     · cases h)
                · rw [dif_neg hj']; simp only [spiderGraph]
                  constructor <;>
                    (rintro (⟨h, _⟩ | ⟨_, _, _, h, hi0⟩ | ⟨_, _, _, _, h, _⟩)
                     · cases h
                     · have hp := Option.some.inj h; cases hp; exact Or.inr (Or.inl ⟨trivial, _, _, rfl, hi0⟩)
                     · cases h)
              · rename_i p₁ p₂; rcases p₁ with ⟨j₁, i₁⟩; rcases p₂ with ⟨j₂, i₂⟩
                dsimp only [toIn]
                by_cases h1 : j₁ = j <;> by_cases h2 : j₂ = j
                · rw [dif_pos h1, dif_pos h2, spider_adj_some_iff, spider_adj_some_iff]
                · rw [dif_pos h1, dif_neg h2, spider_adj_some_iff, spider_adj_some_iff]
                · rw [dif_neg h1, dif_pos h2, spider_adj_some_iff, spider_adj_some_iff]
                · rw [dif_neg h1, dif_neg h2, spider_adj_some_iff, spider_adj_some_iff]
          }
        let toOut (v : SpiderVert a) (hv : v ∈ S_out) : Fin (a j - 1 - m.val) :=
          let i := Classical.choose (Finset.mem_filter.mp hv).2
          have hi := Classical.choose_spec (Finset.mem_filter.mp hv).2
          ⟨i.val - (m.val + 1), by have := i.isLt; have := hi.1; omega⟩
        let invOut (i : Fin (a j - 1 - m.val)) : SpiderVert a :=
          some ⟨j, ⟨m.val + 1 + i.val, by have := i.isLt; omega⟩⟩
        have hinvOut_mem : ∀ i : Fin (a j - 1 - m.val), invOut i ∈ S_out := fun i =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m.val + 1 + i.val, by have := i.isLt; omega⟩, by dsimp only; omega, rfl⟩
        have hOut_iso : ((spiderGraph a).induce (S_out : Set (SpiderVert a))) ≃g
            (SimpleGraph.pathGraph (a j - 1 - m.val)).induce ((Finset.univ : Finset (Fin (a j - 1 - m.val))) : Set (Fin (a j - 1 - m.val))) :=
          { toFun := fun ⟨v, hv⟩ => ⟨toOut v hv, Finset.mem_univ _⟩
            invFun := fun ⟨i, _⟩ => ⟨invOut i, hinvOut_mem i⟩
            left_inv := fun ⟨v, hv⟩ => by
              have hi := Classical.choose_spec (Finset.mem_filter.mp hv).2
              apply Subtype.ext; dsimp only [invOut, toOut]
              have hadd : m.val + 1 + ((Classical.choose (Finset.mem_filter.mp hv).2).val - (m.val + 1)) =
                  (Classical.choose (Finset.mem_filter.mp hv).2).val := by have := hi.1; omega
              calc some ⟨j, ⟨m.val + 1 + ((Classical.choose (Finset.mem_filter.mp hv).2).val - (m.val + 1)), _⟩⟩
                  = some ⟨j, Classical.choose (Finset.mem_filter.mp hv).2⟩ := by congr 2; exact Fin.ext hadd
                _ = v := hi.2.symm
            right_inv := fun ⟨i, _⟩ => by
              have hi := Classical.choose_spec (Finset.mem_filter.mp (hinvOut_mem i)).2
              have hval : (Classical.choose (Finset.mem_filter.mp (hinvOut_mem i)).2).val = m.val + 1 + i.val :=
                (congrArg (fun p : Σ j, Fin (a j) => p.2.val) (Option.some.inj hi.2)).symm
              apply Subtype.ext; apply Fin.ext; dsimp only [toOut]; omega
            map_rel_iff' := fun {u v} => by
              change (SimpleGraph.pathGraph (a j - 1 - m.val)).Adj (toOut u.1 u.2) (toOut v.1 v.2) ↔
                (spiderGraph a).Adj u.1 v.1
              have hu := Classical.choose_spec (Finset.mem_filter.mp u.2).2
              have hv := Classical.choose_spec (Finset.mem_filter.mp v.2).2
              have h1g : m.val < (Classical.choose (Finset.mem_filter.mp u.2).2).val := hu.1
              have h2g : m.val < (Classical.choose (Finset.mem_filter.mp v.2).2).val := hv.1
              rw [SimpleGraph.pathGraph_adj]
              constructor
              · intro hadj
                dsimp only [toOut] at hadj
                exact Or.inr (Or.inr ⟨j, _, _, hu.2, hv.2, by rcases hadj with hs | hs <;> [left; right] <;> omega⟩)
              · intro hadj
                rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j', i₁, i₂, h1, h2, hstep⟩
                · rw [hu.2] at h; cases h
                · rw [hv.2] at h; cases h
                · rw [hu.2] at h1; rw [hv.2] at h2
                  have p1 := Option.some.inj h1; have p2 := Option.some.inj h2
                  cases p1; cases p2
                  dsimp only [toOut]
                  rcases hstep with hs | hs <;> [left; right] <;> omega
          }
        have hIn_lt : ∑ i : Fin k, a' i < n := by
          have h1 := Finset.sum_update_of_mem (Finset.mem_univ j) (f := a) (b := m.val)
          rw [Finset.sdiff_singleton_eq_erase] at h1
          have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)
          have hm := m.isLt; dsimp only [a']; omega
        have hIn_card : Nat.card { U // IsMaxSubTubing (spiderGraph a) S_in U } = spiderCat a' := by
          rw [maxSubTubing_card_congr hIn_iso, ih _ hIn_lt a' rfl]
        have hIn_conn : ((spiderGraph a).induce (S_in : Set (SpiderVert a))).Connected := by
          let φ0 : spiderGraph a' ≃g (spiderGraph a').induce ((Finset.univ : Finset (SpiderVert a')) : Set (SpiderVert a')) :=
            ⟨⟨fun x => ⟨x, Finset.mem_univ _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
          let φ := φ0.trans hIn_iso.symm
          exact connected_of_iso φ (spiderGraph_connected a')
        have hIn_sub : S_in ⊆ Finset.univ.erase (some ⟨j, m⟩) := by
          intro v hv; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq; rw [heq] at hv
          rcases (Finset.mem_filter.mp hv).2 with hne | hlt
          · exact hne rfl
          · exact absurd hlt (lt_irrefl _)
        have hcomp_in : ∀ v ∈ S_in, compOf (spiderGraph a) (Finset.univ.erase (some ⟨j, m⟩)) v = S_in := by
          intro v hv
          have h1 := subset_compOf_of_connected hIn_sub hv hIn_conn
          refine Finset.Subset.antisymm ?_ h1
          intro w hw
          rcases (mem_compOf_iff (hIn_sub hv)).mp hw with ⟨_, ⟨p⟩⟩
          have hstay : ∀ {x y : ((Finset.univ.erase (some ⟨j, m⟩) : Finset (SpiderVert a)) : Set (SpiderVert a))}
              (q : ((spiderGraph a).induce ((Finset.univ.erase (some ⟨j, m⟩) : Finset (SpiderVert a)) : Set (SpiderVert a))).Walk x y),
              x.1 ∈ S_in → y.1 ∈ S_in := by
            intro x y q
            induction q with
            | nil => exact id
            | @cons x y z hadj q ihq =>
              intro hx; apply ihq
              have hyne : y.1 ≠ some ⟨j, m⟩ := (Finset.mem_erase.mp y.2).1
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              cases hx' : x.1 with
              | none =>
                cases hy' : y.1 with
                | none => trivial
                | some p =>
                  rcases p with ⟨j', i⟩
                  rcases hadj with ⟨_, j'', i'', he, hi0⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩
                  · change y.1 = _ at he; rw [hy'] at he; have hp := Option.some.inj he; cases hp
                    by_cases hjj : j' = j
                    · subst hjj; right
                      by_contra hnot
                      dsimp only at hi0 hnot; have hm0 : m.val = 0 := by omega
                      exact hyne (by rw [hy']; congr 2; exact Fin.ext (by omega))
                    · left; exact hjj
                  · change y.1 = none at h; rw [hy'] at h; cases h
                  · change x.1 = some _ at h; rw [hx'] at h; cases h
              | some px =>
                rcases px with ⟨jx, ix⟩
                have hxm : jx ≠ j ∨ ix.val < m.val := by
                  simpa [S_in, hx'] using (Finset.mem_filter.mp hx).2
                cases hy' : y.1 with
                | none => trivial
                | some py =>
                  rcases py with ⟨jy, iy⟩
                  rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨j', a1, a2, h1', h2', hstep⟩
                  · change x.1 = none at h; rw [hx'] at h; cases h
                  · change y.1 = none at h; rw [hy'] at h; cases h
                  · change x.1 = _ at h1'; change y.1 = _ at h2'; rw [hx'] at h1'; rw [hy'] at h2'
                    have p1 := Option.some.inj h1'; have p2 := Option.some.inj h2'
                    cases p1; cases p2
                    rcases hxm with hne | hlt
                    · left; exact hne
                    · by_cases hjj : jx = j
                      · subst hjj; right
                        by_contra hge
                        dsimp only at hlt hge hstep
                        have hval : a2.val = m.val := by omega
                        exact hyne (by rw [hy']; exact congrArg (fun x : Fin (a jx) => (some ⟨jx, x⟩ : SpiderVert a)) (Fin.ext hval))
                      · left; exact hjj
          exact hstay p hv
        by_cases hOut : m.val + 1 < a j
        · have hOut_card : Nat.card { U // IsMaxSubTubing (spiderGraph a) S_out U } =
              catalan (a j - 1 - m.val) := by
            rw [maxSubTubing_card_congr hOut_iso, pathGraph_maxTubingCard _ (by omega)]
          have hOut_conn : ((spiderGraph a).induce (S_out : Set (SpiderVert a))).Connected := by
            let φ0 : SimpleGraph.pathGraph (a j - 1 - m.val) ≃g
                (SimpleGraph.pathGraph (a j - 1 - m.val)).induce ((Finset.univ : Finset (Fin (a j - 1 - m.val))) : Set (Fin (a j - 1 - m.val))) :=
              ⟨⟨fun x => ⟨x, Finset.mem_univ _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
            let φ := φ0.trans hOut_iso.symm
            exact connected_of_iso φ (pathGraph_connected (by omega))
          have hOut_sub : S_out ⊆ Finset.univ.erase (some ⟨j, m⟩) := by
            intro v hv; refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            rcases (Finset.mem_filter.mp hv).2 with ⟨i, hgt, rfl⟩
            intro heq; have hp := Option.some.inj heq; cases hp; omega
          have hcomp_out : ∀ v ∈ S_out, compOf (spiderGraph a) (Finset.univ.erase (some ⟨j, m⟩)) v = S_out := by
            intro v hv
            have h1 := subset_compOf_of_connected hOut_sub hv hOut_conn
            refine Finset.Subset.antisymm ?_ h1
            intro w hw
            rcases (mem_compOf_iff (hOut_sub hv)).mp hw with ⟨_, ⟨p⟩⟩
            have hstay : ∀ {x y : ((Finset.univ.erase (some ⟨j, m⟩) : Finset (SpiderVert a)) : Set (SpiderVert a))}
                (q : ((spiderGraph a).induce ((Finset.univ.erase (some ⟨j, m⟩) : Finset (SpiderVert a)) : Set (SpiderVert a))).Walk x y),
                x.1 ∈ S_out → y.1 ∈ S_out := by
              intro x y q
              induction q with
              | nil => exact id
              | @cons x y z hadj q ihq =>
                intro hx; apply ihq
                rcases (Finset.mem_filter.mp hx).2 with ⟨ix, hgt, hxx⟩
                have hyne : y.1 ≠ some ⟨j, m⟩ := (Finset.mem_erase.mp y.2).1
                rcases hadj with ⟨h, _⟩ | ⟨h, j'', i'', he, hi0⟩ | ⟨j', a1, a2, h1', h2', hstep⟩
                · change x.1 = none at h; rw [hxx] at h; cases h
                · change x.1 = _ at he; rw [hxx] at he; have hp := Option.some.inj he; cases hp; omega
                · change x.1 = _ at h1'; change y.1 = _ at h2'; rw [hxx] at h1'; have hp := Option.some.inj h1'; cases hp
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, a2, ?_, h2'⟩
                  by_contra hle
                  have : a2.val = m.val := by omega
                  exact hyne (by rw [h2']; congr 2; exact Fin.ext this)
            exact hstay p hv
          have hCs : subComps (spiderGraph a) (Finset.univ.erase (some ⟨j, m⟩)) = {S_in, S_out} := by
            ext c; simp only [subComps, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨v, hv, rfl⟩
              have hvne : v ≠ some ⟨j, m⟩ := (Finset.mem_erase.mp hv).1
              cases v with
              | none => exact Or.inl (hcomp_in none (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩))
              | some p =>
                rcases p with ⟨j', i⟩
                by_cases hj' : j' = j
                · subst hj'
                  have : i.val ≠ m.val := fun h => hvne (congrArg (fun x : Fin (a j') => (some ⟨j', x⟩ : SpiderVert a)) (Fin.ext h))
                  rcases lt_or_gt_of_ne this with hlt | hgt
                  · exact Or.inl (hcomp_in _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hlt⟩))
                  · exact Or.inr (hcomp_out _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hgt, rfl⟩))
                · exact Or.inl (hcomp_in _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hj'⟩))
            · rintro (rfl | rfl)
              · exact ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩,
                  hcomp_in none (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)⟩
              · have hmem : some ⟨j, ⟨m.val + 1, hOut⟩⟩ ∈ S_out :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m.val + 1, hOut⟩, by dsimp only; omega, rfl⟩
                exact ⟨_, hOut_sub hmem, hcomp_out _ hmem⟩
          have hne_io : S_in ≠ S_out := by
            intro h
            have hn_in : (none : SpiderVert a) ∈ S_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
            have hn_out : (none : SpiderVert a) ∈ S_out := h ▸ hn_in
            rcases (Finset.mem_filter.mp hn_out).2 with ⟨_, _, hcon⟩; cases hcon
          refine (Finset.prod_congr (s₂ := {S_in, S_out}) (by convert hCs) fun _ _ => rfl).trans ?_
          rw [Finset.prod_pair hne_io, hIn_card, hOut_card, mul_comm]
        · have hCs : subComps (spiderGraph a) (Finset.univ.erase (some ⟨j, m⟩)) = {S_in} := by
            ext c; simp only [subComps, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨v, hv, rfl⟩
              have hvne : v ≠ some ⟨j, m⟩ := (Finset.mem_erase.mp hv).1
              cases v with
              | none => exact hcomp_in none (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)
              | some p =>
                rcases p with ⟨j', i⟩
                by_cases hj' : j' = j
                · subst hj'
                  have : i.val ≠ m.val := fun h => hvne (congrArg (fun x : Fin (a j') => (some ⟨j', x⟩ : SpiderVert a)) (Fin.ext h))
                  exact hcomp_in _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by have := i.isLt; dsimp only; omega)⟩)
                · exact hcomp_in _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hj'⟩)
            · rintro rfl
              exact ⟨none, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩,
                hcomp_in none (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)⟩
          have hz : a j - 1 - m.val = 0 := by omega
          refine (Finset.prod_congr (s₂ := {S_in}) (by convert hCs) fun _ _ => rfl).trans ?_
          rw [Finset.prod_singleton, hIn_card, hz, catalan_zero, one_mul]

end Tubings

end OMA_mo_271076_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_271076_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact catalan_eq_centralBinom_div
  · exact OMA_mo_271076_c2_proof.catalanPS_eq
  · intro x hx
    exact ⟨OMA_mo_271076_c2_proof.summable_catalan_real hx,
      OMA_mo_271076_c2_proof.catalan_tsum_closed hx⟩
  · intro k
    exact ⟨OMA_mo_271076_c2_proof.isUnit_denomPS k,
      OMA_mo_271076_c2_proof.spiderPS_mul_denomPS k,
      OMA_mo_271076_c2_proof.spiderPS_unique k⟩
  · intro k a
    constructor
    · rw [← OMA_mo_271076_c2_proof.spiderGraph_maxTubingCard a]
      exact Nat.card_congr
        (Equiv.subtypeEquivRight (OMA_mo_271076_c2_proof.isMaxTubing_iff_isMaxSubTubing_univ _))
    · intro T hT
      have hc := OMA_mo_271076_c2_proof.maxSubTubing_card_eq
        Finset.univ_nonempty
        (by
          let φ : OMA.S_mo_271076_c2.spiderGraph a ≃g
              (OMA.S_mo_271076_c2.spiderGraph a).induce ((Finset.univ : Finset (OMA.S_mo_271076_c2.SpiderVert a)) : Set (OMA.S_mo_271076_c2.SpiderVert a)) :=
            ⟨⟨fun x => ⟨x, Finset.mem_univ _⟩, fun x => x.1, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
          exact OMA_mo_271076_c2_proof.connected_of_iso φ (OMA_mo_271076_c2_proof.spiderGraph_connected a))
        T ((OMA_mo_271076_c2_proof.isMaxTubing_iff_isMaxSubTubing_univ _ T).mp hT)
      rw [Finset.card_univ, Fintype.card_option, Fintype.card_sigma] at hc
      simpa using hc
  · exact OMA_mo_271076_c2_proof.spiderCat_ballot_formula
  · intro m r hr
    cases r with
    | zero => omega
    | succ r => simpa [OMA_mo_271076_c2_proof.ballotExt] using
        OMA_mo_271076_c2_proof.coeff_catalanPS_pow (r + 1) m
  · exact OMA_mo_271076_c2_proof.spiderCat_single
  · exact OMA_mo_271076_c2_proof.spiderCat_pair
  · exact OMA_mo_271076_c2_proof.spiderPS_two_eq_divDiff.2
  · exact OMA_mo_271076_c2_proof.spiderCat_star
  · intro k a σ; exact OMA_mo_271076_c2_proof.spiderCat_perm a σ
  · intro k a; exact OMA_mo_271076_c2_proof.spiderCat_zero_cons a
  · exact OMA_mo_271076_c2_proof.spiderCat_values
