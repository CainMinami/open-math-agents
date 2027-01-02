import OMAStatements.S_oeis_a171792_c2

namespace OMA.S_oeis_a171792_c2
open PowerSeries Finset

private lemma binom (r n : ℕ) :
    coeff n ((X + X ^ 2 : ℚ⟦X⟧) ^ r) =
      if r ≤ n then (r.choose (n - r) : ℚ) else 0 := by
  have h : (1 + X : ℚ⟦X⟧) ^ r =
      ((1 + Polynomial.X : Polynomial ℚ) ^ r).toPowerSeries := by simp
  rw [show (X + X ^ 2 : ℚ⟦X⟧) = X * (1 + X) by ring, mul_pow,
    coeff_X_pow_mul', h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private lemma compose (A : ℚ⟦X⟧) (n : ℕ) :
    coeff n (A.subst (X + X ^ 2 : ℚ⟦X⟧)) =
      (∑ r ∈ range n, (r.choose (n - r) : ℚ) * coeff r A) + coeff n A := by
  have hs : HasSubst (X + X ^ 2 : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · rw [sum_range_succ]
    simp only [binom, le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, smul_eq_mul, mul_one]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    rw [if_pos (mem_range.mp hr).le, mul_comm]
  · intro r hr
    rw [Function.mem_support] at hr
    by_contra h
    simp [binom, show ¬ r ≤ n by simp at h; omega] at hr

private def seq (n : ℕ) : ℕ :=
  (if n = 1 then 1 else 0) +
    ∑ r ∈ range n, if _h : r < n then r.choose (n - r) * seq r else 0
termination_by n

private lemma seq_eq (n : ℕ) :
    seq n = (if n = 1 then 1 else 0) + ∑ r ∈ range n, r.choose (n - r) * seq r := by
  rw [seq]
  congr 1
  exact sum_congr rfl fun r hr => dif_pos (mem_range.mp hr)

private lemma seq_rat (n : ℕ) :
    (seq n : ℚ) = (if n = 1 then 1 else 0) +
      ∑ r ∈ range n, (r.choose (n - r) : ℚ) * seq r := by
  exact_mod_cast seq_eq n

private lemma fixed_iff (A : ℚ⟦X⟧) :
    A = (1 / 2 : ℚ) • (X + A.subst (X + X ^ 2 : ℚ⟦X⟧)) ↔
      ∀ n, coeff n A = (seq n : ℚ) := by
  constructor
  · intro he n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn := congrArg (coeff n) he
      simp only [map_smul, smul_eq_mul, map_add, coeff_X, compose] at hn
      have hs : (∑ r ∈ range n, (r.choose (n - r) : ℚ) * coeff r A) =
          ∑ r ∈ range n, (r.choose (n - r) : ℚ) * seq r :=
        sum_congr rfl fun r hr => by rw [ih r (mem_range.mp hr)]
      rw [hs] at hn
      linarith only [hn, seq_rat n]
  · intro h
    ext n
    simp only [map_smul, smul_eq_mul, map_add, coeff_X, compose, h]
    linarith only [seq_rat n]

private lemma seq_rec (n : ℕ) (hn : 2 ≤ n) :
    seq n = ∑ r ∈ Icc ((n + 1) / 2) (n - 1), r.choose (n - r) * seq r := by
  rw [seq_eq, if_neg (show n ≠ 1 by omega), zero_add]
  symm
  refine sum_subset (fun r hr => mem_range.mpr ?_) ?_
  · have := mem_Icc.mp hr
    omega
  · intro r hr h
    simp only [mem_range, mem_Icc] at hr h
    rw [Nat.choose_eq_zero_of_lt (show r < n - r by omega), zero_mul]

/- 在模 2 的递推里，只有 r 本身是 2 的幂且 n = 2r 时，求和项才可能非零。 -/
private lemma parity (n : ℕ) : (seq n : ZMod 2) ≠ 0 ↔ ∃ j : ℕ, n = 2 ^ j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 1
    · subst n
      have h1 : seq 1 = 1 := by simp [seq_eq 1]
      exact iff_of_true (by simp [h1]) ⟨0, by simp⟩
    have off (r : ℕ) (hr : r ∈ range n) (h : n ≠ r * 2) :
        (r.choose (n - r) : ZMod 2) * seq r = 0 := by
      have lt := mem_range.mp hr
      by_cases hz : (seq r : ZMod 2) = 0
      · rw [hz, mul_zero]
      obtain ⟨j, rfl⟩ := (ih r lt).mp hz
      have hd : 2 ∣ (2 ^ j).choose (n - 2 ^ j) :=
        Nat.prime_two.dvd_choose_pow (by omega) (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
    rw [seq_eq n, if_neg hn, zero_add, Nat.cast_sum]
    simp only [Nat.cast_mul]
    constructor
    · intro h
      by_contra he
      apply h
      refine sum_eq_zero fun r hr => ?_
      by_cases hz : (seq r : ZMod 2) = 0
      · rw [hz, mul_zero]
      apply off r hr
      intro eq
      obtain ⟨j, hj⟩ := (ih r (mem_range.mp hr)).mp hz
      exact he ⟨j + 1, by rw [pow_succ, ← hj, eq]⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp [hn] at hj
      | succ j =>
        rw [pow_succ] at hj
        have hp : 0 < 2 ^ j := by positivity
        have lt : 2 ^ j < n := by omega
        rw [sum_eq_single_of_mem (2 ^ j) (mem_range.mpr lt)
          (fun r hr hne => off r hr (by omega)),
          show n - 2 ^ j = 2 ^ j by omega, Nat.choose_self, Nat.cast_one, one_mul]
        exact (ih _ lt).mpr ⟨j, rfl⟩

/- 若 2 f(m+1) = f(m) + g(m)，则部分和满足
   ∑_{m<N} f(m) + 2 f(N) = 2 f(0) + ∑_{m<N} g(m)。
   先用此式控制部分和，再对递推求和以确定极限。 -/
private lemma sum_step (f g : ℕ → ℝ) (b : ℝ)
    (hf : ∀ m, 0 ≤ f m) (hg : ∀ m, 0 ≤ g m) (hb : HasSum g b)
    (step : ∀ m, 2 * f (m + 1) = f m + g m) :
    HasSum f (2 * f 0 + b) := by
  have finite (N : ℕ) : (∑ m ∈ range N, f m) + 2 * f N =
      2 * f 0 + ∑ m ∈ range N, g m := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith only [ih, step N]
  have hs : Summable f := by
    apply summable_of_sum_range_le hf (c := 2 * f 0 + b)
    intro N
    have le := hb.summable.sum_le_tsum (range N) (fun i _ => hg i)
    rw [hb.tsum_eq] at le
    linarith only [finite N, hf N, le]
  obtain ⟨a, ha⟩ := hs
  have ht : HasSum (fun m => f (m + 1)) (a - f 0) := by
    rw [hasSum_nat_add_iff]
    simpa using ha
  have hh : HasSum (fun m => 2 * f (m + 1)) (a + b) :=
    (ha.add hb).congr_fun step
  have eq := hh.unique (ht.mul_left 2)
  rwa [show 2 * f 0 + b = a by linarith only [eq]]

private noncomputable def weight (k m : ℕ) : ℝ :=
  ((coeff k (G m) : ℚ) : ℝ) / 2 ^ (m + 1)

private lemma iter_coeff (k m : ℕ) :
    coeff k (G (m + 1)) =
      (∑ r ∈ range k, (r.choose (k - r) : ℚ) * coeff r (G m)) + coeff k (G m) := by
  rw [show G (m + 1) = (G m).subst (X + X ^ 2 : ℚ⟦X⟧) from
    Function.iterate_succ_apply' _ _ _, compose]

private lemma weight_nonneg (k m : ℕ) : 0 ≤ weight k m := by
  have pos : 0 ≤ coeff k (G m) := by
    induction m generalizing k with
    | zero =>
      change 0 ≤ coeff k (X : ℚ⟦X⟧)
      rw [coeff_X]
      split <;> norm_num
    | succ m ih =>
      rw [iter_coeff]
      exact add_nonneg (sum_nonneg fun r _ => mul_nonneg (by positivity) (ih r)) (ih k)
  unfold weight
  positivity

private lemma weight_step (k m : ℕ) :
    2 * weight k (m + 1) = weight k m +
      ∑ r ∈ range k, (r.choose (k - r) : ℝ) * weight r m := by
  unfold weight
  rw [iter_coeff, pow_succ (2 : ℝ) (m + 1)]
  push_cast
  simp only [← mul_div_assoc, ← Finset.sum_div]
  field_simp
  ring

private lemma expansion (k : ℕ) : HasSum (weight k) (seq k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let g (m : ℕ) := ∑ r ∈ range k, (r.choose (k - r) : ℝ) * weight r m
    let b := ∑ r ∈ range k, (r.choose (k - r) : ℝ) * seq r
    have hb : HasSum g b := by
      exact hasSum_sum (f := fun r m => (r.choose (k - r) : ℝ) * weight r m)
        (a := fun r => (r.choose (k - r) : ℝ) * seq r) (s := range k)
        (fun r hr => (ih r (mem_range.mp hr)).mul_left _)
    have hg (m : ℕ) : 0 ≤ g m :=
      sum_nonneg fun r _ => mul_nonneg (by positivity) (weight_nonneg r m)
    have h0 : 2 * weight k 0 = (if k = 1 then 1 else 0 : ℝ) := by
      change 2 * (((coeff k (X : ℚ⟦X⟧) : ℚ) : ℝ) / 2 ^ (0 + 1 : ℕ)) = _
      rw [coeff_X]
      split <;> norm_num
    have ha : (seq k : ℝ) = 2 * weight k 0 + b := by
      rw [h0]
      unfold b
      exact_mod_cast seq_eq k
    rw [ha]
    exact sum_step _ _ _ (weight_nonneg k) hg hb (weight_step k)

end OMA.S_oeis_a171792_c2

open PowerSeries OMA.S_oeis_a171792_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a171792_c2.main := by
  constructor
  · let A := PowerSeries.mk fun n => (seq n : ℚ)
    have ha (n : ℕ) : coeff n A = (seq n : ℚ) := coeff_mk _ _
    refine ⟨A, ⟨?_, (fixed_iff A).mpr ha⟩, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff, ha, seq_eq 0]
      simp
    · intro B hb
      exact PowerSeries.ext fun n => ((fixed_iff B).mp hb.2 n).trans (ha n).symm
  · intro A _ he
    have h := (fixed_iff A).mp he
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h]
      simp [seq_eq 1]
    · intro n hn
      simp only [h]
      exact_mod_cast seq_rec n hn
    · intro k
      refine ⟨seq k, h k, ?_⟩
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
      exact parity k
    · intro k
      rw [h, Rat.cast_natCast]
      exact expansion k
