import OMAReductions.R_oeis_a395565_R1_H1_R1
import Mathlib

open Finset Filter Topology

private lemma altChoose {n r : ℕ} (hn : 0 < n) :
    (∑ k ∈ range (r + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ)) =
      (-1 : ℤ) ^ r * ((n - 1).choose r : ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : n.choose (r + 1) = (n - 1).choose r + (n - 1).choose (r + 1) := by
      simpa [Nat.sub_add_cancel (Nat.succ_le_of_lt hn)] using Nat.choose_succ_succ (n - 1) r
    have hsign : (-1 : ℤ) ^ (r + 1) = -(-1 : ℤ) ^ r := by
      rw [pow_succ]
      ring
    rw [hsign, show ((n.choose (r + 1) : ℤ) =
        ((n - 1).choose r : ℤ) + ((n - 1).choose (r + 1) : ℤ)) by exact_mod_cast hpascal]
    ring

private lemma evenBound (n m : ℕ) :
    (if n = 0 then (1 : ℤ) else 0) ≤
      ∑ k ∈ range (2 * m + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
  by_cases hn : n = 0
  · subst hn
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      have : (Nat.choose 0 k : ℤ) = 0 := by
        exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)
      simp [this]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  · rw [if_neg hn, altChoose (Nat.pos_of_ne_zero hn)]
    have hsign : (-1 : ℤ) ^ (2 * m) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul]
    exact_mod_cast Nat.zero_le ((n - 1).choose (2 * m))

private lemma oddBound (n m : ℕ) :
    (∑ k ∈ range (2 * m + 2), (-1 : ℤ) ^ k * (n.choose k : ℤ)) ≤
      if n = 0 then (1 : ℤ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      have : (Nat.choose 0 k : ℤ) = 0 := by
        exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0)
      simp [this]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  · rw [if_neg hn, altChoose (Nat.pos_of_ne_zero hn)]
    have hsign : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hsign]
    have : (0 : ℤ) ≤ ((n - 1).choose (2 * m + 1) : ℤ) := by
      exact_mod_cast Nat.zero_le _
    linarith

private lemma halfLimit :
    Tendsto (fun n : ℕ => ∑ m ∈ range n, (-1 : ℝ) ^ m / m.factorial) atTop
      (𝓝 (Real.exp (-1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfac : Tendsto (fun n : ℕ => (1 : ℝ) / n.factorial) atTop (𝓝 0) := by
    simpa [one_pow] using (Real.summable_pow_div_factorial (1 : ℝ)).tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfac) (ε / 2) (by linarith)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hbound := Real.exp_bound (x := -1) (by norm_num) hn0
  have hle : |Real.exp (-1) - ∑ m ∈ range n, (-1 : ℝ) ^ m / m.factorial| ≤
      (n.succ : ℝ) / (n.factorial * n) := by
    simpa [one_pow] using hbound
  have htwo : (n.succ : ℝ) / (n.factorial * n) ≤ 2 / n.factorial := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (n.succ : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    nlinarith
  have hsmall : (1 : ℝ) / n.factorial < ε / 2 := by
    have hdist := hN n (le_trans (Nat.le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    exact hdist
  have hlt : (n.succ : ℝ) / (n.factorial * n) < ε := by
    have htwo' : 2 / n.factorial = 2 * ((1 : ℝ) / n.factorial) := by ring
    linarith [htwo, hsmall, htwo']
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt hle hlt

private lemma coeff (n k : ℕ) (hk : k ≤ n) :
    ((-1 : ℝ) ^ k / k.factorial) * ((-1 : ℝ) ^ (n - k) / (n - k).factorial) =
      (-1 : ℝ) ^ n * (n.choose k : ℝ) / n.factorial := by
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hfact := Nat.choose_mul_factorial_mul_factorial hk
  rw [div_mul_div_comm, hpow, mul_comm, mul_div_assoc]
  have hcast : ((n.factorial : ℕ) : ℝ) =
      (n.choose k : ℝ) * k.factorial * (n - k).factorial := by
    exact_mod_cast hfact.symm
  field_simp
  linarith

private lemma seriesLimit :
    Tendsto (fun r : ℕ => ∑ k ∈ range r, (-2 : ℝ) ^ k / k.factorial) atTop
      (𝓝 (Real.exp (-2))) := by
  let f : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / n.factorial
  have hnorm : Summable fun n => ‖f n‖ := by
    simpa [f, abs_div, abs_pow, abs_neg, abs_one, one_pow] using
      Real.summable_pow_div_factorial (1 : ℝ)
  have hsummF : Summable f := hnorm.of_norm
  have htsum : ∑' n, f n = Real.exp (-1) :=
    tendsto_nhds_unique hsummF.hasSum.tendsto_sum_nat halfLimit
  have hinner : ∀ n, ∑ k ∈ range (n + 1), f k * f (n - k) =
      (-2 : ℝ) ^ n / n.factorial := by
    intro n
    calc
      ∑ k ∈ range (n + 1), f k * f (n - k)
          = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ n * (n.choose k : ℝ) / n.factorial := by
            refine Finset.sum_congr rfl fun k hk => ?_
            exact coeff n k (by
              have := mem_range.mp hk
              omega)
      _ = (-1 : ℝ) ^ n / n.factorial * ∑ k ∈ range (n + 1), (n.choose k : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = (-1 : ℝ) ^ n / n.factorial * (2 : ℝ) ^ n := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_two]
      _ = (-2 : ℝ) ^ n / n.factorial := by
            rw [div_mul_eq_mul_div, ← mul_pow, neg_one_mul]
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm
  rw [htsum, ← Real.exp_add, show (-1 : ℝ) + -1 = -2 by ring] at hprod
  have hsumm : Summable fun n => (-2 : ℝ) ^ n / n.factorial :=
    Real.summable_pow_div_factorial (-2)
  have htsum2 : ∑' n, (-2 : ℝ) ^ n / n.factorial = Real.exp (-2) := by
    rw [hprod]
    exact tsum_congr fun n => (hinner n).symm
  rw [← htsum2]
  simpa using hsumm.hasSum.tendsto_sum_nat

theorem OMA.solution : OMA.R_oeis_a395565_R1_H1_R1.H3 := by
  intro s f d hmom
  let Z : ℕ → ℕ := fun x => ((s x).filter fun q => f q = 0).card
  let M : ℕ → ℕ → ℕ := fun x k => ∑ q ∈ s x, (f q).choose k
  have hL : 1 / Real.exp 2 = Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
  rw [hL, Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp seriesLimit) (ε / 2) hε2
  let m : ℕ := R
  have hEvenIdx : R ≤ 2 * m + 1 := by omega
  have hOddIdx : R ≤ 2 * m + 2 := by omega
  let evenPart : ℝ := ∑ k ∈ range (2 * m + 1), (-2 : ℝ) ^ k / k.factorial
  let oddPart : ℝ := ∑ k ∈ range (2 * m + 2), (-2 : ℝ) ^ k / k.factorial
  have hEvenClose : dist evenPart (Real.exp (-2)) < ε / 2 := hR _ hEvenIdx
  have hOddClose : dist oddPart (Real.exp (-2)) < ε / 2 := hR _ hOddIdx
  have hterm (k : ℕ) :
      Tendsto (fun x : ℕ => (-1 : ℝ) ^ k * ((M x k : ℝ) / d x)) atTop
        (𝓝 ((-2 : ℝ) ^ k / k.factorial)) := by
    have hM : Tendsto (fun x : ℕ => (M x k : ℝ) / d x) atTop
        (𝓝 ((2 : ℝ) ^ k / k.factorial)) := by
      simpa [M, Nat.cast_sum] using hmom k
    have hmul := hM.const_mul ((-1 : ℝ) ^ k)
    have heq : (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / k.factorial) =
        (-2 : ℝ) ^ k / k.factorial := by
      rw [← mul_div_assoc, ← mul_pow]
      ring
    rw [heq] at hmul
    exact hmul
  have hEvenMom :
      Tendsto (fun x : ℕ =>
        ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ k * ((M x k : ℝ) / d x)) atTop (𝓝 evenPart) := by
    simpa [evenPart] using tendsto_finsetSum _ fun k _ => hterm k
  have hOddMom :
      Tendsto (fun x : ℕ =>
        ∑ k ∈ range (2 * m + 2), (-1 : ℝ) ^ k * ((M x k : ℝ) / d x)) atTop (𝓝 oddPart) := by
    simpa [oddPart] using tendsto_finsetSum _ fun k _ => hterm k
  have hpos : ∀ᶠ x : ℕ in atTop, 0 < (d x : ℝ) := by
    have hclose := (Metric.tendsto_nhds.mp (hmom 0)) (1 / 2) (by norm_num)
    filter_upwards [hclose] with x hx
    have hcard : (∑ q ∈ s x, ((f q).choose 0 : ℝ)) = (s x).card := by
      simp [Nat.choose_zero_right]
    have hratio : dist (((s x).card : ℝ) / d x) 1 < 1 / 2 := by
      simpa [hcard, pow_zero, Nat.factorial_zero, Nat.cast_one] using hx
    by_contra hnot
    have hd0 : d x = 0 := Nat.eq_zero_of_not_pos (by exact_mod_cast hnot)
    rw [Real.dist_eq] at hratio
    simp [hd0] at hratio
    norm_num at hratio
  have hEv : ∀ᶠ x : ℕ in atTop,
      dist ((Z x : ℝ) / d x) (Real.exp (-2)) < ε := by
    filter_upwards [(Metric.tendsto_nhds.mp hEvenMom) (ε / 2) hε2,
        (Metric.tendsto_nhds.mp hOddMom) (ε / 2) hε2, hpos] with x hxe hxo hd
    let evenMoment : ℝ := ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ k * ((M x k : ℝ) / d x)
    let oddMoment : ℝ := ∑ k ∈ range (2 * m + 2), (-1 : ℝ) ^ k * ((M x k : ℝ) / d x)
    have hZint : (Z x : ℤ) = ∑ q ∈ s x, if f q = 0 then (1 : ℤ) else 0 := by
      unfold Z
      rw [card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    have hupZ : (Z x : ℤ) ≤ ∑ k ∈ range (2 * m + 1), (-1 : ℤ) ^ k * (M x k : ℤ) := by
      rw [hZint]
      refine le_trans (Finset.sum_le_sum fun q _ => evenBound (f q) m) (le_of_eq ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ← Nat.cast_sum]
    have hloZ : (∑ k ∈ range (2 * m + 2), (-1 : ℤ) ^ k * (M x k : ℤ)) ≤ (Z x : ℤ) := by
      rw [hZint]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun q _ => oddBound (f q) m)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ← Nat.cast_sum]
    have hcastEven :
        (∑ k ∈ range (2 * m + 1), ((-1 : ℤ) ^ k * (M x k : ℤ) : ℝ)) =
          (d x : ℝ) * evenMoment := by
      unfold evenMoment
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Int.cast_neg, Int.cast_one, Int.cast_natCast]
      field_simp [hd.ne']
    have hcastOdd :
        (∑ k ∈ range (2 * m + 2), ((-1 : ℤ) ^ k * (M x k : ℤ) : ℝ)) =
          (d x : ℝ) * oddMoment := by
      unfold oddMoment
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Int.cast_neg, Int.cast_one, Int.cast_natCast]
      field_simp [hd.ne']
    have hhi : (Z x : ℝ) / d x ≤ evenMoment := by
      rw [div_le_iff₀ hd, mul_comm, ← hcastEven]
      exact_mod_cast hupZ
    have hlo : oddMoment ≤ (Z x : ℝ) / d x := by
      rw [le_div_iff₀ hd, mul_comm, ← hcastOdd]
      exact_mod_cast hloZ
    have hEvenAbs : dist evenMoment (Real.exp (-2)) < ε := by
      have htri := dist_triangle evenMoment evenPart (Real.exp (-2))
      linarith [hxe, hEvenClose, htri]
    have hOddAbs : dist oddMoment (Real.exp (-2)) < ε := by
      have htri := dist_triangle oddMoment oddPart (Real.exp (-2))
      linarith [hxo, hOddClose, htri]
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [Real.dist_eq, abs_lt] at hOddAbs
      linarith [hlo, hOddAbs.1]
    · rw [Real.dist_eq, abs_lt] at hEvenAbs
      linarith [hhi, hEvenAbs.2]
  exact eventually_atTop.mp hEv
