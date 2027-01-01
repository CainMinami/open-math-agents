import OMAReductions.R_oeis_a124168_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a124168

/- Recurrence and initial values from A124168.R1. -/
private lemma nb_zero_of_lt {n k : ℕ} (h : k + 1 < n) : nb n k = 0 := by
  rw [nb]
  simp [h]

private lemma nb_init {n : ℕ} (hn : 1 ≤ n) : nb n (n - 1) = 1 := by
  rw [nb]
  have h2 : (n - 1) + 1 = n := by omega
  simp [h2]

private lemma nb_rec {n k : ℕ} (hk : n ≤ k) :
    nb n k = ∑ i ∈ Finset.range n, nb n (k - 1 - i) := by
  rw [nb]
  have h1 : ¬ (k + 1 < n) := by omega
  have h2 : ¬ (k + 1 = n) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun i => nb n (k - 1 - i))]

private lemma nb_step_two {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    nb n (k + 1) + nb n (k - n) = 2 * nb n k := by
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  have h1 : nb n (k + 1) = nb n k + ∑ i ∈ Finset.range (n - 1), nb n (k - 1 - i) := by
    rw [nb_rec (by omega), hrange, Finset.sum_range_succ']
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    have hidx : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
    rw [hidx]
  have h2 : nb n k = (∑ i ∈ Finset.range (n - 1), nb n (k - 1 - i)) + nb n (k - n) := by
    rw [nb_rec hk, hrange, Finset.sum_range_succ]
    have hlast : k - 1 - (n - 1) = k - n := by omega
    rw [hlast]
  omega

/-! ### Part 2: Exact Regime-I & Regime-II Closed Forms -/

private lemma nb_self {n : ℕ} (hn : 2 ≤ n) : nb n n = 1 := by
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
  rw [nb_rec (le_refl n), hrange, Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range (n - 1), nb n (n - 1 - (i + 1)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [Finset.mem_range] at hi
    exact nb_zero_of_lt (by omega)
  rw [hzero, zero_add]
  simpa using nb_init (by omega : 1 ≤ n)

private lemma nb_regime_one {n e : ℕ} (hn : 2 ≤ n) (he : e < n) : nb n (n + e) = 2 ^ e := by
  induction e with
  | zero =>
    simpa using nb_self hn
  | succ e ih =>
    have hstep := nb_step_two hn (by omega : n ≤ n + e)
    have hsub : n + e - n = e := by omega
    have hadd : n + e + 1 = n + (e + 1) := by omega
    have h0 : nb n e = 0 := nb_zero_of_lt (by omega)
    have hih := ih (by omega)
    rw [hadd, hsub, h0, add_zero, hih] at hstep
    have hpow : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    omega

private lemma nb_two_mul {n : ℕ} (hn : 2 ≤ n) : nb n (2 * n) = 2 ^ n - 1 := by
  have hstep := nb_step_two hn (by omega : n ≤ 2 * n - 1)
  have h1 : 2 * n - 1 + 1 = 2 * n := by omega
  have h2 : 2 * n - 1 - n = n - 1 := by omega
  have h3 : 2 * n - 1 = n + (n - 1) := by omega
  rw [h1, h2, h3, nb_init (by omega), nb_regime_one hn (by omega)] at hstep
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega


private lemma double_step (m r : ℕ) (hm : 2 ≤ m) :
    nb m (m+(r+1)) + nb m r = 2 * nb m (m+r) := by
  simpa [add_assoc] using nb_step_two hm (Nat.le_add_right m r)

private lemma double_bound (m r : ℕ) (hm : 2 ≤ m) :
    nb m (m+r) ≤ 2^r := by
  induction r with
  | zero => simp [nb_self hm]
  | succ r ih =>
    have := double_step m r hm
    rw [pow_succ]
    omega

private lemma scaled_defect (m r : ℕ) (hm : 2 ≤ m) (hr : m ≤ r) :
    nb m (m+r) < 2^r ∧
    2^r * 2^m ≤ nb m (m+r)*2^m + r*2^r := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [← two_mul, nb_two_mul hm]
    have h : 0 < 2^m := by positivity
    refine ⟨by omega, ?_⟩
    have h' : 2^m-1+1 = 2^m := by omega
    nlinarith only [Nat.mul_le_mul_right (2^m) (show 1 ≤ m by omega),
      congrArg (fun x => x * 2^m) h']
  | succ r hr ih =>
    have h := double_step m r hm
    have hl := double_bound m (r-m) hm
    rw [Nat.add_sub_of_le hr] at hl
    have hu : nb m r * 2^m ≤ 2^r := by
      have t := Nat.mul_le_mul_right (2^m) hl
      rwa [← pow_add,Nat.sub_add_cancel hr] at t
    rw [pow_succ]
    refine ⟨by omega, ?_⟩
    nlinarith only [ih.2,hu,congrArg (fun z => z*2^m) h,
      show 0 ≤ 2^r by omega]

theorem OMA.solution : OMA.R_oeis_a124168_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro m r hm hr hh
  obtain ⟨upper,lower⟩ := scaled_defect m r hm hr
  refine ⟨?_,upper⟩
  by_contra! bad
  nlinarith only [lower,Nat.mul_le_mul_right (2^m) bad,
    Nat.mul_lt_mul_of_pos_right hh (by positivity : 0 < 2^r)]
