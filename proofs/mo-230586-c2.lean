import OMAStatements.S_mo_230586_c2

open OMA.S_mo_230586_c2 Polynomial Filter
open scoped Topology

private def bits (m n k : ℕ) := 2 * (n - k) + min k (m * (n - k))
private def marks (b : Bool) (k : ℕ) : ℕ := if b then k + 1 else 1
private noncomputable def count (m : ℕ) (b : Bool) (n k : ℕ) : ℝ :=
  (enumerator m b n).coeff k
private noncomputable def total (m : ℕ) (b : Bool) (n : ℕ) :=
  ∑ k ∈ Finset.range (n + 1), count m b n k

private lemma formula (m : ℕ) (b : Bool) {n k : ℕ} (h : k ≤ n) :
    count m b n k = (2 : ℝ) ^ bits m n k * marks b k := by
  unfold count enumerator
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem k
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
  · norm_num [Objects, bits, marks, pow_add, pow_mul, mul_assoc]
  · intro j _ hj
    simp [coeff_monomial, hj]

private lemma base (m : ℕ) (b : Bool) (n : ℕ) :
    count m b n 0 = (2 : ℝ) ^ (2 * n) := by
  rw [formula m b (Nat.zero_le n)]
  simp [bits, marks]

private lemma lower (m : ℕ) (b : Bool) (n : ℕ) :
    (2 : ℝ) ^ (2 * n) ≤ total m b n := by
  rw [← base m b n]
  exact Finset.single_le_sum (f := count m b n) (fun i _ => Nat.cast_nonneg _)
    (Finset.mem_range.mpr (Nat.succ_pos n))

private lemma upper (m : ℕ) (b : Bool) (n : ℕ) :
    total m b n ≤ (2 : ℝ) ^ (2 * n) * (n + 1 : ℝ)^2 := by
  unfold total
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), (2 : ℝ) ^ (2*n) * (n+1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [formula m b h]
      apply mul_le_mul _ _ (Nat.cast_nonneg _) (by positivity)
      · apply pow_le_pow_right₀ (by norm_num)
        unfold bits
        omega
      · exact_mod_cast (show marks b i ≤ n + 1 by unfold marks; split <;> omega)
    _ = _ := by simp; ring


private lemma shape (m : ℕ) {n k : ℕ} (hn : 0 < (n : ℝ)) (hk : k ≤ n) :
    rate m (k / (n : ℝ)) * n =
      (2 * (n : ℝ) - bits m n k) * Real.log 2 := by
  unfold rate bits
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_min, Nat.cast_mul, Nat.cast_sub hk,
    Nat.cast_ofNat, mul_right_comm, add_mul, div_mul_cancel₀ _ hn.ne',
    max_mul_of_nonneg _ _ hn.le, zero_mul, sub_mul, div_mul_cancel₀ _ hn.ne',
    mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
  congr 1
  rcases le_total (k : ℝ) (m * ((n : ℝ) - k)) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

private lemma different (m n : ℕ) (hn : 0 < n) :
    law m false n 0 ≠ law m true n 0 := by
  have h : total m false n < total m true n := by
    apply Finset.sum_lt_sum
    · intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [formula m false hi', formula m true hi']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp [marks]
    · refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
      rw [formula m false le_rfl, formula m true le_rfl]
      apply mul_lt_mul_of_pos_left _ (by positivity)
      simp [marks, hn]
  change count m false n 0 / total m false n ≠ count m true n 0 / total m true n
  rw [base, base]
  exact ne_of_gt (div_lt_div_of_pos_left (by positivity)
    (lt_of_lt_of_le (by positivity) (lower m false n)) h)

private lemma small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.log ((n : ℝ) + 1) < ε * n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < ε / 6 by positivity)), eventually_ge_atTop 1] with n h hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change ‖Real.log ((n : ℝ) + 1)‖ ≤ ε / 6 * ‖(n : ℝ) + 1‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)] at h
  nlinarith [(le_abs_self _).trans h]

private lemma separate (m l : ℕ) (h : m < l) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, rate l x < rate m x := by
  let x : ℝ := (l + 1 : ℝ) / (l + 2)
  have hx : x < 1 := (div_lt_one (by positivity : (0 : ℝ) < l + 2)).mpr (by linarith)
  refine ⟨x, ⟨by unfold x; positivity, hx⟩, ?_⟩
  have a : 0 < x - l * (1 - x) := by
    have e : x * ((l : ℝ) + 2) = l + 1 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have d := mul_lt_mul_of_pos_right (show (m : ℝ) < l by exact_mod_cast h) (sub_pos.mpr hx)
  unfold rate
  apply mul_lt_mul_of_pos_right _ (Real.log_pos (by norm_num))
  rw [max_eq_right a.le, max_eq_right (by linarith : 0 ≤ x - m * (1 - x))]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_230586_c2.main := by
  refine ⟨?_, ?_, different, separate⟩
  · intro m b n k hk
    have hp : 0 < count m b n k := by
      rw [formula m b hk]
      have : 0 < marks b k := by unfold marks; split <;> omega
      positivity
    unfold count at hp
    exact_mod_cast hp
  intro m b ε he
  filter_upwards [small he, eventually_gt_atTop 0] with n hs hn
  intro k hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : (1 : ℝ) ≤ marks b k := by
    exact_mod_cast (show 1 ≤ marks b k by unfold marks; split <;> omega)
  have hm' : (marks b k : ℝ) ≤ n + 1 := by
    exact_mod_cast (show marks b k ≤ n + 1 by unfold marks; split <;> omega)
  have hp : 0 < (marks b k : ℝ) := by linarith
  have ht := lt_of_lt_of_le (by positivity) (lower m b n)
  have lo := Real.log_le_log (by positivity) (lower m b n)
  have hi := Real.log_le_log ht (upper m b n)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hi
  rw [Real.log_pow] at lo
  push_cast at hi lo
  have ml := Real.log_nonneg hm
  have mu := Real.log_le_log hp hm'
  change |-(Real.log (count m b n k / total m b n)) / n - rate m (k / (n : ℝ))| < ε
  rw [formula m b hk, Real.log_div (by positivity) ht.ne',
    Real.log_mul (by positivity) hp.ne', Real.log_pow, div_sub' hn'.ne', mul_comm (n : ℝ) (rate m _),
    shape m hn' hk, abs_div, abs_of_pos hn', div_lt_iff₀ hn', abs_lt]
  constructor <;> linarith
