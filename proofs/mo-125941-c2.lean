import OMAStatements.S_mo_125941_c2

open OMA.S_mo_125941_c2

private lemma altWait_zero : altWait 0 = 0 := by simp [altWait]
private lemma altWait_one : altWait 1 = 2 := by decide

private lemma altWait_succ (s : ℕ) :
    altWait (s + 1) = 2 * altWait s + (if s % 2 = 0 then 2 else 0) := by
  unfold altWait
  by_cases hs : s % 2 = 0
  · simp only [hs, ite_true]
    have hdiv : (s + 1 + 1) / 2 = (s + 1) / 2 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ, Finset.mul_sum]
    have hlast : s + 1 - 2 * ((s + 1) / 2) = 1 := by omega
    rw [hlast, pow_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hsub : s + 1 - 2 * j = (s - 2 * j) + 1 := by omega
    rw [hsub, pow_succ']
  · simp only [hs, ite_false, add_zero]
    have hdiv : (s + 1 + 1) / 2 = (s + 1) / 2 := by omega
    rw [hdiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hsub : s + 1 - 2 * j = (s - 2 * j) + 1 := by omega
    rw [hsub, pow_succ']

private lemma altWait_closed (k : ℕ) (hk : 1 ≤ k) :
    3 * altWait k = 2 ^ (k + 2) - (if k % 2 = 0 then 4 else 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [altWait_succ]
    have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
    have hge : 4 ≤ 2 ^ (k + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_cases hmod : k % 2 = 0
    · simp only [hmod, ite_true, show ¬ ((k + 1) % 2 = 0) by omega, ite_false] at ih ⊢
      omega
    · simp only [hmod, ite_false, show (k + 1) % 2 = 0 by omega, ite_true] at ih ⊢
      omega

private noncomputable def E (k : ℕ) (s : Fin (k + 1)) : ℝ :=
  (altWait k : ℝ) - (altWait s.val : ℝ)

private lemma E_step (k : ℕ) (s : Fin (k + 1)) (hs : s.val < k) :
    E k s = 1 + (E k (afterHead k s) + E k (afterTail k s)) / 2 := by
  unfold E afterHead afterTail
  simp only [hs, dite_true]
  by_cases hmod : s.val % 2 = 0
  · have hmod1 : ¬ s.val % 2 = 1 := by omega
    simp [hmod, hmod1, altWait_zero]
    have hsucc : (altWait (s.val + 1) : ℝ) = 2 * (altWait s.val : ℝ) + 2 := by
      have := altWait_succ s.val
      simp only [hmod, ite_true] at this
      exact_mod_cast this
    linarith
  · have hmod1 : s.val % 2 = 1 := by omega
    simp [hmod, hmod1, altWait_one]
    have hsucc : (altWait (s.val + 1) : ℝ) = 2 * (altWait s.val : ℝ) := by
      have := altWait_succ s.val
      simp only [hmod, ite_false, add_zero] at this
      exact_mod_cast this
    linarith

private noncomputable def err (k n : ℕ) (s : Fin (k + 1)) : ℝ :=
  E k s - capped k n s

private lemma err_zero (k : ℕ) (s : Fin (k + 1)) : err k 0 s = E k s := by
  simp [err, capped]

private lemma err_absorb (k n : ℕ) : err k n ⟨k, by omega⟩ = 0 := by
  cases n with
  | zero => simp [err, E, capped]
  | succ n => simp [err, E, capped]

private lemma err_succ (k n : ℕ) (s : Fin (k + 1)) (hs : s.val < k) :
    err k (n + 1) s = (err k n (afterHead k s) + err k n (afterTail k s)) / 2 := by
  simp only [err, capped, show s.val ≠ k by omega, ite_false]
  rw [E_step k s hs]
  ring

private lemma err_nonneg (k n : ℕ) : ∀ s : Fin (k + 1), 0 ≤ err k n s := by
  induction n with
  | zero =>
    intro s
    rw [err_zero, E]
    have hle : altWait s.val ≤ altWait k := by
      have hmono : ∀ a b, a ≤ b → altWait a ≤ altWait b := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ b _ ih => rw [altWait_succ]; omega
      exact hmono s.val k (by omega)
    have : (altWait s.val : ℝ) ≤ (altWait k : ℝ) := Nat.cast_le.mpr hle
    linarith
  | succ n ih =>
    intro s
    by_cases hs : s.val < k
    · rw [err_succ k n s hs]
      linarith [ih (afterHead k s), ih (afterTail k s)]
    · have hsk : s = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
      rw [hsk, err_absorb]

private lemma err_le_max (k n : ℕ) (M : ℝ) (hM : ∀ s, err k n s ≤ M) :
    ∀ s, err k (n + 1) s ≤ M := by
  intro s
  by_cases hs : s.val < k
  · rw [err_succ k n s hs]
    linarith [hM (afterHead k s), hM (afterTail k s)]
  · have hsk : s = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
    rw [hsk, err_absorb]
    exact (err_nonneg k n ⟨k, by omega⟩).trans (hM ⟨k, by omega⟩)

private lemma err_le_add (k n d : ℕ) (M : ℝ) (hM : ∀ s, err k n s ≤ M) :
    ∀ s, err k (n + d) s ≤ M := by
  induction d with
  | zero => simpa using hM
  | succ d ih => exact err_le_max k (n + d) M ih

private lemma err_decay_step (k : ℕ) (n : ℕ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ s, err k n s ≤ M) :
    ∀ j : ℕ, ∀ s : Fin (k + 1), k - s.val ≤ j →
      err k (n + j) s ≤ (1 - (1 / 2 : ℝ) ^ j) * M := by
  intro j
  induction j with
  | zero =>
    intro s hs
    have hsk : s = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
    rw [hsk, err_absorb]
    norm_num
  | succ j ih =>
    intro s hs
    by_cases hlt : s.val < k
    · rw [show n + (j + 1) = (n + j) + 1 by omega, err_succ k (n + j) s hlt]
      by_cases hmod : s.val % 2 = 0
      · have hH : afterHead k s = ⟨s.val + 1, by omega⟩ := by simp [afterHead, hlt, hmod]
        have h1 : err k (n + j) (afterHead k s) ≤ (1 - (1 / 2 : ℝ) ^ j) * M := by
          rw [hH]; exact ih ⟨s.val + 1, by omega⟩ (by simp; omega)
        have h2 : err k (n + j) (afterTail k s) ≤ M := err_le_add k n j M hM _
        rw [pow_succ]
        linarith
      · have hmod1 : s.val % 2 = 1 := by omega
        have hT : afterTail k s = ⟨s.val + 1, by omega⟩ := by simp [afterTail, hlt, hmod1]
        have h1 : err k (n + j) (afterTail k s) ≤ (1 - (1 / 2 : ℝ) ^ j) * M := by
          rw [hT]; exact ih ⟨s.val + 1, by omega⟩ (by simp; omega)
        have h2 : err k (n + j) (afterHead k s) ≤ M := err_le_add k n j M hM _
        rw [pow_succ]
        linarith
    · have hsk : s = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
      rw [hsk, err_absorb]
      have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith

private lemma err_block_decay (k : ℕ) (m : ℕ) :
    ∀ s : Fin (k + 1), err k (m * k) s ≤ (1 - (1 / 2 : ℝ) ^ k) ^ m * (altWait k : ℝ) := by
  induction m with
  | zero =>
    intro s
    simp only [zero_mul, pow_zero, one_mul, err_zero, E]
    linarith [show (0 : ℝ) ≤ (altWait s.val : ℝ) by positivity]
  | succ m ih =>
    intro s
    rw [Nat.succ_mul]
    have hM0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ m * (altWait k : ℝ) := by
      have h1 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      positivity
    have h := err_decay_step k (m * k) ((1 - (1 / 2 : ℝ) ^ k) ^ m * (altWait k : ℝ)) hM0 ih k s
      (by omega)
    rw [pow_succ']
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_125941_c2.main := by
  refine ⟨?_, altWait_closed, by decide⟩
  intro k hk
  have hq0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hq1 : 1 - (1 / 2 : ℝ) ^ k < 1 := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  have htend_pow : Filter.Tendsto (fun m : ℕ => (1 - (1 / 2 : ℝ) ^ k) ^ m * (altWait k : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (altWait k : ℝ)
  have htend_div : Filter.Tendsto (fun n : ℕ => (1 - (1 / 2 : ℝ) ^ k) ^ (n / k) * (altWait k : ℝ))
      Filter.atTop (nhds 0) :=
    htend_pow.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * k, fun n hn => by
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hn⟩)
  have htend_err : Filter.Tendsto (fun n : ℕ => err k n ⟨0, by omega⟩) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => err_nonneg k n ⟨0, by omega⟩) (fun n => ?_) htend_div
    have hdiv : n = (n / k) * k + n % k := by
      have := Nat.div_add_mod n k; linarith
    conv_lhs => rw [hdiv]
    exact err_le_add k ((n / k) * k) (n % k) _ (err_block_decay k (n / k)) ⟨0, by omega⟩
  have hcap : ∀ n, capped k n ⟨0, by omega⟩ = (altWait k : ℝ) - err k n ⟨0, by omega⟩ := by
    intro n
    simp only [err, E, altWait_zero, Nat.cast_zero, sub_zero]
    ring
  simp_rw [hcap]
  simpa using tendsto_const_nhds.sub htend_err
