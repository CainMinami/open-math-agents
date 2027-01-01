import OMAStatements.S_mo_335539_c2

open OMA.S_mo_335539_c2 Filter
namespace RunExample
noncomputable section

def height (m : ℕ) (p : ℕ → ℝ) (last : ℝ) : ℝ :=
  6 + |last| + |p (2*m+1)| + |p (2*m+2)|

def state : ℕ → (ℕ → ℝ) × ℝ
  | 0 => (partialCoeff (fun _ => 0) 0, 0)
  | m+1 =>
    let q := state m
    let t := height m q.1 q.2
    (step (step q.1 (2*m+1) t) (2*m+2) (t+1), t+1)

def T (m : ℕ) := height m (state m).1 (state m).2

def f (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i % 2 = 1 then T (i/2) else T (i/2-1) + 1

lemma oddF (m : ℕ) : f (2*m+1) = T m := by
  unfold f
  rw [if_neg (by omega), if_pos (by omega), show (2*m+1)/2 = m by omega]

lemma evenF (m : ℕ) : f (2*m+2) = T m + 1 := by
  unfold f
  rw [if_neg (by omega), if_neg (by omega), show (2*m+2)/2-1 = m by omega]

lemma pairState (m : ℕ) : partialCoeff f (2*m) = (state m).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, partialCoeff, partialCoeff, ih, oddF, evenF]
    rfl

lemma unchanged (p : ℕ → ℝ) (t : ℝ) {k i : ℕ} (h : k < i) :
    step p i t k = p k := by
  simp [step, Nat.div_eq_of_lt h]

lemma linearStep (p : ℕ → ℝ) (t : ℝ) {k i : ℕ} (lo : i ≤ k) (hi : k < 2*i) :
    step p i t k = p k - t * p (k-i) := by
  have hd : k / i = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  simp [step, hd, binomTerm, sub_eq_add_neg]

lemma baseTwo : coeff f 2 = 8 := by
  change partialCoeff f (2*0+2) 2 = _
  rw [partialCoeff, partialCoeff, evenF 0, oddF 0]
  norm_num [step, binomTerm, Finset.sum_range_succ, Nat.factorial, T, state, height, partialCoeff]

lemma Tzero : T 0 = 6 := by
  norm_num [T, height, state, partialCoeff]

lemma growth (m : ℕ) : T m + 1 < T (m+1) := by
  have e : (state (m+1)).2 = T m + 1 := rfl
  change T m + 1 < height (m+1) _ _
  unfold height
  rw [e]
  linarith [le_abs_self (T m + 1), abs_nonneg ((state (m+1)).1 (2*(m+1)+1)),
    abs_nonneg ((state (m+1)).1 (2*(m+1)+2))]

lemma increasing : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | n
  · change (0 : ℝ) < f (2*0+1)
    rw [oddF, Tzero]
    norm_num
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show n = 2*m by omega, oddF, evenF]
    linarith
  · rw [show n = 2*m+1 by omega, evenF, show 2*m+1+1+1 = 2*(m+1)+1 by omega, oddF]
    exact growth m

lemma unboundedF : Tendsto f atTop atTop := by
  have bound (m : ℕ) : (m : ℝ) ≤ T m := by
    induction m with
    | zero => rw [Tzero]; norm_num
    | succ m ih => push_cast; linarith [growth m]
  apply tendsto_atTop.2
  intro r
  obtain ⟨m, hm⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop (2*m+1)] with i hi
  apply le_trans _ (increasing.monotone hi)
  rw [oddF]
  exact hm.le.trans (bound m)

lemma constantTerm (n : ℕ) : partialCoeff f n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialCoeff, unchanged _ _ (by omega), ih]

lemma firstTerm (n : ℕ) : partialCoeff f (n+1) 1 = -6 := by
  induction n with
  | zero =>
    rw [partialCoeff, linearStep _ _ (by omega) (by omega), oddF 0, Tzero]
    norm_num [partialCoeff]
  | succ n ih => rw [partialCoeff, unchanged _ _ (by omega), ih]

lemma oddSign (m : ℕ) : coeff f (2*m+1) < 0 := by
  unfold coeff
  rw [partialCoeff, linearStep _ _ le_rfl (by omega), Nat.sub_self, constantTerm,
    oddF, pairState]
  unfold T height
  linarith [le_abs_self ((state m).1 (2*m+1)), abs_nonneg (state m).2,
    abs_nonneg ((state m).1 (2*m+2))]

lemma evenSign (m : ℕ) : 0 ≤ coeff f (2*m) := by
  cases m with
  | zero => exact zero_le_one
  | succ m =>
    rw [show 2*(m+1) = 2*m+2 by omega]
    by_cases h : m = 0
    · subst m
      change 0 ≤ coeff f 2
      rw [baseTwo]
      norm_num
    unfold coeff
    rw [partialCoeff, linearStep _ _ le_rfl (by omega), Nat.sub_self, constantTerm,
      partialCoeff, linearStep _ _ (by omega) (by omega),
      show 2*m+2-(2*m+1) = 1 by omega, evenF, oddF]
    have h1 : partialCoeff f (2*m) 1 = -6 := by
      convert firstTerm (2*m-1) using 2
      omega
    rw [h1, pairState]
    unfold T height
    linarith [neg_le_abs ((state m).1 (2*m+2)), abs_nonneg (state m).2,
      abs_nonneg ((state m).1 (2*m+1)), abs_nonneg ((state m).1 (2*m+2))]

end
end RunExample

open RunExample in
theorem OMA.solution : type_of% @OMA.S_mo_335539_c2.main := by
  refine ⟨f, fun _ => 1, fun i hi => increasing hi, increasing, unboundedF,
    ⟨id, rfl, ?_⟩, fun _ => rfl, ?_⟩
  · intro m
    refine ⟨Nat.zero_lt_one, rfl, ?_, ?_⟩
    · change ∀ k, m ≤ k → k < m+1 → _
      intro k hl hu
      obtain rfl : k = m := by omega
      exact Iff.rfl
    · change ¬ (0 ≤ coeff f (m+1) ↔ 0 ≤ coeff f m)
      intro he
      rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [show m = 2*j by omega] at he
        exact (oddSign j).not_ge (he.mpr (evenSign j))
      · rw [show m = 2*j+1 by omega, show 2*j+1+1 = 2*(j+1) by omega] at he
        exact (oddSign j).not_ge (he.mp (evenSign (j+1)))
  · intro ht
    obtain ⟨n, hn⟩ := (tendsto_atTop.1 ht 2).exists
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hn
