import OMAStatements.S_oeis_a289036_c2
open OMA.S_oeis_a289036_c2 Filter Topology

private lemma base : endPos 0 = 0 := by rw [endPos]; simp

private lemma bounds (m : ℕ) : 3*m ≤ endPos m ∧ endPos m ≤ 4*m := by
  rw [endPos]
  generalize h : Nat.findGreatest (fun j => (if _h : j < m then decide (endPos j ≤ 2*m+1) else false) = true) m = j
  have hj : j ≤ m := by rw [← h]; exact Nat.findGreatest_le m
  omega

private lemma block (m : ℕ) (hm : 0 < m) :
    ∃ j : ℕ, j < m ∧ endPos m + j = 4*m ∧ endPos j ≤ 2*m+1 ∧
      (j+1 = m ∨ (j+1 < m ∧ 2*m+1 < endPos (j+1))) := by
  let P := fun j => (if _h : j < m then decide (endPos j ≤ 2*m+1) else false) = true
  let j := Nat.findGreatest P m
  have hs : P j := Nat.findGreatest_spec (Nat.zero_le m) (by simp [P, hm, base])
  simp [P] at hs
  refine ⟨j, hs.1, ?_, hs.2, ?_⟩
  · rw [endPos]
    change 4*m - j + j = _
    omega
  · by_cases he : j+1 = m
    · exact Or.inl he
    right
    refine ⟨by omega, ?_⟩
    by_contra! h
    have hh : j+1 ≤ j := Nat.le_findGreatest (by omega : j+1 ≤ m)
      (show P (j+1) by simp [P, show j+1 < m by omega, h])
    omega

private lemma root : 1 < (Real.sqrt 2) ∧ (Real.sqrt 2) < 2 ∧ (Real.sqrt 2)^2 = 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have := Real.sqrt_nonneg 2
  exact ⟨by nlinarith, by nlinarith, h⟩

private lemma err (m : ℕ) :
    (2+(Real.sqrt 2))*m - 4 ≤ (endPos m : ℝ) ∧ (endPos m : ℝ) ≤ (2+(Real.sqrt 2))*m + 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m = 0
    · simp [hz, base]
    obtain ⟨j,hj,he,hl,hu⟩ := block m (by omega)
    obtain ⟨hr,hr',hs⟩ := root
    have e : (endPos m : ℝ) + j = 4*m := by exact_mod_cast he
    have l : (endPos j : ℝ) ≤ 2*m+1 := by exact_mod_cast hl
    have u : 2*(m:ℝ)+1 ≤ (2+(Real.sqrt 2))*(j+1:ℝ)+4 := by
      rcases hu with h|⟨lt,h⟩
      · rw [show (j:ℝ)+1 = m by exact_mod_cast h]
        nlinarith
      · have t : 2*(m:ℝ)+1 < endPos (j+1) := by exact_mod_cast h
        have b := (ih (j+1) lt).2
        push_cast at b
        linarith
    have id : (2+(Real.sqrt 2))*((2-(Real.sqrt 2))*m) = 2*(m:ℝ) := by linear_combination -(m:ℝ)*hs
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < 2+(Real.sqrt 2) by linarith)
      linarith only [id, hr, l, (ih j hj).1, congrArg (fun x : ℝ => (2+(Real.sqrt 2))*x) e]
    · apply le_of_mul_le_mul_left _ (show 0 < 2+(Real.sqrt 2) by linarith)
      linarith only [id, hr, u, congrArg (fun x : ℝ => (2+(Real.sqrt 2))*x) e]

private lemma posInfo (n : ℕ) :
    ∃ j : ℕ, a n = n+j ∧ endPos j ≤ n+j ∧ n+(j+1) < endPos (j+1) ∧
      (3 ≤ n → 1 ≤ j) := by
  let P := fun j => endPos j ≤ n+j
  let j := Nat.findGreatest P n
  have h : P j := Nat.findGreatest_spec (Nat.zero_le n) (by simp [P, base])
  change endPos j ≤ n+j at h
  refine ⟨j, rfl, h, ?_, ?_⟩
  · by_contra! bad
    have := (bounds (j+1)).1
    have hh : j+1 ≤ j := Nat.le_findGreatest (P := P) (by omega : j+1 ≤ n) bad
    omega
  · intro hn
    have := (bounds 1).2
    exact Nat.le_findGreatest (P := P) (by omega : 1 ≤ n) (by unfold P; omega)

private lemma approxPos (n : ℕ) :
    (Real.sqrt 2)*n - 4 ≤ (a n : ℝ) ∧ (a n : ℝ) ≤ (Real.sqrt 2)*n + 4 := by
  obtain ⟨j,e,l,u,_⟩ := posInfo n
  obtain ⟨hr,hr',hs⟩ := root
  have id : (1+(Real.sqrt 2))*((Real.sqrt 2)*n) = (2+(Real.sqrt 2))*(n:ℝ) := by linear_combination (n:ℝ)*hs
  have lo : (endPos j : ℝ) ≤ (n:ℝ)+j := by exact_mod_cast l
  have hi : (n:ℝ)+(j+1:ℝ) < endPos (j+1) := by exact_mod_cast u
  have b := (err (j+1)).2
  push_cast at b
  rw [e]
  push_cast
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 1+(Real.sqrt 2) by linarith)
    linarith only [id, hr, hi, b]
  · apply le_of_mul_le_mul_left _ (show 0 < 1+(Real.sqrt 2) by linarith)
    linarith only [id, hr, lo, (err j).1]

private lemma early (n : ℕ) (hn : n ≤ 2) : a n = n := by
  obtain ⟨j,e,l,_,_⟩ := posInfo n
  have := (bounds j).1
  obtain ⟨k,hk,he,_⟩ := block 1 (by decide)
  by_cases hj : j = 1
  · subst j
    omega
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a289036_c2.main := by
  refine ⟨?_, early 1 (by decide), early 2 (by decide), ?_⟩
  · have t := tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)
    have c : Tendsto (fun _ : ℕ => (Real.sqrt 2)) atTop (𝓝 (Real.sqrt 2)) := tendsto_const_nhds
    have l := c.sub t
    have u := c.add t
    rw [sub_zero] at l
    rw [add_zero] at u
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h : (0:ℝ) < n := by exact_mod_cast hn
      change (Real.sqrt 2) - 4/(n:ℝ) ≤ (a n : ℝ)/n
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h]
      linarith [(approxPos n).1]
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h : (0:ℝ) < n := by exact_mod_cast hn
      change (a n : ℝ)/n ≤ (Real.sqrt 2) + 4/(n:ℝ)
      rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ h]
      linarith [(approxPos n).2]
  · intro n hn
    have h : (0:ℝ) < n := by exact_mod_cast hn
    obtain ⟨j,e,l,_,p⟩ := posInfo n
    constructor
    · have b : (a n : ℝ)/n ≤ 2 := by
        rw [div_le_iff₀ h]
        have := (bounds j).1
        exact_mod_cast (show a n ≤ 2*n by omega)
      linarith [root.1]
    · by_cases big : 3 ≤ n
      · have b : (1:ℝ) < (a n : ℝ)/n := by
          rw [lt_div_iff₀ h, one_mul]
          have := p big
          exact_mod_cast (show n < a n by omega)
        exact iff_of_true (by linarith) big
      · rw [early n (by omega), div_self h.ne']
        exact iff_of_false (by linarith) big
