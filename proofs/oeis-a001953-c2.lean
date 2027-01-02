import OMAStatements.S_oeis_a001953_c2
open OMA.S_oeis_a001953_c2 Filter Topology

noncomputable section
private def F (c x : ℝ) := 1 / (2*x*(x+1)+c)
private def D (c : ℝ) (m k : ℕ) := F c (m+k : ℝ) - F c ((m : ℝ)+k+1)

private lemma bounds (m k : ℕ) :
    0 < D 1 m k ∧ D 1 m k < 1 / ((m : ℝ)+k+1)^3 ∧
    1 / ((m : ℝ)+k+1)^3 < D (1/2) m k := by
  unfold D F
  have h : 0 ≤ (m : ℝ)+k := by positivity
  generalize (m : ℝ) + k = x at h ⊢
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> nlinarith [sq_nonneg x]

private lemma telescope (m : ℕ) (c : ℝ) (hc : 0 < c) (hp : ∀ k, 0 ≤ D c m k) :
    HasSum (D c m) (F c m) := by
  let f : ℕ → ℝ := fun k => F c ((m : ℝ)+k)
  have ht : Tendsto f atTop (𝓝 0) := by
    unfold f F
    simp only [one_div]
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro k
    nlinarith [show (0:ℝ) ≤ m by positivity, show (0:ℝ) ≤ k by positivity,
      sq_nonneg ((m : ℝ)+k)]
  rw [hasSum_iff_tendsto_nat_of_nonneg hp]
  have he : D c m = fun k => f k - f (k+1) := by
    funext k
    simp [D, f, add_assoc]
  rw [he]
  simp only [Finset.sum_range_sub']
  simpa [show f 0 = F c m by simp [f]] using (tendsto_const_nhds (x := f 0)).sub ht

private lemma tail (m : ℕ) : F 1 m < s m ∧ s m < F (1/2) m := by
  let g : ℕ → ℝ := fun k => 1 / ((m : ℝ)+k+1)^3
  have l := telescope m 1 (by norm_num) (fun k => (bounds m k).1.le)
  have u := telescope m (1/2) (by norm_num) (fun k =>
    le_trans (by unfold g; positivity : 0 ≤ g k) (bounds m k).2.2.le)
  have hg : Summable g := Summable.of_nonneg_of_le (fun k => by unfold g; positivity)
    (fun k => (bounds m k).2.2.le) u.summable
  rw [← l.tsum_eq, ← u.tsum_eq]
  exact ⟨l.summable.tsum_lt_tsum (fun k => (bounds m k).2.1.le) (bounds m 0).2.1 hg,
    hg.tsum_lt_tsum (fun k => (bounds m k).2.2.le) (bounds m 0).2.2 u.summable⟩

private def t (n : ℕ) : ℝ := n / Real.sqrt 2

private lemma sqt (n : ℕ) : 2 * t n ^ 2 = (n : ℝ)^2 := by
  unfold t
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private lemma rounding (n : ℕ) :
    (a n : ℝ) - 1/2 < t n ∧ t n < (a n : ℝ) + 1/2 := by
  have h : (a n : ℝ) ≤ t n + 1/2 := Nat.floor_le (by positivity)
  have j : t n + 1/2 < (a n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, by linarith⟩
  by_contra! he
  have e : t n = (a n : ℝ) - 1/2 := by linarith
  have p := sqt n
  rw [e] at p
  have q : 4 * a n ^ 2 + 1 = 2 * n ^ 2 + 4 * a n := by
    exact_mod_cast (show 4 * (a n : ℝ)^2 + 1 = 2 * (n : ℝ)^2 + 4 * a n by linarith)
  omega

private lemma inequalities (n : ℕ) (hn : 1 ≤ n) :
    s (a n) < 1 / (n : ℝ)^2 ∧ 1 / (n : ℝ)^2 < s (a n - 1) := by
  obtain ⟨h,j⟩ := rounding n
  have ht : 0 ≤ t n := by unfold t; positivity
  have ha : 1 ≤ a n := by
    by_contra! he
    rw [show a n = 0 by omega, Nat.cast_zero] at j
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sqt n]
  have ha' : (1:ℝ) ≤ a n := by exact_mod_cast ha
  have p : 2 * a n ^ 2 < n ^ 2 + 2 * a n := by
    exact_mod_cast (show 2 * (a n : ℝ)^2 < (n : ℝ)^2 + 2 * a n by
      nlinarith [sqt n, mul_self_lt_mul_self (by linarith : 0 ≤ (a n : ℝ) - 1/2) h])
  have q : 2 * (a n : ℝ)^2 + 1 ≤ (n : ℝ)^2 + 2 * a n := by
    exact_mod_cast Nat.succ_le_of_lt p
  constructor
  · apply (tail (a n)).2.trans
    unfold F
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [sqt n, mul_self_lt_mul_self ht j]
  · apply lt_of_le_of_lt _ (tail (a n - 1)).1
    unfold F
    have hl : 1 / (n : ℝ)^2 ≤ F 1 (↑(a n - 1 : ℕ)) := by
      unfold F
      apply one_div_le_one_div_of_le (by positivity)
      rw [Nat.cast_sub ha, Nat.cast_one]
      nlinarith
    exact hl

private lemma step (n i j : ℕ) (x y b : ℝ) (hb : 1 < b)
    (hx : x*b = n) (hy : y*b = (n : ℝ)+1)
    (hi : (i : ℝ)-1/2 < x ∧ x < (i : ℝ)+1/2)
    (hj : (j : ℝ)-1/2 < y ∧ y < (j : ℝ)+1/2) :
    (j = i ∨ j = i+1) ∧ (j = i+1 ↔ ∃ k, beatty b k = n) := by
  have bp : 0 < b := by linarith
  have xy : x < y := lt_of_mul_lt_mul_right (by linarith : x*b < y*b) bp.le
  have yx : y < x+1 := lt_of_mul_lt_mul_right (by nlinarith : y*b < (x+1)*b) bp.le
  have p : i < j+1 := by exact_mod_cast (show (i : ℝ) < j+1 by linarith)
  have q : j < i+2 := by exact_mod_cast (show (j : ℝ) < i+2 by linarith)
  refine ⟨by omega, ?_⟩
  constructor
  · intro e
    subst j
    push_cast at hj
    refine ⟨i, (Nat.floor_eq_iff (by positivity : 0 ≤ ((i : ℝ)+1/2)*b)).2 ?_⟩
    rw [← hy, ← hx]
    exact ⟨(mul_lt_mul_of_pos_right hi.2 bp).le, mul_lt_mul_of_pos_right (by linarith) bp⟩
  · rintro ⟨k,hk⟩
    obtain ⟨l,u⟩ := (Nat.floor_eq_iff (by positivity : 0 ≤ ((k : ℝ)+1/2)*b)).1 hk
    rw [← hx] at l
    rw [← hy] at u
    have l' := le_of_mul_le_mul_right l bp
    have u' := lt_of_mul_lt_mul_right u bp.le
    have r : i < k+1 := by exact_mod_cast (show (i : ℝ) < k+1 by linarith)
    have s' : k < j := by exact_mod_cast (show (k : ℝ) < j by linarith)
    omega

private lemma a_le (n : ℕ) : a n ≤ n := by
  have h := rounding n
  have ht : t n ≤ n := by
    unfold t
    apply div_le_self (by positivity)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have p : a n < n+1 := by exact_mod_cast (show (a n : ℝ) < n+1 by linarith)
  omega

private lemma complement (n : ℕ) :
    (↑(n - a n : ℕ) : ℝ)-1/2 < (n : ℝ)-t n ∧
    (n : ℝ)-t n < (↑(n - a n : ℕ) : ℝ)+1/2 := by
  have h := rounding n
  rw [Nat.cast_sub (a_le n)]
  constructor <;> linarith

private lemma mulT (n : ℕ) : t n * Real.sqrt 2 = n :=
  div_mul_cancel₀ _ (by positivity)

private lemma mulC (n : ℕ) : ((n : ℝ)-t n)*(2+Real.sqrt 2) = n := by
  have h := mulT n
  have e : (n : ℝ)*Real.sqrt 2 = 2*t n := by
    rw [← h, mul_assoc, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_comm]
  linarith

end

theorem OMA.solution : type_of% @OMA.S_oeis_a001953_c2.main := by
  refine ⟨inequalities, fun n => ?_⟩
  have hb : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  obtain ⟨p,q⟩ := step n _ _ _ _ _ hb (mulT n) (by simpa using mulT (n+1))
    (rounding n) (rounding (n+1))
  have r := (step n _ _ _ _ _ (by linarith : 1 < 2+Real.sqrt 2) (mulC n)
    (by simpa using mulC (n+1)) (complement n) (complement (n+1))).2
  dsimp only
  rw [← q, ← r]
  have hn := a_le n
  omega
