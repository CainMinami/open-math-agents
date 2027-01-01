import OMAStatements.S_oeis_a001954_c2

open Filter Topology Real OMA.S_oeis_a001954_c2

private noncomputable def b (c x : ℝ) := 1 / (2*x*(x+1)+c)

private lemma telescope (m : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hp : 0 < (m : ℝ) ∨ 0 < c) :
    HasSum (fun j : ℕ => b c (m+j) - b c (m+j+1)) (b c m) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => ?_) _).2
  · let f (j : ℕ) := b c (m+j)
    have ht : Tendsto f atTop (𝓝 0) := by
      simp only [f, b, one_div]
      apply Tendsto.inv_tendsto_atTop
      refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
      intro j
      nlinarith [sq_nonneg ((m : ℝ)+j)]
    have eq (n : ℕ) : (∑ j ∈ Finset.range n, (b c (m+j) - b c (m+j+1))) =
        b c m - f n := by
      simpa [f, add_assoc] using Finset.sum_range_sub' f n
    simp only [eq]
    simpa using (tendsto_const_nhds (x := b c m)).sub ht
  · apply sub_nonneg.mpr
    unfold b
    apply one_div_le_one_div_of_le
    · rcases hp with h|h <;> positivity
    · nlinarith

private lemma conv (m : ℕ) :
    Summable (fun j : ℕ => 1 / ((m : ℝ)+j+1)^3) := by
  have h : Summable (fun j : ℕ => 1 / (j : ℝ)^3) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  simpa [add_assoc, add_comm, add_left_comm] using (summable_nat_add_iff (m+1)).2 h

private lemma upper (m : ℕ) (hm : 0 < (m : ℝ)) : s m < b 0 m := by
  have t := telescope m 0 le_rfl (.inl hm)
  have h (j : ℕ) : 1 / ((m : ℝ)+j+1)^3 < b 0 (m+j) - b 0 (m+j+1) := by
    generalize hx : (m : ℝ)+j = x
    have hx' : 0 < x := hx ▸ by positivity
    simp only [b, add_zero]
    field_simp
    nlinarith
  exact (Summable.tsum_lt_tsum (fun j => (h j).le) (h 0) (conv m) t.summable).trans_eq t.tsum_eq

private lemma lower (m : ℕ) : b 1 m < s m := by
  have t := telescope m 1 (by norm_num) (.inr one_pos)
  have h (j : ℕ) : b 1 (m+j) - b 1 (m+j+1) < 1 / ((m : ℝ)+j+1)^3 := by
    generalize hx : (m : ℝ)+j = x
    have hx' : 0 ≤ x := hx ▸ by positivity
    unfold b
    field_simp
    linarith
  exact t.tsum_eq.symm.trans_lt (Summable.tsum_lt_tsum (fun j => (h j).le) (h 0) t.summable (conv m))

private noncomputable def x (n : ℕ) : ℝ := n / √2

private lemma xsq (n : ℕ) : 2 * x n ^ 2 = (n : ℝ)^2 := by
  unfold x
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private lemma near (n : ℕ) :
    (a n : ℝ) - 1/2 < x n ∧ x n < (a n : ℝ) + 1/2 := by
  have h : (a n : ℝ) ≤ x n + 1/2 := Nat.floor_le (by unfold x; positivity : 0 ≤ x n + 1/2)
  have g : x n + 1/2 < (a n : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, by linarith⟩
  by_contra! e
  have he : x n = (a n : ℝ) - 1/2 := by linarith
  have ht := xsq n
  rw [he] at ht
  have hi : 2 * (n : ℤ)^2 = 4 * (a n : ℤ)^2 - 4 * (a n : ℤ) + 1 := by
    exact_mod_cast (show 2 * (n : ℝ)^2 = 4 * (a n : ℝ)^2 - 4 * (a n : ℝ) + 1 by linarith)
  omega

private lemma tails (n : ℕ) (hn : 1 ≤ n) :
    s (a n) < 1 / (n : ℝ)^2 ∧ 1 / (n : ℝ)^2 < s (a n - 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ x n := by unfold x; positivity
  obtain ⟨hl,hu⟩ := near n
  have hp : 1 ≤ a n := by
    by_contra! hh
    have hz : a n = 0 := by omega
    rw [hz, Nat.cast_zero] at hu
    nlinarith [xsq n]
  have hp' : (1 : ℝ) ≤ a n := by exact_mod_cast hp
  have i : 2*(n : ℤ)^2 < 4*(a n : ℤ)*((a n : ℤ)+1)+1 := by
    exact_mod_cast (show 2*(n : ℝ)^2 < 4*(a n : ℝ)*((a n : ℝ)+1)+1 by
      nlinarith [xsq n])
  have j : 4*((a n : ℤ)-1)*(a n : ℤ)+1 < 2*(n : ℤ)^2 := by
    exact_mod_cast (show 4*((a n : ℝ)-1)*(a n : ℝ)+1 < 2*(n : ℝ)^2 by
      nlinarith [xsq n])
  have u : (n : ℤ)^2 ≤ 2*(a n : ℤ)*((a n : ℤ)+1) := by linarith
  have l : 2*((a n : ℤ)-1)*(a n : ℤ)+1 ≤ (n : ℤ)^2 := by linarith
  constructor
  · apply (upper (a n) (by linarith)).trans_le
    unfold b
    rw [add_zero]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast u
  · apply lt_of_le_of_lt _ (lower (a n - 1))
    unfold b
    apply one_div_le_one_div_of_le (by positivity)
    rw [Nat.cast_sub hp, Nat.cast_one, sub_add_cancel]
    exact_mod_cast l

private lemma positions (n p q : ℕ) (r y z : ℝ) (hr : 0 < r)
    (hy : y*r = n) (hz : z*r = (n : ℝ)+1)
    (py : (p : ℝ)-1/2 < y ∧ y < (p : ℝ)+1/2)
    (qz : (q : ℝ)-1/2 < z ∧ z < (q : ℝ)+1/2) :
    p < q ↔ ∃ k : ℕ, ⌊((k : ℝ)+1/2)*r⌋₊ = n := by
  constructor
  · intro h
    have h' : (p : ℝ)+1 ≤ q := by exact_mod_cast h
    refine ⟨p, (Nat.floor_eq_iff (by positivity)).2 ⟨?_, ?_⟩⟩
    · rw [← hy]
      exact mul_le_mul_of_nonneg_right py.2.le hr.le
    · rw [← hz]
      exact mul_lt_mul_of_pos_right (by linarith [qz.1]) hr
  · rintro ⟨k,hk⟩
    obtain ⟨h,g⟩ := (Nat.floor_eq_iff (by positivity : 0 ≤ ((k : ℝ)+1/2)*r)).1 hk
    rw [← hy] at h
    rw [← hz] at g
    have u := (mul_le_mul_iff_left₀ hr).mp h
    have v := (mul_lt_mul_iff_left₀ hr).mp g
    have i : p < k+1 := by exact_mod_cast (show (p : ℝ) < k+1 by linarith [py.1])
    have j : k < q := by exact_mod_cast (show (k : ℝ) < q by linarith [qz.2])
    omega

private lemma le_index (n : ℕ) : a n ≤ n := by
  have hr : 1 ≤ √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  have h : x n ≤ n := div_le_self (by positivity) hr
  have h' : (a n : ℝ) < n + 1 := by linarith [(near n).1]
  exact Nat.le_of_lt_succ (by exact_mod_cast h')

private lemma complement (n : ℕ) :
    ((n - a n : ℕ) : ℝ)-1/2 < n - x n ∧
    (n : ℝ) - x n < ((n - a n : ℕ) : ℝ)+1/2 := by
  rw [Nat.cast_sub (le_index n)]
  constructor <;> linarith [(near n).1, (near n).2]

private lemma prodX (n : ℕ) : x n * √2 = n :=
  div_mul_cancel₀ _ (by positivity)

private lemma prodY (n : ℕ) : ((n : ℝ) - x n) * (2 + √2) = n := by
  have h := congrArg (fun t : ℝ => t * √2) (prodX n)
  change x n * √2 * √2 = (n : ℝ) * √2 at h
  rw [mul_assoc, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith [prodX n]

theorem OMA.solution : type_of% @OMA.S_oeis_a001954_c2.main := by
  refine ⟨tails, ?_⟩
  intro n
  dsimp only
  have step : x (n+1) = x n + 1 / √2 := by simp [x, add_div]
  have small : (1 : ℝ) / √2 ≤ 1 := div_le_self (by norm_num) (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)])
  have pos : (0 : ℝ) < 1 / √2 := by positivity
  obtain ⟨h,g⟩ := near n
  obtain ⟨h',g'⟩ := near (n+1)
  have lo : a n < a (n+1)+1 := by
    exact_mod_cast (show (a n : ℝ) < a (n+1)+1 by linarith)
  have hi : a (n+1) < a n + 2 := by
    exact_mod_cast (show (a (n+1) : ℝ) < a n + 2 by linarith)
  have h1 : a n < a (n+1) ↔ ∃ k, A001953 k = n :=
    positions n _ _ (√2) (x n) (x (n+1)) (by positivity) (prodX n)
      (by simpa using prodX (n+1)) (near n) (near (n+1))
  have h0 : n - a n < n+1 - a (n+1) ↔ ∃ k, A001954 k = n :=
    positions n _ _ (2+√2) ((n : ℝ)-x n) (((n+1 : ℕ) : ℝ)-x (n+1)) (by positivity) (prodY n)
      (by simpa using prodY (n+1)) (complement n) (complement (n+1))
  rw [← h0, ← h1]
  have := le_index n
  omega
