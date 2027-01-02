import OMAStatements.S_oeis_a279879_c2

/-! The even-stage live cells and odd-stage dead cells stay inside expanding
diamonds. On the axis each stage has a solid interval of deviations from the
background. The resulting geometric sums give the recurrence and series. -/

open OMA.S_oeis_a279879_c2 PowerSeries

namespace Rule213

private def rule (c l r d u : Bool) : Bool :=
  Nat.testBit 213 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

private theorem step (n : ℕ) (x y : ℤ) :
    state (n + 1) x y = rule (state n x y)
      (state n (x - 1) y) (state n (x + 1) y)
      (state n x (y - 1)) (state n x (y + 1)) := rfl

private theorem reflect (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    rw [step, step, ih x y, ih (x - 1) y, ih (x + 1) y,
      show -y - 1 = -(y + 1) by omega, show -y + 1 = -(y - 1) by omega,
      ih x (y + 1), ih x (y - 1)]
    unfold rule
    ac_rfl

private def Outside (k x y : ℤ) : Prop :=
  k < x + y ∨ k < x - y ∨ k < -x + y ∨ k < -x - y

private theorem exterior (k : ℕ) :
    (∀ x y, Outside k x y → state (2 * k) x y = false) ∧
    (∀ x y, Outside k x y → state (2 * k + 1) x y = true) := by
  have odd_of_even (m : ℕ)
      (even : ∀ x y, Outside m x y → state (2 * m) x y = false) :
      ∀ x y, Outside m x y → state (2 * m + 1) x y = true := by
    intro x y h
    rw [step, even x y h]
    by_cases hx : x < 0
    · rw [even (x - 1) y (by unfold Outside at *; omega)]
      cases state (2 * m) (x + 1) y <;> cases state (2 * m) x (y - 1) <;>
        cases state (2 * m) x (y + 1) <;> rfl
    · rw [even (x + 1) y (by unfold Outside at *; omega)]
      cases state (2 * m) (x - 1) y <;> cases state (2 * m) x (y - 1) <;>
        cases state (2 * m) x (y + 1) <;> rfl
  induction k with
  | zero =>
    have even : ∀ x y, Outside 0 x y → state (2 * 0) x y = false := by
      intro x y h
      have hne : ¬ (x = 0 ∧ y = 0) := by
        rintro ⟨rfl, rfl⟩
        simp [Outside] at h
      simp [state, hne]
    exact ⟨even, odd_of_even 0 even⟩
  | succ k ih =>
    have even : ∀ x y, Outside (k + 1) x y → state (2 * (k + 1)) x y = false := by
      intro x y h
      have near (u v : ℤ) (hx : x - 1 ≤ u) (hx' : u ≤ x + 1)
          (hy : y - 1 ≤ v) (hy' : v ≤ y + 1) (one : u = x ∨ v = y) :
          Outside k u v := by
        unfold Outside at *
        omega
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, step,
        ih.2 x y (near x y (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)),
        ih.2 (x - 1) y (near _ _ (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)),
        ih.2 (x + 1) y (near _ _ (by omega) (by omega) (by omega) (by omega) (Or.inr rfl)),
        ih.2 x (y - 1) (near _ _ (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)),
        ih.2 x (y + 1) (near _ _ (by omega) (by omega) (by omega) (by omega) (Or.inl rfl))]
      rfl
    exact ⟨even, odd_of_even (k + 1) even⟩

private def OnAxis (k : ℕ) (x : ℤ) : Prop := -(k : ℤ) ≤ x ∧ x ≤ k

private theorem baseEven (x : ℤ) (h : OnAxis 2 x) : state 4 x 0 = true := by
  unfold OnAxis at h
  rcases (show x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 by omega) with
    h | h | h | h | h <;> subst x <;> decide

private theorem baseOdd (x : ℤ) (h : OnAxis 1 x) : state 3 x 0 = false := by
  unfold OnAxis at h
  rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with
    h | h | h <;> subst x <;> decide

private theorem oddAxis {k : ℕ} (even : ∀ x, OnAxis k x → state (2 * k) x 0 = true)
    (x : ℤ) (hx : OnAxis k x) : state (2 * k + 1) x 0 = false := by
  have symmetry : state (2 * k) x (0 - 1) = state (2 * k) x (0 + 1) := by
    simpa using reflect (2 * k) x 1
  rw [step, even x hx, symmetry]
  unfold OnAxis at hx
  by_cases middle : -(k : ℤ) < x ∧ x < k
  · rw [even (x - 1) (by unfold OnAxis; omega),
      even (x + 1) (by unfold OnAxis; omega)]
    cases state (2 * k) x (0 + 1) <;> rfl
  · have above : Outside k x 1 := by unfold Outside; omega
    rw [show (0 : ℤ) + 1 = 1 by rfl, (exterior k).1 x 1 above]
    cases state (2 * k) (x - 1) 0 <;> cases state (2 * k) (x + 1) 0 <;> rfl

private theorem evenAxisNext {k : ℕ} (hk : 0 < k)
    (odd : ∀ x, OnAxis k x → state (2 * k + 1) x 0 = false)
    (x : ℤ) (hx : OnAxis (k + 1) x) : state (2 * (k + 1)) x 0 = true := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, step]
  by_cases h : OnAxis k x
  · rw [odd x h]
    unfold OnAxis at h
    by_cases left : -(k : ℤ) < x
    · rw [odd (x - 1) (by unfold OnAxis; omega)]
      cases state (2 * k + 1) (x + 1) 0 <;> cases state (2 * k + 1) x (0 - 1) <;>
        cases state (2 * k + 1) x (0 + 1) <;> rfl
    · rw [odd (x + 1) (by unfold OnAxis; omega)]
      cases state (2 * k + 1) (x - 1) 0 <;> cases state (2 * k + 1) x (0 - 1) <;>
        cases state (2 * k + 1) x (0 + 1) <;> rfl
  · unfold OnAxis at hx h
    have off (u v : ℤ) (h' : Outside k u v) := (exterior k).2 u v h'
    rw [off x 0 (by unfold Outside; omega), off x (0 - 1) (by unfold Outside; omega),
      off x (0 + 1) (by unfold Outside; omega)]
    by_cases left : x < 0
    · rw [odd (x + 1) (by unfold OnAxis; omega),
        off (x - 1) 0 (by unfold Outside; omega)]
      rfl
    · rw [odd (x - 1) (by unfold OnAxis; omega),
        off (x + 1) 0 (by unfold Outside; omega)]
      rfl

private theorem evenAxis (k : ℕ) (hk : 2 ≤ k) (x : ℤ) (hx : OnAxis k x) :
    state (2 * k) x 0 = true := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases h : 2 ≤ k
    · exact evenAxisNext (by omega) (oddAxis (ih h)) x hx
    · have : k = 1 := by omega
      subst k
      exact baseEven x hx

private theorem oddAxisAll (k : ℕ) (hk : 1 ≤ k) (x : ℤ) (hx : OnAxis k x) :
    state (2 * k + 1) x 0 = false := by
  by_cases h : 2 ≤ k
  · exact oddAxis (evenAxis k h) x hx
  · have : k = 1 := by omega
    subst k
    exact baseOdd x hx

private theorem a_reverse (n : ℕ) :
    a n = ∑ j ∈ Finset.range (n + 1), ((state n (-(j : ℤ)) 0).toNat : ℤ) * 2 ^ j := by
  unfold a
  rw [← Finset.sum_range_reflect (fun j =>
    ((state n (-(j : ℤ)) 0).toNat : ℤ) * 2 ^ j)]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ n := by have := Finset.mem_range.mp hj; omega
  have h₁ : n + 1 - 1 - j = n - j := by omega
  have h₂ : (j : ℤ) - n = -((n - j : ℕ) : ℤ) := by omega
  rw [h₁, h₂]

private theorem geom (n : ℕ) : ∑ j ∈ Finset.range n, (2 : ℤ) ^ j = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem lowSum (k n : ℕ) (h : k ≤ n) :
    (∑ j ∈ Finset.range (n + 1), if j ≤ k then (2 : ℤ) ^ j else 0) = 2 ^ (k + 1) - 1 := by
  rw [← Finset.sum_filter]
  have hf : (Finset.range (n + 1)).filter (· ≤ k) = Finset.range (k + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, geom]

private theorem aEven (k : ℕ) (hk : 2 ≤ k) : a (2 * k) = (2 : ℤ) ^ (k + 1) - 1 := by
  rw [a_reverse, ← lowSum k (2 * k) (by omega)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ≤ k
  · rw [if_pos h, evenAxis k hk (-(j : ℤ)) (by unfold OnAxis; omega)]
    simp
  · rw [if_neg h, (exterior k).1 (-(j : ℤ)) 0 (by unfold Outside; omega)]
    simp

private theorem aOdd (k : ℕ) (hk : 1 ≤ k) :
    a (2 * k + 1) = (2 : ℤ) ^ (2 * k + 2) - 2 ^ (k + 1) := by
  rw [a_reverse]
  calc
    _ = ∑ j ∈ Finset.range (2 * k + 1 + 1),
        ((2 : ℤ) ^ j - if j ≤ k then 2 ^ j else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : j ≤ k
          · rw [if_pos h, oddAxisAll k hk (-(j : ℤ)) (by unfold OnAxis; omega)]
            simp
          · rw [if_neg h, (exterior k).2 (-(j : ℤ)) 0 (by unfold Outside; omega)]
            simp
    _ = _ := by
      rw [Finset.sum_sub_distrib, geom, lowSum k (2 * k + 1) (by omega)]
      ring

private theorem recurrence (n : ℕ) (hn : 8 < n) :
    a n = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6) := by
  have odd (k : ℕ) :
      a (2 * k + 9) = 7 * a (2 * k + 7) - 14 * a (2 * k + 5) + 8 * a (2 * k + 3) := by
    rw [show 2 * k + 9 = 2 * (k + 4) + 1 by omega,
      show 2 * k + 7 = 2 * (k + 3) + 1 by omega,
      show 2 * k + 5 = 2 * (k + 2) + 1 by omega,
      show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
    rw [aOdd (k + 4) (by omega), aOdd (k + 3) (by omega),
      aOdd (k + 2) (by omega), aOdd (k + 1) (by omega)]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, pow_add]
    ring
  have even (k : ℕ) :
      a (2 * k + 10) = 7 * a (2 * k + 8) - 14 * a (2 * k + 6) + 8 * a (2 * k + 4) := by
    rw [show 2 * k + 10 = 2 * (k + 5) by omega,
      show 2 * k + 8 = 2 * (k + 4) by omega,
      show 2 * k + 6 = 2 * (k + 3) by omega,
      show 2 * k + 4 = 2 * (k + 2) by omega]
    simp only [aEven _ (by omega : 2 ≤ k + 5), aEven _ (by omega : 2 ≤ k + 4),
      aEven _ (by omega : 2 ≤ k + 3), aEven _ (by omega : 2 ≤ k + 2),
      Nat.add_assoc, Nat.reduceAdd, pow_add]
    ring
  rcases (show (∃ k, n = 2 * k + 9) ∨ (∃ k, n = 2 * k + 10) by
    by_cases h : n % 2 = 0
    · exact Or.inr ⟨(n - 10) / 2, by omega⟩
    · exact Or.inl ⟨(n - 9) / 2, by omega⟩) with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show 2 * k + 9 - 2 = 2 * k + 7 by omega,
      show 2 * k + 9 - 4 = 2 * k + 5 by omega,
      show 2 * k + 9 - 6 = 2 * k + 3 by omega]
    exact odd k
  · rw [show 2 * k + 10 - 2 = 2 * k + 8 by omega,
      show 2 * k + 10 - 4 = 2 * k + 6 by omega,
      show 2 * k + 10 - 6 = 2 * k + 4 by omega]
    exact even k

private theorem shiftedCoeff (n k : ℕ) (c : ℤ) :
    coeff n (mk a * (C c * X ^ k)) = c * (if k ≤ n then a (n - k) else 0) := by
  rw [show mk a * (C c * X ^ k) = C c * (mk a * X ^ k) by ac_rfl,
    coeff_C_mul, coeff_mul_X_pow']
  simp only [coeff_mk]

private theorem seriesIdentity :
    mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      (1 + 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 14 * X ^ 6 + 8 * X ^ 8 :
        PowerSeries ℤ) := by
  have denominator :
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) :
        PowerSeries ℤ) = 1 - C 7 * X ^ 2 + C 14 * X ^ 4 - C 8 * X ^ 6 := by
    simp
    ring
  have numerator :
      (1 + 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 14 * X ^ 6 + 8 * X ^ 8 :
        PowerSeries ℤ) =
      1 + C 2 * X ^ 1 - C 5 * X ^ 2 - C 2 * X ^ 3 + C 7 * X ^ 4 -
        C 14 * X ^ 6 + C 8 * X ^ 8 := by simp
  rw [denominator, numerator, mul_sub, mul_add, mul_sub, mul_one]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, shiftedCoeff, coeff_mk, coeff_one, coeff_C_mul_X_pow]
  by_cases hn : 8 < n
  · have h₁ := recurrence n hn
    simp only [if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 8 by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 4 ≤ n by omega), if_pos (show 6 ≤ n by omega)]
    linarith
  · have hn' : n ≤ 8 := by omega
    have a0 : a 0 = 1 := by decide
    have a1 : a 1 = 2 := by decide
    have a2 : a 2 = 2 := by decide
    have a3 : a 3 = 12 := aOdd 1 (by decide)
    have a4 : a 4 = 7 := aEven 2 (by decide)
    have a5 : a 5 = 56 := aOdd 2 (by decide)
    have a6 : a 6 = 15 := aEven 3 (by decide)
    have a7 : a 7 = 240 := aOdd 3 (by decide)
    have a8 : a 8 = 31 := aEven 4 (by decide)
    interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8]

end Rule213

theorem OMA.solution : type_of% @OMA.S_oeis_a279879_c2.main :=
  ⟨Rule213.recurrence, Rule213.seriesIdentity⟩
