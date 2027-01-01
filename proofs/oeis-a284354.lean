import OMAStatements.S_oeis_a284354

namespace OMA.S_oeis_a284354

open PowerSeries Finset Nat

def tick (f : ℤ → ℤ → Bool) (x y : ℤ) :=
  testBit 899 ((f x y).toNat + 2 * ((f (x - 1) y).toNat + (f (x + 1) y).toNat +
    (f x (y - 1)).toNat + (f x (y + 1)).toNat))

/-- At odd times only the four orthogonal neighbors are off. -/
def oddState (x y : ℤ) := decide
  (¬ ((x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1))))

/-- At positive even times only the four diagonal neighbors are off. -/
def evenState (x y : ℤ) := decide
  (¬ ((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)))

lemma cycle : tick (state 0) = oddState ∧
    tick oddState = evenState ∧ tick evenState = oddState := by
  refine ⟨?_, ?_, ?_⟩ <;> funext x y
  all_goals
    simp only [tick, state, oddState, evenState, Bool.toNat, Bool.cond_eq_ite, decide_eq_true_eq]
    split_ifs <;> (first | apply true_eq_decide_iff.mpr | apply false_eq_decide_iff.mpr) <;> lia

lemma pattern (m : ℕ) :
    state (2 * m + 1) = oddState ∧ state (2 * m + 2) = evenState := by
  have step {t : ℕ} {f : ℤ → ℤ → Bool} (h : state t = f) :
      state (t + 1) = tick f := congrArg tick h
  induction m with
  | zero => exact ⟨cycle.1, (step (t := 1) cycle.1).trans cycle.2.1⟩
  | succ m ih =>
    have h := (step ih.2).trans cycle.2.2
    exact ⟨h, (step h).trans cycle.2.1⟩

variable (n : ℕ)

lemma geom :
    (∑ j ∈ range n, 2 ^ (n - 1 - j)) + 1 = 2 ^ n := by
  rw [sum_range_reflect (λ j ↦ 2 ^ j), geomSum_eq (by decide)]
  simp [Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))]

lemma even (h : n % 2 = 0) : 4 * (a n : ℤ) = 2 ^ (n + 3) - 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := ⟨n / 2 - 1, by lia⟩
  let n := 2 * m + 2
  have H : a n + 1 = 2 ^ (n + 1) := by
    simpa [n, a, (pattern m).2, evenState] using geom (n + 1)
  zify at H
  change _ = (2 : ℤ) ^ (n + 1 + 2) - 4
  rw [pow_add]
  linarith

lemma odd (h : n % 2 = 1) : 4 * (a n : ℤ) = 3 * 2 ^ (n + 1) - 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by lia⟩
  let k := 2 * m
  have H : a (k + 1) + 1 = 3 * 2 ^ k := by
    unfold a
    rw [sum_range_succ', sum_range_succ']
    have on (x : ℕ) : ((x : ℤ) + 1 ≠ 0 ∧ (x : ℤ) + 1 + 1 ≠ -1) := by lia
    simp [k, (pattern m).1, oddState, Nat.add_sub_add_right, pow_succ, on]
    have := geom k
    simp [k] at this
    lia
  zify at H
  change _ = (3 : ℤ) * 2 ^ (k + 2) - 4
  rw [pow_add]
  linarith

lemma recurrence (hn : 2 < n) :
    (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by lia⟩
  change (a (k + 3) : ℤ) = a (k + 2) + 4 * a (k + 1) - 4 * a k
  have step (n : ℕ) : (a (n+2) : ℤ) = 4 * a n + 3 := by
    rcases mod_two_eq_zero_or_one n with h | h
    · have h₀ := even n h
      have h₂ := even (n+2) (by lia)
      simp only [pow_add] at *
      linarith
    · have h₀ := odd n h
      have h₂ := odd (n+2) (by lia)
      simp only [pow_add] at *
      linarith
  linarith [step k, step (k+1)]

lemma gf : mk (λ n ↦ (a n : ℤ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X)) =
    (1 + X + X ^ 2 : PowerSeries ℤ) := by
  ring_nf
  ext (_|_|_|m) <;>
    simp [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_mul_C,coeff_X] <;> try decide
  have h := recurrence (m+3) (by lia)
  simp [add_assoc] at h ⊢
  lia

end OMA.S_oeis_a284354

open OMA.S_oeis_a284354 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284354.main := ⟨gf, even, odd, recurrence⟩
