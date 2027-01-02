import OMAStatements.S_mo_102017_c2

open Matrix OMA.S_mo_102017_c2

namespace StreamSolve
variable {n : ℕ} {M : Mat n}

private theorem dominate (h : ∀ i j, 0 ≤ M i j) (u v : Vec n)
    (hv : ∀ i, |u i| ≤ v i) (i : Fin n) :
    |(R M *ᵥ u) i| ≤ (R M *ᵥ v) i := by
  change |∑ j, R M i j * u j| ≤ ∑ j, R M i j * v j
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hr : 0 ≤ R M i j := by
    simp only [R, D, Matrix.sub_apply, diagonal_apply]
    split
    · subst j
      simp
    · simpa using h i j
  rw [abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hv j) hr

private theorem budget (h : ∀ i j, 0 ≤ M i j) (c : ∀ j, ∑ i, M i j = 1)
    (u : Vec n) : mass (R M *ᵥ u) + mass (D M *ᵥ u) ≤ mass u := by
  let v : Vec n := fun i => |u i|
  have total : ∑ i, (M *ᵥ v) i = mass u := by
    change (∑ i, ∑ j, M i j * v j) = _
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, c, one_mul]
    rfl
  unfold mass at *
  rw [← total, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := dominate h u v (fun _ => le_rfl) i
  rw [show R M *ᵥ v = M *ᵥ v - D M *ᵥ v from sub_mulVec M (D M) v, Pi.sub_apply] at hi
  rw [D, mulVec_diagonal] at hi
  rw [D, mulVec_diagonal, abs_mul, abs_of_nonneg (h i i)]
  exact (le_sub_iff_add_le.mp hi)

private theorem contract (h : ∀ i j, 0 ≤ M i j) (c : ∀ j, ∑ i, M i j = 1)
    (u : Vec n) : mass (R M *ᵥ u) ≤ mass u :=
  (le_add_of_nonneg_right (show 0 ≤ mass (D M *ᵥ u) from
    Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (budget h c u)

private theorem certificate (h : ∀ i j, 0 ≤ M i j) (c : ∀ j, ∑ i, M i j = 1)
    (u : Vec n) : mass (D M *ᵥ u) ≤ mass ((1 - R M) *ᵥ u) := by
  rw [sub_mulVec, one_mulVec]
  have ht : mass u ≤ mass (u - R M *ᵥ u) + mass (R M *ᵥ u) := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    simpa only [sub_add_cancel] using abs_add_le (u i - (R M *ᵥ u) i) ((R M *ᵥ u) i)
  linarith [budget h c u]

-- Transport an absolute majorant of the initial residual. Its mass telescopes
-- as the difference of consecutive sums along an auxiliary orbit.
private theorem decay (h : ∀ i j, 0 ≤ M i j) (c : ∀ j, ∑ i, M i j = 1)
    (inv : IsUnit (1 - R M).det) (r : ℕ → Vec n)
    (step : ∀ k, r (k+1) = R M *ᵥ r k) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, mass (r k) ≤ ε := by
  let a : Vec n := fun i => |r 0 i|
  let b := (1 - R M)⁻¹ *ᵥ a
  let y := iterate M 0 b
  have ys (k : ℕ) : y (k+1) = R M *ᵥ y k := by simp [y, iterate]
  have maj (k : ℕ) : ∀ i, |r k i| ≤ (y k - y (k+1)) i := by
    induction k with
    | zero =>
      rw [ys, show y 0 = b from rfl]
      have eq : b - R M *ᵥ b = a := by
        calc
          _ = (1 - R M) *ᵥ b := by rw [sub_mulVec, one_mulVec]
          _ = a := by unfold b; rw [mulVec_mulVec, mul_nonsing_inv _ inv, one_mulVec]
      rw [eq]
      exact fun _ => le_rfl
    | succ k ih =>
      intro i
      rw [step, ys k, ys (k+1), ← mulVec_sub]
      exact dominate h _ _ ih i
  have bound (k : ℕ) : (k : ℝ) * mass (r k) + (∑ i, y k i) ≤ mass b := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul, zero_add]
      exact Finset.sum_le_sum fun i _ => le_abs_self (b i)
    | succ k ih =>
      have drop : mass (r k) ≤ (∑ i, y k i) - ∑ i, y (k+1) i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => maj k i
      have mono : mass (r (k+1)) ≤ mass (r k) := by rw [step]; exact contract h c _
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left mono (show 0 ≤ (k : ℝ) + 1 by positivity)]
  have small (k : ℕ) : mass (y k) ≤ mass b := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [ys]; exact (contract h c _).trans ih
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * mass b / ε)
  refine ⟨K, fun k hk => ?_⟩
  have lo : -(∑ i, y k i) ≤ mass b := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum fun i _ => neg_le_abs (y k i)).trans (small k)
  have big := (div_lt_iff₀ he).mp (hK.trans_le (Nat.cast_le.mpr hk))
  by_contra! bad
  linarith [bound k, mul_le_mul_of_nonneg_left bad.le (Nat.cast_nonneg (α := ℝ) k)]

end StreamSolve

open StreamSolve

theorem OMA.solution : type_of% @OMA.S_mo_102017_c2.main := by
  intro n M h c inv x start
  constructor
  · intro k
    rw [← mulVec_mulVec, ← mulVec_sub]
    apply (certificate h c _).trans
    rw [mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ inv, one_mulVec,
      sub_mulVec, one_mulVec, OMA.S_mo_102017_c2.residual, iterate]
    exact le_of_eq (congrArg mass (by abel))
  · apply decay h c inv
    intro k
    unfold OMA.S_mo_102017_c2.residual
    simp only [mulVec_sub, iterate]
    abel
