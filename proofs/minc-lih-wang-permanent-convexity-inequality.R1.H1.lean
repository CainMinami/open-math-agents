import OMAReductions.R_minc_lih_wang_permanent_convexity_inequality_R1

namespace LihWangN4Proof

open OMA.S_minc_lih_wang_permanent_convexity_inequality Finset Equiv

/-! ## Section 1: Symmetry average `avg` and permanent reduction for `n = 4` -/

private def act (πr πc : Perm (Fin 4)) (tr : Bool) (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  if tr then fun i j => Y (πc j) (πr i) else fun i j => Y (πr i) (πc j)

private def avg (X : Matrix (Fin 4) (Fin 4) ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ → ℝ) : ℝ :=
  ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4),
    (F (fun i j => X (σ i) (τ j)) + F (fun i j => X (τ j) (σ i)))

private lemma avg_add (X : Matrix (Fin 4) (Fin 4) ℝ) (F G : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    avg X (fun Y => F Y + G Y) = avg X F + avg X G := by
  simp only [avg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  ring

private lemma avg_sub (X : Matrix (Fin 4) (Fin 4) ℝ) (F G : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    avg X (fun Y => F Y - G Y) = avg X F - avg X G := by
  simp only [avg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  ring

private lemma avg_smul (X : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    avg X (fun Y => c * F Y) = c * avg X F := by
  simp only [avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  ring

private lemma avg_zero (X : Matrix (Fin 4) (Fin 4) ℝ) : avg X (fun _ => 0) = 0 := by
  simp [avg]

private lemma avg_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (h1 : ∀ σ τ : Perm (Fin 4), 0 ≤ F (fun i j => X (σ i) (τ j)))
    (h2 : ∀ σ τ : Perm (Fin 4), 0 ≤ F (fun i j => X (τ j) (σ i))) :
    0 ≤ avg X F :=
  Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => add_nonneg (h1 σ τ) (h2 σ τ)

private lemma avg_perm_false (X : Matrix (Fin 4) (Fin 4) ℝ) (πr πc : Perm (Fin 4))
    (F : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    avg X (fun Y => F (fun i j => Y (πr i) (πc j))) = avg X F := by
  simp only [avg, Finset.sum_add_distrib]
  congr 1
  · have h1 := Equiv.sum_comp (Equiv.mulRight πr)
      (fun σ : Perm (Fin 4) => ∑ τ : Perm (Fin 4), F (fun i j => X (σ i) (τ j)))
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 := Equiv.sum_comp (Equiv.mulRight πc)
      (fun τ : Perm (Fin 4) => F (fun i j => X (σ (πr i)) (τ j)))
    simpa [Equiv.mulRight, Equiv.Perm.mul_apply] using h2
  · have h1 := Equiv.sum_comp (Equiv.mulRight πr)
      (fun σ : Perm (Fin 4) => ∑ τ : Perm (Fin 4), F (fun i j => X (τ j) (σ i)))
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 := Equiv.sum_comp (Equiv.mulRight πc)
      (fun τ : Perm (Fin 4) => F (fun i j => X (τ j) (σ (πr i))))
    simpa [Equiv.mulRight, Equiv.Perm.mul_apply] using h2

private lemma avg_transpose (X : Matrix (Fin 4) (Fin 4) ℝ) (F : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    avg X (fun Y => F (fun i j => Y j i)) = avg X F := by
  simp only [avg, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;> rw [Finset.sum_comm]

private lemma avg_act (X : Matrix (Fin 4) (Fin 4) ℝ) (πr πc : Perm (Fin 4)) (tr : Bool)
    (F : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    avg X (fun Y => F (act πr πc tr Y)) = avg X F := by
  cases tr
  · exact avg_perm_false X πr πc F
  · let G : Matrix (Fin 4) (Fin 4) ℝ → ℝ := fun Z => F (fun i j => Z j i)
    have h : (fun Y : Matrix (Fin 4) (Fin 4) ℝ => F (act πr πc true Y)) =
        (fun Y => G (fun i j => Y (πc i) (πr j))) := by
      funext Y; simp [act, G]
    rw [h, avg_perm_false X πc πr G]
    exact avg_transpose X F

private lemma avg_row_sum_zero {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0)
    (r : Fin 4) (G : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    avg X (fun Y => (Y r 0 + Y r 1 + Y r 2 + Y r 3) * G Y) = 0 := by
  unfold avg
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
  have hs1 : X (σ r) (τ 0) + X (σ r) (τ 1) + X (σ r) (τ 2) + X (σ r) (τ 3) = 0 := by
    have hsum : ∑ j : Fin 4, X (σ r) (τ j) = 0 := by
      rw [Equiv.sum_comp τ (fun j => X (σ r) j), hrow]
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  have hs2 : X (τ 0) (σ r) + X (τ 1) (σ r) + X (τ 2) (σ r) + X (τ 3) (σ r) = 0 := by
    have hsum : ∑ j : Fin 4, X (τ j) (σ r) = 0 := by
      rw [Equiv.sum_comp τ (fun j => X j (σ r)), hcol]
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  dsimp only
  rw [hs1, hs2]; ring

private lemma avg_col_sum_zero {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0)
    (c : Fin 4) (G : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    avg X (fun Y => (Y 0 c + Y 1 c + Y 2 c + Y 3 c) * G Y) = 0 := by
  have h := avg_row_sum_zero hrow hcol c (fun Y => G (fun i j => Y j i))
  rw [← avg_transpose X (fun Y => (Y 0 c + Y 1 c + Y 2 c + Y 3 c) * G Y)]
  exact h

private lemma sum_diag_prod_eq_24_permanent (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4),
      M (σ 0) (τ 0) * M (σ 1) (τ 1) * M (σ 2) (τ 2) * M (σ 3) (τ 3) = 24 * M.permanent := by
  rw [Finset.sum_comm]
  have inner : ∀ τ : Perm (Fin 4),
      ∑ σ : Perm (Fin 4), M (σ 0) (τ 0) * M (σ 1) (τ 1) * M (σ 2) (τ 2) * M (σ 3) (τ 3) =
        M.permanent := by
    intro τ
    rw [Matrix.permanent]
    have hcomp := Equiv.sum_comp (Equiv.mulRight τ⁻¹)
      (fun σ : Perm (Fin 4) => ∏ i : Fin 4, M (σ i) i)
    rw [← hcomp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hp : ∏ i : Fin 4, M ((σ * τ⁻¹) (τ i)) (τ i) = ∏ j : Fin 4, M ((σ * τ⁻¹) j) j :=
      Equiv.prod_comp τ (fun j => M ((σ * τ⁻¹) j) j)
    have hpt : ∀ i : Fin 4, (σ * τ⁻¹) (τ i) = σ i := fun i => by
      simp [Equiv.Perm.mul_apply]
    have hmul : (Equiv.mulRight τ⁻¹) σ = σ * τ⁻¹ := rfl
    rw [hmul, ← hp]
    simp_rw [hpt]
    rw [Fin.prod_univ_four]
  simp_rw [inner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

private lemma avg_diag_prod_eq_48_permanent (M : Matrix (Fin 4) (Fin 4) ℝ) :
    avg M (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) = 48 * M.permanent := by
  simp only [avg, Finset.sum_add_distrib]
  have h1 := sum_diag_prod_eq_24_permanent M
  have h2 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4),
      M (τ 0) (σ 0) * M (τ 1) (σ 1) * M (τ 2) (σ 2) * M (τ 3) (σ 3) = 24 * M.permanent := by
    have ht := sum_diag_prod_eq_24_permanent M.transpose
    rw [Matrix.permanent_transpose] at ht
    simpa [Matrix.transpose_apply] using ht
  rw [h1, h2]; ring

/-- Expansion of `48 * per (J 4 + t • X)` for any zero-line-sum `4 × 4` matrix `X`. -/
private lemma permanent_segment_expansion {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0) (t : ℝ) :
    48 * (J 4 + t • X).permanent =
      48 * (J 4).permanent +
      t ^ 2 * ((3 / 8 : ℝ) * avg X (fun Y => Y 0 0 * Y 1 1)) +
      t ^ 3 * avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) +
      t ^ 4 * avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) := by
  rw [← avg_diag_prod_eq_48_permanent (J 4 + t • X), ← avg_diag_prod_eq_48_permanent (J 4)]
  have hJ : ∀ i j : Fin 4, J 4 i j = (1 / 4 : ℝ) := by
    intro i j; simp [J]
  have hpt : avg (J 4 + t • X) (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) =
      avg X (fun Y =>
        (1 / 4 + t * Y 0 0) * (1 / 4 + t * Y 1 1) * (1 / 4 + t * Y 2 2) * (1 / 4 + t * Y 3 3)) := by
    simp [avg, hJ]
  have hJval : avg (J 4) (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) =
      avg X (fun _ => (1 / 256 : ℝ)) := by
    simp only [avg, hJ]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [hpt, hJval]
  have h1_0 : avg X (fun Y => Y 0 0) = 0 := by
    have hr := avg_row_sum_zero hrow hcol 0 (fun _ => 1)
    simp only [mul_one] at hr
    have e01 : avg X (fun Y => Y 0 1) = avg X (fun Y => Y 0 0) :=
      avg_perm_false X 1 (Equiv.swap 0 1) (fun Y => Y 0 0)
    have e02 : avg X (fun Y => Y 0 2) = avg X (fun Y => Y 0 0) :=
      avg_perm_false X 1 (Equiv.swap 0 2) (fun Y => Y 0 0)
    have e03 : avg X (fun Y => Y 0 3) = avg X (fun Y => Y 0 0) :=
      avg_perm_false X 1 (Equiv.swap 0 3) (fun Y => Y 0 0)
    rw [avg_add, avg_add, avg_add, e01, e02, e03] at hr
    linarith
  have h1 : ∀ a : Fin 4, avg X (fun Y => Y a a) = 0 := by
    intro a
    have h := avg_perm_false X (Equiv.swap 0 a) (Equiv.swap 0 a) (fun Y => Y 0 0)
    simpa using h.trans h1_0
  have h2_02 : avg X (fun Y => Y 0 0 * Y 2 2) = avg X (fun Y => Y 0 0 * Y 1 1) := by
    simpa [Equiv.swap_apply_def] using
      avg_perm_false X (Equiv.swap 1 2) (Equiv.swap 1 2) (fun Y => Y 0 0 * Y 1 1)
  have h2_03 : avg X (fun Y => Y 0 0 * Y 3 3) = avg X (fun Y => Y 0 0 * Y 1 1) := by
    simpa [Equiv.swap_apply_def] using
      avg_perm_false X (Equiv.swap 1 3) (Equiv.swap 1 3) (fun Y => Y 0 0 * Y 1 1)
  have h2_12 : avg X (fun Y => Y 1 1 * Y 2 2) = avg X (fun Y => Y 0 0 * Y 1 1) := by
    have h := avg_perm_false X (Equiv.swap 0 2) (Equiv.swap 0 2) (fun Y => Y 0 0 * Y 1 1)
    simpa [Equiv.swap_apply_def, mul_comm] using h
  have h2_13 : avg X (fun Y => Y 1 1 * Y 3 3) = avg X (fun Y => Y 0 0 * Y 1 1) := by
    have h := avg_perm_false X (Equiv.swap 0 3) (Equiv.swap 0 3) (fun Y => Y 0 0 * Y 1 1)
    simpa [Equiv.swap_apply_def, mul_comm] using h
  have h2_23 : avg X (fun Y => Y 2 2 * Y 3 3) = avg X (fun Y => Y 0 0 * Y 1 1) := by
    have h := avg_perm_false X (Equiv.swap 0 2) (Equiv.swap 0 2) (fun Y => Y 0 0 * Y 3 3)
    have h' : avg X (fun Y => Y 2 2 * Y 3 3) = avg X (fun Y => Y 0 0 * Y 3 3) := by
      simpa [Equiv.swap_apply_def] using h
    exact h'.trans h2_03
  have h3_013 : avg X (fun Y => Y 0 0 * Y 1 1 * Y 3 3) = avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) := by
    simpa [Equiv.swap_apply_def] using
      avg_perm_false X (Equiv.swap 2 3) (Equiv.swap 2 3) (fun Y => Y 0 0 * Y 1 1 * Y 2 2)
  have h3_023 : avg X (fun Y => Y 0 0 * Y 2 2 * Y 3 3) = avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) := by
    have h := avg_perm_false X (Equiv.swap 1 2) (Equiv.swap 1 2) (fun Y => Y 0 0 * Y 1 1 * Y 3 3)
    have h' : avg X (fun Y => Y 0 0 * Y 2 2 * Y 3 3) = avg X (fun Y => Y 0 0 * Y 1 1 * Y 3 3) := by
      simpa [Equiv.swap_apply_def] using h
    exact h'.trans h3_013
  have h3_123 : avg X (fun Y => Y 1 1 * Y 2 2 * Y 3 3) = avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) := by
    have h := avg_perm_false X (Equiv.swap 0 3) (Equiv.swap 0 3) (fun Y => Y 0 0 * Y 1 1 * Y 2 2)
    simpa [Equiv.swap_apply_def, mul_comm, mul_left_comm, mul_assoc] using h
  have hexp : (fun Y : Matrix (Fin 4) (Fin 4) ℝ =>
      (1 / 4 + t * Y 0 0) * (1 / 4 + t * Y 1 1) * (1 / 4 + t * Y 2 2) * (1 / 4 + t * Y 3 3)) =
      (fun Y => (1 / 256 : ℝ)
        + (t / 64) * Y 0 0 + (t / 64) * Y 1 1 + (t / 64) * Y 2 2 + (t / 64) * Y 3 3
        + (t ^ 2 / 16) * (Y 0 0 * Y 1 1) + (t ^ 2 / 16) * (Y 0 0 * Y 2 2)
        + (t ^ 2 / 16) * (Y 0 0 * Y 3 3) + (t ^ 2 / 16) * (Y 1 1 * Y 2 2)
        + (t ^ 2 / 16) * (Y 1 1 * Y 3 3) + (t ^ 2 / 16) * (Y 2 2 * Y 3 3)
        + (t ^ 3 / 4) * (Y 0 0 * Y 1 1 * Y 2 2) + (t ^ 3 / 4) * (Y 0 0 * Y 1 1 * Y 3 3)
        + (t ^ 3 / 4) * (Y 0 0 * Y 2 2 * Y 3 3) + (t ^ 3 / 4) * (Y 1 1 * Y 2 2 * Y 3 3)
        + t ^ 4 * (Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3)) := by
    funext Y; ring
  rw [hexp]
  simp only [avg_add, avg_smul, h1 0, h1 1, h1 2, h1 3,
    h2_02, h2_03, h2_12, h2_13, h2_23, h3_013, h3_023, h3_123]
  ring

/-- Elementary identities `avg(Y00*Y11) = (1/9) avg(Y00^2)` and
`avg(Y00*Y11*Y22) = (1/9) avg(Y00^3)`, giving `c2 ≥ 0` and `c2 + (3/2) c3 ≥ 0`. -/
private lemma c2_c3_identities {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0) :
    avg X (fun Y => Y 0 0 * Y 1 1) = (1 / 9 : ℝ) * avg X (fun Y => Y 0 0 ^ 2) ∧
    avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) = (1 / 9 : ℝ) * avg X (fun Y => Y 0 0 ^ 3) := by
  have h2_line : avg X (fun Y => Y 0 0 * Y 0 1) = -(1 / 3 : ℝ) * avg X (fun Y => Y 0 0 ^ 2) := by
    have hr := avg_row_sum_zero hrow hcol 0 (fun Y => Y 0 0)
    have hr' : avg X (fun Y => Y 0 0 ^ 2 + Y 0 0 * Y 0 1 + Y 0 0 * Y 0 2 + Y 0 0 * Y 0 3) = 0 := by
      convert hr using 2; funext Y; ring
    have e2 : avg X (fun Y => Y 0 0 * Y 0 2) = avg X (fun Y => Y 0 0 * Y 0 1) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X 1 (Equiv.swap 1 2) (fun Y => Y 0 0 * Y 0 1)
    have e3 : avg X (fun Y => Y 0 0 * Y 0 3) = avg X (fun Y => Y 0 0 * Y 0 1) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X 1 (Equiv.swap 1 3) (fun Y => Y 0 0 * Y 0 1)
    rw [avg_add, avg_add, avg_add, e2, e3] at hr'
    linarith
  have h2_col : avg X (fun Y => Y 0 0 * Y 1 0) = -(1 / 3 : ℝ) * avg X (fun Y => Y 0 0 ^ 2) := by
    have ht := avg_transpose X (fun Y => Y 0 0 * Y 0 1)
    exact ht.trans h2_line
  have h2_disj : avg X (fun Y => Y 0 0 * Y 1 1) = (1 / 9 : ℝ) * avg X (fun Y => Y 0 0 ^ 2) := by
    have hr := avg_row_sum_zero hrow hcol 1 (fun Y => Y 0 0)
    have hr' : avg X (fun Y => Y 0 0 * Y 1 0 + Y 0 0 * Y 1 1 + Y 0 0 * Y 1 2 + Y 0 0 * Y 1 3) = 0 := by
      convert hr using 2; funext Y; ring
    have e2 : avg X (fun Y => Y 0 0 * Y 1 2) = avg X (fun Y => Y 0 0 * Y 1 1) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X 1 (Equiv.swap 1 2) (fun Y => Y 0 0 * Y 1 1)
    have e3 : avg X (fun Y => Y 0 0 * Y 1 3) = avg X (fun Y => Y 0 0 * Y 1 1) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X 1 (Equiv.swap 1 3) (fun Y => Y 0 0 * Y 1 1)
    rw [avg_add, avg_add, avg_add, e2, e3, h2_col] at hr'
    linarith
  have h3_21 : avg X (fun Y => Y 0 0 ^ 2 * Y 0 1) = -(1 / 3 : ℝ) * avg X (fun Y => Y 0 0 ^ 3) := by
    have hr := avg_row_sum_zero hrow hcol 0 (fun Y => Y 0 0 ^ 2)
    have hr' : avg X (fun Y => Y 0 0 ^ 3 + Y 0 0 ^ 2 * Y 0 1 + Y 0 0 ^ 2 * Y 0 2 + Y 0 0 ^ 2 * Y 0 3) = 0 := by
      convert hr using 2; funext Y; ring
    have e2 : avg X (fun Y => Y 0 0 ^ 2 * Y 0 2) = avg X (fun Y => Y 0 0 ^ 2 * Y 0 1) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X 1 (Equiv.swap 1 2) (fun Y => Y 0 0 ^ 2 * Y 0 1)
    have e3 : avg X (fun Y => Y 0 0 ^ 2 * Y 0 3) = avg X (fun Y => Y 0 0 ^ 2 * Y 0 1) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X 1 (Equiv.swap 1 3) (fun Y => Y 0 0 ^ 2 * Y 0 1)
    rw [avg_add, avg_add, avg_add, e2, e3] at hr'
    linarith
  have h3_111_row : avg X (fun Y => Y 0 0 * Y 0 1 * Y 0 2) = (1 / 3 : ℝ) * avg X (fun Y => Y 0 0 ^ 3) := by
    have hr := avg_row_sum_zero hrow hcol 0 (fun Y => Y 0 0 * Y 0 1)
    have hr' : avg X (fun Y => Y 0 0 ^ 2 * Y 0 1 + Y 0 1 ^ 2 * Y 0 0 +
        Y 0 0 * Y 0 1 * Y 0 2 + Y 0 0 * Y 0 1 * Y 0 3) = 0 := by
      convert hr using 2; funext Y; ring
    have e1 : avg X (fun Y => Y 0 1 ^ 2 * Y 0 0) = avg X (fun Y => Y 0 0 ^ 2 * Y 0 1) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X 1 (Equiv.swap 0 1) (fun Y => Y 0 0 ^ 2 * Y 0 1)
    have e3 : avg X (fun Y => Y 0 0 * Y 0 1 * Y 0 3) = avg X (fun Y => Y 0 0 * Y 0 1 * Y 0 2) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X 1 (Equiv.swap 2 3) (fun Y => Y 0 0 * Y 0 1 * Y 0 2)
    rw [avg_add, avg_add, avg_add, e1, e3, h3_21] at hr'
    linarith
  have h3_pair_disj : avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 2) = -(1 / 9 : ℝ) * avg X (fun Y => Y 0 0 ^ 3) := by
    have hc := avg_col_sum_zero hrow hcol 2 (fun Y => Y 0 0 * Y 0 1)
    have hc' : avg X (fun Y => Y 0 0 * Y 0 1 * Y 0 2 + Y 0 0 * Y 0 1 * Y 1 2 +
        Y 0 0 * Y 0 1 * Y 2 2 + Y 0 0 * Y 0 1 * Y 3 2) = 0 := by
      convert hc using 2; funext Y; ring
    have e2 : avg X (fun Y => Y 0 0 * Y 0 1 * Y 2 2) = avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 2) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X (Equiv.swap 1 2) 1 (fun Y => Y 0 0 * Y 0 1 * Y 1 2)
    have e3 : avg X (fun Y => Y 0 0 * Y 0 1 * Y 3 2) = avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 2) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X (Equiv.swap 1 3) 1 (fun Y => Y 0 0 * Y 0 1 * Y 1 2)
    rw [avg_add, avg_add, avg_add, e2, e3, h3_111_row] at hc'
    linarith
  have h3_disj : avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) = (1 / 9 : ℝ) * avg X (fun Y => Y 0 0 ^ 3) := by
    have hc := avg_col_sum_zero hrow hcol 2 (fun Y => Y 0 0 * Y 1 1)
    have hc' : avg X (fun Y => Y 0 0 * Y 1 1 * Y 0 2 + Y 0 0 * Y 1 1 * Y 1 2 +
        Y 0 0 * Y 1 1 * Y 2 2 + Y 0 0 * Y 1 1 * Y 3 2) = 0 := by
      convert hc using 2; funext Y; ring
    have e0 : avg X (fun Y => Y 0 0 * Y 1 1 * Y 0 2) = avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 2) := by
      have h := avg_perm_false X 1 (Equiv.swap 1 2) (fun Y => Y 0 0 * Y 0 1 * Y 1 2)
      simpa [Equiv.swap_apply_def, mul_comm, mul_left_comm, mul_assoc] using h
    have e1 : avg X (fun Y => Y 0 0 * Y 1 1 * Y 1 2) = avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 2) := by
      have hg := avg_perm_false X (Equiv.swap 0 1) ((Equiv.swap 1 2).trans (Equiv.swap 0 1))
        (fun Y => Y 0 0 * Y 0 1 * Y 1 2)
      simpa [Equiv.swap_apply_def, Equiv.trans_apply, mul_comm, mul_left_comm, mul_assoc] using hg
    have e3 : avg X (fun Y => Y 0 0 * Y 1 1 * Y 3 2) = avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) := by
      simpa [Equiv.swap_apply_def] using
        avg_perm_false X (Equiv.swap 2 3) 1 (fun Y => Y 0 0 * Y 1 1 * Y 2 2)
    rw [avg_add, avg_add, avg_add, e0, e1, e3, h3_pair_disj] at hc'
    linarith
  exact ⟨h2_disj, h3_disj⟩

/-- Master reduction: proving `0 ≤ 4 c2 + 6 c3 + 7 c4` implies `H1` for all `α ∈ [1/2, 1]`. -/
private lemma h1_of_Q_nonneg (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsDoublyStochastic A)
    (α : ℝ) (hα1 : (1 / 2 : ℝ) ≤ α) (hα2 : α ≤ 1)
    (hQ : 0 ≤ avg (A - J 4) (fun Y =>
      (3 / 2 : ℝ) * (Y 0 0 * Y 1 1) + 6 * (Y 0 0 * Y 1 1 * Y 2 2) +
        7 * (Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3))) :
    Matrix.permanent (α • J 4 + (1 - α) • A) ≤
      α * Matrix.permanent (J 4) + (1 - α) * Matrix.permanent A := by
  set X : Matrix (Fin 4) (Fin 4) ℝ := A - J 4
  set t : ℝ := 1 - α
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 / 2 := by linarith
  have hrow : ∀ i, ∑ j, X i j = 0 := by
    intro i; simp [X, J, Finset.sum_sub_distrib, hA.2.1 i]
  have hcol : ∀ j, ∑ i, X i j = 0 := by
    intro j; simp [X, J, Finset.sum_sub_distrib, hA.2.2 j]
  have hXnn : ∀ i j, 0 ≤ 1 + 4 * X i j := by
    intro i j
    have h0 := hA.1 i j
    have hXij : X i j = A i j - 1 / 4 := by simp [X, J]
    linarith
  have hmat : α • J 4 + (1 - α) • A = J 4 + t • X := by
    ext i j; simp [X, t]; ring
  have hmat1 : A = J 4 + (1 : ℝ) • X := by
    ext i j; simp [X]
  set c2 : ℝ := (3 / 8 : ℝ) * avg X (fun Y => Y 0 0 * Y 1 1)
  set c3 : ℝ := avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2)
  set c4 : ℝ := avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3)
  have hexp_t := permanent_segment_expansion hrow hcol t
  have hexp_1 := permanent_segment_expansion hrow hcol 1
  rw [← hmat1] at hexp_1
  have hgap : 48 * (α * (J 4).permanent + (1 - α) * A.permanent - (α • J 4 + (1 - α) • A).permanent) =
      t * (1 - t) * (c2 + c3 * (1 + t) + c4 * (1 + t + t ^ 2)) := by
    rw [hmat]
    have ht1' : 1 - α = t := rfl
    have htα : α = 1 - t := by simp [t]
    rw [ht1', htα]
    have h1 : 48 * ((1 - t) * (J 4).permanent + t * A.permanent - (J 4 + t • X).permanent) =
        (1 - t) * (48 * (J 4).permanent) + t * (48 * A.permanent) - 48 * (J 4 + t • X).permanent := by ring
    rw [h1, hexp_1, hexp_t]
    simp only [c2, c3, c4]
    ring
  obtain ⟨hc2_id, hc3_id⟩ := c2_c3_identities hrow hcol
  have hc2_nn : 0 ≤ c2 := by
    have : c2 = (1 / 24 : ℝ) * avg X (fun Y => Y 0 0 ^ 2) := by
      simp only [c2, hc2_id]; ring
    rw [this]
    refine mul_nonneg (by norm_num) (avg_nonneg X _ (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _))
  have hc23_nn : 0 ≤ c2 + (3 / 2 : ℝ) * c3 := by
    have hsum : c2 + (3 / 2 : ℝ) * c3 = (1 / 24 : ℝ) * avg X (fun Y => (1 + 4 * Y 0 0) * Y 0 0 ^ 2) := by
      have h1 : (fun Y : Matrix (Fin 4) (Fin 4) ℝ => (1 + 4 * Y 0 0) * Y 0 0 ^ 2) =
          (fun Y => Y 0 0 ^ 2 + 4 * Y 0 0 ^ 3) := by funext Y; ring
      rw [h1, avg_add, avg_smul]
      simp only [c2, c3, hc2_id, hc3_id]; ring
    rw [hsum]
    refine mul_nonneg (by norm_num) (avg_nonneg X _
      (fun σ τ => mul_nonneg (hXnn (σ 0) (τ 0)) (sq_nonneg _))
      (fun σ τ => mul_nonneg (hXnn (τ 0) (σ 0)) (sq_nonneg _)))
  have hQ' : 0 ≤ 4 * c2 + 6 * c3 + 7 * c4 := by
    rw [avg_add, avg_add, avg_smul, avg_smul, avg_smul] at hQ
    simp only [c2, c3, c4]
    linarith
  have hbracket : 0 ≤ c2 + c3 * (1 + t) + c4 * (1 + t + t ^ 2) := by
    by_cases hc4 : 0 ≤ c4
    · have hdecomp : c2 + c3 * (1 + t) + c4 * (1 + t + t ^ 2) =
          ((1 - 2 * t) / 3) * c2 + (2 * (1 + t) / 3) * (c2 + (3 / 2 : ℝ) * c3) +
          c4 * (1 + t + t ^ 2) := by ring
      rw [hdecomp]
      nlinarith
    · push Not at hc4
      have hdecomp : c2 + c3 * (1 + t) + c4 * (1 + t + t ^ 2) =
          (1 - 2 * t) * ((1 / 3 : ℝ) * c2 + (1 / 6 : ℝ) * (4 * c2 + 6 * c3 + 7 * c4) + (1 / 6 : ℝ) * (-c4)) +
          (t / 2) * (4 * c2 + 6 * c3 + 7 * c4) + (-c4) * t * (1 / 2 - t) := by ring
      rw [hdecomp]
      have h1 : 0 ≤ 1 - 2 * t := by linarith
      have h2 : 0 ≤ (1 / 3 : ℝ) * c2 + (1 / 6 : ℝ) * (4 * c2 + 6 * c3 + 7 * c4) + (1 / 6 : ℝ) * (-c4) := by linarith
      have h3 : 0 ≤ (1 - 2 * t) * ((1 / 3 : ℝ) * c2 + (1 / 6 : ℝ) * (4 * c2 + 6 * c3 + 7 * c4) + (1 / 6 : ℝ) * (-c4)) :=
        mul_nonneg h1 h2
      have h4 : 0 ≤ (t / 2) * (4 * c2 + 6 * c3 + 7 * c4) := mul_nonneg (by linarith) hQ'
      have h5 : 0 ≤ (-c4) * t * (1 / 2 - t) := mul_nonneg (mul_nonneg (by linarith) ht0) (by linarith)
      linarith
  have htot : 0 ≤ 48 * (α * (J 4).permanent + (1 - α) * A.permanent - (α • J 4 + (1 - α) • A).permanent) := by
    rw [hgap]
    exact mul_nonneg (mul_nonneg ht0 (by linarith)) hbracket
  linarith

/-! ## Section 2: Computational data structures (`BTree`, `BST`, packed monomials) and soundness -/

private inductive BTree (α : Type)
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

private def BTree.zero : Nat → BTree Int
  | 0 => .leaf 0
  | d + 1 => let t := BTree.zero d; .node t t

private def BTree.addAt : Nat → Nat → Int → BTree Int → BTree Int
  | 0, _, v, .leaf x => .leaf (x + v)
  | d + 1, idx, v, .node l r =>
    if idx % 2 == 0 then .node (BTree.addAt d (idx / 2) v l) r
    else .node l (BTree.addAt d (idx / 2) v r)
  | _, _, _, t => t

private def BTree.addTree : BTree Int → BTree Int → BTree Int
  | .leaf x, .leaf y => .leaf (x + y)
  | .node l1 r1, .node l2 r2 => .node (l1.addTree l2) (r1.addTree r2)
  | t, _ => t

private def BTree.scale (w : Int) : BTree Int → BTree Int
  | .leaf x => .leaf (w * x)
  | .node l r => .node (l.scale w) (r.scale w)

private def BTree.getNat : Nat → Nat → BTree Nat → Nat
  | 0, _, .leaf x => x
  | d + 1, idx, .node l r =>
    if idx % 2 == 0 then BTree.getNat d (idx / 2) l else BTree.getNat d (idx / 2) r
  | _, _, _ => 0

private def BTree.getInt : Nat → Nat → BTree Int → Int
  | 0, _, .leaf x => x
  | d + 1, idx, .node l r =>
    if idx % 2 == 0 then BTree.getInt d (idx / 2) l else BTree.getInt d (idx / 2) r
  | _, _, _ => 0

private def BTree.allZero : BTree Int → Bool
  | .leaf x => x == 0
  | .node l r => l.allZero && r.allZero

private def BTree.eqTree : BTree Int → BTree Int → Bool
  | .leaf x, .leaf y => x == y
  | .node l1 r1, .node l2 r2 => l1.eqTree l2 && r1.eqTree r2
  | _, _ => false

private def BTree.isFull : Nat → BTree Int → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => BTree.isFull d l ∧ BTree.isFull d r
  | _, _ => False

private lemma BTree.isFull_zero : ∀ d, BTree.isFull d (BTree.zero d)
  | 0 => trivial
  | d + 1 => ⟨BTree.isFull_zero d, BTree.isFull_zero d⟩

private lemma BTree.isFull_addAt : ∀ d idx v {t : BTree Int},
    BTree.isFull d t → BTree.isFull d (BTree.addAt d idx v t)
  | 0, _, _, .leaf _, _ => trivial
  | d + 1, idx, v, .node l r, ⟨hl, hr⟩ => by
    unfold BTree.addAt
    split_ifs
    · exact ⟨BTree.isFull_addAt d _ v hl, hr⟩
    · exact ⟨hl, BTree.isFull_addAt d _ v hr⟩

private lemma BTree.isFull_addTree : ∀ d {t1 t2 : BTree Int},
    BTree.isFull d t1 → BTree.isFull d t2 → BTree.isFull d (t1.addTree t2)
  | 0, .leaf _, .leaf _, _, _ => trivial
  | d + 1, .node _ _, .node _ _, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
    ⟨BTree.isFull_addTree d hl1 hl2, BTree.isFull_addTree d hr1 hr2⟩

private lemma BTree.isFull_scale : ∀ d w {t : BTree Int},
    BTree.isFull d t → BTree.isFull d (t.scale w)
  | 0, _, .leaf _, _ => trivial
  | d + 1, w, .node _ _, ⟨hl, hr⟩ => ⟨BTree.isFull_scale d w hl, BTree.isFull_scale d w hr⟩

private lemma BTree.eqTree_sound : ∀ {t1 t2 : BTree Int}, t1.eqTree t2 = true → t1 = t2
  | .leaf x, .leaf y, h => by simp [BTree.eqTree] at h; subst h; rfl
  | .node l1 r1, .node l2 r2, h => by
    simp [BTree.eqTree, Bool.and_eq_true] at h
    rw [BTree.eqTree_sound h.1, BTree.eqTree_sound h.2]
  | .leaf _, .node _ _, h => by simp [BTree.eqTree] at h
  | .node _ _, .leaf _, h => by simp [BTree.eqTree] at h

/-- Weighted real evaluation of a full `BTree Int` of depth `d` on indices `base + step * i`. -/
private def BTree.evalSum (f : Nat → ℝ) : Nat → Nat → BTree Int → ℝ
  | base, _, .leaf x => (x : ℝ) * f base
  | base, step, .node l r =>
    l.evalSum f base (2 * step) + r.evalSum f (base + step) (2 * step)

private lemma BTree.evalSum_zero (f : Nat → ℝ) : ∀ d base step,
    (BTree.zero d).evalSum f base step = 0
  | 0, base, _ => by simp [BTree.zero, BTree.evalSum]
  | d + 1, base, step => by
    simp only [BTree.zero, BTree.evalSum, BTree.evalSum_zero f d, add_zero]

private lemma BTree.evalSum_allZero (f : Nat → ℝ) : ∀ {t : BTree Int} (base step : Nat),
    t.allZero = true → t.evalSum f base step = 0
  | .leaf x, base, _, h => by simp [BTree.allZero] at h; subst h; simp [BTree.evalSum]
  | .node l r, base, step, h => by
    simp [BTree.allZero, Bool.and_eq_true] at h
    simp [BTree.evalSum, BTree.evalSum_allZero f _ _ h.1, BTree.evalSum_allZero f _ _ h.2]

private lemma BTree.evalSum_addTree (f : Nat → ℝ) : ∀ d {t1 t2 : BTree Int} (base step : Nat),
    BTree.isFull d t1 → BTree.isFull d t2 →
    (t1.addTree t2).evalSum f base step = t1.evalSum f base step + t2.evalSum f base step
  | 0, .leaf x, .leaf y, base, _, _, _ => by simp [BTree.addTree, BTree.evalSum]; ring
  | d + 1, .node l1 r1, .node l2 r2, base, step, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [BTree.addTree, BTree.evalSum,
      BTree.evalSum_addTree f d _ _ hl1 hl2, BTree.evalSum_addTree f d _ _ hr1 hr2]
    ring

private lemma BTree.evalSum_scale (f : Nat → ℝ) (w : Int) : ∀ {t : BTree Int} (base step : Nat),
    (t.scale w).evalSum f base step = (w : ℝ) * t.evalSum f base step
  | .leaf x, base, _ => by simp [BTree.scale, BTree.evalSum]; ring
  | .node l r, base, step => by
    simp only [BTree.scale, BTree.evalSum, BTree.evalSum_scale f w]
    ring

private lemma BTree.evalSum_addAt (f : Nat → ℝ) : ∀ d idx (v : Int) {t : BTree Int} (base step : Nat),
    BTree.isFull d t → idx < 2 ^ d →
    (BTree.addAt d idx v t).evalSum f base step =
      t.evalSum f base step + (v : ℝ) * f (base + step * idx)
  | 0, idx, v, .leaf x, base, step, _, hlt => by
    have hi : idx = 0 := by omega
    subst hi; simp [BTree.addAt, BTree.evalSum]; ring
  | d + 1, idx, v, .node l r, base, step, ⟨hl, hr⟩, hlt => by
    unfold BTree.addAt
    have hdiv : idx / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    split_ifs with hpar
    · have hev : idx % 2 = 0 := by simpa using hpar
      simp only [BTree.evalSum, BTree.evalSum_addAt f d (idx / 2) v base (2 * step) hl hdiv]
      have hidx : base + 2 * step * (idx / 2) = base + step * idx := by
        have : 2 * (idx / 2) = idx := by omega
        calc base + 2 * step * (idx / 2) = base + step * (2 * (idx / 2)) := by ring
          _ = base + step * idx := by rw [this]
      rw [hidx]; ring
    · have hodd : idx % 2 = 1 := by
        have : idx % 2 ≠ 0 := by simpa using hpar
        omega
      simp only [BTree.evalSum, BTree.evalSum_addAt f d (idx / 2) v (base + step) (2 * step) hr hdiv]
      have hidx : base + step + 2 * step * (idx / 2) = base + step * idx := by
        have : 2 * (idx / 2) + 1 = idx := by omega
        calc base + step + 2 * step * (idx / 2) = base + step * (2 * (idx / 2) + 1) := by ring
          _ = base + step * idx := by rw [this]
      rw [hidx]; ring

private lemma BTree.getInt_zero : ∀ d idx, BTree.getInt d idx (BTree.zero d) = 0
  | 0, _ => rfl
  | d + 1, idx => by
    unfold BTree.zero BTree.getInt
    split_ifs <;> exact BTree.getInt_zero d _

private lemma BTree.getInt_addTree : ∀ d idx {t1 t2 : BTree Int},
    BTree.isFull d t1 → BTree.isFull d t2 →
    BTree.getInt d idx (t1.addTree t2) = BTree.getInt d idx t1 + BTree.getInt d idx t2
  | 0, _, .leaf _, .leaf _, _, _ => rfl
  | d + 1, idx, .node _ _, .node _ _, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    unfold BTree.addTree BTree.getInt
    split_ifs
    · exact BTree.getInt_addTree d _ hl1 hl2
    · exact BTree.getInt_addTree d _ hr1 hr2

private lemma BTree.getInt_addAt : ∀ d k idx v {t : BTree Int},
    BTree.isFull d t → k < 2 ^ d → idx < 2 ^ d →
    BTree.getInt d k (BTree.addAt d idx v t) = BTree.getInt d k t + if k = idx then v else 0
  | 0, k, idx, v, .leaf x, _, hk, hi => by
    have : k = 0 := by omega
    have : idx = 0 := by omega
    subst_vars; simp [BTree.addAt, BTree.getInt]
  | d + 1, k, idx, v, .node l r, ⟨hl, hr⟩, hk, hi => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hk' : k / 2 < 2 ^ d := by omega
    have hi' : idx / 2 < 2 ^ d := by omega
    by_cases hidx : (idx % 2 == 0) = true <;> by_cases hk0 : (k % 2 == 0) = true
    · simp only [BTree.addAt, BTree.getInt, hidx, hk0, ↓reduceIte]
      rw [BTree.getInt_addAt d (k / 2) (idx / 2) v hl hk' hi']
      have hiff : k / 2 = idx / 2 ↔ k = idx := by
        have : k % 2 = 0 := by simpa using hk0
        have : idx % 2 = 0 := by simpa using hidx
        omega
      simp [hiff]
    · simp only [BTree.addAt, BTree.getInt, hidx, hk0, Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ idx := by
        have : k % 2 ≠ 0 := by simpa using hk0
        have : idx % 2 = 0 := by simpa using hidx
        omega
      simp [hne]
    · simp only [BTree.addAt, BTree.getInt, hidx, hk0, Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ idx := by
        have : k % 2 = 0 := by simpa using hk0
        have : idx % 2 ≠ 0 := by simpa using hidx
        omega
      simp [hne]
    · simp only [BTree.addAt, BTree.getInt, hidx, hk0, Bool.false_eq_true, ↓reduceIte]
      rw [BTree.getInt_addAt d (k / 2) (idx / 2) v hr hk' hi']
      have hiff : k / 2 = idx / 2 ↔ k = idx := by
        have : k % 2 ≠ 0 := by simpa using hk0
        have : idx % 2 ≠ 0 := by simpa using hidx
        omega
      simp [hiff]

/-! ## Section 3: Packed base-8 monomials, `digitsLe`, `evalPack`, and `applyPack` -/

private def pow8 : Nat → Nat
  | 0 => 1 | 1 => 8 | 2 => 64 | 3 => 512
  | 4 => 4096 | 5 => 32768 | 6 => 262144 | 7 => 2097152
  | 8 => 16777216 | 9 => 134217728 | 10 => 1073741824 | 11 => 8589934592
  | 12 => 68719476736 | 13 => 549755813888 | 14 => 4398046511104 | 15 => 35184372088832
  | _ => 0

private lemma pow8_eq (p : Fin 16) : pow8 p.val = 8 ^ p.val := by
  fin_cases p <;> rfl

private def perm4 (idx x : Nat) : Nat := match idx, x with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 3
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 3 | 3, 3 => 1
  | 4, 0 => 0 | 4, 1 => 3 | 4, 2 => 1 | 4, 3 => 2
  | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 2 | 5, 3 => 1
  | 6, 0 => 1 | 6, 1 => 0 | 6, 2 => 2 | 6, 3 => 3
  | 7, 0 => 1 | 7, 1 => 0 | 7, 2 => 3 | 7, 3 => 2
  | 8, 0 => 1 | 8, 1 => 2 | 8, 2 => 0 | 8, 3 => 3
  | 9, 0 => 1 | 9, 1 => 2 | 9, 2 => 3 | 9, 3 => 0
  | 10, 0 => 1 | 10, 1 => 3 | 10, 2 => 0 | 10, 3 => 2
  | 11, 0 => 1 | 11, 1 => 3 | 11, 2 => 2 | 11, 3 => 0
  | 12, 0 => 2 | 12, 1 => 0 | 12, 2 => 1 | 12, 3 => 3
  | 13, 0 => 2 | 13, 1 => 0 | 13, 2 => 3 | 13, 3 => 1
  | 14, 0 => 2 | 14, 1 => 1 | 14, 2 => 0 | 14, 3 => 3
  | 15, 0 => 2 | 15, 1 => 1 | 15, 2 => 3 | 15, 3 => 0
  | 16, 0 => 2 | 16, 1 => 3 | 16, 2 => 0 | 16, 3 => 1
  | 17, 0 => 2 | 17, 1 => 3 | 17, 2 => 1 | 17, 3 => 0
  | 18, 0 => 3 | 18, 1 => 0 | 18, 2 => 1 | 18, 3 => 2
  | 19, 0 => 3 | 19, 1 => 0 | 19, 2 => 2 | 19, 3 => 1
  | 20, 0 => 3 | 20, 1 => 1 | 20, 2 => 0 | 20, 3 => 2
  | 21, 0 => 3 | 21, 1 => 1 | 21, 2 => 2 | 21, 3 => 0
  | 22, 0 => 3 | 22, 1 => 2 | 22, 2 => 0 | 22, 3 => 1
  | 23, 0 => 3 | 23, 1 => 2 | 23, 2 => 1 | 23, 3 => 0
  | _, _ => 0

private lemma perm4_lt (idx : Fin 24) (x : Fin 4) : perm4 idx.val x.val < 4 := by
  fin_cases idx <;> fin_cases x <;> decide

private lemma perm4_inj (idx : Fin 24) :
    Function.Injective (fun x : Fin 4 => (⟨perm4 idx.val x.val, perm4_lt idx x⟩ : Fin 4)) := by
  intro a b hab
  have hval : perm4 idx.val a.val = perm4 idx.val b.val := congrArg Fin.val hab
  fin_cases idx <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by decide)

private noncomputable def toPerm4 (idx : Fin 24) : Perm (Fin 4) :=
  Equiv.ofBijective (fun x : Fin 4 => ⟨perm4 idx.val x.val, perm4_lt idx x⟩)
    (Finite.injective_iff_bijective.mp (perm4_inj idx))

@[simp] private lemma toPerm4_apply (idx : Fin 24) (x : Fin 4) :
    (toPerm4 idx x).val = perm4 idx.val x.val := rfl

private def applyPackAux (ri ci : Nat) (tr : Bool) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, m, acc =>
    let p := 15 - k
    let d := m % 8
    let m' := m / 8
    let acc' :=
      if d == 0 then acc
      else
        let r := p / 4
        let c := p % 4
        let pr := perm4 ri r
        let pc := perm4 ci c
        let dest := if tr then 4 * pc + pr else 4 * pr + pc
        acc + d * pow8 dest
    applyPackAux ri ci tr k m' acc'

private def applyPack (ri ci : Nat) (tr : Bool) (m : Nat) : Nat := applyPackAux ri ci tr 16 m 0

private def digitsLeAux (lim : Nat) : Nat → Nat → Bool
  | 0, m => m == 0
  | k + 1, m => (m % 8 <= lim) && digitsLeAux lim k (m / 8)

private def digitsLe (lim m : Nat) : Bool := digitsLeAux lim 16 m

private def cellVal (Y : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 16) : ℝ :=
  Y ⟨p.val / 4, by omega⟩ ⟨p.val % 4, by omega⟩

private def evalPack (Y : Matrix (Fin 4) (Fin 4) ℝ) (m : Nat) : ℝ :=
  ∏ p : Fin 16, (cellVal Y p) ^ ((m / 8 ^ p.val) % 8)

private lemma digitsLeAux_sound (lim : Nat) : ∀ k m, digitsLeAux lim k m = true →
    m < 8 ^ k ∧ ∀ j < k, (m / 8 ^ j) % 8 ≤ lim
  | 0, m, h => by
    simp [digitsLeAux] at h; subst h; exact ⟨by norm_num, fun j hj => by omega⟩
  | k + 1, m, h => by
    simp [digitsLeAux, Bool.and_eq_true] at h
    obtain ⟨hlt, hdig⟩ := digitsLeAux_sound lim k (m / 8) h.2
    refine ⟨?_, ?_⟩
    · have : 8 ^ (k + 1) = 8 * 8 ^ k := by ring
      omega
    · intro j hj
      cases j with
      | zero => simpa using h.1
      | succ j' =>
        have hdiv : m / 8 ^ (j' + 1) = (m / 8) / 8 ^ j' := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hdiv]
        exact hdig j' (by omega)

private lemma digitsLe_sound {lim m : Nat} (h : digitsLe lim m = true) :
    m < 8 ^ 16 ∧ ∀ p : Fin 16, (m / 8 ^ p.val) % 8 ≤ lim := by
  obtain ⟨h1, h2⟩ := digitsLeAux_sound lim 16 m h
  exact ⟨h1, fun p => h2 p.val p.isLt⟩

private lemma div_pow8_add_of_noCarry : ∀ k m1 m2,
    (∀ j < k, (m1 / 8 ^ j) % 8 + (m2 / 8 ^ j) % 8 < 8) →
    (m1 + m2) / 8 ^ k = m1 / 8 ^ k + m2 / 8 ^ k
  | 0, m1, m2, _ => by simp
  | k + 1, m1, m2, h => by
    have ih := div_pow8_add_of_noCarry k m1 m2 (fun j hj => h j (by omega))
    have hk := h k (by omega)
    have h1 : (m1 + m2) / 8 ^ (k + 1) = ((m1 + m2) / 8 ^ k) / 8 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have h2 : m1 / 8 ^ (k + 1) = (m1 / 8 ^ k) / 8 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have h3 : m2 / 8 ^ (k + 1) = (m2 / 8 ^ k) / 8 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [h1, h2, h3, ih]
    omega

private lemma digit_add_of_noCarry {m1 m2 : Nat}
    (h : ∀ p : Fin 16, (m1 / 8 ^ p.val) % 8 + (m2 / 8 ^ p.val) % 8 < 8) (p : Fin 16) :
    ((m1 + m2) / 8 ^ p.val) % 8 = (m1 / 8 ^ p.val) % 8 + (m2 / 8 ^ p.val) % 8 := by
  have hd := div_pow8_add_of_noCarry p.val m1 m2 (fun j hj => h ⟨j, by omega⟩)
  have hp := h p
  rw [hd]; omega

private lemma evalPack_add (Y : Matrix (Fin 4) (Fin 4) ℝ) {m1 m2 : Nat}
    (h : ∀ p : Fin 16, (m1 / 8 ^ p.val) % 8 + (m2 / 8 ^ p.val) % 8 < 8) :
    evalPack Y (m1 + m2) = evalPack Y m1 * evalPack Y m2 := by
  unfold evalPack
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [digit_add_of_noCarry h p, pow_add]

private lemma evalPack_zero (Y : Matrix (Fin 4) (Fin 4) ℝ) : evalPack Y 0 = 1 := by
  simp [evalPack]

private lemma evalPack_pow8 (Y : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 16) :
    evalPack Y (pow8 p.val) = cellVal Y p := by
  rw [pow8_eq, evalPack]
  rw [Finset.prod_eq_single p]
  · simp [Nat.div_self (by positivity : 0 < 8 ^ p.val)]
  · intro q _ hqp
    have hd : (8 ^ p.val / 8 ^ q.val) % 8 = 0 := by
      by_cases hlt : p.val < q.val
      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hlt)]
      · have hgt : q.val < p.val := by omega
        have hsub : p.val = q.val + (p.val - q.val) := by omega
        have hsub2 : p.val - q.val = (p.val - q.val - 1) + 1 := by omega
        rw [hsub, pow_add, Nat.mul_div_cancel_left _ (by positivity), hsub2, pow_succ]
        simp
    rw [hd, pow_zero]
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma digitsLe_pow8 (p : Fin 16) : digitsLe 1 (pow8 p.val) = true := by
  fin_cases p <;> rfl

private lemma digitsLe_add {l1 l2 m1 m2 : Nat}
    (h1 : digitsLe l1 m1 = true) (h2 : digitsLe l2 m2 = true) :
    ∀ p : Fin 16, (m1 / 8 ^ p.val) % 8 + (m2 / 8 ^ p.val) % 8 ≤ l1 + l2 := by
  obtain ⟨_, d1⟩ := digitsLe_sound h1
  obtain ⟨_, d2⟩ := digitsLe_sound h2
  intro p; exact Nat.add_le_add (d1 p) (d2 p)

private lemma digitsLe_add_pack {l1 l2 m1 m2 : Nat} (hl : l1 + l2 < 8)
    (h1 : digitsLe l1 m1 = true) (h2 : digitsLe l2 m2 = true) :
    digitsLe (l1 + l2) (m1 + m2) = true := by
  have hnc : ∀ p : Fin 16, (m1 / 8 ^ p.val) % 8 + (m2 / 8 ^ p.val) % 8 < 8 := fun p =>
    Nat.lt_of_le_of_lt (digitsLe_add h1 h2 p) hl
  have h1s := digitsLe_sound h1
  have h2s := digitsLe_sound h2
  have haux : ∀ k (_ : k ≤ 16) (a : Nat),
      (∀ j < k, (a / 8 ^ j) % 8 ≤ l1 + l2) → a < 8 ^ k → digitsLeAux (l1 + l2) k a = true := by
    intro k
    induction k with
    | zero => intro _ a _ ha; simp [digitsLeAux]; omega
    | succ k ih =>
      intro hk a hdig ha
      simp only [digitsLeAux, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by simpa using hdig 0 (by omega), ih (by omega) (a / 8) ?_ ?_⟩
      · intro j hj
        have hdiv : (a / 8) / 8 ^ j = a / 8 ^ (j + 1) := by rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hdiv]; exact hdig (j + 1) (by omega)
      · rw [pow_succ'] at ha; omega
  have hlt : m1 + m2 < 8 ^ 16 := by
    have hdiv := div_pow8_add_of_noCarry 16 m1 m2 (fun j hj => hnc ⟨j, hj⟩)
    have h01 : m1 / 8 ^ 16 = 0 := Nat.div_eq_of_lt h1s.1
    have h02 : m2 / 8 ^ 16 = 0 := Nat.div_eq_of_lt h2s.1
    rw [h01, h02] at hdiv
    exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hdiv
  exact haux 16 (le_refl 16) (m1 + m2)
    (fun j hj => by rw [digit_add_of_noCarry hnc ⟨j, hj⟩]; exact digitsLe_add h1 h2 ⟨j, hj⟩) hlt

private lemma evalPack_add3 (Y : Matrix (Fin 4) (Fin 4) ℝ) {mW m1 m2 : Nat}
    (hW : digitsLe 1 mW = true) (h1 : digitsLe 2 m1 = true) (h2 : digitsLe 2 m2 = true) :
    evalPack Y (mW + m1 + m2) = evalPack Y mW * evalPack Y m1 * evalPack Y m2 := by
  have hW1 : digitsLe 3 (mW + m1) = true := digitsLe_add_pack (by norm_num) hW h1
  have hnc1 : ∀ p : Fin 16, (mW / 8 ^ p.val) % 8 + (m1 / 8 ^ p.val) % 8 < 8 := fun p =>
    Nat.lt_of_le_of_lt (digitsLe_add hW h1 p) (by norm_num)
  have hnc2 : ∀ p : Fin 16, ((mW + m1) / 8 ^ p.val) % 8 + (m2 / 8 ^ p.val) % 8 < 8 := fun p =>
    Nat.lt_of_le_of_lt (digitsLe_add hW1 h2 p) (by norm_num)
  rw [evalPack_add Y hnc2, evalPack_add Y hnc1]

/-- Cell bijection induced by `(ri, ci, tr)`. -/
private noncomputable def cellEquiv (ri ci : Fin 24) (tr : Bool) : Fin 16 ≃ Fin 16 :=
  let e16 : Fin 16 ≃ Fin 4 × Fin 4 :=
    { toFun := fun p => (⟨p.val / 4, by omega⟩, ⟨p.val % 4, by omega⟩)
      invFun := fun rc => ⟨4 * rc.1.val + rc.2.val, by omega⟩
      left_inv := fun p => by ext; dsimp; omega
      right_inv := fun ⟨r, c⟩ => by ext <;> dsimp <;> omega }
  let ePerm : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 :=
    if tr then (Equiv.prodCongr (toPerm4 ri) (toPerm4 ci)).trans (Equiv.prodComm (Fin 4) (Fin 4))
    else Equiv.prodCongr (toPerm4 ri) (toPerm4 ci)
  (e16.trans ePerm).trans e16.symm

private lemma cellEquiv_val (ri ci : Fin 24) (tr : Bool) (p : Fin 16) :
    (cellEquiv ri ci tr p).val =
      if tr then 4 * perm4 ci.val (p.val % 4) + perm4 ri.val (p.val / 4)
      else 4 * perm4 ri.val (p.val / 4) + perm4 ci.val (p.val % 4) := by
  cases tr <;> simp [cellEquiv]

private lemma cellVal_cellEquiv (Y : Matrix (Fin 4) (Fin 4) ℝ) (ri ci : Fin 24) (tr : Bool) (p : Fin 16) :
    cellVal Y (cellEquiv ri ci tr p) = cellVal (act (toPerm4 ri) (toPerm4 ci) tr Y) p := by
  have hr : perm4 ri.val (p.val / 4) < 4 := perm4_lt ri ⟨p.val / 4, by omega⟩
  have hc : perm4 ci.val (p.val % 4) < 4 := perm4_lt ci ⟨p.val % 4, by omega⟩
  cases tr
  · simp only [cellVal, act, Bool.false_eq_true, ↓reduceIte, cellEquiv_val]
    congr 1 <;> ext <;> dsimp <;> omega
  · simp only [cellVal, act, ↓reduceIte, cellEquiv_val]
    congr 1 <;> ext <;> dsimp <;> omega

private lemma applyPackAux_eq (ri ci : Fin 24) (tr : Bool) :
    ∀ k (_ : k ≤ 16) (m acc : Nat),
      applyPackAux ri.val ci.val tr k m acc =
        acc + ∑ j : Fin k, ((m / 8 ^ j.val) % 8) *
          8 ^ (cellEquiv ri ci tr ⟨16 - k + j.val, by omega⟩).val
  | 0, _, m, acc => by simp [applyPackAux]
  | k + 1, hk, m, acc => by
    unfold applyPackAux
    dsimp only
    rw [applyPackAux_eq ri ci tr k (by omega) (m / 8)]
    have hdest : (if tr then 4 * perm4 ci.val ((15 - k) % 4) + perm4 ri.val ((15 - k) / 4)
        else 4 * perm4 ri.val ((15 - k) / 4) + perm4 ci.val ((15 - k) % 4)) =
        (cellEquiv ri ci tr ⟨16 - (k + 1) + 0, by omega⟩).val := by
      rw [cellEquiv_val]
      have hp0 : 16 - (k + 1) + 0 = 15 - k := by omega
      simp only [hp0]
    have hpow : pow8 (cellEquiv ri ci tr ⟨16 - (k + 1) + 0, by omega⟩).val =
        8 ^ (cellEquiv ri ci tr ⟨16 - (k + 1) + 0, by omega⟩).val := pow8_eq _
    have hsum : ∑ j : Fin (k + 1),
        ((m / 8 ^ j.val) % 8) * 8 ^ (cellEquiv ri ci tr ⟨16 - (k + 1) + j.val, by omega⟩).val =
        (m % 8) * 8 ^ (cellEquiv ri ci tr ⟨16 - (k + 1) + 0, by omega⟩).val +
        ∑ j : Fin k, (((m / 8) / 8 ^ j.val) % 8) *
          8 ^ (cellEquiv ri ci tr ⟨16 - k + j.val, by omega⟩).val := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hdiv : m / 8 ^ (j.val + 1) = (m / 8) / 8 ^ j.val := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        have hidx : (⟨16 - (k + 1) + (j.val + 1), by omega⟩ : Fin 16) =
            ⟨16 - k + j.val, by omega⟩ := by ext; dsimp; omega
        simp only [Fin.val_succ, hdiv]
        congr 2
        exact congrArg (fun x => (cellEquiv ri ci tr x).val) hidx
    rw [hsum]
    by_cases hd : (m % 8 == 0) = true
    · simp only [hd, ↓reduceIte]
      have : m % 8 = 0 := by simpa using hd
      rw [this]; simp
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, hdest, hpow]
      omega

private lemma base8_digit_sum : ∀ n (f : Fin n → Nat), (∀ i, f i < 8) →
    (∑ i : Fin n, f i * 8 ^ i.val) < 8 ^ n ∧
    ∀ q : Fin n, ((∑ i : Fin n, f i * 8 ^ i.val) / 8 ^ q.val) % 8 = f q
  | 0, f, _ => ⟨by simp, fun q => Fin.elim0 q⟩
  | n + 1, f, hf => by
    obtain ⟨hlt, hdig⟩ := base8_digit_sum n (fun i => f i.succ) (fun i => hf i.succ)
    have hsplit : ∑ i : Fin (n + 1), f i * 8 ^ i.val =
        f 0 + 8 * ∑ i : Fin n, f i.succ * 8 ^ i.val := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hf0 := hf 0
    refine ⟨?_, ?_⟩
    · rw [hsplit, pow_succ']; omega
    · intro q
      refine Fin.cases ?_ ?_ q
      · rw [hsplit]; simp; omega
      · intro q'
        rw [hsplit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have hd0 : (f 0 + 8 * ∑ i : Fin n, f i.succ * 8 ^ i.val) / 8 =
            ∑ i : Fin n, f i.succ * 8 ^ i.val := by omega
        rw [hd0]
        exact hdig q'

private lemma evalPack_applyPack (Y : Matrix (Fin 4) (Fin 4) ℝ) (ri ci : Fin 24) (tr : Bool) (m : Nat) :
    evalPack Y (applyPack ri.val ci.val tr m) =
      evalPack (act (toPerm4 ri) (toPerm4 ci) tr Y) m := by
  have happ : applyPack ri.val ci.val tr m =
      ∑ q : Fin 16, ((m / 8 ^ ((cellEquiv ri ci tr).symm q).val) % 8) * 8 ^ q.val := by
    unfold applyPack
    rw [applyPackAux_eq ri ci tr 16 (le_refl 16) m 0, zero_add]
    have hsimp : ∑ j : Fin 16, ((m / 8 ^ j.val) % 8) *
        8 ^ (cellEquiv ri ci tr ⟨16 - 16 + j.val, by omega⟩).val =
        ∑ j : Fin 16, ((m / 8 ^ j.val) % 8) * 8 ^ (cellEquiv ri ci tr j).val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (⟨16 - 16 + j.val, by omega⟩ : Fin 16) = j := by ext; dsimp; omega
      rw [hj]
    rw [hsimp]
    exact (Equiv.sum_comp (cellEquiv ri ci tr).symm
      (fun j : Fin 16 => ((m / 8 ^ j.val) % 8) * 8 ^ (cellEquiv ri ci tr j).val)).symm.trans
      (Finset.sum_congr rfl fun q _ => by simp)
  have hdig := (base8_digit_sum 16
    (fun q : Fin 16 => (m / 8 ^ ((cellEquiv ri ci tr).symm q).val) % 8)
    (fun _ => Nat.mod_lt _ (by norm_num))).2
  rw [happ, evalPack]
  have hprod : ∏ p : Fin 16, cellVal Y p ^
      ((∑ q : Fin 16, (m / 8 ^ ((cellEquiv ri ci tr).symm q).val) % 8 * 8 ^ q.val) / 8 ^ p.val % 8) =
      ∏ p : Fin 16, cellVal Y p ^ ((m / 8 ^ ((cellEquiv ri ci tr).symm p).val) % 8) :=
    Finset.prod_congr rfl fun p _ => by rw [hdig p]
  rw [hprod]
  rw [← Equiv.prod_comp (cellEquiv ri ci tr)
    (fun p : Fin 16 => cellVal Y p ^ ((m / 8 ^ ((cellEquiv ri ci tr).symm p).val) % 8))]
  unfold evalPack
  refine Finset.prod_congr rfl fun p _ => by simp [cellVal_cellEquiv]

private lemma avg_evalPack_applyPack (X : Matrix (Fin 4) (Fin 4) ℝ) (ri ci : Fin 24) (tr : Bool) (m : Nat) :
    avg X (fun Y => evalPack Y (applyPack ri.val ci.val tr m)) =
      avg X (fun Y => evalPack Y m) := by
  simp_rw [evalPack_applyPack]
  exact avg_act X (toPerm4 ri) (toPerm4 ci) tr (fun Y => evalPack Y m)

/-! ## Section 4: Witness BST, `evalPoly`, weight expansion `expandW`, and direct block accumulators -/

private inductive BST
  | empty
  | n (key gid ri ci : Nat) (tr : Bool) (l r : BST)

private def BST.lookup : BST → Nat → Option Nat
  | .empty, _ => none
  | .n k gid _ _ _ l r, q => if q < k then l.lookup q else if k < q then r.lookup q else some gid

private def BST.valid (ct : BTree Nat) : BST → Bool
  | .empty => true
  | .n k gid ri ci tr l r =>
    (k < 281474976710656) && (gid < 206) && (ri < 24) && (ci < 24) &&
    (applyPack ri ci tr k == BTree.getNat 8 gid ct) && l.valid ct && r.valid ct

private lemma BST.lookup_sound (X : Matrix (Fin 4) (Fin 4) ℝ) (ct : BTree Nat) :
    ∀ {t : BST} {m gid : Nat}, t.valid ct = true → t.lookup m = some gid →
      gid < 206 ∧ avg X (fun Y => evalPack Y m) = avg X (fun Y => evalPack Y (BTree.getNat 8 gid ct))
  | .empty, _, _, _, h => by simp [BST.lookup] at h
  | .n k g ri ci tr l r, m, gid, hv, hl => by
    simp only [BST.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨_, hgid⟩, hri⟩, hci⟩, happ⟩, hvl⟩, hvr⟩ := hv
    unfold BST.lookup at hl
    split_ifs at hl with hlt hgt
    · exact BST.lookup_sound X ct hvl hl
    · exact BST.lookup_sound X ct hvr hl
    · have hm : m = k := by omega
      have hg : g = gid := Option.some.inj hl
      subst hm; subst hg
      refine ⟨hgid, ?_⟩
      rw [← happ]
      exact (avg_evalPack_applyPack X ⟨ri, hri⟩ ⟨ci, hci⟩ tr m).symm

/-- Real evaluation of a formal polynomial `List (Int × Nat)` at matrix `Y`. -/
private def evalPoly (Y : Matrix (Fin 4) (Fin 4) ℝ) : List (Int × Nat) → ℝ
  | [] => 0
  | (c, m) :: rest => (c : ℝ) * evalPack Y m + evalPoly Y rest

private lemma evalPoly_append (Y : Matrix (Fin 4) (Fin 4) ℝ) (xs ys : List (Int × Nat)) :
    evalPoly Y (xs ++ ys) = evalPoly Y xs + evalPoly Y ys := by
  induction xs with
  | nil => simp [evalPoly]
  | cons hd tl ih => rcases hd with ⟨c, m⟩; simp [evalPoly, ih]; ring

/-- Weight polynomial builder for `∏ p ∈ ps, (1 + 4 * cellVal Y p)`. -/
private def expandWStep (p : Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => []
  | (c, m) :: rest => (c, m) :: (4 * c, m + pow8 p) :: expandWStep p rest

private def expandW : List Nat → List (Int × Nat)
  | [] => [(1, 0)]
  | p :: rest => expandWStep p (expandW rest)

private lemma evalPoly_expandWStep (Y : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 16) {l : Nat} (hl : l + 1 < 8) :
    ∀ ws : List (Int × Nat), ws.all (fun x => digitsLe l x.2) = true →
      evalPoly Y (expandWStep p.val ws) = (1 + 4 * cellVal Y p) * evalPoly Y ws ∧
      (expandWStep p.val ws).all (fun x => digitsLe (l + 1) x.2) = true
  | [], _ => by simp [expandWStep, evalPoly]
  | (c, m) :: rest, hws => by
    simp only [List.all_cons, Bool.and_eq_true] at hws
    obtain ⟨ih_eval, ih_deg⟩ := evalPoly_expandWStep Y p hl rest hws.2
    have hnc : ∀ q : Fin 16, (m / 8 ^ q.val) % 8 + (pow8 p.val / 8 ^ q.val) % 8 < 8 := fun q =>
      Nat.lt_of_le_of_lt (digitsLe_add hws.1 (digitsLe_pow8 p) q) hl
    have hdig0 : digitsLe (l + 1) m = true := by
      have hz : digitsLe 0 0 = true := rfl
      simpa using digitsLe_add_pack (by omega : l + 1 < 8) hws.1 (by rfl : digitsLe 1 0 = true)
    have hdig1 : digitsLe (l + 1) (m + pow8 p.val) = true :=
      digitsLe_add_pack hl hws.1 (digitsLe_pow8 p)
    refine ⟨?_, ?_⟩
    · simp only [expandWStep, evalPoly, ih_eval, evalPack_add Y hnc, evalPack_pow8 Y p, Int.cast_mul,
        Int.cast_ofNat]
      ring
    · simp only [expandWStep, List.all_cons, Bool.and_eq_true]
      exact ⟨hdig0, hdig1, ih_deg⟩

private lemma evalPoly_expandW_nonneg (Y : Matrix (Fin 4) (Fin 4) ℝ)
    (hY : ∀ i j : Fin 4, 0 ≤ 1 + 4 * Y i j) :
    ∀ ps : List Nat, ps.length ≤ 4 → ps.all (fun p => p < 16) = true →
      0 ≤ evalPoly Y (expandW ps) ∧ (expandW ps).all (fun x => digitsLe ps.length x.2) = true
  | [], _, _ => by
    refine ⟨?_, by rfl⟩
    simp [expandW, evalPoly, evalPack_zero]
  | p :: rest, hlen, hps => by
    simp only [List.length_cons] at hlen ⊢
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hps
    obtain ⟨ih_nn, ih_deg⟩ := evalPoly_expandW_nonneg Y hY rest (by omega) hps.2
    obtain ⟨heval, hdeg⟩ := evalPoly_expandWStep Y ⟨p, hps.1⟩ (by omega) (expandW rest) ih_deg
    refine ⟨?_, hdeg⟩
    simp only [expandW, heval]
    exact mul_nonneg (hY ⟨p / 4, by omega⟩ ⟨p % 4, by omega⟩) ih_nn

/-! ## Section 5: Bucket-255 miss-counter soundness for `addHit`, `accWDiag`, `accWCross`, `accRelsChunk` -/

private def addHit (bst : BST) (c : Int) (m : Nat) (t : BTree Int) : BTree Int :=
  match bst.lookup m with
  | some gid => BTree.addAt 8 gid c t
  | none => BTree.addAt 8 255 1 t

private lemma isFull_addHit (bst : BST) (c : Int) (m : Nat) {t : BTree Int} (ht : BTree.isFull 8 t) :
    BTree.isFull 8 (addHit bst c m t) := by
  unfold addHit
  cases bst.lookup m <;> exact BTree.isFull_addAt 8 _ _ ht

private lemma addHit_miss_ge (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true)
    (c : Int) (m : Nat) {t : BTree Int} (ht : BTree.isFull 8 t) :
    BTree.getInt 8 255 t ≤ BTree.getInt 8 255 (addHit bst c m t) := by
  unfold addHit
  cases h : bst.lookup m with
  | none =>
    rw [BTree.getInt_addAt 8 255 255 1 ht (by norm_num) (by norm_num)]
    simp
  | some gid =>
    have hgid : gid < 206 := (BST.lookup_sound 0 ct hv h).1
    rw [BTree.getInt_addAt 8 255 gid c ht (by norm_num) (by omega)]
    have hne : (255 : Nat) ≠ gid := by omega
    simp [hne]

private lemma addHit_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) (c : Int) (m : Nat) {t : BTree Int} (ht : BTree.isFull 8 t)
    (hmiss : BTree.getInt 8 255 (addHit bst c m t) = BTree.getInt 8 255 t) :
    (addHit bst c m t).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
      t.evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 +
      (c : ℝ) * avg X (fun Y => evalPack Y m) := by
  unfold addHit at hmiss ⊢
  cases h : bst.lookup m with
  | none =>
    rw [h] at hmiss
    rw [BTree.getInt_addAt 8 255 255 1 ht (by norm_num) (by norm_num)] at hmiss
    simp at hmiss
  | some gid =>
    obtain ⟨hgid, heq⟩ := BST.lookup_sound X ct hv h
    rw [BTree.evalSum_addAt _ 8 gid c 0 1 ht (by omega)]
    simp [heq]

private def accRow (bst : BST) (cW : Int) (mW : Nat) (c1 : Int) (m1 : Nat) :
    List (Int × Nat) → BTree Int → BTree Int
  | [], t => t
  | (c2, m2) :: rest, t => accRow bst cW mW c1 m1 rest (addHit bst (cW * c1 * c2) (mW + m1 + m2) t)

private def accCross (bst : BST) (cW : Int) (mW : Nat) :
    List (Int × Nat) → List (Int × Nat) → BTree Int
  | [], _ => BTree.zero 8
  | (c1, m1) :: rest, fb =>
    (accRow bst cW mW (2 * c1) m1 fb (BTree.zero 8)).addTree (accCross bst cW mW rest fb)

private def accDiag (bst : BST) (cW : Int) (mW : Nat) : List (Int × Nat) → BTree Int
  | [] => BTree.zero 8
  | (c1, m1) :: rest =>
    (addHit bst (cW * (c1 * c1)) (mW + m1 + m1)
      (accRow bst cW mW (2 * c1) m1 rest (BTree.zero 8))).addTree (accDiag bst cW mW rest)

private def accWDiag (bst : BST) : List (Int × Nat) → List (Int × Nat) → BTree Int
  | [], _ => BTree.zero 8
  | (cW, mW) :: rest, fa => (accDiag bst cW mW fa).addTree (accWDiag bst rest fa)

private def accWCross (bst : BST) : List (Int × Nat) → List (Int × Nat) → List (Int × Nat) → BTree Int
  | [], _, _ => BTree.zero 8
  | (cW, mW) :: rest, fa, fb => (accCross bst cW mW fa fb).addTree (accWCross bst rest fa fb)

private lemma isFull_accRow (bst : BST) (cW : Int) (mW : Nat) (c1 : Int) (m1 : Nat) :
    ∀ fb {t : BTree Int}, BTree.isFull 8 t → BTree.isFull 8 (accRow bst cW mW c1 m1 fb t)
  | [], _, ht => ht
  | (_, _) :: rest, _, ht => isFull_accRow bst cW mW c1 m1 rest (isFull_addHit bst _ _ ht)

private lemma isFull_accCross (bst : BST) (cW : Int) (mW : Nat) :
    ∀ fa fb, BTree.isFull 8 (accCross bst cW mW fa fb)
  | [], _ => BTree.isFull_zero 8
  | (_, _) :: rest, fb =>
    BTree.isFull_addTree 8
      (isFull_accRow bst cW mW _ _ fb (BTree.isFull_zero 8))
      (isFull_accCross bst cW mW rest fb)

private lemma isFull_accDiag (bst : BST) (cW : Int) (mW : Nat) :
    ∀ fa, BTree.isFull 8 (accDiag bst cW mW fa)
  | [] => BTree.isFull_zero 8
  | (_, _) :: rest =>
    BTree.isFull_addTree 8
      (isFull_addHit bst _ _ (isFull_accRow bst cW mW _ _ rest (BTree.isFull_zero 8)))
      (isFull_accDiag bst cW mW rest)

private lemma isFull_accWDiag (bst : BST) : ∀ ws fa, BTree.isFull 8 (accWDiag bst ws fa)
  | [], _ => BTree.isFull_zero 8
  | (_, _) :: rest, fa =>
    BTree.isFull_addTree 8 (isFull_accDiag bst _ _ fa) (isFull_accWDiag bst rest fa)

private lemma isFull_accWCross (bst : BST) : ∀ ws fa fb, BTree.isFull 8 (accWCross bst ws fa fb)
  | [], _, _ => BTree.isFull_zero 8
  | (_, _) :: rest, fa, fb =>
    BTree.isFull_addTree 8 (isFull_accCross bst _ _ fa fb) (isFull_accWCross bst rest fa fb)

private lemma accRow_miss_ge (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true)
    (cW : Int) (mW : Nat) (c1 : Int) (m1 : Nat) :
    ∀ fb {t : BTree Int}, BTree.isFull 8 t →
      BTree.getInt 8 255 t ≤ BTree.getInt 8 255 (accRow bst cW mW c1 m1 fb t)
  | [], _, _ => le_refl _
  | (c2, m2) :: rest, _, ht =>
    le_trans (addHit_miss_ge bst ct hv (cW * c1 * c2) (mW + m1 + m2) ht)
      (accRow_miss_ge bst ct hv cW mW c1 m1 rest (isFull_addHit bst _ _ ht))

private lemma accCross_miss_nonneg (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true)
    (cW : Int) (mW : Nat) :
    ∀ fa fb, 0 ≤ BTree.getInt 8 255 (accCross bst cW mW fa fb)
  | [], _ => by simp [accCross, BTree.getInt_zero]
  | (c1, m1) :: rest, fb => by
    unfold accCross
    rw [BTree.getInt_addTree 8 255 (isFull_accRow bst cW mW (2 * c1) m1 fb (BTree.isFull_zero 8))
      (isFull_accCross bst cW mW rest fb)]
    have h1 := accRow_miss_ge bst ct hv cW mW (2 * c1) m1 fb (BTree.isFull_zero 8)
    rw [BTree.getInt_zero] at h1
    exact add_nonneg h1 (accCross_miss_nonneg bst ct hv cW mW rest fb)

private lemma accDiag_miss_nonneg (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true)
    (cW : Int) (mW : Nat) :
    ∀ fa, 0 ≤ BTree.getInt 8 255 (accDiag bst cW mW fa)
  | [] => by simp [accDiag, BTree.getInt_zero]
  | (c1, m1) :: rest => by
    unfold accDiag
    rw [BTree.getInt_addTree 8 255
      (isFull_addHit bst _ _ (isFull_accRow bst cW mW (2 * c1) m1 rest (BTree.isFull_zero 8)))
      (isFull_accDiag bst cW mW rest)]
    have h1 := accRow_miss_ge bst ct hv cW mW (2 * c1) m1 rest (BTree.isFull_zero 8)
    rw [BTree.getInt_zero] at h1
    have h2 := addHit_miss_ge bst ct hv (cW * (c1 * c1)) (mW + m1 + m1)
      (isFull_accRow bst cW mW (2 * c1) m1 rest (BTree.isFull_zero 8))
    exact add_nonneg (le_trans h1 h2) (accDiag_miss_nonneg bst ct hv cW mW rest)

private lemma accWDiag_miss_nonneg (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true) :
    ∀ ws fa, 0 ≤ BTree.getInt 8 255 (accWDiag bst ws fa)
  | [], _ => by simp [accWDiag, BTree.getInt_zero]
  | (cW, mW) :: rest, fa => by
    unfold accWDiag
    rw [BTree.getInt_addTree 8 255 (isFull_accDiag bst cW mW fa) (isFull_accWDiag bst rest fa)]
    exact add_nonneg (accDiag_miss_nonneg bst ct hv cW mW fa) (accWDiag_miss_nonneg bst ct hv rest fa)

private lemma accWCross_miss_nonneg (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true) :
    ∀ ws fa fb, 0 ≤ BTree.getInt 8 255 (accWCross bst ws fa fb)
  | [], _, _ => by simp [accWCross, BTree.getInt_zero]
  | (cW, mW) :: rest, fa, fb => by
    unfold accWCross
    rw [BTree.getInt_addTree 8 255 (isFull_accCross bst cW mW fa fb) (isFull_accWCross bst rest fa fb)]
    exact add_nonneg (accCross_miss_nonneg bst ct hv cW mW fa fb) (accWCross_miss_nonneg bst ct hv rest fa fb)

private lemma accRow_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) (cW : Int) (mW : Nat) (c1 : Int) (m1 : Nat)
    (hW : digitsLe 1 mW = true) (h1 : digitsLe 2 m1 = true) :
    ∀ fb {t : BTree Int}, BTree.isFull 8 t →
      fb.all (fun x => digitsLe 2 x.2) = true →
      BTree.getInt 8 255 (accRow bst cW mW c1 m1 fb t) = BTree.getInt 8 255 t →
      (accRow bst cW mW c1 m1 fb t).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
        t.evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 +
        avg X (fun Y => (cW : ℝ) * evalPack Y mW * ((c1 : ℝ) * evalPack Y m1 * evalPoly Y fb))
  | [], t, _, _, _ => by simp [accRow, evalPoly, avg_zero]
  | (c2, m2) :: rest, t, ht, hfb, hmiss => by
    simp only [List.all_cons, Bool.and_eq_true] at hfb
    simp only [accRow] at hmiss ⊢
    have hm1 := addHit_miss_ge bst ct hv (cW * c1 * c2) (mW + m1 + m2) ht
    have hm2 := accRow_miss_ge bst ct hv cW mW c1 m1 rest
      (isFull_addHit bst (cW * c1 * c2) (mW + m1 + m2) ht)
    have e1 : BTree.getInt 8 255 (addHit bst (cW * c1 * c2) (mW + m1 + m2) t) =
        BTree.getInt 8 255 t := by omega
    have e2 : BTree.getInt 8 255 (accRow bst cW mW c1 m1 rest
        (addHit bst (cW * c1 * c2) (mW + m1 + m2) t)) =
        BTree.getInt 8 255 (addHit bst (cW * c1 * c2) (mW + m1 + m2) t) := by omega
    rw [accRow_evalSum X bst ct hv cW mW c1 m1 hW h1 rest (isFull_addHit bst _ _ ht) hfb.2 e2,
        addHit_evalSum X bst ct hv (cW * c1 * c2) (mW + m1 + m2) ht e1]
    have hcomb : ((cW * c1 * c2 : Int) : ℝ) * avg X (fun Y => evalPack Y (mW + m1 + m2)) +
        avg X (fun Y => (cW : ℝ) * evalPack Y mW * ((c1 : ℝ) * evalPack Y m1 * evalPoly Y rest)) =
        avg X (fun Y => (cW : ℝ) * evalPack Y mW * ((c1 : ℝ) * evalPack Y m1 * evalPoly Y ((c2, m2) :: rest))) := by
      rw [← avg_smul, ← avg_add]
      congr 1; funext Y
      simp only [evalPoly, evalPack_add3 Y hW h1 hfb.1, Int.cast_mul]; ring
    linarith

private lemma accCross_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) (cW : Int) (mW : Nat) (hW : digitsLe 1 mW = true) :
    ∀ fa fb,
      fa.all (fun x => digitsLe 2 x.2) = true →
      fb.all (fun x => digitsLe 2 x.2) = true →
      BTree.getInt 8 255 (accCross bst cW mW fa fb) = 0 →
      (accCross bst cW mW fa fb).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
        avg X (fun Y => (cW : ℝ) * evalPack Y mW * (2 * evalPoly Y fa * evalPoly Y fb))
  | [], _, _, _, _ => by simp [accCross, BTree.evalSum_zero, evalPoly, avg_zero]
  | (c1, m1) :: rest, fb, hfa, hfb, hmiss => by
    simp only [List.all_cons, Bool.and_eq_true] at hfa
    unfold accCross at hmiss ⊢
    rw [BTree.getInt_addTree 8 255 (isFull_accRow bst cW mW (2 * c1) m1 fb (BTree.isFull_zero 8))
      (isFull_accCross bst cW mW rest fb)] at hmiss
    have hm1 := accRow_miss_ge bst ct hv cW mW (2 * c1) m1 fb (BTree.isFull_zero 8)
    rw [BTree.getInt_zero] at hm1
    have hm2 := accCross_miss_nonneg bst ct hv cW mW rest fb
    have e1 : BTree.getInt 8 255 (accRow bst cW mW (2 * c1) m1 fb (BTree.zero 8)) =
        BTree.getInt 8 255 (BTree.zero 8) := by rw [BTree.getInt_zero]; omega
    have e2 : BTree.getInt 8 255 (accCross bst cW mW rest fb) = 0 := by omega
    rw [BTree.evalSum_addTree _ 8 0 1 (isFull_accRow bst cW mW (2 * c1) m1 fb (BTree.isFull_zero 8))
        (isFull_accCross bst cW mW rest fb),
      accRow_evalSum X bst ct hv cW mW (2 * c1) m1 hW hfa.1 fb (BTree.isFull_zero 8) hfb e1,
      BTree.evalSum_zero, zero_add,
      accCross_evalSum X bst ct hv cW mW hW rest fb hfa.2 hfb e2, ← avg_add]
    congr 1; funext Y
    simp only [evalPoly, Int.cast_mul, Int.cast_ofNat]; ring

private lemma accDiag_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) (cW : Int) (mW : Nat) (hW : digitsLe 1 mW = true) :
    ∀ fa,
      fa.all (fun x => digitsLe 2 x.2) = true →
      BTree.getInt 8 255 (accDiag bst cW mW fa) = 0 →
      (accDiag bst cW mW fa).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
        avg X (fun Y => (cW : ℝ) * evalPack Y mW * (evalPoly Y fa) ^ 2)
  | [], _, _ => by simp [accDiag, BTree.evalSum_zero, evalPoly, avg_zero]
  | (c1, m1) :: rest, hfa, hmiss => by
    simp only [List.all_cons, Bool.and_eq_true] at hfa
    unfold accDiag at hmiss ⊢
    set r0 := accRow bst cW mW (2 * c1) m1 rest (BTree.zero 8)
    have hr0 : BTree.isFull 8 r0 := isFull_accRow bst cW mW (2 * c1) m1 rest (BTree.isFull_zero 8)
    rw [BTree.getInt_addTree 8 255 (isFull_addHit bst _ _ hr0) (isFull_accDiag bst cW mW rest)] at hmiss
    have hm1 : 0 ≤ BTree.getInt 8 255 r0 := by
      have h := accRow_miss_ge bst ct hv cW mW (2 * c1) m1 rest (BTree.isFull_zero 8)
      rwa [BTree.getInt_zero] at h
    have hm2 := addHit_miss_ge bst ct hv (cW * (c1 * c1)) (mW + m1 + m1) hr0
    have hm3 := accDiag_miss_nonneg bst ct hv cW mW rest
    have e1 : BTree.getInt 8 255 r0 = BTree.getInt 8 255 (BTree.zero 8) := by
      rw [BTree.getInt_zero]; omega
    have e2 : BTree.getInt 8 255 (addHit bst (cW * (c1 * c1)) (mW + m1 + m1) r0) =
        BTree.getInt 8 255 r0 := by omega
    have e3 : BTree.getInt 8 255 (accDiag bst cW mW rest) = 0 := by omega
    rw [BTree.evalSum_addTree _ 8 0 1 (isFull_addHit bst _ _ hr0) (isFull_accDiag bst cW mW rest),
      addHit_evalSum X bst ct hv (cW * (c1 * c1)) (mW + m1 + m1) hr0 e2,
      accRow_evalSum X bst ct hv cW mW (2 * c1) m1 hW hfa.1 rest (BTree.isFull_zero 8) hfa.2 e1,
      BTree.evalSum_zero, zero_add,
      accDiag_evalSum X bst ct hv cW mW hW rest hfa.2 e3,
      ← avg_smul, ← avg_add, ← avg_add]
    congr 1; funext Y
    simp only [evalPoly, evalPack_add3 Y hW hfa.1 hfa.1, Int.cast_mul, Int.cast_ofNat]; ring

private lemma accWDiag_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) :
    ∀ ws fa,
      ws.all (fun x => digitsLe 1 x.2) = true →
      fa.all (fun x => digitsLe 2 x.2) = true →
      BTree.getInt 8 255 (accWDiag bst ws fa) = 0 →
      (accWDiag bst ws fa).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
        avg X (fun Y => evalPoly Y ws * (evalPoly Y fa) ^ 2)
  | [], _, _, _, _ => by simp [accWDiag, BTree.evalSum_zero, evalPoly, avg_zero]
  | (cW, mW) :: rest, fa, hws, hfa, hmiss => by
    simp only [List.all_cons, Bool.and_eq_true] at hws
    unfold accWDiag at hmiss ⊢
    rw [BTree.getInt_addTree 8 255 (isFull_accDiag bst cW mW fa) (isFull_accWDiag bst rest fa)] at hmiss
    have hm1 := accDiag_miss_nonneg bst ct hv cW mW fa
    have hm2 := accWDiag_miss_nonneg bst ct hv rest fa
    have e1 : BTree.getInt 8 255 (accDiag bst cW mW fa) = 0 := by omega
    have e2 : BTree.getInt 8 255 (accWDiag bst rest fa) = 0 := by omega
    rw [BTree.evalSum_addTree _ 8 0 1 (isFull_accDiag bst cW mW fa) (isFull_accWDiag bst rest fa),
      accDiag_evalSum X bst ct hv cW mW hws.1 fa hfa e1,
      accWDiag_evalSum X bst ct hv rest fa hws.2 hfa e2, ← avg_add]
    congr 1; funext Y; simp only [evalPoly]; ring

private lemma accWCross_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) :
    ∀ ws fa fb,
      ws.all (fun x => digitsLe 1 x.2) = true →
      fa.all (fun x => digitsLe 2 x.2) = true →
      fb.all (fun x => digitsLe 2 x.2) = true →
      BTree.getInt 8 255 (accWCross bst ws fa fb) = 0 →
      (accWCross bst ws fa fb).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
        avg X (fun Y => evalPoly Y ws * (2 * evalPoly Y fa * evalPoly Y fb))
  | [], _, _, _, _, _, _ => by simp [accWCross, BTree.evalSum_zero, evalPoly, avg_zero]
  | (cW, mW) :: rest, fa, fb, hws, hfa, hfb, hmiss => by
    simp only [List.all_cons, Bool.and_eq_true] at hws
    unfold accWCross at hmiss ⊢
    rw [BTree.getInt_addTree 8 255 (isFull_accCross bst cW mW fa fb) (isFull_accWCross bst rest fa fb)] at hmiss
    have hm1 := accCross_miss_nonneg bst ct hv cW mW fa fb
    have hm2 := accWCross_miss_nonneg bst ct hv rest fa fb
    have e1 : BTree.getInt 8 255 (accCross bst cW mW fa fb) = 0 := by omega
    have e2 : BTree.getInt 8 255 (accWCross bst rest fa fb) = 0 := by omega
    rw [BTree.evalSum_addTree _ 8 0 1 (isFull_accCross bst cW mW fa fb) (isFull_accWCross bst rest fa fb),
      accCross_evalSum X bst ct hv cW mW hws.1 fa fb hfa hfb e1,
      accWCross_evalSum X bst ct hv rest fa fb hws.2 hfa hfb e2, ← avg_add]
    congr 1; funext Y; simp only [evalPoly]; ring

private def fromSparseSmall : List (Nat × Int) → BTree Int → BTree Int
  | [], t => t
  | (gid, v) :: rest, t => fromSparseSmall rest (BTree.addAt 8 gid v t)

private def fromSparse : List (Nat × Int) → BTree Int
  | [] => BTree.zero 8
  | a1::a2::a3::a4::a5::a6::a7::a8::rest =>
    (fromSparseSmall [a1,a2,a3,a4,a5,a6,a7,a8] (BTree.zero 8)).addTree (fromSparse rest)
  | xs => fromSparseSmall xs (BTree.zero 8)

private lemma isFull_fromSparseSmall : ∀ xs {t : BTree Int},
    BTree.isFull 8 t → BTree.isFull 8 (fromSparseSmall xs t)
  | [], _, ht => ht
  | (_, _) :: rest, _, ht => isFull_fromSparseSmall rest (BTree.isFull_addAt 8 _ _ ht)

private lemma isFull_fromSparse : ∀ xs, BTree.isFull 8 (fromSparse xs)
  | [] => BTree.isFull_zero 8
  | _::_::_::_::_::_::_::_::rest =>
    BTree.isFull_addTree 8 (isFull_fromSparseSmall _ (BTree.isFull_zero 8)) (isFull_fromSparse rest)
  | [a1] => isFull_fromSparseSmall [a1] (BTree.isFull_zero 8)
  | [a1,a2] => isFull_fromSparseSmall [a1,a2] (BTree.isFull_zero 8)
  | [a1,a2,a3] => isFull_fromSparseSmall [a1,a2,a3] (BTree.isFull_zero 8)
  | [a1,a2,a3,a4] => isFull_fromSparseSmall [a1,a2,a3,a4] (BTree.isFull_zero 8)
  | [a1,a2,a3,a4,a5] => isFull_fromSparseSmall [a1,a2,a3,a4,a5] (BTree.isFull_zero 8)
  | [a1,a2,a3,a4,a5,a6] => isFull_fromSparseSmall [a1,a2,a3,a4,a5,a6] (BTree.isFull_zero 8)
  | [a1,a2,a3,a4,a5,a6,a7] => isFull_fromSparseSmall [a1,a2,a3,a4,a5,a6,a7] (BTree.isFull_zero 8)

private lemma fromSparseSmall_getInt_255 : ∀ xs {t : BTree Int},
    BTree.isFull 8 t → xs.all (fun x => x.1 < 206) = true →
    BTree.getInt 8 255 (fromSparseSmall xs t) = BTree.getInt 8 255 t
  | [], _, _, _ => rfl
  | (gid, v) :: rest, t, ht, hxs => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs
    rw [fromSparseSmall, fromSparseSmall_getInt_255 rest (BTree.isFull_addAt 8 gid v ht) hxs.2,
        BTree.getInt_addAt 8 255 gid v ht (by norm_num) (by omega)]
    have hne : (255 : Nat) ≠ gid := by omega
    simp [hne]

private lemma fromSparse_getInt_255 : ∀ xs,
    xs.all (fun x => x.1 < 206) = true → BTree.getInt 8 255 (fromSparse xs) = 0
  | [], _ => BTree.getInt_zero 8 255
  | a1::a2::a3::a4::a5::a6::a7::a8::rest, hxs => by
    simp only [List.all_cons, Bool.and_eq_true] at hxs
    unfold fromSparse
    rw [BTree.getInt_addTree 8 255 (isFull_fromSparseSmall _ (BTree.isFull_zero 8)) (isFull_fromSparse rest),
        fromSparseSmall_getInt_255 _ (BTree.isFull_zero 8) (by
          simp [hxs.1, hxs.2.1, hxs.2.2.1, hxs.2.2.2.1, hxs.2.2.2.2.1,
                hxs.2.2.2.2.2.1, hxs.2.2.2.2.2.2.1, hxs.2.2.2.2.2.2.2.1]),
        BTree.getInt_zero, fromSparse_getInt_255 rest hxs.2.2.2.2.2.2.2.2]
    rfl
  | [a1], hxs => by
    simpa [fromSparse, BTree.getInt_zero] using fromSparseSmall_getInt_255 [a1] (BTree.isFull_zero 8) hxs
  | [a1,a2], hxs => by
    simpa [fromSparse, BTree.getInt_zero] using fromSparseSmall_getInt_255 [a1,a2] (BTree.isFull_zero 8) hxs
  | [a1,a2,a3], hxs => by
    simpa [fromSparse, BTree.getInt_zero] using fromSparseSmall_getInt_255 [a1,a2,a3] (BTree.isFull_zero 8) hxs
  | [a1,a2,a3,a4], hxs => by
    simpa [fromSparse, BTree.getInt_zero] using fromSparseSmall_getInt_255 [a1,a2,a3,a4] (BTree.isFull_zero 8) hxs
  | [a1,a2,a3,a4,a5], hxs => by
    simpa [fromSparse, BTree.getInt_zero] using fromSparseSmall_getInt_255 [a1,a2,a3,a4,a5] (BTree.isFull_zero 8) hxs
  | [a1,a2,a3,a4,a5,a6], hxs => by
    simpa [fromSparse, BTree.getInt_zero] using fromSparseSmall_getInt_255 [a1,a2,a3,a4,a5,a6] (BTree.isFull_zero 8) hxs
  | [a1,a2,a3,a4,a5,a6,a7], hxs => by
    simpa [fromSparse, BTree.getInt_zero] using fromSparseSmall_getInt_255 [a1,a2,a3,a4,a5,a6,a7] (BTree.isFull_zero 8) hxs

/-- Relations accumulator and soundness (every relation evaluates to `0` inside `avg X`). -/
private def addRelOne (bst : BST) (lam : Int) (isCol : Bool) (rc : Nat) (gp : Nat) (t : BTree Int) : BTree Int :=
  let step (i : Nat) (a : BTree Int) :=
    addHit bst (-lam) (gp + pow8 (if isCol then 4 * i + rc else 4 * rc + i)) a
  step 3 (step 2 (step 1 (step 0 t)))

private def accRelsSmall (bst : BST) : List (Int × Bool × Nat × Nat) → BTree Int → BTree Int
  | [], t => t
  | (l, b, r, g) :: rest, t => accRelsSmall bst rest (addRelOne bst l b r g t)

private def accRelsChunk (bst : BST) : List (Int × Bool × Nat × Nat) → BTree Int
  | [] => BTree.zero 8
  | a1::a2::a3::a4::rest =>
    (accRelsSmall bst [a1,a2,a3,a4] (BTree.zero 8)).addTree (accRelsChunk bst rest)
  | xs => accRelsSmall bst xs (BTree.zero 8)

private lemma isFull_addRelOne (bst : BST) (lam : Int) (isCol : Bool) (rc gp : Nat) {t : BTree Int}
    (ht : BTree.isFull 8 t) : BTree.isFull 8 (addRelOne bst lam isCol rc gp t) :=
  isFull_addHit bst _ _ (isFull_addHit bst _ _ (isFull_addHit bst _ _ (isFull_addHit bst _ _ ht)))

private lemma isFull_accRelsSmall (bst : BST) : ∀ xs {t : BTree Int},
    BTree.isFull 8 t → BTree.isFull 8 (accRelsSmall bst xs t)
  | [], _, ht => ht
  | (_, _, _, _) :: rest, _, ht => isFull_accRelsSmall bst rest (isFull_addRelOne bst _ _ _ _ ht)

private lemma isFull_accRelsChunk (bst : BST) : ∀ xs, BTree.isFull 8 (accRelsChunk bst xs)
  | [] => BTree.isFull_zero 8
  | _::_::_::_::rest =>
    BTree.isFull_addTree 8 (isFull_accRelsSmall bst _ (BTree.isFull_zero 8)) (isFull_accRelsChunk bst rest)
  | [a1] => isFull_accRelsSmall bst [a1] (BTree.isFull_zero 8)
  | [a1,a2] => isFull_accRelsSmall bst [a1,a2] (BTree.isFull_zero 8)
  | [a1,a2,a3] => isFull_accRelsSmall bst [a1,a2,a3] (BTree.isFull_zero 8)

private lemma addRelOne_miss_ge (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true)
    (lam : Int) (isCol : Bool) (rc gp : Nat) {t : BTree Int} (ht : BTree.isFull 8 t) :
    BTree.getInt 8 255 t ≤ BTree.getInt 8 255 (addRelOne bst lam isCol rc gp t) := by
  dsimp only [addRelOne]
  set t0 := addHit bst (-lam) (gp + pow8 (if isCol then 4 * 0 + rc else 4 * rc + 0)) t
  set t1 := addHit bst (-lam) (gp + pow8 (if isCol then 4 * 1 + rc else 4 * rc + 1)) t0
  set t2 := addHit bst (-lam) (gp + pow8 (if isCol then 4 * 2 + rc else 4 * rc + 2)) t1
  have ht0 : BTree.isFull 8 t0 := isFull_addHit bst _ _ ht
  have ht1 : BTree.isFull 8 t1 := isFull_addHit bst _ _ ht0
  have ht2 : BTree.isFull 8 t2 := isFull_addHit bst _ _ ht1
  exact le_trans (addHit_miss_ge bst ct hv _ _ ht)
    (le_trans (addHit_miss_ge bst ct hv _ _ ht0)
      (le_trans (addHit_miss_ge bst ct hv _ _ ht1) (addHit_miss_ge bst ct hv _ _ ht2)))

private lemma accRelsSmall_miss_ge (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true) :
    ∀ xs {t : BTree Int}, BTree.isFull 8 t →
      BTree.getInt 8 255 t ≤ BTree.getInt 8 255 (accRelsSmall bst xs t)
  | [], _, _ => le_refl _
  | (l, b, r, g) :: rest, _, ht =>
    le_trans (addRelOne_miss_ge bst ct hv l b r g ht)
      (accRelsSmall_miss_ge bst ct hv rest (isFull_addRelOne bst l b r g ht))

private lemma accRelsChunk_miss_nonneg (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true) :
    ∀ xs, 0 ≤ BTree.getInt 8 255 (accRelsChunk bst xs)
  | [] => by simp [accRelsChunk, BTree.getInt_zero]
  | a1::a2::a3::a4::rest => by
    unfold accRelsChunk
    rw [BTree.getInt_addTree 8 255 (isFull_accRelsSmall bst _ (BTree.isFull_zero 8))
      (isFull_accRelsChunk bst rest)]
    have h1 := accRelsSmall_miss_ge bst ct hv [a1,a2,a3,a4] (BTree.isFull_zero 8)
    rw [BTree.getInt_zero] at h1
    exact add_nonneg h1 (accRelsChunk_miss_nonneg bst ct hv rest)
  | [a1] => by
    have h := accRelsSmall_miss_ge bst ct hv [a1] (BTree.isFull_zero 8)
    simpa [accRelsChunk, BTree.getInt_zero] using h
  | [a1,a2] => by
    have h := accRelsSmall_miss_ge bst ct hv [a1,a2] (BTree.isFull_zero 8)
    simpa [accRelsChunk, BTree.getInt_zero] using h
  | [a1,a2,a3] => by
    have h := accRelsSmall_miss_ge bst ct hv [a1,a2,a3] (BTree.isFull_zero 8)
    simpa [accRelsChunk, BTree.getInt_zero] using h

private lemma addRelOne_evalSum {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0)
    (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true)
    (lam : Int) (isCol : Bool) (rc gp : Nat) (hrc : rc < 4) (hgp : digitsLe 5 gp = true)
    {t : BTree Int} (ht : BTree.isFull 8 t)
    (hmiss : BTree.getInt 8 255 (addRelOne bst lam isCol rc gp t) = BTree.getInt 8 255 t) :
    (addRelOne bst lam isCol rc gp t).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
      t.evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 := by
  dsimp only [addRelOne] at hmiss ⊢
  set t0 := addHit bst (-lam) (gp + pow8 (if isCol then 4 * 0 + rc else 4 * rc + 0)) t
  set t1 := addHit bst (-lam) (gp + pow8 (if isCol then 4 * 1 + rc else 4 * rc + 1)) t0
  set t2 := addHit bst (-lam) (gp + pow8 (if isCol then 4 * 2 + rc else 4 * rc + 2)) t1
  set t3 := addHit bst (-lam) (gp + pow8 (if isCol then 4 * 3 + rc else 4 * rc + 3)) t2
  have ht0 : BTree.isFull 8 t0 := isFull_addHit bst _ _ ht
  have ht1 : BTree.isFull 8 t1 := isFull_addHit bst _ _ ht0
  have ht2 : BTree.isFull 8 t2 := isFull_addHit bst _ _ ht1
  have m0 : BTree.getInt 8 255 t ≤ BTree.getInt 8 255 t0 :=
    addHit_miss_ge bst ct hv (-lam) (gp + pow8 (if isCol then 4 * 0 + rc else 4 * rc + 0)) ht
  have m1 : BTree.getInt 8 255 t0 ≤ BTree.getInt 8 255 t1 :=
    addHit_miss_ge bst ct hv (-lam) (gp + pow8 (if isCol then 4 * 1 + rc else 4 * rc + 1)) ht0
  have m2 : BTree.getInt 8 255 t1 ≤ BTree.getInt 8 255 t2 :=
    addHit_miss_ge bst ct hv (-lam) (gp + pow8 (if isCol then 4 * 2 + rc else 4 * rc + 2)) ht1
  have m3 : BTree.getInt 8 255 t2 ≤ BTree.getInt 8 255 t3 :=
    addHit_miss_ge bst ct hv (-lam) (gp + pow8 (if isCol then 4 * 3 + rc else 4 * rc + 3)) ht2
  have hmiss' : BTree.getInt 8 255 t3 = BTree.getInt 8 255 t := hmiss
  have e0 : BTree.getInt 8 255 t0 = BTree.getInt 8 255 t := by omega
  have e1 : BTree.getInt 8 255 t1 = BTree.getInt 8 255 t0 := by omega
  have e2 : BTree.getInt 8 255 t2 = BTree.getInt 8 255 t1 := by omega
  have e3 : BTree.getInt 8 255 t3 = BTree.getInt 8 255 t2 := by omega
  rw [addHit_evalSum X bst ct hv _ _ ht2 e3,
      addHit_evalSum X bst ct hv _ _ ht1 e2,
      addHit_evalSum X bst ct hv _ _ ht0 e1,
      addHit_evalSum X bst ct hv _ _ ht e0]
  have hcell : ∀ i : Fin 4,
      avg X (fun Y => evalPack Y (gp + pow8 (if isCol then 4 * i.val + rc else 4 * rc + i.val))) =
        avg X (fun Y => (if isCol then Y i ⟨rc, hrc⟩ else Y ⟨rc, hrc⟩ i) * evalPack Y gp) := by
    intro i
    have hi : i.val < 4 := i.isLt
    let p : Fin 16 := ⟨if isCol then 4 * i.val + rc else 4 * rc + i.val, by cases isCol <;> simp <;> omega⟩
    have hp : (if isCol then 4 * i.val + rc else 4 * rc + i.val) = p.val := rfl
    rw [hp]
    have hnc : ∀ q : Fin 16, (gp / 8 ^ q.val) % 8 + (pow8 p.val / 8 ^ q.val) % 8 < 8 := fun q =>
      Nat.lt_of_le_of_lt (digitsLe_add hgp (digitsLe_pow8 p) q) (by norm_num)
    congr 1; funext Y
    rw [evalPack_add Y hnc, evalPack_pow8 Y p, mul_comm]
    congr 1
    cases isCol
    · simp only [cellVal, p, Bool.false_eq_true, ↓reduceIte]
      congr 1 <;> ext <;> dsimp <;> omega
    · simp only [cellVal, p, ↓reduceIte]
      congr 1 <;> ext <;> dsimp <;> omega
  have h0 := hcell 0; have h1 := hcell 1; have h2 := hcell 2; have h3 := hcell 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  have h3' : avg X (fun Y => evalPack Y (gp + pow8 (if isCol then 4 * 3 + rc else 4 * rc + 3))) =
      avg X (fun Y => (if isCol then Y 3 ⟨rc, hrc⟩ else Y ⟨rc, hrc⟩ 3) * evalPack Y gp) := h3
  rw [h0, h1, h2, h3']
  have hzero : avg X (fun Y => (if isCol then Y 0 ⟨rc, hrc⟩ else Y ⟨rc, hrc⟩ 0) * evalPack Y gp) +
      avg X (fun Y => (if isCol then Y 1 ⟨rc, hrc⟩ else Y ⟨rc, hrc⟩ 1) * evalPack Y gp) +
      avg X (fun Y => (if isCol then Y 2 ⟨rc, hrc⟩ else Y ⟨rc, hrc⟩ 2) * evalPack Y gp) +
      avg X (fun Y => (if isCol then Y 3 ⟨rc, hrc⟩ else Y ⟨rc, hrc⟩ 3) * evalPack Y gp) = 0 := by
    rw [← avg_add, ← avg_add, ← avg_add]
    cases isCol
    · have hr := avg_row_sum_zero hrow hcol ⟨rc, hrc⟩ (fun Y => evalPack Y gp)
      convert hr using 2; funext Y; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · have hc := avg_col_sum_zero hrow hcol ⟨rc, hrc⟩ (fun Y => evalPack Y gp)
      convert hc using 2; funext Y; simp only [↓reduceIte]; ring
  have hcast : ((-lam : Int) : ℝ) = -(lam : ℝ) := by push_cast; ring
  rw [hcast]
  linear_combination -(lam : ℝ) * hzero

private lemma accRelsSmall_evalSum {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0)
    (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true) :
    ∀ xs {t : BTree Int}, BTree.isFull 8 t →
      xs.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true →
      BTree.getInt 8 255 (accRelsSmall bst xs t) = BTree.getInt 8 255 t →
      (accRelsSmall bst xs t).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
        t.evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1
  | [], _, _, _, _ => rfl
  | (l, b, r, g) :: rest, t, ht, hxs, hmiss => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs
    simp only [accRelsSmall] at hmiss ⊢
    have m1 := addRelOne_miss_ge bst ct hv l b r g ht
    have m2 := accRelsSmall_miss_ge bst ct hv rest (isFull_addRelOne bst l b r g ht)
    have e1 : BTree.getInt 8 255 (addRelOne bst l b r g t) = BTree.getInt 8 255 t := by omega
    have e2 : BTree.getInt 8 255 (accRelsSmall bst rest (addRelOne bst l b r g t)) =
        BTree.getInt 8 255 (addRelOne bst l b r g t) := by omega
    rw [accRelsSmall_evalSum hrow hcol bst ct hv rest (isFull_addRelOne bst l b r g ht) hxs.2 e2,
        addRelOne_evalSum hrow hcol bst ct hv l b r g hxs.1.1 hxs.1.2 ht e1]

private lemma accRelsChunk_evalSum {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0)
    (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true) :
    ∀ xs, xs.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true →
      BTree.getInt 8 255 (accRelsChunk bst xs) = 0 →
      (accRelsChunk bst xs).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 = 0
  | [], _, _ => by simp [accRelsChunk, BTree.evalSum_zero]
  | a1::a2::a3::a4::rest, hxs, hmiss => by
    unfold accRelsChunk at hmiss ⊢
    rw [BTree.getInt_addTree 8 255 (isFull_accRelsSmall bst _ (BTree.isFull_zero 8))
      (isFull_accRelsChunk bst rest)] at hmiss
    have hm1 := accRelsSmall_miss_ge bst ct hv [a1,a2,a3,a4] (BTree.isFull_zero 8)
    rw [BTree.getInt_zero] at hm1
    have hm2 := accRelsChunk_miss_nonneg bst ct hv rest
    have hz1 : BTree.getInt 8 255 (accRelsSmall bst [a1,a2,a3,a4] (BTree.zero 8)) =
        BTree.getInt 8 255 (BTree.zero 8) := by rw [BTree.getInt_zero]; omega
    have hz2 : BTree.getInt 8 255 (accRelsChunk bst rest) = 0 := by omega
    simp only [List.all_cons, Bool.and_eq_true] at hxs
    have hxs4 : [a1,a2,a3,a4].all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := by
      simp [hxs.1, hxs.2.1, hxs.2.2.1, hxs.2.2.2.1]
    rw [BTree.evalSum_addTree _ 8 0 1 (isFull_accRelsSmall bst _ (BTree.isFull_zero 8))
        (isFull_accRelsChunk bst rest),
      accRelsSmall_evalSum hrow hcol bst ct hv _ (BTree.isFull_zero 8) hxs4 hz1,
      BTree.evalSum_zero, zero_add,
      accRelsChunk_evalSum hrow hcol bst ct hv rest hxs.2.2.2.2 hz2]
  | [a1], hxs, hmiss => by
    simpa [accRelsChunk, BTree.evalSum_zero, BTree.getInt_zero] using
      accRelsSmall_evalSum hrow hcol bst ct hv [a1] (BTree.isFull_zero 8) hxs
        (by simpa [accRelsChunk, BTree.getInt_zero] using hmiss)
  | [a1,a2], hxs, hmiss => by
    simpa [accRelsChunk, BTree.evalSum_zero, BTree.getInt_zero] using
      accRelsSmall_evalSum hrow hcol bst ct hv [a1,a2] (BTree.isFull_zero 8) hxs
        (by simpa [accRelsChunk, BTree.getInt_zero] using hmiss)
  | [a1,a2,a3], hxs, hmiss => by
    simpa [accRelsChunk, BTree.evalSum_zero, BTree.getInt_zero] using
      accRelsSmall_evalSum hrow hcol bst ct hv [a1,a2,a3] (BTree.isFull_zero 8) hxs
        (by simpa [accRelsChunk, BTree.getInt_zero] using hmiss)

/-- Direct evaluation of the 3-term target monomials `Y00*Y11`, `Y00*Y11*Y22`, `Y00*Y11*Y22*Y33`. -/
private lemma evalPack_target2 (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    evalPack Y 32769 = Y 0 0 * Y 1 1 := by
  have h : (32769 : Nat) = pow8 (0 : Fin 16).val + pow8 (5 : Fin 16).val := rfl
  rw [h, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
      (digitsLe_add (digitsLe_pow8 0) (digitsLe_pow8 5) p) (by norm_num)),
    evalPack_pow8 Y 0, evalPack_pow8 Y 5]
  rfl

private lemma evalPack_target3 (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    evalPack Y 1073774593 = Y 0 0 * Y 1 1 * Y 2 2 := by
  have h : (1073774593 : Nat) = 32769 + pow8 (10 : Fin 16).val := rfl
  have hd : digitsLe 1 32769 = true := rfl
  rw [h, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
      (digitsLe_add hd (digitsLe_pow8 10) p) (by norm_num)),
    evalPack_target2, evalPack_pow8 Y 10]
  rfl

private lemma evalPack_target4 (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    evalPack Y 35185445863425 = Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3 := by
  have h : (35185445863425 : Nat) = 1073774593 + pow8 (15 : Fin 16).val := rfl
  have hd : digitsLe 1 1073774593 = true := rfl
  rw [h, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
      (digitsLe_add hd (digitsLe_pow8 15) p) (by norm_num)),
    evalPack_target3, evalPack_pow8 Y 15]
  rfl

/-! ## Section 6: Glue helpers for certificate assembly -/

private class IsFull8 (t : BTree Int) : Prop where
  full : BTree.isFull 8 t

local instance : IsFull8 (BTree.zero 8) := ⟨BTree.isFull_zero 8⟩
local instance (xs : List (Nat × Int)) : IsFull8 (fromSparse xs) := ⟨isFull_fromSparse xs⟩
local instance (t : BTree Int) [h : IsFull8 t] (w : Int) : IsFull8 (t.scale w) :=
  ⟨BTree.isFull_scale 8 w h.full⟩
local instance (t1 t2 : BTree Int) [h1 : IsFull8 t1] [h2 : IsFull8 t2] : IsFull8 (t1.addTree t2) :=
  ⟨BTree.isFull_addTree 8 h1.full h2.full⟩
local instance (bst : BST) (c : Int) (m : Nat) (t : BTree Int) [h : IsFull8 t] :
    IsFull8 (addHit bst c m t) :=
  ⟨isFull_addHit bst c m h.full⟩

private lemma evalSum_addTree8 {f : Nat → ℝ} {t1 t2 : BTree Int} [h1 : IsFull8 t1] [h2 : IsFull8 t2] :
    (t1.addTree t2).evalSum f 0 1 = t1.evalSum f 0 1 + t2.evalSum f 0 1 :=
  BTree.evalSum_addTree f 8 0 1 h1.full h2.full

private lemma fromSparse_evalSum_diag (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) (ws fa : List (Int × Nat)) (sp : List (Nat × Int))
    (hws : ws.all (fun x => digitsLe 1 x.2) = true)
    (hfa : fa.all (fun x => digitsLe 2 x.2) = true)
    (heq : (accWDiag bst ws fa).eqTree (fromSparse sp) = true)
    (hlt : sp.all (fun x => x.1 < 206) = true) :
    (fromSparse sp).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
      avg X (fun Y => evalPoly Y ws * (evalPoly Y fa) ^ 2) := by
  have htree := BTree.eqTree_sound heq
  rw [← htree]
  exact accWDiag_evalSum X bst ct hv ws fa hws hfa (by rw [htree]; exact fromSparse_getInt_255 sp hlt)

private lemma fromSparse_evalSum_cross (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) (ws fa fb : List (Int × Nat)) (sp : List (Nat × Int))
    (hws : ws.all (fun x => digitsLe 1 x.2) = true)
    (hfa : fa.all (fun x => digitsLe 2 x.2) = true)
    (hfb : fb.all (fun x => digitsLe 2 x.2) = true)
    (heq : (accWCross bst ws fa fb).eqTree (fromSparse sp) = true)
    (hlt : sp.all (fun x => x.1 < 206) = true) :
    (fromSparse sp).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
      avg X (fun Y => evalPoly Y ws * (2 * evalPoly Y fa * evalPoly Y fb)) := by
  have htree := BTree.eqTree_sound heq
  rw [← htree]
  exact accWCross_evalSum X bst ct hv ws fa fb hws hfa hfb
    (by rw [htree]; exact fromSparse_getInt_255 sp hlt)

private lemma fromSparse_evalSum_rels {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0)
    (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true)
    (rs : List (Int × Bool × Nat × Nat)) (sp : List (Nat × Int))
    (hrs : rs.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true)
    (heq : (accRelsChunk bst rs).eqTree (fromSparse sp) = true)
    (hlt : sp.all (fun x => x.1 < 206) = true) :
    (fromSparse sp).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 = 0 := by
  have htree := BTree.eqTree_sound heq
  rw [← htree]
  exact accRelsChunk_evalSum hrow hcol bst ct hv rs hrs
    (by rw [htree]; exact fromSparse_getInt_255 sp hlt)

private lemma avg_expandW_sq_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j)
    (ps : List Nat) (hlen : ps.length ≤ 4) (hlt : ps.all (fun p => p < 16) = true)
    (s : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    0 ≤ avg X (fun Y => evalPoly Y (expandW ps) * (s Y) ^ 2) := by
  refine avg_nonneg X _ (fun σ τ => ?_) (fun σ τ => ?_)
  · exact mul_nonneg (evalPoly_expandW_nonneg _ (fun i j => hXnn (σ i) (τ j)) ps hlen hlt).1 (sq_nonneg _)
  · exact mul_nonneg (evalPoly_expandW_nonneg _ (fun i j => hXnn (τ j) (σ i)) ps hlen hlt).1 (sq_nonneg _)

private lemma targetTree_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) (D : Int) (hDeven : 2 * (D / 2) = D)
    (hmiss : BTree.getInt 8 255
      (addHit bst (-(7 * D)) 35185445863425
        (addHit bst (-(6 * D)) 1073774593
          (addHit bst (-(3 * (D / 2))) 32769 (BTree.zero 8)))) = 0) :
    (addHit bst (-(7 * D)) 35185445863425
      (addHit bst (-(6 * D)) 1073774593
        (addHit bst (-(3 * (D / 2))) 32769 (BTree.zero 8)))).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
    -(D : ℝ) * avg X (fun Y =>
      (3 / 2 : ℝ) * (Y 0 0 * Y 1 1) + 6 * (Y 0 0 * Y 1 1 * Y 2 2) +
        7 * (Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3)) := by
  set t0 := BTree.zero 8
  set t1 := addHit bst (-(3 * (D / 2))) 32769 t0
  set t2 := addHit bst (-(6 * D)) 1073774593 t1
  set t3 := addHit bst (-(7 * D)) 35185445863425 t2
  have ht0 : BTree.isFull 8 t0 := BTree.isFull_zero 8
  have ht1 : BTree.isFull 8 t1 := isFull_addHit bst _ _ ht0
  have ht2 : BTree.isFull 8 t2 := isFull_addHit bst _ _ ht1
  have hz0 : BTree.getInt 8 255 t0 = 0 := BTree.getInt_zero 8 255
  have m1 : BTree.getInt 8 255 t0 ≤ BTree.getInt 8 255 t1 := addHit_miss_ge bst ct hv _ _ ht0
  have m2 : BTree.getInt 8 255 t1 ≤ BTree.getInt 8 255 t2 := addHit_miss_ge bst ct hv _ _ ht1
  have m3 : BTree.getInt 8 255 t2 ≤ BTree.getInt 8 255 t3 := addHit_miss_ge bst ct hv _ _ ht2
  have hmiss' : BTree.getInt 8 255 t3 = 0 := hmiss
  have e1 : BTree.getInt 8 255 t1 = BTree.getInt 8 255 t0 := by omega
  have e2 : BTree.getInt 8 255 t2 = BTree.getInt 8 255 t1 := by omega
  have e3 : BTree.getInt 8 255 t3 = BTree.getInt 8 255 t2 := by omega
  rw [addHit_evalSum X bst ct hv _ _ ht2 e3,
      addHit_evalSum X bst ct hv _ _ ht1 e2,
      addHit_evalSum X bst ct hv _ _ ht0 e1,
      BTree.evalSum_zero, zero_add]
  simp_rw [evalPack_target2, evalPack_target3, evalPack_target4]
  rw [avg_add, avg_add, avg_smul, avg_smul, avg_smul]
  have hDr : (2 : ℝ) * ((D / 2 : Int) : ℝ) = (D : ℝ) := by exact_mod_cast hDeven
  push_cast
  linear_combination -(3 / 2 : ℝ) * hDr * avg X (fun Y => Y 0 0 * Y 1 1)

private lemma sq_blocks_2 (w a0 a1 : ℝ) :
    w * a0 ^ 2 + w * (2 * a0 * a1) + w * a1 ^ 2 = w * (a0 + a1) ^ 2 := by ring

private lemma sq_blocks_3 (w a0 a1 a2 : ℝ) :
    w * a0 ^ 2 + w * (2 * a0 * a1) + w * (2 * a0 * a2) +
    w * a1 ^ 2 + w * (2 * a1 * a2) + w * a2 ^ 2 = w * (a0 + a1 + a2) ^ 2 := by ring

private lemma sq_blocks_4 (w a0 a1 a2 a3 : ℝ) :
    w * a0 ^ 2 + w * (2 * a0 * a1) + w * (2 * a0 * a2) + w * (2 * a0 * a3) +
    w * a1 ^ 2 + w * (2 * a1 * a2) + w * (2 * a1 * a3) +
    w * a2 ^ 2 + w * (2 * a2 * a3) + w * a3 ^ 2 = w * (a0 + a1 + a2 + a3) ^ 2 := by ring

private lemma sq_blocks_5 (w a0 a1 a2 a3 a4 : ℝ) :
    w * a0 ^ 2 + w * (2 * a0 * a1) + w * (2 * a0 * a2) + w * (2 * a0 * a3) + w * (2 * a0 * a4) +
    w * a1 ^ 2 + w * (2 * a1 * a2) + w * (2 * a1 * a3) + w * (2 * a1 * a4) +
    w * a2 ^ 2 + w * (2 * a2 * a3) + w * (2 * a2 * a4) +
    w * a3 ^ 2 + w * (2 * a3 * a4) + w * a4 ^ 2 = w * (a0 + a1 + a2 + a3 + a4) ^ 2 := by ring

private lemma sq_blocks_6 (w a0 a1 a2 a3 a4 a5 : ℝ) :
    w * a0 ^ 2 + w * (2 * a0 * a1) + w * (2 * a0 * a2) + w * (2 * a0 * a3) + w * (2 * a0 * a4) + w * (2 * a0 * a5) +
    w * a1 ^ 2 + w * (2 * a1 * a2) + w * (2 * a1 * a3) + w * (2 * a1 * a4) + w * (2 * a1 * a5) +
    w * a2 ^ 2 + w * (2 * a2 * a3) + w * (2 * a2 * a4) + w * (2 * a2 * a5) +
    w * a3 ^ 2 + w * (2 * a3 * a4) + w * (2 * a3 * a5) +
    w * a4 ^ 2 + w * (2 * a4 * a5) + w * a5 ^ 2 = w * (a0 + a1 + a2 + a3 + a4 + a5) ^ 2 := by ring

private lemma sq_blocks_7 (w a0 a1 a2 a3 a4 a5 a6 : ℝ) :
    w * a0 ^ 2 + w * (2 * a0 * a1) + w * (2 * a0 * a2) + w * (2 * a0 * a3) + w * (2 * a0 * a4) + w * (2 * a0 * a5) + w * (2 * a0 * a6) +
    w * a1 ^ 2 + w * (2 * a1 * a2) + w * (2 * a1 * a3) + w * (2 * a1 * a4) + w * (2 * a1 * a5) + w * (2 * a1 * a6) +
    w * a2 ^ 2 + w * (2 * a2 * a3) + w * (2 * a2 * a4) + w * (2 * a2 * a5) + w * (2 * a2 * a6) +
    w * a3 ^ 2 + w * (2 * a3 * a4) + w * (2 * a3 * a5) + w * (2 * a3 * a6) +
    w * a4 ^ 2 + w * (2 * a4 * a5) + w * (2 * a4 * a6) +
    w * a5 ^ 2 + w * (2 * a5 * a6) + w * a6 ^ 2 = w * (a0 + a1 + a2 + a3 + a4 + a5 + a6) ^ 2 := by ring

private lemma sq_blocks_8 (w a0 a1 a2 a3 a4 a5 a6 a7 : ℝ) :
    w * a0 ^ 2 + w * (2 * a0 * a1) + w * (2 * a0 * a2) + w * (2 * a0 * a3) + w * (2 * a0 * a4) + w * (2 * a0 * a5) + w * (2 * a0 * a6) + w * (2 * a0 * a7) +
    w * a1 ^ 2 + w * (2 * a1 * a2) + w * (2 * a1 * a3) + w * (2 * a1 * a4) + w * (2 * a1 * a5) + w * (2 * a1 * a6) + w * (2 * a1 * a7) +
    w * a2 ^ 2 + w * (2 * a2 * a3) + w * (2 * a2 * a4) + w * (2 * a2 * a5) + w * (2 * a2 * a6) + w * (2 * a2 * a7) +
    w * a3 ^ 2 + w * (2 * a3 * a4) + w * (2 * a3 * a5) + w * (2 * a3 * a6) + w * (2 * a3 * a7) +
    w * a4 ^ 2 + w * (2 * a4 * a5) + w * (2 * a4 * a6) + w * (2 * a4 * a7) +
    w * a5 ^ 2 + w * (2 * a5 * a6) + w * (2 * a5 * a7) +
    w * a6 ^ 2 + w * (2 * a6 * a7) + w * a7 ^ 2 = w * (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) ^ 2 := by ring


/-! ## Section 7: Canonical graph table and witness BST (2,750 monomials -> 206 orbits) -/

private abbrev E : BST := .empty
private abbrev F : Bool := false
private abbrev T : Bool := true
private abbrev LP := List (Int × Nat)
private abbrev LS := List (Nat × Int)
private abbrev deg1 (xs : LP) : Prop := xs.all (fun x => digitsLe 1 x.2) = true
private abbrev deg2 (xs : LP) : Prop := xs.all (fun x => digitsLe 2 x.2) = true
private def canonTree : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 70368744177664) (.leaf 43998718722048)) (.node (.leaf 36284959555584) (.leaf 35803923218944))) (.node (.node (.leaf 145135534866432) (.leaf 5507223912448)) (.node (.leaf 45088566673408) (.leaf 0)))) (.node (.node (.node (.leaf 43989055045632) (.leaf 9363030802432)) (.node (.leaf 149533581377536) (.leaf 0))) (.node (.node (.leaf 13211319402496) (.leaf 40133384470528)) (.node (.leaf 40157944217600) (.leaf 0))))) (.node (.node (.node (.node (.leaf 4956392259584) (.leaf 40141972307968)) (.node (.leaf 620624871424) (.leaf 206292910592))) (.node (.node (.leaf 17600775979008) (.leaf 5499707719680)) (.node (.leaf 17609365913600) (.leaf 0)))) (.node (.node (.node (.leaf 35743791579136) (.leaf 70988295307264)) (.node (.leaf 114357799223296) (.leaf 0))) (.node (.node (.leaf 36293547393024) (.leaf 620626968576)) (.node (.leaf 71477919481856) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 74766790688768) (.leaf 5515811749888)) (.node (.leaf 4957468098560) (.leaf 4467976045056))) (.node (.node (.leaf 75385265979392) (.leaf 1177896878080)) (.node (.leaf 13821204758528) (.leaf 0)))) (.node (.node (.node (.leaf 5025111736320) (.leaf 71469331644416)) (.node (.leaf 80264348827648) (.leaf 0))) (.node (.node (.leaf 4973572128768) (.leaf 5017731858432)) (.node (.leaf 109960826454016) (.leaf 0))))) (.node (.node (.node (.node (.leaf 79164837199872) (.leaf 13752487378944)) (.node (.leaf 35253226045952) (.leaf 137707651584))) (.node (.node (.leaf 9904194584576) (.leaf 1170380685312)) (.node (.leaf 9912784519168) (.leaf 0)))) (.node (.node (.node (.leaf 1100587466752) (.leaf 1238026420224)) (.node (.leaf 110509508526080) (.leaf 0))) (.node (.node (.leaf 9354440867840) (.leaf 4956528836608)) (.node (.leaf 40210557566976) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 4406636445696) (.leaf 40150428024832)) (.node (.leaf 35803923218432) (.leaf 1169306944000))) (.node (.node (.leaf 110500918591488) (.leaf 35812513153024)) (.node (.leaf 75393855913984) (.leaf 0)))) (.node (.node (.node (.leaf 40140764348416) (.leaf 106103947919360)) (.node (.leaf 145685290680320) (.leaf 0))) (.node (.node (.leaf 9363028705280) (.leaf 39652348133376)) (.node (.leaf 5042291605504) (.leaf 0))))) (.node (.node (.node (.node (.leaf 140737488355328) (.leaf 75325138534400)) (.node (.leaf 4467976044544) (.leaf 627199705600))) (.node (.node (.leaf 44538810859520) (.leaf 35804996960256)) (.node (.leaf 44547400794112) (.leaf 0)))) (.node (.node (.node (.leaf 4956394356736) (.leaf 36353679032320)) (.node (.leaf 52785148067840) (.leaf 0))) (.node (.node (.leaf 1177894780928) (.leaf 4467978141696)) (.node (.leaf 36843303206912) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 39591008534528) (.leaf 5034775412736)) (.node (.leaf 628141064192) (.leaf 39651272557056))) (.node (.node (.leaf 79173427134464) (.leaf 636730998784)) (.node (.leaf 79182017069056) (.leaf 0)))) (.node (.node (.node (.leaf 4964982194176) (.leaf 36834715369472)) (.node (.leaf 79783312490496) (.leaf 0))) (.node (.node (.leaf 70928163667968) (.leaf 628143161344)) (.node (.leaf 106112535756800) (.leaf 0))))) (.node (.node (.node (.node (.leaf 40200893890560) (.leaf 40209485922304)) (.node (.leaf 211106232532992) (.leaf 0))) (.node (.node (.leaf 9423158247424) (.leaf 629214806016)) (.node (.leaf 9431748182016) (.leaf 0)))) (.node (.node (.node (.leaf 68853957120) (.leaf 9355514609664)) (.node (.leaf 48936857370624) (.leaf 0))) (.node (.node (.leaf 70919575830528) (.leaf 4475492499456)) (.node (.leaf 1727650594816) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 39582418599936) (.leaf 70936753602560)) (.node (.leaf 1650343280640) (.leaf 5017597641216))) (.node (.node (.leaf 114349209288704) (.leaf 1658933215232)) (.node (.leaf 14302241095680) (.leaf 0)))) (.node (.node (.node (.leaf 13202729467904) (.leaf 5033703768064)) (.node (.leaf 118747255799808) (.leaf 0))) (.node (.node (.leaf 40149354283008) (.leaf 9347058892800)) (.node (.leaf 9371618639872) (.leaf 0))))) (.node (.node (.node (.node (.leaf 550831652864) (.leaf 39660935970816)) (.node (.leaf 4949012381696) (.leaf 4475490402816))) (.node (.node (.leaf 75325136437248) (.leaf 1651417022464)) (.node (.leaf 75333726371840) (.leaf 0)))) (.node (.node (.node (.leaf 628138967040) (.leaf 40201969729536)) (.node (.leaf 83571473645568) (.leaf 0))) (.node (.node (.leaf 35812511055872) (.leaf 4949014478848)) (.node (.leaf 40691593904128) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 40132174413824) (.leaf 35821100990464)) (.node (.leaf 1109177401344) (.leaf 70437598134784))) (.node (.node (.leaf 109959752712192) (.leaf 1117767335936)) (.node (.leaf 9972914061312) (.leaf 0)))) (.node (.node (.node (.leaf 8813272891392) (.leaf 40683006066688)) (.node (.leaf 110569638068224) (.leaf 0))) (.node (.node (.leaf 74776454365184) (.leaf 4536695521280)) (.node (.leaf 79174500876288) (.leaf 0))))) (.node (.node (.node (.node (.leaf 75316546502656) (.leaf 9904196681728)) (.node (.leaf 137573433856) (.leaf 618626548224))) (.node (.node (.leaf 40209483825152) (.leaf 4958541840384)) (.node (.leaf 40218073759744) (.leaf 0)))) (.node (.node (.node (.leaf 619551129600) (.leaf 40141840187392)) (.node (.leaf 79723182948352) (.leaf 0))) (.node (.node (.leaf 5025113833472) (.leaf 35261818077184)) (.node (.leaf 36362266869760) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 105553116266496) (.leaf 9364102447104)) (.node (.leaf 1169306943488) (.leaf 620624871936))) (.node (.node (.leaf 79714593013760) (.leaf 5026187575296)) (.node (.leaf 44607530336256) (.leaf 0)))) (.node (.node (.node (.leaf 9354438770688) (.leaf 75317622341632)) (.node (.leaf 114898965102592) (.leaf 0))) (.node (.node (.leaf 5033701670912) (.leaf 8866022555648)) (.node (.leaf 4982162063360) (.leaf 0))))) (.node (.node (.node (.node (.leaf 109951162777600) (.leaf 44538812956672)) (.node (.leaf 619551130112) (.leaf 146163368448))) (.node (.node (.leaf 13752485281792) (.leaf 5018671382528)) (.node (.leaf 13761075216384) (.leaf 0)))) (.node (.node (.node (.leaf 35735203741696) (.leaf 1719062757376)) (.node (.leaf 21998822490112) (.leaf 0))) (.node (.node (.leaf 40140766445568) (.leaf 628141326336)) (.node (.leaf 70996883144704) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 8804682956800) (.leaf 1186484715520)) (.node (.leaf 1101661208576) (.leaf 35321945522688))) (.node (.node (.leaf 48387101556736) (.leaf 36286033297408)) (.node (.leaf 48395691491328) (.leaf 0)))) (.node (.node (.node (.leaf 39592082276352) (.leaf 2200099094528)) (.node (.leaf 145144124801024) (.leaf 0))) (.node (.node (.leaf 40141838090240) (.leaf 1101663305728)) (.node (.leaf 75326210179072) (.leaf 0))))) (.node (.node (.node (.node (.leaf 74775380623360) (.leaf 9423160344576)) (.node (.leaf 180319906955264) (.leaf 0))) (.node (.node (.leaf 43997644980224) (.leaf 621698613248)) (.node (.leaf 13219909337088) (.leaf 0)))) (.node (.node (.node (.leaf 175921860444160) (.leaf 36293549490176)) (.node (.leaf 18150531792896) (.leaf 0))) (.node (.node (.leaf 40133250252800) (.leaf 5025113833984)) (.node (.leaf 1246614257664) (.leaf 0)))))))))
private def bstLLLL : BST := (.n 4163 37 22 19 F (.n 138 35 18 15 F (.n 40 31 18 4 F (.n 17 4 18 16 F (.n 10 4 18 22 F (.n 4 10 18 18 F (.n 3 3 18 18 F (.n 2 0 18 18 F E E) E) (.n 9 1 18 16 F (.n 5 31 18 18 F E E) E)) (.n 13 79 18 22 F (.n 12 32 18 22 F (.n 11 11 18 22 F E E) E) (.n 16 0 18 4 F E E))) (.n 26 33 18 16 F (.n 20 80 18 22 F (.n 19 33 18 22 F (.n 18 12 18 16 F E E) E) (.n 25 11 18 16 F (.n 24 3 18 4 F E E) E)) (.n 33 32 18 16 F (.n 32 10 18 4 F (.n 27 81 18 16 F E E) E) (.n 34 80 18 16 F E E)))) (.n 81 13 18 11 F (.n 72 1 18 3 F (.n 66 4 18 19 F (.n 65 1 18 13 F (.n 41 79 18 16 F E E) E) (.n 68 32 18 19 F (.n 67 11 18 19 F E E) E)) (.n 75 34 18 21 F (.n 74 13 18 21 F (.n 73 5 18 9 F E E) E) (.n 80 4 18 5 F E E))) (.n 129 4 18 13 F (.n 89 34 18 11 F (.n 88 11 18 5 F (.n 82 35 18 17 F E E) E) (.n 128 0 18 1 F E E)) (.n 136 4 18 3 F (.n 131 33 18 19 F (.n 130 12 18 13 F E E) E) (.n 137 13 18 9 F E E))))) (.n 586 36 18 18 F (.n 201 34 18 9 F (.n 153 83 18 11 F (.n 145 35 18 9 F (.n 144 12 18 3 F (.n 139 83 18 21 F E E) E) (.n 152 33 18 5 F (.n 146 84 18 9 F E E) E)) (.n 194 33 18 13 F (.n 193 11 18 13 F (.n 192 3 18 1 F E E) E) (.n 200 11 18 3 F E E))) (.n 515 11 18 18 F (.n 264 32 18 3 F (.n 257 32 18 13 F (.n 256 10 18 1 F E E) E) (.n 514 4 18 18 F (.n 265 82 18 9 F E E) E)) (.n 578 13 18 18 F (.n 523 34 18 20 F (.n 522 13 18 20 F E E) E) (.n 579 34 18 18 F E E)))) (.n 4112 7 22 22 F (.n 4104 2 16 16 F (.n 4098 4 22 18 T (.n 4097 1 16 18 T (.n 587 85 18 18 F E E) E) (.n 4100 32 22 18 T (.n 4099 11 22 18 T E E) E)) (.n 4107 37 22 22 F (.n 4106 15 22 22 F (.n 4105 6 22 22 F E E) E) (.n 4108 87 22 22 F E E))) (.n 4121 39 22 22 F (.n 4115 88 22 22 F (.n 4114 38 22 22 F (.n 4113 16 22 22 F E E) E) (.n 4120 17 22 22 F E E)) (.n 4161 6 22 19 F (.n 4160 2 16 13 F (.n 4122 89 22 22 F E E) E) (.n 4162 15 22 19 F E E)))))) (.n 12297 39 22 22 T (.n 8208 21 16 16 F (.n 4234 93 22 21 F (.n 4224 7 22 19 F (.n 4170 41 22 21 F (.n 4169 18 22 21 F (.n 4168 8 22 21 F E E) E) (.n 4177 42 22 23 F (.n 4176 19 22 23 F E E) E)) (.n 4232 19 22 21 F (.n 4226 38 22 19 F (.n 4225 16 22 19 F E E) E) (.n 4233 42 22 21 F E E))) (.n 8195 33 22 18 T (.n 8192 0 4 18 F (.n 4289 39 22 19 F (.n 4288 17 22 19 F E E) E) (.n 8194 12 16 18 T (.n 8193 4 16 18 T E E) E)) (.n 8202 38 22 22 T (.n 8201 16 22 22 T (.n 8200 7 16 16 F E E) E) (.n 8203 88 22 22 T E E)))) (.n 8712 22 22 20 F (.n 8265 49 22 21 F (.n 8257 16 22 19 T (.n 8256 7 16 13 F (.n 8209 47 22 22 F E E) E) (.n 8264 22 22 21 F (.n 8258 38 22 19 T E E) E)) (.n 8704 7 16 12 F (.n 8321 47 22 19 F (.n 8320 21 16 13 F E E) E) (.n 8705 16 22 18 T E E))) (.n 8777 109 22 18 F (.n 8769 49 22 18 F (.n 8768 22 22 18 F (.n 8713 49 22 20 F E E) E) (.n 8776 51 22 18 F E E)) (.n 12290 33 16 18 T (.n 12289 11 16 18 T (.n 12288 3 4 18 F E E) E) (.n 12296 17 16 16 F E E))))) (.n 32800 32 22 4 T (.n 32777 6 22 16 F (.n 32770 7 22 16 F (.n 16384 10 4 18 F (.n 12353 39 22 19 T (.n 12352 17 16 13 F E E) E) (.n 32769 2 16 22 F (.n 16385 32 16 18 T E E) E)) (.n 32773 91 22 16 F (.n 32772 40 22 16 F (.n 32771 17 22 16 F E E) E) (.n 32776 1 16 4 T E E))) (.n 32786 38 22 16 F (.n 32780 90 22 16 F (.n 32779 39 22 16 F (.n 32778 16 22 16 F E E) E) (.n 32785 15 22 16 F (.n 32784 4 22 4 T E E) E)) (.n 32793 37 22 16 F (.n 32792 11 22 4 T (.n 32787 89 22 16 F E E) E) (.n 32794 88 22 16 F E E)))) (.n 32848 15 22 5 F (.n 32836 95 22 17 F (.n 32833 8 22 11 F (.n 32832 2 16 3 F (.n 32801 87 22 16 F E E) E) (.n 32835 43 22 17 F (.n 32834 19 22 17 F E E) E)) (.n 32842 42 22 17 F (.n 32841 18 22 11 F (.n 32840 6 22 5 F E E) E) (.n 32843 94 22 17 F E E))) (.n 32896 7 22 5 F (.n 32856 37 22 5 F (.n 32850 93 22 17 F (.n 32849 41 22 11 F E E) E) (.n 32857 92 22 11 F E E)) (.n 32899 97 22 17 F (.n 32898 44 22 11 F (.n 32897 19 22 11 F E E) E) (.n 32904 16 22 5 F E E)))))))
private def bstLLLR : BST := (.n 65560 33 22 4 T (.n 37384 24 16 10 F (.n 36882 117 22 16 F (.n 36864 1 4 16 F (.n 32962 97 22 11 F (.n 32913 93 22 11 F (.n 32912 38 22 5 F (.n 32906 96 22 11 F E E) E) (.n 32961 43 22 11 F (.n 32960 17 22 5 F E E) E)) (.n 33024 40 22 5 F (.n 32969 94 22 11 F (.n 32968 39 22 5 F E E) E) (.n 33025 95 22 11 F E E))) (.n 36873 23 16 16 F (.n 36867 39 16 22 T (.n 36866 16 16 22 T (.n 36865 6 16 22 F E E) E) (.n 36872 6 16 16 F (.n 36868 90 16 22 T E E) E)) (.n 36880 16 16 16 T (.n 36875 116 22 22 F (.n 36874 53 22 22 F E E) E) (.n 36881 53 22 16 F E E)))) (.n 36945 119 22 17 F (.n 36931 118 22 23 F (.n 36928 8 16 9 F (.n 36889 116 22 16 F (.n 36888 39 16 16 T E E) E) (.n 36930 54 22 23 F (.n 36929 24 16 21 F E E) E)) (.n 36938 119 22 23 F (.n 36937 55 22 17 F (.n 36936 24 16 11 F E E) E) (.n 36944 54 22 17 F E E))) (.n 37001 121 22 17 F (.n 36994 120 22 23 F (.n 36993 56 22 23 F (.n 36992 22 16 9 F E E) E) (.n 37000 56 22 17 F E E)) (.n 37376 8 16 8 F (.n 37057 122 22 23 F (.n 37056 52 16 9 F E E) E) (.n 37377 24 16 20 F E E))))) (.n 45056 11 4 22 F (.n 40969 53 16 22 F (.n 40960 4 4 22 F (.n 37441 57 22 22 F (.n 37440 25 16 0 F (.n 37385 55 22 16 F E E) E) (.n 37449 124 22 16 F (.n 37448 57 22 16 F E E) E)) (.n 40963 89 16 22 T (.n 40962 38 16 22 T (.n 40961 15 16 22 F E E) E) (.n 40968 16 16 16 F E E))) (.n 41026 129 16 21 F (.n 40977 128 16 16 F (.n 40976 47 16 16 F (.n 40970 117 16 22 T E E) E) (.n 41025 54 16 21 F (.n 41024 19 16 15 F E E) E)) (.n 41088 50 16 15 F (.n 41033 130 22 23 F (.n 41032 56 16 11 F E E) E) (.n 41089 131 16 15 F E E)))) (.n 65538 21 16 22 F (.n 45121 118 16 21 F (.n 45064 39 16 16 F (.n 45058 88 16 22 T (.n 45057 37 16 22 F E E) E) (.n 45120 43 16 15 F (.n 45065 116 16 22 F E E) E)) (.n 65536 0 4 4 F (.n 49153 87 16 22 F (.n 49152 32 4 22 F E E) E) (.n 65537 7 16 22 F E E))) (.n 65546 47 22 16 F (.n 65544 4 16 4 T (.n 65540 104 22 16 F (.n 65539 48 22 16 F E E) E) (.n 65545 16 22 16 T E E)) (.n 65553 38 22 16 T (.n 65552 12 16 4 T (.n 65547 103 22 16 F E E) E) (.n 65554 102 22 16 F E E)))))) (.n 73729 38 16 22 F (.n 66112 22 22 4 F (.n 65664 21 16 3 F (.n 65608 16 22 5 T (.n 65601 22 22 11 F (.n 65600 7 16 3 F (.n 65561 88 22 16 T E E) E) (.n 65603 107 22 17 F (.n 65602 50 22 17 F E E) E)) (.n 65616 38 22 5 T (.n 65610 106 22 17 F (.n 65609 49 22 11 F E E) E) (.n 65617 105 22 11 F E E))) (.n 65729 107 22 11 F (.n 65672 47 22 5 F (.n 65666 108 22 11 F (.n 65665 50 22 11 F E E) E) (.n 65728 48 22 5 F (.n 65673 106 22 11 F E E) E)) (.n 66056 16 22 4 T (.n 66049 22 22 10 F (.n 66048 7 16 2 F E E) E) (.n 66057 49 22 10 F E E)))) (.n 69648 38 16 16 T (.n 69634 47 16 22 F (.n 66121 109 22 4 F (.n 66120 49 22 4 F (.n 66113 51 22 4 F E E) E) (.n 69633 16 16 22 F (.n 69632 4 4 16 F E E) E)) (.n 69641 53 16 16 F (.n 69640 15 16 16 F (.n 69635 103 16 22 T E E) E) (.n 69642 128 16 22 F E E))) (.n 69704 54 16 11 F (.n 69697 56 16 21 F (.n 69696 19 16 9 F (.n 69649 117 16 16 T E E) E) (.n 69698 131 22 17 F E E)) (.n 69761 132 16 15 F (.n 69760 50 16 9 F (.n 69705 130 22 17 F E E) E) (.n 73728 12 4 16 F E E))))) (.n 98432 48 16 3 F (.n 98307 111 16 22 F (.n 77824 33 4 22 F (.n 73737 117 16 16 F (.n 73736 38 16 16 F (.n 73730 102 16 22 F E E) E) (.n 73793 120 16 21 F (.n 73792 44 16 9 F E E) E)) (.n 98305 17 16 22 F (.n 98304 3 4 4 F (.n 77825 88 16 22 F E E) E) (.n 98306 48 16 22 F E E))) (.n 98368 17 16 3 F (.n 98314 103 22 16 T (.n 98313 39 22 16 T (.n 98312 11 16 4 T E E) E) (.n 98321 89 22 16 T (.n 98320 33 16 4 T E E) E)) (.n 98376 39 22 5 T (.n 98370 113 22 17 F (.n 98369 52 22 11 F E E) E) (.n 98377 112 22 11 F E E)))) (.n 131072 10 4 4 F (.n 102409 116 16 16 F (.n 102401 39 16 22 F (.n 102400 11 4 16 F (.n 98433 113 22 11 F E E) E) (.n 102408 37 16 16 F (.n 102402 103 16 22 F E E) E)) (.n 106496 33 4 16 F (.n 102465 122 16 21 F (.n 102464 43 16 9 F E E) E) (.n 106497 89 16 22 F E E))) (.n 131136 40 16 3 F (.n 131080 32 16 4 T (.n 131074 104 16 22 F (.n 131073 40 16 22 F E E) E) (.n 131081 90 22 16 T E E)) (.n 135169 90 16 22 F (.n 135168 32 4 16 F (.n 131137 115 22 11 F E E) E) (.n 163840 31 4 4 F E E)))))))
private def bstLLL : BST := .n 32905 42 22 11 F bstLLLL bstLLLR
private def bstLLRL : BST := (.n 295040 16 16 3 T (.n 266313 55 22 15 F (.n 262225 42 22 9 F (.n 262162 44 22 9 F (.n 262153 8 22 9 F (.n 262147 17 22 13 F (.n 262146 7 22 13 F (.n 262145 2 16 19 F E E) E) (.n 262152 2 16 5 F (.n 262148 40 22 13 F E E) E)) (.n 262160 7 22 3 F (.n 262155 43 22 15 F (.n 262154 19 22 15 F E E) E) (.n 262161 19 22 9 F E E))) (.n 262211 39 22 13 F (.n 262208 1 16 1 T (.n 262169 43 22 9 F (.n 262168 17 22 3 F E E) E) (.n 262210 16 22 13 F (.n 262209 6 22 13 F E E) E)) (.n 262218 42 22 15 F (.n 262217 18 22 9 F (.n 262216 6 22 3 F E E) E) (.n 262224 16 22 3 F E E)))) (.n 266243 39 16 19 T (.n 262336 11 22 1 T (.n 262274 38 22 13 F (.n 262273 15 22 13 F (.n 262272 4 22 1 T E E) E) (.n 262281 41 22 9 F (.n 262280 15 22 3 F E E) E)) (.n 266241 6 16 19 F (.n 266240 1 4 13 F (.n 262337 37 22 13 F E E) E) (.n 266242 16 16 19 T E E))) (.n 266257 56 22 21 F (.n 266250 54 22 21 F (.n 266249 24 16 23 F (.n 266248 8 16 11 F E E) E) (.n 266256 22 16 11 F E E)) (.n 266306 53 22 19 F (.n 266305 23 16 13 F (.n 266304 6 16 13 F E E) E) (.n 266312 24 16 9 F E E))))) (.n 294914 22 16 21 F (.n 270336 4 4 19 F (.n 266761 57 22 19 F (.n 266752 8 16 6 F (.n 266369 53 22 13 F (.n 266368 16 16 13 T E E) E) (.n 266760 25 16 2 F (.n 266753 24 16 18 F E E) E)) (.n 266824 57 22 13 F (.n 266817 55 22 13 F (.n 266816 24 16 7 F E E) E) (.n 266825 124 22 13 F E E))) (.n 270401 53 16 19 F (.n 270344 19 16 17 F (.n 270338 38 16 19 T (.n 270337 15 16 19 F E E) E) (.n 270400 16 16 13 F (.n 270345 54 16 23 F E E) E)) (.n 294912 1 4 3 F (.n 274433 37 16 19 F (.n 274432 11 4 19 F E E) E) (.n 294913 8 16 21 F E E)))) (.n 294937 118 22 11 F (.n 294923 122 22 11 F (.n 294920 6 16 5 F (.n 294916 115 16 21 F (.n 294915 52 16 21 F E E) E) (.n 294922 56 22 11 F (.n 294921 24 16 17 F E E) E)) (.n 294930 120 22 11 F (.n 294929 54 22 11 F (.n 294928 16 16 5 T E E) E) (.n 294936 39 16 5 T E E))) (.n 294984 23 16 3 F (.n 294978 56 22 9 F (.n 294977 24 16 15 F (.n 294976 6 16 3 F E E) E) (.n 294979 122 22 9 F E E)) (.n 294992 53 22 5 F (.n 294986 121 22 9 F (.n 294985 55 22 9 F E E) E) (.n 294993 119 22 11 F E E)))))) (.n 327683 113 16 23 F (.n 299024 49 16 11 F (.n 295488 24 16 1 F (.n 295105 118 22 9 F (.n 295048 53 22 3 F (.n 295042 120 22 9 F (.n 295041 54 22 9 F E E) E) (.n 295104 39 16 3 T (.n 295049 119 22 9 F E E) E)) (.n 295432 24 16 4 F (.n 295425 25 16 12 F (.n 295424 8 16 0 F E E) E) (.n 295433 57 22 5 F E E))) (.n 299010 49 16 21 F (.n 295497 124 22 3 F (.n 295496 55 22 3 F (.n 295489 57 22 3 F E E) E) (.n 299009 18 16 21 F (.n 299008 5 4 9 F E E) E)) (.n 299017 55 16 17 F (.n 299016 18 16 11 F (.n 299011 112 16 21 F E E) E) (.n 299018 130 16 23 F E E)))) (.n 303106 105 16 21 F (.n 299081 136 16 9 F (.n 299073 55 16 15 F (.n 299072 18 16 9 F (.n 299025 130 16 17 F E E) E) (.n 299080 55 16 9 F (.n 299074 130 16 21 F E E) E)) (.n 303104 13 4 21 F (.n 299137 130 16 15 F (.n 299136 49 16 9 F E E) E) (.n 303105 41 16 21 F E E))) (.n 307200 34 4 21 F (.n 303168 42 16 15 F (.n 303113 119 16 23 F (.n 303112 42 16 17 F E E) E) (.n 303169 119 16 21 F E E)) (.n 327681 19 16 23 F (.n 327680 4 4 5 F (.n 307201 92 16 21 F E E) E) (.n 327682 50 16 23 F E E))))) (.n 360448 11 4 5 F (.n 327808 47 16 3 F (.n 327744 16 16 3 F (.n 327690 131 16 23 F (.n 327689 54 16 17 F (.n 327688 15 16 5 F E E) E) (.n 327697 129 16 17 F (.n 327696 38 16 5 T E E) E)) (.n 327752 53 16 5 F (.n 327746 132 16 21 F (.n 327745 56 16 15 F E E) E) (.n 327753 130 22 11 F E E))) (.n 331785 119 16 17 F (.n 331777 42 16 23 F (.n 331776 13 4 11 F (.n 327809 131 22 11 F E E) E) (.n 331784 41 16 11 F (.n 331778 106 16 23 F E E) E)) (.n 335872 35 4 17 F (.n 331841 121 16 15 F (.n 331840 42 16 9 F E E) E) (.n 335873 93 16 23 F E E)))) (.n 524288 0 4 1 F (.n 360513 122 16 15 F (.n 360456 37 16 5 F (.n 360450 107 16 23 F (.n 360449 43 16 23 F E E) E) (.n 360512 39 16 3 F (.n 360457 118 16 17 F E E) E)) (.n 393216 32 4 5 F (.n 364545 94 16 23 F (.n 364544 34 4 11 F E E) E) (.n 393217 95 16 23 F E E))) (.n 524297 22 22 9 F (.n 524291 48 22 13 F (.n 524290 21 16 19 F (.n 524289 7 16 19 F E E) E) (.n 524296 7 16 5 F E E)) (.n 524305 50 22 9 F (.n 524304 21 16 5 F (.n 524298 50 22 15 F E E) E) (.n 524352 4 16 1 T E E)))))))
private def bstLLRR : BST := (.n 16777220 32 19 18 T (.n 561161 121 16 17 F (.n 532481 38 16 19 F (.n 524865 49 22 7 F (.n 524800 7 16 0 F (.n 524361 49 22 9 F (.n 524360 16 22 3 T (.n 524354 47 22 13 F E E) E) (.n 524417 38 22 13 T (.n 524416 12 16 1 T E E) E)) (.n 524809 51 22 1 F (.n 524808 22 22 1 F (.n 524801 22 22 7 F E E) E) (.n 524864 16 22 1 T E E))) (.n 528392 19 16 11 F (.n 528384 4 4 13 F (.n 524873 109 22 1 F (.n 524872 49 22 1 F E E) E) (.n 528386 47 16 19 F (.n 528385 16 16 19 F E E) E)) (.n 528449 53 16 13 F (.n 528448 15 16 13 F (.n 528393 56 16 23 F E E) E) (.n 532480 12 4 13 F E E)))) (.n 557121 54 16 15 F (.n 557065 56 16 17 F (.n 557058 50 16 21 F (.n 557057 19 16 21 F (.n 557056 4 4 3 F E E) E) (.n 557064 16 16 5 F (.n 557059 113 16 21 F E E) E)) (.n 557073 131 22 9 F (.n 557072 47 16 5 F (.n 557066 132 16 23 F E E) E) (.n 557120 15 16 3 F E E))) (.n 557185 129 16 15 F (.n 557129 130 22 9 F (.n 557128 53 16 3 F (.n 557122 131 16 21 F E E) E) (.n 557184 38 16 3 T E E)) (.n 561154 106 16 21 F (.n 561153 42 16 21 F (.n 561152 13 4 9 F E E) E) (.n 561160 42 16 11 F E E))))) (.n 786497 39 22 13 T (.n 589889 120 16 15 F (.n 589825 44 16 21 F (.n 565248 35 4 15 F (.n 561217 119 16 15 F (.n 561216 41 16 9 F E E) E) (.n 589824 12 4 3 F (.n 565249 93 16 21 F E E) E)) (.n 589833 120 16 17 F (.n 589832 38 16 5 F (.n 589826 108 16 21 F E E) E) (.n 589888 38 16 3 F E E))) (.n 786433 17 16 19 F (.n 622592 33 4 5 F (.n 593921 96 16 21 F (.n 593920 35 4 9 F E E) E) (.n 786432 3 4 1 F (.n 622593 97 16 23 F E E) E)) (.n 786441 52 22 9 F (.n 786440 17 16 5 F (.n 786434 48 16 19 F E E) E) (.n 786496 11 16 1 T E E)))) (.n 823297 94 16 21 F (.n 819208 39 16 5 F (.n 819200 11 4 3 F (.n 790529 39 16 19 F (.n 790528 11 4 13 F E E) E) (.n 819202 107 16 21 F (.n 819201 43 16 21 F E E) E)) (.n 819265 118 16 15 F (.n 819264 37 16 3 F (.n 819209 122 16 17 F E E) E) (.n 823296 34 4 9 F E E))) (.n 1081344 32 4 3 F (.n 1048576 10 4 1 F (.n 851969 97 16 21 F (.n 851968 33 4 3 F E E) E) (.n 1048577 40 16 19 F E E)) (.n 16777218 4 19 18 T (.n 16777217 1 13 18 T (.n 1081345 95 16 21 F E E) E) (.n 16777219 11 19 18 T E E)))))) (.n 16781384 26 21 21 F (.n 16777344 7 19 19 F (.n 16777241 39 19 22 F (.n 16777232 7 19 22 F (.n 16777226 15 19 22 F (.n 16777225 6 19 22 F (.n 16777224 2 13 16 F E E) E) (.n 16777228 87 19 22 F (.n 16777227 37 19 22 F E E) E)) (.n 16777235 88 19 22 F (.n 16777234 38 19 22 F (.n 16777233 16 19 22 F E E) E) (.n 16777240 17 19 22 F E E))) (.n 16777288 8 19 21 F (.n 16777281 6 19 19 F (.n 16777280 2 13 13 F (.n 16777242 89 19 22 F E E) E) (.n 16777283 37 19 19 F (.n 16777282 15 19 19 F E E) E)) (.n 16777296 19 19 23 F (.n 16777290 41 19 21 F (.n 16777289 18 19 21 F E E) E) (.n 16777297 42 19 23 F E E)))) (.n 16781315 34 21 18 T (.n 16777408 17 19 19 F (.n 16777352 19 19 21 F (.n 16777346 38 19 19 F (.n 16777345 16 19 19 F E E) E) (.n 16777354 93 19 21 F (.n 16777353 42 19 21 F E E) E)) (.n 16781313 5 9 18 T (.n 16781312 1 3 18 T (.n 16777409 39 19 19 F E E) E) (.n 16781314 13 21 18 T E E))) (.n 16781328 22 21 22 T (.n 16781322 41 21 22 T (.n 16781321 18 21 22 T (.n 16781320 8 21 22 T E E) E) (.n 16781323 92 21 22 T E E)) (.n 16781377 18 21 19 T (.n 16781376 8 21 19 T (.n 16781329 49 21 22 T E E) E) (.n 16781378 41 21 19 T E E))))) (.n 16809985 8 11 22 T (.n 16781897 142 21 18 F (.n 16781832 26 21 20 F (.n 16781441 49 21 19 T (.n 16781440 22 21 19 T (.n 16781385 59 21 21 F E E) E) (.n 16781825 18 21 18 T (.n 16781824 8 21 18 T E E) E)) (.n 16781889 59 21 18 F (.n 16781888 26 21 18 F (.n 16781833 59 21 20 F E E) E) (.n 16781896 61 21 18 F E E))) (.n 16785472 19 23 19 T (.n 16785410 35 17 18 T (.n 16785409 13 11 18 T (.n 16785408 4 5 18 T E E) E) (.n 16785417 42 23 22 T (.n 16785416 19 23 22 T E E) E)) (.n 16789505 34 11 18 T (.n 16789504 11 5 18 T (.n 16785473 42 23 19 T E E) E) (.n 16809984 2 3 16 F E E)))) (.n 16810008 43 15 16 T (.n 16809994 54 23 22 T (.n 16809988 95 17 22 T (.n 16809987 43 17 22 T (.n 16809986 19 17 22 T E E) E) (.n 16809993 24 21 16 T (.n 16809992 8 9 16 T E E) E)) (.n 16810001 54 21 16 T (.n 16810000 19 15 16 T (.n 16809995 118 23 22 T E E) E) (.n 16810002 129 21 16 T E E))) (.n 16810051 146 23 23 F (.n 16810049 27 23 23 F (.n 16810048 9 9 9 F (.n 16810009 118 21 16 T E E) E) (.n 16810050 62 23 23 F E E)) (.n 16810058 147 23 23 F (.n 16810057 63 21 17 F (.n 16810056 27 21 17 F E E) E) (.n 16810064 62 21 17 F E E)))))))
private def bstLLR : BST := .n 524353 16 22 13 T bstLLRL bstLLRR
private def bstLL : BST := .n 163841 91 16 22 F bstLLL bstLLR
private def bstLRLL : BST := (.n 17039424 8 9 13 T (.n 16842754 50 17 22 T (.n 16814090 119 23 22 T (.n 16810505 63 21 16 F (.n 16810176 65 21 17 F (.n 16810114 148 23 23 F (.n 16810113 64 23 23 F (.n 16810112 28 21 17 F E E) E) (.n 16810121 149 21 17 F (.n 16810120 64 21 17 F E E) E)) (.n 16810497 27 23 22 F (.n 16810496 9 9 8 F (.n 16810177 150 23 23 F E E) E) (.n 16810504 27 21 16 F E E))) (.n 16814081 18 11 22 T (.n 16810568 66 21 16 F (.n 16810561 66 23 22 F (.n 16810560 29 21 16 F E E) E) (.n 16814080 6 5 22 F (.n 16810569 153 21 16 F E E) E)) (.n 16814088 24 11 16 T (.n 16814083 94 17 22 T (.n 16814082 42 17 22 T E E) E) (.n 16814089 55 17 22 T E E)))) (.n 16818177 41 11 22 T (.n 16814152 68 23 23 F (.n 16814144 27 17 21 F (.n 16814097 130 23 22 T (.n 16814096 56 11 16 T E E) E) (.n 16814146 147 23 23 T (.n 16814145 63 17 21 T E E) E)) (.n 16814209 159 23 23 F (.n 16814208 69 23 23 F (.n 16814153 157 23 23 F E E) E) (.n 16818176 15 5 22 F E E))) (.n 16818241 147 17 21 T (.n 16818185 119 17 22 T (.n 16818184 54 17 22 T (.n 16818178 93 17 22 T E E) E) (.n 16818240 62 17 21 F E E)) (.n 16842752 7 5 22 F (.n 16822273 92 11 22 T (.n 16822272 37 5 22 F E E) E) (.n 16842753 22 11 22 T E E))))) (.n 16850945 105 11 22 T (.n 16842825 159 21 17 T (.n 16842769 120 21 16 T (.n 16842761 56 21 16 T (.n 16842760 19 9 16 T (.n 16842755 107 17 22 T E E) E) (.n 16842768 44 9 16 T (.n 16842762 131 17 22 T E E) E)) (.n 16842818 165 17 21 F (.n 16842817 69 17 21 F (.n 16842816 28 11 15 F E E) E) (.n 16842824 64 21 17 T E E))) (.n 16846856 54 11 16 T (.n 16846848 16 5 22 F (.n 16842881 167 23 23 F (.n 16842880 71 17 21 F E E) E) (.n 16846850 106 17 22 T (.n 16846849 49 11 22 T E E) E)) (.n 16846913 159 17 21 F (.n 16846912 64 17 21 F (.n 16846857 130 17 22 T E E) E) (.n 16850944 38 5 22 F E E)))) (.n 16908289 115 11 22 T (.n 16875584 65 11 15 F (.n 16875522 113 17 22 T (.n 16875521 52 11 22 T (.n 16875520 17 5 22 F E E) E) (.n 16875529 122 21 16 T (.n 16875528 43 9 16 T E E) E)) (.n 16879617 112 11 22 T (.n 16879616 39 5 22 F (.n 16875585 161 17 21 F E E) E) (.n 16908288 40 5 22 F E E))) (.n 17039368 9 9 11 F (.n 17039362 19 17 19 T (.n 17039361 8 11 19 T (.n 17039360 2 3 13 F E E) E) (.n 17039363 43 17 19 T E E)) (.n 17039376 28 21 15 F (.n 17039370 62 23 21 F (.n 17039369 27 23 21 F E E) E) (.n 17039377 64 23 21 F E E)))))) (.n 17076232 63 11 17 F (.n 17047552 15 5 19 F (.n 17039936 27 21 13 F (.n 17039489 54 21 13 T (.n 17039432 27 21 15 F (.n 17039426 54 23 19 T (.n 17039425 24 21 13 T E E) E) (.n 17039488 19 15 13 T (.n 17039433 63 21 15 F E E) E)) (.n 17039880 29 21 13 F (.n 17039873 27 23 19 F (.n 17039872 9 9 6 F E E) E) (.n 17039881 66 23 19 F E E))) (.n 17043458 42 17 19 T (.n 17039945 153 21 13 F (.n 17039944 66 21 13 F (.n 17039937 63 21 13 F E E) E) (.n 17043457 18 11 19 T (.n 17043456 6 5 19 F E E) E)) (.n 17043520 24 11 13 T (.n 17043465 63 17 23 T (.n 17043464 27 17 23 F E E) E) (.n 17043521 55 17 19 T E E)))) (.n 17072192 27 11 15 F (.n 17072136 27 11 17 F (.n 17072129 26 11 21 F (.n 17072128 8 5 21 F (.n 17047553 41 11 19 T E E) E) (.n 17072131 140 17 21 T (.n 17072130 60 17 21 T E E) E)) (.n 17072144 64 11 17 T (.n 17072138 158 17 23 T (.n 17072137 68 17 23 F E E) E) (.n 17072145 173 17 23 F E E))) (.n 17072256 64 11 15 T (.n 17072200 73 17 21 F (.n 17072194 158 17 21 T (.n 17072193 68 17 21 F E E) E) (.n 17072201 176 23 21 F E E)) (.n 17076225 59 11 21 F (.n 17076224 18 5 21 F (.n 17072257 173 17 21 F E E) E) (.n 17076226 139 17 21 T E E))))) (.n 17301568 19 9 13 T (.n 17104960 64 11 15 F (.n 17104896 19 5 23 F (.n 17076289 157 17 21 F (.n 17076288 63 11 15 F (.n 17076233 157 17 23 F E E) E) (.n 17080321 138 11 21 F (.n 17080320 41 5 21 F E E) E)) (.n 17104904 62 11 17 F (.n 17104898 144 17 23 F (.n 17104897 60 11 23 F E E) E) (.n 17104905 158 17 23 F E E))) (.n 17301504 7 5 19 F (.n 17108993 139 11 23 F (.n 17108992 42 5 23 F (.n 17104961 160 17 21 F E E) E) (.n 17137665 140 11 23 F (.n 17137664 43 5 23 F E E) E)) (.n 17301512 28 11 17 F (.n 17301506 50 17 19 T (.n 17301505 22 11 19 T E E) E) (.n 17301513 69 17 23 F E E)))) (.n 17338368 42 5 21 F (.n 17334274 144 17 21 F (.n 17305601 49 11 19 T (.n 17305600 16 5 19 F (.n 17301569 56 21 13 T E E) E) (.n 17334273 60 11 21 F (.n 17334272 19 5 21 F E E) E)) (.n 17334336 62 11 15 F (.n 17334281 160 17 23 F (.n 17334280 64 11 17 F E E) E) (.n 17334337 158 17 21 F E E))) (.n 17563649 52 11 19 T (.n 17367041 141 11 21 F (.n 17367040 44 5 21 F (.n 17338369 139 11 21 F E E) E) (.n 17563648 17 5 19 F E E)) (.n 33554432 0 1 18 F (.n 17596417 140 11 21 F (.n 17596416 43 5 21 F E E) E) (.n 33554433 4 13 18 T E E)))))))
private def bstLRLR : BST := (.n 33882112 50 5 23 F (.n 33587266 148 23 23 T (.n 33555017 109 19 18 F (.n 33554504 22 19 21 F (.n 33554448 21 13 16 F (.n 33554441 16 19 22 T (.n 33554440 7 13 16 F (.n 33554435 33 19 18 T E E) E) (.n 33554443 88 19 22 T (.n 33554442 38 19 22 T E E) E)) (.n 33554497 16 19 19 T (.n 33554496 7 13 13 F (.n 33554449 47 19 22 F E E) E) (.n 33554498 38 19 19 T E E))) (.n 33554952 22 19 20 F (.n 33554561 47 19 19 F (.n 33554560 21 13 13 F (.n 33554505 49 19 21 F E E) E) (.n 33554945 16 19 18 T (.n 33554944 7 13 12 F E E) E)) (.n 33555009 49 19 18 F (.n 33555008 22 19 18 F (.n 33554953 49 19 20 F E E) E) (.n 33555016 51 19 18 F E E)))) (.n 33587201 19 11 22 T (.n 33558592 19 21 19 T (.n 33558530 35 15 18 T (.n 33558529 13 9 18 T (.n 33558528 4 3 18 T E E) E) (.n 33558537 42 21 22 T (.n 33558536 19 21 22 T E E) E)) (.n 33562625 35 9 18 T (.n 33562624 12 3 18 T (.n 33558593 42 21 19 T E E) E) (.n 33587200 7 3 16 F E E))) (.n 33587210 120 23 22 T (.n 33587208 22 9 16 T (.n 33587203 97 17 22 T (.n 33587202 44 11 22 T E E) E) (.n 33587209 56 23 22 T E E)) (.n 33587264 28 9 9 F (.n 33587217 131 15 16 T (.n 33587216 50 15 16 T E E) E) (.n 33587265 64 23 23 T E E))))) (.n 33624065 106 11 22 T (.n 33591361 149 17 21 T (.n 33591297 42 11 22 T (.n 33587328 71 15 11 F (.n 33587273 159 23 23 T (.n 33587272 69 15 11 F E E) E) (.n 33591296 16 5 22 T (.n 33587329 168 21 17 F E E) E)) (.n 33591305 121 17 22 T (.n 33591304 56 17 22 T (.n 33591298 96 11 22 T E E) E) (.n 33591360 64 17 21 T E E))) (.n 33619976 50 9 16 T (.n 33619968 21 3 16 F (.n 33595393 93 11 22 T (.n 33595392 38 5 22 T E E) E) (.n 33619970 108 11 22 T (.n 33619969 50 11 22 T E E) E)) (.n 33620033 167 23 23 T (.n 33620032 71 9 9 F (.n 33619977 132 15 16 T E E) E) (.n 33624064 47 5 22 F E E)))) (.n 33820673 42 11 19 T (.n 33816584 28 9 11 F (.n 33816576 7 3 13 F (.n 33652737 113 11 22 T (.n 33652736 48 5 22 F E E) E) (.n 33816578 44 11 19 T (.n 33816577 19 11 19 T E E) E)) (.n 33816641 56 23 19 T (.n 33816640 22 9 13 T (.n 33816585 64 23 21 T E E) E) (.n 33820672 16 5 19 T E E))) (.n 33849353 160 17 23 T (.n 33849346 141 11 21 T (.n 33849345 60 11 21 T (.n 33849344 22 5 21 F E E) E) (.n 33849352 69 9 11 F E E)) (.n 33853440 49 5 21 F (.n 33849409 160 17 21 T (.n 33849408 69 9 9 F E E) E) (.n 33853441 139 11 21 T E E)))))) (.n 134217745 15 19 16 F (.n 50368512 39 5 22 T (.n 50331712 17 13 13 F (.n 50331648 3 1 18 F (.n 34078721 50 11 19 T (.n 34078720 21 3 13 F (.n 33882113 144 11 23 F E E) E) (.n 34111489 144 11 21 F (.n 34111488 50 5 21 F E E) E)) (.n 50331656 17 13 16 F (.n 50331650 33 13 18 T (.n 50331649 11 13 18 T E E) E) (.n 50331657 39 19 22 T E E))) (.n 50364418 97 11 22 T (.n 50335745 34 9 18 T (.n 50335744 11 3 18 T (.n 50331713 39 19 19 T E E) E) (.n 50364417 43 11 22 T (.n 50364416 17 3 16 F E E) E)) (.n 50364480 65 9 9 F (.n 50364425 122 23 22 T (.n 50364424 52 9 16 T E E) E) (.n 50364481 150 23 23 T E E)))) (.n 67141633 95 11 22 T (.n 50626560 52 5 21 F (.n 50397185 107 11 22 T (.n 50397184 48 3 16 F (.n 50368513 94 11 22 T E E) E) (.n 50593793 43 11 19 T (.n 50593792 17 3 13 F E E) E)) (.n 67108865 32 13 18 T (.n 67108864 10 1 18 F (.n 50626561 140 11 21 T E E) E) (.n 67141632 40 3 16 F E E))) (.n 134217736 1 13 4 T (.n 134217731 17 19 16 F (.n 134217730 7 19 16 F (.n 134217729 2 13 22 F E E) E) (.n 134217732 40 19 16 F E E)) (.n 134217739 39 19 16 F (.n 134217738 16 19 16 F (.n 134217737 6 19 16 F E E) E) (.n 134217744 4 19 4 T E E))))) (.n 134217872 38 19 5 F (.n 134217795 43 19 17 F (.n 134217760 32 19 4 T (.n 134217752 11 19 4 T (.n 134217747 89 19 16 F (.n 134217746 38 19 16 F E E) E) (.n 134217754 88 19 16 F (.n 134217753 37 19 16 F E E) E)) (.n 134217793 8 19 11 F (.n 134217792 2 13 3 F (.n 134217761 87 19 16 F E E) E) (.n 134217794 19 19 17 F E E))) (.n 134217856 7 19 5 F (.n 134217802 42 19 17 F (.n 134217801 18 19 11 F (.n 134217800 6 19 5 F E E) E) (.n 134217809 41 19 11 F (.n 134217808 15 19 5 F E E) E)) (.n 134217864 16 19 5 F (.n 134217858 44 19 11 F (.n 134217857 19 19 11 F E E) E) (.n 134217865 42 19 11 F E E)))) (.n 134221840 19 17 16 T (.n 134221826 19 15 22 T (.n 134217921 43 19 11 F (.n 134217920 17 19 5 F (.n 134217873 93 19 11 F E E) E) (.n 134221825 8 9 22 T (.n 134221824 2 3 22 F E E) E)) (.n 134221833 24 21 22 T (.n 134221832 8 11 16 T (.n 134221827 43 15 22 T E E) E) (.n 134221834 54 21 22 T E E))) (.n 134221890 62 21 23 F (.n 134221888 9 9 15 F (.n 134221842 129 21 22 T (.n 134221841 54 23 16 T E E) E) (.n 134221889 27 21 23 F E E)) (.n 134221952 28 21 23 F (.n 134221897 63 21 23 F (.n 134221896 27 23 17 F E E) E) (.n 134221953 64 21 23 F E E)))))))
private def bstLRL : BST := .n 33554434 12 13 18 T bstLRLL bstLRLR
private def bstLRRL : BST := (.n 134283274 106 23 16 T (.n 134250632 49 21 5 T (.n 134250504 5 9 4 T (.n 134225928 22 11 16 T (.n 134222408 66 23 16 F (.n 134222345 63 21 22 F (.n 134222344 27 23 16 F (.n 134222337 27 21 22 F E E) E) (.n 134222401 66 21 22 F (.n 134222400 29 21 22 F E E) E)) (.n 134225921 19 9 22 T (.n 134225920 7 5 16 F (.n 134222409 153 21 22 F E E) E) (.n 134225922 44 9 22 T E E))) (.n 134250496 1 3 4 T (.n 134225985 64 21 23 T (.n 134225984 28 11 9 F (.n 134225929 56 21 22 T E E) E) (.n 134230017 43 9 22 T (.n 134230016 17 5 16 F E E) E)) (.n 134250499 52 21 16 T (.n 134250498 22 21 16 T (.n 134250497 8 21 16 T E E) E) (.n 134250500 115 21 16 T E E)))) (.n 134250562 60 21 17 F (.n 134250514 105 21 16 T (.n 134250507 112 21 16 T (.n 134250506 49 21 16 T (.n 134250505 18 21 16 T E E) E) (.n 134250513 41 21 16 T (.n 134250512 13 21 4 T E E) E)) (.n 134250560 8 21 5 T (.n 134250521 92 21 16 T (.n 134250520 34 21 4 T E E) E) (.n 134250561 26 21 11 F E E))) (.n 134250576 41 21 5 T (.n 134250569 59 21 11 F (.n 134250568 18 21 5 T (.n 134250563 140 21 17 F E E) E) (.n 134250570 139 21 17 F E E)) (.n 134250625 60 21 11 F (.n 134250624 22 21 5 T (.n 134250577 138 21 11 F E E) E) (.n 134250626 141 21 11 F E E))))) (.n 134254657 68 23 17 F (.n 134251081 142 21 4 F (.n 134251016 18 21 4 T (.n 134250689 140 21 11 F (.n 134250688 52 21 5 T (.n 134250633 139 21 11 F E E) E) (.n 134251009 26 21 10 F (.n 134251008 8 21 4 T E E) E)) (.n 134251073 61 21 4 F (.n 134251072 26 21 4 F (.n 134251017 59 21 10 F E E) E) (.n 134251080 59 21 4 F E E))) (.n 134254601 55 17 16 T (.n 134254594 56 11 22 T (.n 134254593 24 11 22 T (.n 134254592 6 5 16 F E E) E) (.n 134254600 18 11 16 T (.n 134254595 122 11 22 T E E) E)) (.n 134254609 119 23 16 T (.n 134254608 42 17 16 T (.n 134254602 130 23 16 T E E) E) (.n 134254656 27 17 11 F E E)))) (.n 134258752 64 17 11 F (.n 134258688 16 5 16 F (.n 134254665 157 23 17 F (.n 134254664 63 17 11 T (.n 134254658 158 23 17 F E E) E) (.n 134254721 160 23 17 F (.n 134254720 69 23 17 F E E) E)) (.n 134258696 49 11 16 T (.n 134258690 120 11 22 T (.n 134258689 54 11 22 T E E) E) (.n 134258697 130 17 16 T E E))) (.n 134283265 19 23 16 T (.n 134262785 118 11 22 T (.n 134262784 39 5 16 F (.n 134258753 173 23 17 F E E) E) (.n 134283264 4 5 4 T E E)) (.n 134283272 13 11 4 T (.n 134283267 113 23 16 T (.n 134283266 50 23 16 T E E) E) (.n 134283273 42 23 16 T E E)))))) (.n 134479945 63 21 9 F (.n 134316040 34 11 4 T (.n 134287361 54 17 16 T (.n 134283336 42 23 5 T (.n 134283328 19 23 5 T (.n 134283281 93 23 16 T (.n 134283280 35 17 4 T E E) E) (.n 134283330 144 23 17 F (.n 134283329 60 23 11 T E E) E)) (.n 134283393 144 23 11 F (.n 134283392 50 23 5 T (.n 134283337 139 23 11 T E E) E) (.n 134287360 15 5 16 F E E))) (.n 134291456 38 5 16 F (.n 134287369 119 17 16 T (.n 134287368 41 11 16 T (.n 134287362 131 23 16 T E E) E) (.n 134287425 158 23 17 T (.n 134287424 62 17 11 F E E) E)) (.n 134316033 43 23 16 T (.n 134316032 11 5 4 T (.n 134291457 129 11 22 T E E) E) (.n 134316034 107 23 16 T E E)))) (.n 134479875 65 21 9 F (.n 134348800 32 5 4 T (.n 134316097 140 23 11 T (.n 134316096 43 23 5 T (.n 134316041 94 23 16 T E E) E) (.n 134320129 118 17 16 T (.n 134320128 37 5 16 F E E) E)) (.n 134479873 9 9 21 F (.n 134479872 2 3 3 F (.n 134348801 95 23 16 T E E) E) (.n 134479874 28 21 9 F E E))) (.n 134479889 62 23 11 F (.n 134479882 64 23 11 F (.n 134479881 27 23 11 F (.n 134479880 8 11 5 T E E) E) (.n 134479888 19 17 5 T E E)) (.n 134479938 64 21 9 F (.n 134479937 27 21 9 F (.n 134479936 8 9 3 T E E) E) (.n 134479944 24 21 3 T E E))))) (.n 134512642 69 23 11 F (.n 134483968 8 5 11 F (.n 134480393 66 23 5 F (.n 134480384 9 9 0 F (.n 134480001 62 21 9 F (.n 134480000 19 15 3 T E E) E) (.n 134480392 27 23 5 F (.n 134480385 29 21 3 F E E) E)) (.n 134480456 63 21 3 F (.n 134480449 66 21 3 F (.n 134480448 27 21 3 F E E) E) (.n 134480457 153 21 3 F E E))) (.n 134484033 73 17 11 F (.n 134483976 26 11 11 F (.n 134483970 64 11 23 T (.n 134483969 27 11 23 F E E) E) (.n 134484032 27 11 9 F (.n 134483977 68 17 17 F E E) E)) (.n 134512640 6 5 5 F (.n 134488065 62 11 23 F (.n 134488064 19 5 17 F E E) E) (.n 134512641 27 17 17 F E E)))) (.n 134512713 157 23 11 F (.n 134512657 147 23 11 T (.n 134512649 63 17 17 T (.n 134512648 18 11 5 T (.n 134512643 161 23 11 F E E) E) (.n 134512656 42 17 5 T (.n 134512650 159 23 11 F E E) E)) (.n 134512706 160 23 11 F (.n 134512705 68 23 11 F (.n 134512704 24 11 3 T E E) E) (.n 134512712 55 17 5 T E E))) (.n 134516738 159 11 23 T (.n 134516736 18 5 11 F (.n 134512769 158 23 11 F (.n 134512768 56 11 3 T E E) E) (.n 134516737 63 11 23 F E E)) (.n 134516800 63 11 9 F (.n 134516745 157 17 17 F (.n 134516744 59 11 11 F E E) E) (.n 134516801 176 17 11 F E E)))))))
private def bstLRRR : BST := (.n 151027841 160 21 17 F (.n 150994954 53 19 22 F (.n 134774784 16 5 5 F (.n 134578176 37 5 5 F (.n 134545417 147 17 17 T (.n 134545409 62 17 17 F (.n 134545408 15 5 5 F (.n 134520833 147 11 23 F E E) E) (.n 134545416 41 11 5 T (.n 134545410 165 23 11 F E E) E)) (.n 134549504 41 5 11 F (.n 134545473 158 23 11 T (.n 134545472 54 17 5 T E E) E) (.n 134549505 147 17 17 F E E))) (.n 134742025 69 17 17 F (.n 134742017 28 11 23 F (.n 134742016 7 5 5 F (.n 134578177 146 17 17 F E E) E) (.n 134742024 22 11 5 T (.n 134742018 71 17 17 F E E) E)) (.n 134746112 19 5 11 F (.n 134742081 64 21 9 T (.n 134742080 19 9 3 T E E) E) (.n 134746113 64 11 23 F E E)))) (.n 135004160 17 5 5 F (.n 134774849 173 23 11 F (.n 134774792 49 11 5 T (.n 134774786 167 17 17 F (.n 134774785 64 17 17 F E E) E) (.n 134774848 54 11 3 T (.n 134774793 159 17 17 F E E) E)) (.n 134807552 38 5 5 F (.n 134778881 149 11 23 F (.n 134778880 42 5 11 F E E) E) (.n 134807553 148 17 17 F E E))) (.n 150994945 6 13 22 F (.n 135036929 150 17 17 F (.n 135036928 39 5 5 F (.n 135004161 65 11 23 F E E) E) (.n 150994944 1 1 16 F E E)) (.n 150994952 6 13 16 F (.n 150994947 39 13 22 T (.n 150994946 16 13 22 T E E) E) (.n 150994953 23 13 16 F E E))))) (.n 150999048 24 9 16 T (.n 150995456 8 13 8 F (.n 150995010 54 19 23 F (.n 150994962 117 19 16 F (.n 150994961 53 19 16 F (.n 150994960 16 13 16 T E E) E) (.n 150995009 24 13 21 F (.n 150995008 8 13 9 F E E) E)) (.n 150995072 22 13 9 F (.n 150995017 55 19 17 F (.n 150995016 24 13 11 F E E) E) (.n 150995073 56 19 23 F E E))) (.n 150995528 57 19 16 F (.n 150995465 55 19 16 F (.n 150995464 24 13 10 F (.n 150995457 24 13 20 F E E) E) (.n 150995521 57 19 22 F (.n 150995520 25 13 0 F E E) E)) (.n 150999041 18 9 22 T (.n 150999040 6 3 22 F (.n 150995529 124 19 16 F E E) E) (.n 150999042 42 15 22 T E E)))) (.n 151027721 55 15 16 T (.n 151027712 6 3 16 F (.n 150999105 63 15 21 T (.n 150999104 27 15 21 F (.n 150999049 55 15 22 T E E) E) (.n 151003137 42 9 22 T (.n 151003136 16 3 22 T E E) E)) (.n 151027715 122 9 22 T (.n 151027714 56 9 22 T (.n 151027713 24 9 22 T E E) E) (.n 151027720 18 9 16 T E E))) (.n 151027777 68 21 17 F (.n 151027729 119 21 16 T (.n 151027728 42 15 16 T (.n 151027722 130 21 16 T E E) E) (.n 151027776 27 15 11 F E E)) (.n 151027785 157 21 17 F (.n 151027784 63 15 11 T (.n 151027778 158 21 17 F E E) E) (.n 151027840 69 21 17 F E E)))))) (.n 151552000 56 5 17 F (.n 151257089 27 9 21 F (.n 151060481 56 15 16 T (.n 151031872 73 9 9 F (.n 151031810 121 9 22 T (.n 151031809 55 9 22 T (.n 151031808 23 3 16 F E E) E) (.n 151031817 136 9 16 T (.n 151031816 55 9 16 T E E) E)) (.n 151035905 119 11 22 T (.n 151035904 53 5 22 F (.n 151031873 176 21 23 T E E) E) (.n 151060480 16 3 16 T E E))) (.n 151064576 53 5 16 F (.n 151060489 121 15 16 T (.n 151060488 42 9 16 T (.n 151060482 132 11 22 T E E) E) (.n 151060545 160 21 17 T (.n 151060544 64 15 11 T E E) E)) (.n 151093249 122 15 16 T (.n 151093248 39 3 16 T (.n 151064577 130 11 22 T E E) E) (.n 151257088 8 3 9 F E E)))) (.n 151289864 63 9 11 T (.n 151261184 24 3 21 F (.n 151257097 73 15 9 F (.n 151257096 27 9 11 F (.n 151257090 64 9 21 T E E) E) (.n 151257153 68 15 15 F (.n 151257152 26 9 9 F E E) E)) (.n 151289857 68 11 23 F (.n 151289856 24 3 11 F (.n 151261185 63 9 21 T E E) E) (.n 151289858 160 11 23 T E E))) (.n 151293953 157 11 23 F (.n 151289921 188 9 15 F (.n 151289920 68 9 9 F (.n 151289865 176 11 17 T E E) E) (.n 151293952 55 5 17 F E E)) (.n 151519232 22 3 9 F (.n 151322625 158 11 23 F (.n 151322624 54 5 17 F E E) E) (.n 151519233 69 11 23 F E E))))) (.n 168034304 19 3 15 F (.n 167804928 16 3 16 F (.n 167772169 53 13 22 F (.n 167772161 15 13 22 F (.n 167772160 4 1 22 F (.n 151552001 160 11 23 F E E) E) (.n 167772168 16 13 16 F (.n 167772162 38 13 22 T E E) E)) (.n 167776256 15 3 22 F (.n 167772225 54 13 21 F (.n 167772224 19 13 15 F E E) E) (.n 167776257 41 9 22 T E E))) (.n 167804993 173 21 17 F (.n 167804936 49 9 16 T (.n 167804930 120 9 22 T (.n 167804929 54 9 22 T E E) E) (.n 167804992 64 15 11 F (.n 167804937 130 15 16 T E E) E)) (.n 167837696 47 3 16 F (.n 167809025 119 9 22 T (.n 167809024 53 3 22 F E E) E) (.n 167837697 131 11 22 T E E)))) (.n 268435459 48 19 16 F (.n 184582144 39 3 16 F (.n 168067073 158 11 23 T (.n 168067072 56 3 11 F (.n 168034305 62 9 21 F E E) E) (.n 184549377 37 13 22 F (.n 184549376 11 1 22 F E E) E)) (.n 268435457 7 13 22 F (.n 268435456 0 1 4 F (.n 184582145 118 9 22 T E E) E) (.n 268435458 21 13 22 F E E))) (.n 268435473 38 19 16 T (.n 268435466 47 19 16 F (.n 268435465 16 19 16 T (.n 268435464 4 13 4 T E E) E) (.n 268435472 12 13 4 T E E)) (.n 268435520 7 13 3 F (.n 268435481 88 19 16 T (.n 268435480 33 19 4 T E E) E) (.n 268435521 22 19 11 F E E)))))))
private def bstLRR : BST := .n 134520832 42 5 17 F bstLRRL bstLRRR
private def bstLR : BST := .n 134222336 9 9 14 F bstLRL bstLRR
private def bstL : BST := .n 16810065 147 21 17 F bstLL bstLR
private def bstRLLL : BST := (.n 285212681 53 13 16 F (.n 268472384 64 17 11 T (.n 268468224 4 3 4 T (.n 268436040 49 19 4 F (.n 268435969 22 19 10 F (.n 268435584 21 13 3 F (.n 268435529 49 19 11 F (.n 268435528 16 19 5 T E E) E) (.n 268435968 7 13 2 F (.n 268435585 50 19 11 F E E) E)) (.n 268436032 22 19 4 F (.n 268435977 49 19 10 F (.n 268435976 16 19 4 T E E) E) (.n 268436033 51 19 4 F E E))) (.n 268439561 56 23 16 T (.n 268439553 22 9 22 T (.n 268439552 7 3 22 F (.n 268436041 109 19 4 F E E) E) (.n 268439560 19 11 16 T (.n 268439554 50 15 22 T E E) E)) (.n 268443648 21 3 22 F (.n 268439617 69 15 21 F (.n 268439616 28 9 15 F E E) E) (.n 268443649 50 9 22 T E E)))) (.n 268468290 144 21 17 F (.n 268468234 106 21 16 T (.n 268468227 113 21 16 T (.n 268468226 50 21 16 T (.n 268468225 19 21 16 T E E) E) (.n 268468233 42 21 16 T (.n 268468232 13 9 4 T E E) E)) (.n 268468288 19 21 5 T (.n 268468241 93 21 16 T (.n 268468240 35 15 4 T E E) E) (.n 268468289 60 21 11 T E E))) (.n 268472320 16 5 16 T (.n 268468352 50 21 5 T (.n 268468297 139 21 11 T (.n 268468296 42 21 5 T E E) E) (.n 268468353 144 21 11 F E E)) (.n 268472328 42 11 16 T (.n 268472322 132 9 22 T (.n 268472321 56 17 16 T E E) E) (.n 268472329 121 17 16 T E E))))) (.n 268701696 22 5 11 F (.n 268505088 38 5 16 T (.n 268500994 108 21 16 T (.n 268476417 131 9 22 T (.n 268476416 47 5 16 F (.n 268472385 160 23 17 T E E) E) (.n 268500993 44 21 16 T (.n 268500992 12 3 4 T E E) E)) (.n 268501056 44 21 5 T (.n 268501001 96 21 16 T (.n 268501000 35 9 4 T E E) E) (.n 268501057 141 21 11 T E E))) (.n 268697602 71 15 15 F (.n 268533761 97 23 16 T (.n 268533760 33 5 4 T (.n 268505089 120 17 16 T E E) E) (.n 268697601 28 9 21 F (.n 268697600 7 3 3 F E E) E)) (.n 268697664 22 9 3 T (.n 268697609 64 23 11 T (.n 268697608 19 11 5 T E E) E) (.n 268697665 69 15 15 F E E)))) (.n 268763136 38 5 5 T (.n 268730377 149 17 17 T (.n 268730369 64 17 17 T (.n 268730368 16 5 5 T (.n 268701697 69 9 21 F E E) E) (.n 268730376 42 11 5 T (.n 268730370 167 17 17 T E E) E)) (.n 268734464 49 5 11 F (.n 268730433 160 23 11 T (.n 268730432 56 17 5 T E E) E) (.n 268734465 159 17 17 T E E))) (.n 268992513 168 11 23 F (.n 268959745 71 9 21 F (.n 268959744 21 3 3 F (.n 268763137 148 17 17 T E E) E) (.n 268992512 47 5 5 F E E)) (.n 285212674 47 13 22 F (.n 285212673 16 13 22 F (.n 285212672 4 1 16 F E E) E) (.n 285212680 15 13 16 F E E)))))) (.n 402718721 97 21 16 T (.n 302022656 38 3 16 F (.n 285245505 158 21 17 T (.n 285245441 54 15 16 T (.n 285216768 16 3 22 F (.n 285212737 56 13 21 F (.n 285212736 19 13 9 F E E) E) (.n 285245440 15 3 16 F (.n 285216769 49 9 22 T E E) E)) (.n 285245449 119 15 16 T (.n 285245448 41 9 16 T (.n 285245442 131 21 16 T E E) E) (.n 285245504 62 15 11 F E E))) (.n 285474817 64 9 21 F (.n 285278208 38 3 16 T (.n 285249537 130 9 22 T (.n 285249536 53 3 16 F E E) E) (.n 285474816 19 3 9 F (.n 285278209 120 15 16 T E E) E)) (.n 301989888 12 1 16 F (.n 285507585 173 11 23 F (.n 285507584 54 3 11 F E E) E) (.n 301989889 38 13 22 F E E)))) (.n 402685952 11 3 4 T (.n 402653193 39 19 16 T (.n 402653185 17 13 22 F (.n 402653184 3 1 4 F (.n 302022657 129 9 22 T E E) E) (.n 402653192 11 13 4 T (.n 402653186 48 13 22 F E E) E)) (.n 402657280 17 3 22 F (.n 402653249 52 19 11 F (.n 402653248 17 13 3 F E E) E) (.n 402657281 52 9 22 T E E))) (.n 402686016 43 21 5 T (.n 402685960 34 9 4 T (.n 402685954 107 21 16 T (.n 402685953 43 21 16 T E E) E) (.n 402685961 94 21 16 T E E)) (.n 402690049 122 17 16 T (.n 402690048 39 5 16 T (.n 402686017 140 21 11 T E E) E) (.n 402718720 33 3 4 T E E))))) (.n 1073741841 19 19 9 F (.n 536903680 32 3 4 T (.n 419430401 39 13 22 F (.n 402948096 39 5 5 T (.n 402915329 65 9 21 F (.n 402915328 17 3 3 F E E) E) (.n 419430400 11 1 16 F (.n 402948097 150 17 17 T E E) E)) (.n 536870912 10 1 4 F (.n 419463169 118 15 16 T (.n 419463168 37 3 16 F E E) E) (.n 536870913 40 13 22 F E E))) (.n 1073741832 2 13 5 F (.n 1073741826 7 19 13 F (.n 1073741825 2 13 19 F (.n 536903681 95 21 16 T E E) E) (.n 1073741828 40 19 13 F (.n 1073741827 17 19 13 F E E) E)) (.n 1073741835 43 19 15 F (.n 1073741834 19 19 15 F (.n 1073741833 8 19 9 F E E) E) (.n 1073741840 7 19 3 F E E)))) (.n 1073741904 16 19 3 F (.n 1073741890 16 19 13 F (.n 1073741849 43 19 9 F (.n 1073741848 17 19 3 F (.n 1073741842 44 19 9 F E E) E) (.n 1073741889 6 19 13 F (.n 1073741888 1 13 1 T E E) E)) (.n 1073741897 18 19 9 F (.n 1073741896 6 19 3 F (.n 1073741891 39 19 13 F E E) E) (.n 1073741898 42 19 15 F E E))) (.n 1073741960 15 19 3 F (.n 1073741953 15 19 13 F (.n 1073741952 4 19 1 T (.n 1073741905 42 19 9 F E E) E) (.n 1073741954 38 19 13 F E E)) (.n 1073742017 37 19 13 F (.n 1073742016 11 19 1 T (.n 1073741961 41 19 9 F E E) E) (.n 1073745920 2 3 19 F E E)))))))
private def bstRLLR : BST := (.n 1073782784 19 5 15 F (.n 1073774610 148 21 11 F (.n 1073746505 153 21 19 F (.n 1073745992 27 23 15 F (.n 1073745936 28 21 21 F (.n 1073745928 9 9 17 F (.n 1073745923 43 15 19 T (.n 1073745922 19 15 19 T E E) E) (.n 1073745930 62 21 21 F (.n 1073745929 27 21 21 F E E) E)) (.n 1073745985 24 21 19 T (.n 1073745984 8 11 13 T (.n 1073745937 64 21 21 F E E) E) (.n 1073745986 54 21 19 T E E))) (.n 1073746440 29 21 19 F (.n 1073746049 54 23 13 T (.n 1073746048 19 17 13 T (.n 1073745993 63 21 21 F E E) E) (.n 1073746433 27 21 19 F (.n 1073746432 9 9 12 F E E) E)) (.n 1073746497 63 21 19 F (.n 1073746496 27 23 13 F (.n 1073746441 66 21 19 F E E) E) (.n 1073746504 66 23 13 F E E)))) (.n 1073774593 9 9 23 F (.n 1073750080 22 11 13 T (.n 1073750018 44 9 19 T (.n 1073750017 19 9 19 T (.n 1073750016 7 5 13 F E E) E) (.n 1073750025 64 21 21 T (.n 1073750024 28 11 11 F E E) E)) (.n 1073754113 43 9 19 T (.n 1073754112 17 5 13 F (.n 1073750081 56 21 19 T E E) E) (.n 1073774592 2 3 5 F E E))) (.n 1073774601 27 21 11 F (.n 1073774596 151 21 11 F (.n 1073774595 65 21 11 F (.n 1073774594 28 21 11 F E E) E) (.n 1073774600 8 9 5 T E E)) (.n 1073774608 19 15 5 T (.n 1073774603 150 21 11 F (.n 1073774602 64 21 11 F E E) E) (.n 1073774609 62 21 11 F E E))))) (.n 1073775113 66 21 5 F (.n 1073774673 147 21 11 F (.n 1073774659 150 23 9 F (.n 1073774656 8 11 3 T (.n 1073774617 146 21 11 F (.n 1073774616 43 15 5 T E E) E) (.n 1073774658 64 23 9 F (.n 1073774657 27 23 9 F E E) E)) (.n 1073774666 149 21 11 F (.n 1073774665 63 21 11 F (.n 1073774664 24 21 5 T E E) E) (.n 1073774672 54 21 5 T E E))) (.n 1073774784 43 17 3 T (.n 1073774722 148 23 9 F (.n 1073774721 62 23 9 F (.n 1073774720 19 17 3 T E E) E) (.n 1073774729 147 23 9 F (.n 1073774728 54 23 3 T E E) E)) (.n 1073775105 29 21 5 F (.n 1073775104 9 9 2 F (.n 1073774785 146 23 9 F E E) E) (.n 1073775112 27 21 5 F E E)))) (.n 1073778698 177 23 15 F (.n 1073778689 27 11 21 F (.n 1073775176 63 21 5 F (.n 1073775169 66 23 3 F (.n 1073775168 27 23 3 F E E) E) (.n 1073778688 8 5 9 F (.n 1073775177 153 21 5 F E E) E)) (.n 1073778696 27 11 11 F (.n 1073778691 150 11 21 T (.n 1073778690 64 11 21 T E E) E) (.n 1073778697 73 17 9 F E E))) (.n 1073778754 173 17 15 F (.n 1073778752 26 11 9 F (.n 1073778705 177 23 9 F (.n 1073778704 64 11 11 T E E) E) (.n 1073778753 68 17 15 F E E)) (.n 1073778816 60 17 9 T (.n 1073778761 176 23 9 F (.n 1073778760 68 17 9 F E E) E) (.n 1073778817 158 17 15 T E E)))))) (.n 1073872896 40 5 3 F (.n 1073807433 159 21 11 T (.n 1073807362 71 17 15 F (.n 1073782849 158 17 15 F (.n 1073782792 64 11 11 F (.n 1073782786 148 11 21 T (.n 1073782785 62 11 21 F E E) E) (.n 1073782848 60 11 15 F (.n 1073782793 177 17 15 F E E) E)) (.n 1073807360 7 5 3 F (.n 1073786881 146 11 21 F (.n 1073786880 43 5 15 F E E) E) (.n 1073807361 28 11 21 F E E))) (.n 1073807377 148 21 11 T (.n 1073807369 64 21 11 T (.n 1073807368 19 9 5 T (.n 1073807363 169 23 9 F E E) E) (.n 1073807376 44 9 5 T (.n 1073807370 168 23 9 F E E) E)) (.n 1073807426 167 23 9 F (.n 1073807425 69 17 15 F (.n 1073807424 22 11 3 T E E) E) (.n 1073807432 56 21 5 T E E)))) (.n 1073815553 148 11 21 F (.n 1073811464 62 11 11 F (.n 1073811456 19 5 9 F (.n 1073807489 165 17 15 F (.n 1073807488 50 17 3 T E E) E) (.n 1073811458 168 17 15 F (.n 1073811457 64 11 21 F E E) E)) (.n 1073811521 160 17 15 F (.n 1073811520 60 11 9 F (.n 1073811465 177 17 9 F E E) E) (.n 1073815552 44 5 9 F E E))) (.n 1073840137 150 21 11 T (.n 1073840130 169 17 15 F (.n 1073840129 65 11 21 F (.n 1073840128 17 5 3 F E E) E) (.n 1073840136 43 9 5 T E E)) (.n 1073844224 43 5 9 F (.n 1073840193 161 17 15 F (.n 1073840192 52 11 3 T E E) E) (.n 1073844225 150 11 21 F E E))))) (.n 1074004544 18 21 1 T (.n 1074004032 5 9 1 T (.n 1074003976 8 21 3 T (.n 1074003969 8 21 13 T (.n 1074003968 1 3 1 T (.n 1073872897 151 11 21 F E E) E) (.n 1074003971 52 21 13 T (.n 1074003970 22 21 13 T E E) E)) (.n 1074003984 22 21 3 T (.n 1074003978 60 21 15 F (.n 1074003977 26 21 9 F E E) E) (.n 1074003985 60 21 9 F E E))) (.n 1074004097 41 21 13 T (.n 1074004040 18 21 3 T (.n 1074004034 49 21 13 T (.n 1074004033 18 21 13 T E E) E) (.n 1074004096 13 21 1 T (.n 1074004041 59 21 9 F E E) E)) (.n 1074004488 26 21 1 F (.n 1074004481 26 21 7 F (.n 1074004480 8 21 1 T E E) E) (.n 1074004489 61 21 1 F E E)))) (.n 1074012160 16 5 13 F (.n 1074008066 56 11 19 T (.n 1074004553 142 21 1 F (.n 1074004552 59 21 1 F (.n 1074004545 59 21 7 F E E) E) (.n 1074008065 24 11 19 T (.n 1074008064 6 5 13 F E E) E)) (.n 1074008128 18 11 13 T (.n 1074008073 68 23 15 F (.n 1074008072 27 17 9 F E E) E) (.n 1074008129 55 17 13 T E E))) (.n 1074036739 161 23 9 F (.n 1074036737 27 17 15 F (.n 1074036736 6 5 3 F (.n 1074012161 54 11 19 T E E) E) (.n 1074036738 69 23 9 F E E)) (.n 1074036746 160 23 9 F (.n 1074036745 68 23 9 F (.n 1074036744 24 11 5 T E E) E) (.n 1074036752 56 11 5 T E E)))))))
private def bstRLL : BST := .n 1073745921 8 9 19 T bstRLLL bstRLLR
private def bstRLRL : BST := (.n 1090551809 27 9 23 F (.n 1074298945 147 17 15 T (.n 1074069568 49 11 3 T (.n 1074040840 63 11 11 F (.n 1074036864 42 17 3 T (.n 1074036802 159 23 9 F (.n 1074036801 63 17 15 T (.n 1074036800 18 11 3 T E E) E) (.n 1074036809 157 23 9 F (.n 1074036808 55 17 3 T E E) E)) (.n 1074040833 63 11 21 F (.n 1074040832 18 5 9 F (.n 1074036865 147 23 9 T E E) E) (.n 1074040834 159 11 21 T E E))) (.n 1074069504 16 5 3 F (.n 1074040897 157 17 15 F (.n 1074040896 59 11 9 F (.n 1074040841 176 17 9 F E E) E) (.n 1074044929 147 11 21 F (.n 1074044928 42 5 15 F E E) E)) (.n 1074069512 54 11 5 T (.n 1074069506 167 17 15 F (.n 1074069505 64 17 15 F E E) E) (.n 1074069513 173 23 9 F E E)))) (.n 1074266176 13 11 1 T (.n 1074266112 4 5 1 T (.n 1074073601 149 11 21 F (.n 1074073600 42 5 9 F (.n 1074069569 159 17 15 F E E) E) (.n 1074102273 150 17 15 F (.n 1074102272 39 5 3 F E E) E)) (.n 1074266120 19 23 3 T (.n 1074266114 50 23 13 T (.n 1074266113 19 23 13 T E E) E) (.n 1074266121 60 23 9 T E E))) (.n 1074298881 62 17 15 F (.n 1074270209 54 17 13 T (.n 1074270208 15 5 13 F (.n 1074266177 42 23 13 T E E) E) (.n 1074298880 15 5 3 F E E)) (.n 1074298889 158 23 9 T (.n 1074298888 54 17 3 T (.n 1074298882 165 23 9 F E E) E) (.n 1074298944 41 11 3 T E E))))) (.n 1090519113 55 19 15 F (.n 1090519042 16 13 19 T (.n 1074528257 43 23 13 T (.n 1074331648 38 5 3 F (.n 1074302977 147 17 15 F (.n 1074302976 41 5 9 F E E) E) (.n 1074528256 11 5 1 T (.n 1074331649 148 17 15 F E E) E)) (.n 1090519040 1 1 13 F (.n 1074561025 146 17 15 F (.n 1074561024 37 5 3 F E E) E) (.n 1090519041 6 13 19 F E E))) (.n 1090519057 56 19 21 F (.n 1090519049 24 13 23 F (.n 1090519048 8 13 11 F (.n 1090519043 39 13 19 T E E) E) (.n 1090519056 22 13 11 F (.n 1090519050 54 19 21 F E E) E)) (.n 1090519106 53 19 19 F (.n 1090519105 23 13 13 F (.n 1090519104 6 13 13 F E E) E) (.n 1090519112 24 13 9 F E E)))) (.n 1090523136 6 3 19 F (.n 1090519561 57 19 19 F (.n 1090519552 8 13 6 F (.n 1090519169 53 19 13 F (.n 1090519168 16 13 13 T E E) E) (.n 1090519560 25 13 2 F (.n 1090519553 24 13 18 F E E) E)) (.n 1090519624 57 19 13 F (.n 1090519617 55 19 13 F (.n 1090519616 24 13 7 F E E) E) (.n 1090519625 124 19 13 F E E))) (.n 1090523200 24 9 13 T (.n 1090523144 27 15 23 F (.n 1090523138 42 15 19 T (.n 1090523137 18 9 19 T E E) E) (.n 1090523145 63 15 23 T E E)) (.n 1090527233 42 9 19 T (.n 1090527232 16 3 19 T (.n 1090523201 55 15 19 T E E) E) (.n 1090551808 8 3 11 F E E)))))) (.n 1090785281 55 9 19 T (.n 1090560000 54 5 21 F (.n 1090551880 68 15 11 F (.n 1090551824 60 15 11 T (.n 1090551816 26 9 11 F (.n 1090551811 150 9 23 T (.n 1090551810 64 9 23 T E E) E) (.n 1090551818 173 15 17 F (.n 1090551817 68 15 17 F E E) E)) (.n 1090551873 73 15 11 F (.n 1090551872 27 9 9 F (.n 1090551825 158 15 17 T E E) E) (.n 1090551874 177 21 17 F E E))) (.n 1090555906 149 9 23 T (.n 1090551937 177 21 11 F (.n 1090551936 64 9 9 T (.n 1090551881 176 21 11 F E E) E) (.n 1090555905 63 9 23 T (.n 1090555904 24 3 23 F E E) E)) (.n 1090555968 68 11 15 F (.n 1090555913 176 9 23 T (.n 1090555912 68 9 17 F E E) E) (.n 1090555969 176 11 21 T E E)))) (.n 1090617344 52 3 11 F (.n 1090584585 160 15 17 T (.n 1090584577 69 11 21 F (.n 1090584576 22 3 11 F (.n 1090560001 147 11 21 T E E) E) (.n 1090584584 60 9 11 T (.n 1090584578 167 9 23 T E E) E)) (.n 1090588672 56 5 21 F (.n 1090584641 185 15 11 F (.n 1090584640 69 11 15 F E E) E) (.n 1090588673 159 11 21 F E E))) (.n 1090781192 27 15 9 F (.n 1090781185 24 9 19 T (.n 1090781184 6 3 13 F (.n 1090617345 161 11 21 F E E) E) (.n 1090781186 56 9 19 T E E)) (.n 1090781249 55 15 13 T (.n 1090781248 18 9 13 T (.n 1090781193 68 21 15 F E E) E) (.n 1090785280 23 3 13 F E E))))) (.n 1107296321 53 13 19 F (.n 1090846721 160 11 21 F (.n 1090814016 63 9 9 T (.n 1090813954 160 11 21 T (.n 1090813953 68 11 21 F (.n 1090813952 24 3 9 F E E) E) (.n 1090813961 188 9 17 F (.n 1090813960 68 9 11 F E E) E)) (.n 1090818049 157 11 21 F (.n 1090818048 55 5 15 F (.n 1090814017 176 11 15 T E E) E) (.n 1090846720 56 5 15 F E E))) (.n 1107296257 15 13 19 F (.n 1091076096 54 5 15 F (.n 1091043329 56 15 13 T (.n 1091043328 16 3 13 T E E) E) (.n 1107296256 4 1 19 F (.n 1091076097 158 11 21 F E E) E)) (.n 1107296265 54 13 23 F (.n 1107296264 19 13 17 F (.n 1107296258 38 13 19 T E E) E) (.n 1107296320 16 13 13 F E E)))) (.n 1107333121 147 9 23 T (.n 1107329032 60 9 17 F (.n 1107329024 19 3 17 F (.n 1107300353 41 9 19 T (.n 1107300352 15 3 19 F E E) E) (.n 1107329026 148 9 23 T (.n 1107329025 62 9 23 F E E) E)) (.n 1107329089 177 15 17 F (.n 1107329088 64 9 9 F (.n 1107329033 158 15 17 F E E) E) (.n 1107333120 54 3 23 F E E))) (.n 1107591168 56 3 9 F (.n 1107558400 16 3 13 F (.n 1107361793 165 11 21 F (.n 1107361792 50 3 17 F E E) E) (.n 1107558401 54 9 19 T E E)) (.n 1124073473 37 13 19 F (.n 1124073472 11 1 19 F (.n 1107591169 158 11 21 T E E) E) (.n 1124106240 43 3 17 F E E)))))))
private def bstRLRR : BST := (.n 1208258560 55 5 9 F (.n 1207992384 24 9 3 T (.n 1207960129 57 19 3 F (.n 1207959617 24 13 15 F (.n 1207959561 24 13 17 F (.n 1207959554 22 13 21 F (.n 1207959553 8 13 21 F (.n 1207959552 1 1 3 F E E) E) (.n 1207959560 6 13 5 F (.n 1207959555 52 13 21 F E E) E)) (.n 1207959569 54 19 11 F (.n 1207959568 16 13 5 T (.n 1207959562 56 19 11 F E E) E) (.n 1207959616 6 13 3 F E E))) (.n 1207960064 8 13 0 F (.n 1207959625 55 19 9 F (.n 1207959624 23 13 3 F (.n 1207959618 56 19 9 F E E) E) (.n 1207959681 54 19 9 F (.n 1207959680 16 13 3 T E E) E)) (.n 1207960073 57 19 5 F (.n 1207960072 24 13 4 F (.n 1207960065 25 13 12 F E E) E) (.n 1207960128 24 13 1 F E E)))) (.n 1207967745 60 9 21 T (.n 1207963656 27 9 17 F (.n 1207963648 8 3 21 F (.n 1207960137 124 19 3 F (.n 1207960136 55 19 3 F E E) E) (.n 1207963650 60 15 21 T (.n 1207963649 26 9 21 F E E) E)) (.n 1207963713 68 15 21 F (.n 1207963712 27 9 15 F (.n 1207963657 68 15 23 F E E) E) (.n 1207967744 22 3 21 F E E))) (.n 1207992328 18 9 5 T (.n 1207992322 69 21 11 F (.n 1207992321 27 15 17 F (.n 1207992320 6 3 5 F E E) E) (.n 1207992323 161 21 11 F E E)) (.n 1207992336 42 15 5 T (.n 1207992330 159 21 11 F (.n 1207992329 63 15 17 T E E) E) (.n 1207992337 147 21 11 T E E))))) (.n 1208025153 160 21 11 T (.n 1207996425 176 9 17 T (.n 1207992449 158 21 11 F (.n 1207992392 55 15 5 T (.n 1207992386 160 21 11 F (.n 1207992385 68 21 11 F E E) E) (.n 1207992448 56 9 3 T (.n 1207992393 157 21 11 F E E) E)) (.n 1207996418 160 9 23 T (.n 1207996417 68 9 23 F (.n 1207996416 24 3 17 F E E) E) (.n 1207996424 63 9 17 T E E))) (.n 1208025089 64 15 17 T (.n 1208000512 56 5 11 F (.n 1207996481 188 9 21 F (.n 1207996480 68 11 9 F E E) E) (.n 1208025088 16 3 5 T (.n 1208000513 158 9 23 T E E) E)) (.n 1208025097 149 15 17 T (.n 1208025096 42 9 5 T (.n 1208025090 167 15 17 T E E) E) (.n 1208025152 56 15 5 T E E)))) (.n 1208221761 63 15 15 T (.n 1208221697 27 15 15 F (.n 1208057856 39 3 5 T (.n 1208029185 173 9 23 F (.n 1208029184 54 5 11 F E E) E) (.n 1208221696 6 3 3 F (.n 1208057857 150 15 17 T E E) E)) (.n 1208221705 68 21 9 F (.n 1208221704 24 9 5 T (.n 1208221698 69 21 9 F E E) E) (.n 1208221760 18 9 3 T E E))) (.n 1208254466 185 9 21 F (.n 1208254464 23 3 3 F (.n 1208225793 68 9 21 F (.n 1208225792 24 3 15 F E E) E) (.n 1208254465 73 9 21 F E E)) (.n 1208254528 55 9 3 T (.n 1208254473 176 21 11 T (.n 1208254472 55 9 5 T E E) E) (.n 1208254529 176 21 9 T E E)))))) (.n 1342181376 19 3 23 F (.n 1224769600 63 9 9 F (.n 1224736776 18 13 11 F (.n 1208516608 53 5 3 F (.n 1208287233 177 11 23 F (.n 1208287232 53 5 5 F (.n 1208258561 176 11 21 F E E) E) (.n 1208483841 64 15 15 T (.n 1208483840 16 3 3 T E E) E)) (.n 1224736769 18 13 21 F (.n 1224736768 5 1 9 F (.n 1208516609 177 11 21 F E E) E) (.n 1224736770 49 13 21 F E E))) (.n 1224769536 18 3 11 F (.n 1224736833 55 13 15 F (.n 1224736832 18 13 9 F (.n 1224736777 55 13 17 F E E) E) (.n 1224740865 59 9 21 F (.n 1224740864 18 3 21 F E E) E)) (.n 1224769544 59 9 11 F (.n 1224769538 159 9 23 T (.n 1224769537 63 9 23 F E E) E) (.n 1224769545 157 15 17 F E E)))) (.n 1241513985 41 13 21 F (.n 1224998912 18 3 9 F (.n 1224773633 157 9 23 F (.n 1224773632 55 3 17 F (.n 1224769601 176 15 11 F E E) E) (.n 1224802305 159 15 17 T (.n 1224802304 49 3 11 F E E) E)) (.n 1225031681 176 9 21 F (.n 1225031680 55 3 9 F (.n 1224998913 63 9 21 F E E) E) (.n 1241513984 13 1 21 F E E))) (.n 1342177282 50 13 23 F (.n 1342177280 4 1 5 F (.n 1241546753 147 9 23 F (.n 1241546752 42 3 17 F E E) E) (.n 1342177281 19 13 23 F E E)) (.n 1342177344 16 13 3 F (.n 1342177289 54 13 17 F (.n 1342177288 15 13 5 F E E) E) (.n 1342177345 56 13 15 F E E))))) (.n 1476395009 43 13 23 F (.n 1342242816 38 3 5 T (.n 1342210057 147 15 17 T (.n 1342210049 62 15 17 F (.n 1342210048 15 3 5 F (.n 1342181377 60 9 23 F E E) E) (.n 1342210056 41 9 5 T (.n 1342210050 165 21 11 F E E) E)) (.n 1342214144 54 3 17 F (.n 1342210113 158 21 11 T (.n 1342210112 54 15 5 T E E) E) (.n 1342214145 158 9 23 F E E))) (.n 1358954496 13 1 11 F (.n 1342439425 64 15 15 F (.n 1342439424 16 3 3 F (.n 1342242817 148 15 17 T E E) E) (.n 1342472193 177 9 23 F (.n 1342472192 53 3 5 F E E) E)) (.n 1358987265 147 15 17 F (.n 1358987264 41 3 11 F (.n 1358954497 42 13 23 F E E) E) (.n 1476395008 11 1 5 F E E)))) (.n 2147483665 50 19 9 F (.n 2147483651 48 19 13 F (.n 2147483648 0 1 1 F (.n 1476427777 146 15 17 F (.n 1476427776 37 3 5 F E E) E) (.n 2147483650 21 13 19 F (.n 2147483649 7 13 19 F E E) E)) (.n 2147483658 50 19 15 F (.n 2147483657 22 19 9 F (.n 2147483656 7 13 5 F E E) E) (.n 2147483664 21 13 5 F E E))) (.n 2147483721 49 19 9 F (.n 2147483714 47 19 13 F (.n 2147483713 16 19 13 T (.n 2147483712 4 13 1 T E E) E) (.n 2147483720 16 19 3 T E E)) (.n 2147484160 7 13 0 F (.n 2147483777 38 19 13 T (.n 2147483776 12 13 1 T E E) E) (.n 2147484161 22 19 7 F E E)))))))
private def bstRLR : BST := .n 1124106241 146 9 23 F bstRLRL bstRLRR
private def bstRL : BST := .n 1074036753 158 23 9 F bstRLL bstRLR
private def bstRRLL : BST := (.n 2164293634 168 15 17 F (.n 2147549192 50 9 5 T (.n 2147516432 50 15 5 T (.n 2147487808 19 11 13 T (.n 2147487744 7 3 19 F (.n 2147484225 49 19 7 F (.n 2147484224 16 19 1 T (.n 2147484169 51 19 1 F E E) E) (.n 2147484233 109 19 1 F (.n 2147484232 49 19 1 F E E) E)) (.n 2147487752 28 9 17 F (.n 2147487746 50 15 19 T (.n 2147487745 22 9 19 T E E) E) (.n 2147487753 69 15 23 F E E))) (.n 2147516418 71 15 17 F (.n 2147491841 50 9 19 T (.n 2147491840 21 3 19 F (.n 2147487809 56 23 13 T E E) E) (.n 2147516417 28 9 23 F (.n 2147516416 7 3 5 F E E) E)) (.n 2147516425 69 15 17 F (.n 2147516424 22 9 5 T (.n 2147516419 169 21 11 F E E) E) (.n 2147516426 167 21 11 F E E)))) (.n 2147520514 167 11 21 T (.n 2147516489 159 23 9 T (.n 2147516481 64 23 9 T (.n 2147516480 19 11 3 T (.n 2147516433 165 15 17 F E E) E) (.n 2147516488 56 23 3 T (.n 2147516482 168 21 11 F E E) E)) (.n 2147520512 22 5 9 F (.n 2147516545 148 23 9 T (.n 2147516544 44 11 3 T E E) E) (.n 2147520513 69 9 23 F E E))) (.n 2147524608 50 5 15 F (.n 2147520576 60 11 9 T (.n 2147520521 185 17 9 F (.n 2147520520 69 9 17 F E E) E) (.n 2147520577 160 17 15 T E E)) (.n 2147549185 71 9 23 F (.n 2147549184 21 3 5 F (.n 2147524609 165 9 23 F E E) E) (.n 2147549186 183 9 23 F E E))))) (.n 2147778624 42 11 3 T (.n 2147745800 19 21 3 T (.n 2147581952 48 5 3 F (.n 2147549249 167 23 9 T (.n 2147549248 50 11 3 T (.n 2147549193 167 21 11 T E E) E) (.n 2147553281 167 11 21 F (.n 2147553280 50 5 9 F E E) E)) (.n 2147745793 19 21 13 T (.n 2147745792 4 3 1 T (.n 2147581953 169 11 21 F E E) E) (.n 2147745794 50 21 13 T E E))) (.n 2147778560 16 5 3 T (.n 2147745857 42 21 13 T (.n 2147745856 13 9 1 T (.n 2147745801 60 21 9 T E E) E) (.n 2147749889 56 17 13 T (.n 2147749888 16 5 13 T E E) E)) (.n 2147778568 56 17 3 T (.n 2147778562 167 17 15 T (.n 2147778561 64 17 15 T E E) E) (.n 2147778569 160 23 9 T E E)))) (.n 2164260865 16 13 19 F (.n 2148007936 12 3 1 T (.n 2147782657 159 17 15 T (.n 2147782656 49 5 9 F (.n 2147778625 149 17 15 T E E) E) (.n 2147811329 168 11 21 F (.n 2147811328 47 5 3 F E E) E)) (.n 2148040705 148 17 15 T (.n 2148040704 38 5 3 T (.n 2148007937 44 21 13 T E E) E) (.n 2164260864 4 1 13 F E E))) (.n 2164260929 53 13 13 F (.n 2164260873 56 13 23 F (.n 2164260872 19 13 11 F (.n 2164260866 47 13 19 F E E) E) (.n 2164260928 15 13 13 F E E)) (.n 2164293632 19 3 11 F (.n 2164264961 49 9 19 T (.n 2164264960 16 3 19 F E E) E) (.n 2164293633 64 9 23 F E E)))))) (.n 2298511360 42 3 11 F (.n 2281701440 15 13 3 F (.n 2164555776 54 3 9 F (.n 2164297729 159 9 23 F (.n 2164293696 62 9 9 F (.n 2164293641 160 15 17 F (.n 2164293640 60 9 11 F E E) E) (.n 2164297728 56 3 23 F (.n 2164293697 177 15 11 F E E) E)) (.n 2164523008 15 3 13 F (.n 2164326401 167 9 23 F (.n 2164326400 50 3 11 F E E) E) (.n 2164523009 54 15 13 T E E))) (.n 2281701376 4 1 3 F (.n 2181038081 38 13 19 F (.n 2181038080 12 1 13 F (.n 2164555777 173 11 21 F E E) E) (.n 2181070849 148 9 23 F (.n 2181070848 44 3 11 F E E) E)) (.n 2281701384 16 13 5 F (.n 2281701378 50 13 21 F (.n 2281701377 19 13 21 F E E) E) (.n 2281701385 56 13 17 F E E)))) (.n 2281738240 56 3 17 F (.n 2281734146 167 15 17 F (.n 2281705473 60 9 21 F (.n 2281705472 19 3 21 F (.n 2281701441 54 13 15 F E E) E) (.n 2281734145 64 15 17 F (.n 2281734144 16 3 5 F E E) E)) (.n 2281734208 54 9 3 T (.n 2281734153 159 15 17 F (.n 2281734152 49 9 5 T E E) E) (.n 2281734209 173 21 11 F E E))) (.n 2281963521 62 15 15 F (.n 2281766913 168 9 23 F (.n 2281766912 47 3 5 F (.n 2281738241 160 9 23 F E E) E) (.n 2281963520 15 3 3 F E E)) (.n 2298478592 13 1 9 F (.n 2281996289 177 9 21 F (.n 2281996288 53 3 3 F E E) E) (.n 2298478593 42 13 21 F E E))))) (.n 3221262336 52 5 9 F (.n 3221225536 11 13 1 T (.n 3221225472 3 1 1 F (.n 2415919105 44 13 21 F (.n 2415919104 12 1 3 F (.n 2298511361 149 9 23 F E E) E) (.n 2415951873 148 15 17 F (.n 2415951872 38 3 5 F E E) E)) (.n 3221225480 17 13 5 F (.n 3221225474 48 13 19 F (.n 3221225473 17 13 19 F E E) E) (.n 3221225481 52 19 9 F E E))) (.n 3221258242 169 15 17 F (.n 3221229569 52 9 19 T (.n 3221229568 17 3 19 F (.n 3221225537 39 19 13 T E E) E) (.n 3221258241 65 9 23 F (.n 3221258240 17 3 5 F E E) E)) (.n 3221258304 43 11 3 T (.n 3221258249 161 15 17 F (.n 3221258248 52 9 5 T E E) E) (.n 3221258305 150 23 9 T E E)))) (.n 3238035457 150 9 23 F (.n 3221520384 39 5 3 T (.n 3221291009 169 9 23 F (.n 3221291008 48 3 5 F (.n 3221262337 161 9 23 F E E) E) (.n 3221487617 43 21 13 T (.n 3221487616 11 3 1 T E E) E)) (.n 3238002689 39 13 19 F (.n 3238002688 11 1 13 F (.n 3221520385 150 17 15 T E E) E) (.n 3238035456 43 3 11 F E E))) (.n 4294967296 10 1 1 F (.n 3355475968 39 3 5 F (.n 3355443201 43 13 21 F (.n 3355443200 11 1 3 F E E) E) (.n 3355475969 150 15 17 F E E)) (.n 4295000065 151 9 23 F (.n 4295000064 40 3 5 F (.n 4294967297 40 13 19 F E E) E) (.n 550831652865 30 0 18 F E E)))))))
private def bstRRLR : BST := (.n 8804682956864 19 7 1 T (.n 4956526477312 24 0 4 F (.n 1177894781440 164 6 0 F (.n 1101661212672 184 4 3 F (.n 620626968576 184 0 0 F (.n 620624875520 186 2 13 F (.n 550831653376 29 0 0 T (.n 550831652928 29 2 1 T E E) E) (.n 620625133568 182 2 1 F (.n 620624904192 186 2 3 F E E) E)) (.n 628141326336 187 0 0 F (.n 628141096960 190 0 2 F (.n 628141068288 190 0 12 F E E) E) (.n 628143161344 182 0 0 F E E))) (.n 1109177663488 185 3 4 F (.n 1101663305728 183 0 0 F (.n 1101661470720 167 4 3 T (.n 1101661241344 167 5 5 T E E) E) (.n 1109177434112 160 3 4 T (.n 1109177405440 186 3 10 F E E) E)) (.n 1177894780936 166 7 16 F (.n 1177894780929 174 7 22 F (.n 1109179498496 167 1 2 T E E) E) (.n 1177894780992 164 6 1 F E E)))) (.n 4949012385792 187 4 3 F (.n 1727650594816 126 0 0 F (.n 1177911558144 134 1 16 F (.n 1177894813696 166 1 16 F (.n 1177894785024 174 1 22 F E E) E) (.n 1246614257664 127 0 0 F (.n 1178028998656 133 1 16 F E E) E)) (.n 4406636445760 8 7 1 T (.n 4406636445704 9 6 4 F (.n 4406636445697 9 6 18 F E E) E) (.n 4406636446208 8 6 0 T E E))) (.n 4956392259592 27 6 4 F (.n 4949014478848 185 0 0 F (.n 4949012643840 176 4 3 T (.n 4949012414464 176 4 5 T E E) E) (.n 4956392259585 29 6 18 F E E)) (.n 4956392263680 29 0 18 F (.n 4956392260096 26 6 0 F (.n 4956392259648 27 6 1 F E E) E) (.n 4956409036800 25 0 12 F E E))))) (.n 5025111736384 66 6 1 F (.n 4964982198272 72 0 18 F (.n 4964982194176 22 0 0 F (.n 4957468131328 188 0 2 F (.n 4957468102656 190 2 6 F (.n 4957466001408 24 0 1 F E E) E) (.n 4957470195712 160 0 0 T (.n 4957468360704 176 0 1 T E E) E)) (.n 4964982194240 69 7 3 F (.n 4964982194184 69 7 5 F (.n 4964982194177 72 6 18 F E E) E) (.n 4964982194688 60 6 0 T E E))) (.n 4973572132864 175 0 18 F (.n 4973572128776 161 7 5 F (.n 4973572128769 175 6 18 F (.n 4964998971392 58 1 3 F E E) E) (.n 4973572129280 140 6 0 T (.n 4973572128832 161 7 3 F E E) E)) (.n 5025111736321 66 6 18 F (.n 5025111736320 20 0 0 F (.n 4973588905984 126 1 3 F E E) E) (.n 5025111736328 66 6 4 F E E)))) (.n 5033718448128 134 0 12 F (.n 5033701670913 170 6 18 F (.n 5025245954048 57 0 4 F (.n 5025128513536 57 0 18 F (.n 5025111736832 61 6 0 F E E) E) (.n 5033701670912 51 0 0 F (.n 5026185478144 57 0 1 F E E) E)) (.n 5033701671424 145 6 0 F (.n 5033701670976 170 6 1 F (.n 5033701670920 170 6 4 F E E) E) (.n 5033701675008 170 0 18 F E E))) (.n 5514738008064 50 0 2 F (.n 5042291605504 114 0 0 F (.n 5034775412736 134 0 0 F (.n 5033835888640 134 0 2 F E E) E) (.n 5102421147648 110 0 12 F E E)) (.n 8804682956801 28 6 18 F (.n 5583457484800 110 0 2 F (.n 5523327942656 113 0 2 F E E) E) (.n 8804682956808 28 6 4 F E E)))))) (.n 9423158247488 152 6 1 F (.n 9354440868352 145 0 0 T (.n 8813407109120 50 1 1 F (.n 8813272891393 71 6 18 F (.n 8804817174528 22 1 1 F (.n 8804699734016 22 1 7 F (.n 8804682957312 22 6 0 T E E) E) (.n 8813272891392 21 0 0 F (.n 8805756698624 16 1 1 T E E) E)) (.n 8813272891904 50 6 0 T (.n 8813272891456 50 7 1 T (.n 8813272891400 71 6 4 F E E) E) (.n 8813289668608 50 1 7 F E E))) (.n 9354438771200 60 6 0 F (.n 9354438770689 67 6 18 F (.n 8821862825984 48 1 1 F (.n 8814346633216 47 1 1 F E E) E) (.n 9354438770752 62 6 1 F (.n 9354438770696 64 6 4 F E E) E)) (.n 9354440867848 182 12 2 T (.n 9354440867841 194 12 12 F (.n 9354438774784 67 0 18 F E E) E) (.n 9354440867904 166 12 0 T E E)))) (.n 9363028709376 172 0 18 F (.n 9363028705280 50 0 0 F (.n 9354457645056 164 0 12 F (.n 9354455547904 58 0 12 F (.n 9354440871936 164 2 12 F E E) E) (.n 9355512512512 54 0 1 F (.n 9354572988416 56 0 4 F E E) E)) (.n 9363028705344 165 7 3 F (.n 9363028705288 167 6 4 F (.n 9363028705281 172 6 18 F E E) E) (.n 9363028705792 144 6 0 F E E))) (.n 9364102447104 131 0 0 F (.n 9363045482496 135 0 12 F (.n 9363028967424 165 1 3 F (.n 9363028738048 167 0 4 F E E) E) (.n 9363162923008 132 0 2 F E E)) (.n 9423158247425 154 6 18 F (.n 9423158247424 46 0 0 F (.n 9371618639872 113 0 0 F E E) E) (.n 9423158247432 154 6 4 F E E))))) (.n 13202863685632 52 1 1 F (.n 9904194588672 156 0 18 F (.n 9431748182016 110 0 0 F (.n 9423175024640 125 0 18 F (.n 9423160344576 143 0 0 F (.n 9423158247936 143 6 0 F E E) E) (.n 9424231989248 123 0 1 F (.n 9423292465152 125 0 4 F E E) E)) (.n 9904194584640 148 6 1 F (.n 9904194584584 148 6 4 F (.n 9904194584577 156 6 18 F E E) E) (.n 9904194585088 141 6 0 F E E))) (.n 13202729467905 65 6 18 F (.n 9905268326400 120 0 1 F (.n 9904328802304 120 0 4 F (.n 9904211361792 127 0 12 F E E) E) (.n 9972914061312 101 0 0 F (.n 9912784519168 108 0 0 F E E) E)) (.n 13202729468416 52 6 0 T (.n 13202729467968 43 7 1 T (.n 13202729467912 65 6 4 F E E) E) (.n 13202746245120 52 1 7 F E E)))) (.n 13280038879232 107 0 6 F (.n 13211319403008 113 6 0 T (.n 13211319402497 169 6 18 F (.n 13211319402496 48 0 0 F (.n 13203803209728 39 1 1 T E E) E) (.n 13211319402560 107 7 1 T (.n 13211319402504 169 6 4 F E E) E)) (.n 13212393144320 103 1 1 T (.n 13211453620224 113 1 1 F (.n 13211336179712 113 1 7 F E E) E) (.n 13219909337088 111 0 0 F E E))) (.n 13752485285888 155 0 18 F (.n 13752485281856 146 6 1 F (.n 13752485281800 150 6 4 F (.n 13752485281793 155 6 18 F E E) E) (.n 13752485282304 140 6 0 F E E)) (.n 13753559023616 118 0 1 F (.n 13752619499520 122 0 4 F (.n 13752502059008 126 0 12 F E E) E) (.n 13761075216384 107 0 0 F E E)))))))
private def bstRRL : BST := .n 550831652872 29 3 4 T bstRRLL bstRRLR
private def bstRRRL : BST := (.n 40149354283008 49 0 0 F (.n 39582435377152 8 0 18 F (.n 35812511055872 57 0 0 F (.n 35184372088896 2 12 1 F (.n 17600910196736 115 1 1 F (.n 17600775979072 95 7 1 T (.n 17600775979016 151 6 4 F (.n 17600775979009 151 6 18 F E E) E) (.n 17600792756224 115 1 7 F (.n 17600775979520 115 6 0 T E E) E)) (.n 35184372088833 2 12 18 F (.n 17609365913600 104 0 0 F (.n 17601849720832 90 1 1 T E E) E) (.n 35184372088840 2 12 4 F E E))) (.n 35743791579144 68 7 4 F (.n 35253091565568 1 0 12 F (.n 35185445863425 30 0 23 F (.n 35184372089344 1 12 0 T E E) E) (.n 35743791579137 74 6 18 F (.n 35734127902720 1 0 2 F E E) E)) (.n 35743791583232 74 0 18 F (.n 35743791579648 63 6 0 T (.n 35743791579200 68 6 1 F E E) E) (.n 35743808356352 57 1 2 F E E)))) (.n 36293681610752 130 1 4 F (.n 36293547393032 158 7 4 T (.n 35813584797696 134 0 1 F (.n 35812645273600 137 0 2 F (.n 35812527833088 137 0 12 F E E) E) (.n 36293547393025 181 6 18 F (.n 35821100990464 133 0 0 F E E) E)) (.n 36293547397120 181 0 18 F (.n 36293547393536 159 6 0 F (.n 36293547393088 160 6 1 F E E) E) (.n 36293564170240 134 1 4 F E E))) (.n 39582418599937 8 12 18 F (.n 36362266869760 125 0 0 F (.n 36302137327616 131 1 4 F (.n 36294621134848 132 0 1 F E E) E) (.n 39582418599936 1 0 0 F E E)) (.n 39582418600448 6 12 0 F (.n 39582418600000 6 12 1 F (.n 39582418599944 8 12 4 F E E) E) (.n 39582418604032 8 2 18 F E E))))) (.n 40132174414336 18 12 0 F (.n 39592082276864 55 6 0 T (.n 39591142752256 24 0 2 F (.n 39591008534592 24 6 1 T (.n 39591008534536 27 12 2 F (.n 39591008534529 27 12 12 F E E) E) (.n 39591025311744 24 0 12 F (.n 39591008535040 18 6 0 T E E) E)) (.n 39592082276360 73 6 4 F (.n 39592082276353 73 6 18 F (.n 39592082276352 23 0 0 F E E) E) (.n 39592082276416 55 6 1 T E E))) (.n 39651138076672 5 0 6 F (.n 39593156018176 53 1 1 F (.n 39592216494080 55 1 0 F (.n 39592099053568 55 1 6 F E E) E) (.n 39600672210944 53 1 0 F (.n 39599598469120 16 0 0 T E E) E)) (.n 40132174413832 18 12 4 F (.n 40132174413825 20 12 18 F (.n 40132174413824 5 0 0 F E E) E) (.n 40132174413888 18 12 1 F E E)))) (.n 40141838090240 55 0 0 F (.n 40140764348928 59 6 0 F (.n 40140764348417 66 12 12 F (.n 40132191191040 20 0 18 F (.n 40132174417920 20 2 18 F E E) E) (.n 40140764348480 63 6 1 F (.n 40140764348424 63 6 4 F E E) E)) (.n 40140781125632 57 0 12 F (.n 40140764381184 63 0 4 F (.n 40140764352512 66 2 12 F E E) E) (.n 40140898566144 55 0 2 F E E))) (.n 40141838094336 180 0 18 F (.n 40141838090304 157 6 1 F (.n 40141838090248 176 6 4 F (.n 40141838090241 180 6 18 F E E) E) (.n 40141838090752 157 6 0 F E E)) (.n 40141972307968 136 0 0 F (.n 40141854867456 137 0 6 F (.n 40141838123008 176 0 4 F E E) E) (.n 40142911832064 130 0 1 F E E)))))) (.n 43997644980232 168 6 4 F (.n 40209618042880 124 0 2 F (.n 40200893890561 45 12 18 F (.n 40149371060224 133 0 12 F (.n 40149354283072 159 12 0 T (.n 40149354283016 159 12 2 T (.n 40149354283009 171 6 18 F E E) E) (.n 40149354287104 171 0 18 F (.n 40149354283520 139 6 0 T E E) E)) (.n 40157944217600 112 0 0 F (.n 40150428024832 130 0 0 F (.n 40149488500736 130 0 2 F E E) E) (.n 40200893890560 14 0 0 F E E))) (.n 40209483825160 153 6 4 F (.n 40200893891072 45 12 0 F (.n 40200893890624 45 12 1 F (.n 40200893890568 45 12 4 F E E) E) (.n 40209483825153 153 6 18 F (.n 40209483825152 45 0 0 F E E) E)) (.n 40209483829248 153 0 18 F (.n 40209483825664 142 6 0 F (.n 40209483825216 153 6 1 F E E) E) (.n 40209500602368 124 0 12 F E E)))) (.n 43989055045633 64 12 12 F (.n 40690520162304 42 0 2 F (.n 40269613367296 36 0 18 F (.n 40218073759744 109 0 0 F (.n 40210557566976 124 0 0 F E E) E) (.n 40681930227712 13 0 4 F (.n 40278203301888 99 0 12 F E E) E)) (.n 40750649704448 36 0 4 F (.n 40699110096896 106 0 2 F (.n 40691593904128 121 0 0 F E E) E) (.n 43980465111040 4 0 1 F E E))) (.n 43989071822848 56 0 12 F (.n 43989055046144 49 6 0 T (.n 43989055045696 54 6 1 T (.n 43989055045640 64 12 2 F E E) E) (.n 43989055049728 64 2 12 F E E)) (.n 43997644980224 47 0 0 F (.n 43990128787456 53 0 1 F (.n 43989189263360 56 0 2 F E E) E) (.n 43997644980225 168 6 18 F E E))))) (.n 45088566673408 96 0 0 F (.n 44538810859528 149 6 4 F (.n 44006234914816 103 0 0 T (.n 43997661757440 131 1 7 F (.n 43997644980736 106 6 0 T (.n 43997644980288 131 7 1 T E E) E) (.n 43998718722048 128 0 0 F (.n 43997779197952 131 1 1 F E E) E)) (.n 44530220924928 13 0 1 F (.n 44066364456960 106 0 6 F (.n 44057774522368 42 0 6 F E E) E) (.n 44538810859521 154 12 12 F E E))) (.n 44538945077248 121 0 2 F (.n 44538810863616 154 2 12 F (.n 44538810860032 139 6 0 F (.n 44538810859584 147 6 1 F E E) E) (.n 44538827636736 125 0 12 F (.n 44538810892288 149 0 4 F E E) E)) (.n 44598940401664 36 0 1 F (.n 44547400794112 106 0 0 F (.n 44539884601344 119 0 1 F E E) E) (.n 44607530336256 99 0 0 F E E)))) (.n 70368744177664 0 0 0 F (.n 48387118333952 122 0 12 F (.n 48387101556800 118 6 1 T (.n 48387101556744 150 12 2 F (.n 48387101556737 150 12 12 F E E) E) (.n 48387101560832 150 2 12 F (.n 48387101557248 112 6 0 T E E) E)) (.n 48395691491328 103 0 0 F (.n 48388175298560 116 0 1 F (.n 48387235774464 122 0 2 F E E) E) (.n 48455821033472 94 0 6 F E E))) (.n 70437463654400 4 0 12 F (.n 70368744177728 7 12 1 F (.n 70368744177672 7 12 4 F (.n 70368744177665 7 12 18 F E E) E) (.n 70368744178176 4 12 0 T E E)) (.n 70928163667976 173 7 4 F (.n 70928163667969 179 6 18 F (.n 70918499991552 4 0 2 F E E) E) (.n 70928163668032 158 6 1 F E E)))))))
private def bstRRRR : BST := (.n 79714593013768 96 12 4 F (.n 75325136437249 152 12 12 F (.n 74776454365184 53 0 0 F (.n 74766790689280 15 12 0 F (.n 71477919481856 120 0 0 F (.n 70928180445184 133 1 2 F (.n 70928163700736 173 1 4 F (.n 70928163672064 179 0 18 F E E) E) (.n 70996883144704 123 0 0 F (.n 70928297885696 130 1 2 F E E) E)) (.n 74766790688776 19 12 4 F (.n 74766790688769 19 12 18 F (.n 74766790688768 4 0 0 F E E) E) (.n 74766790688832 16 12 1 F E E))) (.n 74775380623368 62 12 2 F (.n 74766807465984 19 0 18 F (.n 74766790950912 16 2 1 F (.n 74766790692864 19 2 18 F E E) E) (.n 74775380623361 62 12 12 F (.n 74767864430592 16 0 1 F E E) E)) (.n 74775397400576 54 0 12 F (.n 74775380623872 41 6 0 T (.n 74775380623424 54 12 0 T E E) E) (.n 74775514841088 54 0 2 F E E)))) (.n 74845173841920 119 0 6 F (.n 74776588582912 130 1 0 F (.n 74776454365248 130 6 1 T (.n 74776454365192 177 6 4 F (.n 74776454365185 177 6 18 F E E) E) (.n 74776471142400 130 1 6 F (.n 74776454365696 119 6 0 T E E) E)) (.n 74785044299776 117 0 0 T (.n 74783970557952 38 0 0 T (.n 74777528107008 128 0 1 F E E) E) (.n 74835510165504 13 0 6 F E E))) (.n 75316546503168 41 12 0 F (.n 75316546502664 42 12 4 F (.n 75316546502657 46 12 18 F (.n 75316546502656 13 0 0 F E E) E) (.n 75316546502720 42 12 1 F E E)) (.n 75316563279872 46 0 18 F (.n 75316546535424 42 2 4 F (.n 75316546506752 46 2 18 F E E) E) (.n 75316680720384 42 0 4 F E E))))) (.n 79164837199872 12 0 0 F (.n 75385265979393 99 12 18 F (.n 75325153214464 123 0 12 F (.n 75325136437760 138 6 0 F (.n 75325136437312 147 12 0 F (.n 75325136437256 147 12 2 F E E) E) (.n 75325136470016 147 2 2 F (.n 75325136441344 152 2 12 F E E) E)) (.n 75333726371840 105 0 0 F (.n 75326210179072 119 0 0 F (.n 75325270654976 119 0 2 F E E) E) (.n 75385265979392 36 0 0 F E E))) (.n 75393855913984 98 0 0 F (.n 75385265979904 98 12 0 F (.n 75385265979456 99 12 1 F (.n 75385265979400 99 12 4 F E E) E) (.n 75385282756608 99 0 18 F (.n 75385265983488 99 2 18 F E E) E)) (.n 75874892251136 93 0 2 F (.n 75866302316544 35 0 2 F (.n 75453985456128 86 0 12 F E E) E) (.n 75935021793280 86 0 2 F E E)))) (.n 79173427138560 148 2 12 F (.n 79164853977088 44 0 18 F (.n 79164837199936 38 12 1 F (.n 79164837199880 44 12 4 F (.n 79164837199873 44 12 18 F E E) E) (.n 79164837203968 44 2 18 F (.n 79164837200384 38 12 0 F E E) E)) (.n 79173427134528 129 6 1 T (.n 79173427134472 148 12 2 F (.n 79173427134465 148 12 12 F E E) E) (.n 79173427134976 105 6 0 T E E))) (.n 79182017069056 102 0 0 F (.n 79173561352192 120 0 2 F (.n 79173443911680 120 0 12 F (.n 79173427396608 129 0 1 T E E) E) (.n 79174500876288 117 0 0 F E E)) (.n 79714593013760 35 0 0 F (.n 79242146611200 93 0 6 F (.n 79233556676608 35 0 6 F E E) E) (.n 79714593013761 101 12 18 F E E)))))) (.n 110500918624256 94 2 4 F (.n 109951162777664 39 12 1 F (.n 84112639524864 83 0 1 F (.n 79714727231488 96 0 4 F (.n 79714593017856 101 2 18 F (.n 79714593014272 93 12 0 F (.n 79714593013824 93 12 1 F E E) E) (.n 79714609790976 101 0 18 F (.n 79714593046528 96 2 4 F E E) E)) (.n 83562883710976 33 0 1 F (.n 80264348827648 84 0 0 F (.n 79783312490496 86 0 0 F E E) E) (.n 83571473645568 89 0 0 F E E))) (.n 105621835743232 11 0 12 F (.n 105553116266504 17 12 4 F (.n 105553116266497 17 12 18 F (.n 105553116266496 3 0 0 F E E) E) (.n 105553116267008 11 12 0 T (.n 105553116266560 17 12 1 F E E) E)) (.n 109951162777601 43 12 18 F (.n 109951162777600 11 0 0 F (.n 106102872080384 11 0 2 F E E) E) (.n 109951162777608 43 12 4 F E E)))) (.n 109959886929920 118 0 2 F (.n 109959752712193 146 12 12 F (.n 109951163039744 39 2 1 F (.n 109951162781696 43 2 18 F (.n 109951162778112 37 12 0 F E E) E) (.n 109952236519424 39 0 1 F (.n 109951179554816 43 0 18 F E E) E)) (.n 109959752712704 92 6 0 T (.n 109959752712256 118 12 0 T (.n 109959752712200 146 12 2 F E E) E) (.n 109959769489408 118 0 12 F E E))) (.n 110500918591489 100 12 18 F (.n 110019882254336 34 0 6 F (.n 109968342646784 88 0 0 T (.n 109960826454016 116 0 0 F E E) E) (.n 110500918591488 34 0 0 F E E)) (.n 110500918592000 92 12 0 F (.n 110500918591552 94 12 1 F (.n 110500918591496 94 12 4 F E E) E) (.n 110500918595584 100 2 18 F E E))))) (.n 140737488355840 32 12 0 T (.n 114349209550848 89 2 1 F (.n 114349209288705 97 12 18 F (.n 110569638068224 85 0 0 F (.n 110501052809216 94 0 4 F (.n 110500935368704 100 0 18 F E E) E) (.n 114349209288704 33 0 0 F (.n 111050674405376 83 0 2 F E E) E)) (.n 114349209289216 88 12 0 F (.n 114349209288768 89 12 1 F (.n 114349209288712 97 12 4 F E E) E) (.n 114349209292800 97 2 18 F E E))) (.n 118747255799808 81 0 0 F (.n 114417928765440 83 0 6 F (.n 114350283030528 89 0 1 F (.n 114349226065920 97 0 18 F E E) E) (.n 114898965102592 83 0 0 F E E)) (.n 140737488355336 40 12 4 F (.n 140737488355329 40 12 18 F (.n 140737488355328 10 0 0 F E E) E) (.n 140737488355392 40 12 1 F E E)))) (.n 145136608608256 90 0 1 F (.n 145135534866496 90 12 1 F (.n 145135534866432 32 0 0 F (.n 141287244169216 32 0 2 F (.n 140806207832064 32 0 12 F E E) E) (.n 145135534866440 95 12 4 F (.n 145135534866433 95 12 18 F E E) E)) (.n 145135535128576 90 2 1 F (.n 145135534870528 95 2 18 F (.n 145135534866944 87 12 0 F E E) E) (.n 145135551643648 95 0 18 F E E))) (.n 175921860444161 91 12 18 F (.n 149533581377536 80 0 0 F (.n 145685290680320 82 0 0 F (.n 145204254343168 82 0 6 F E E) E) (.n 175921860444160 31 0 0 F E E)) (.n 175921860444672 79 12 0 T (.n 175921860444224 91 12 1 F (.n 175921860444168 91 12 4 F E E) E) (.n 180319906955264 79 0 0 F E E)))))))
private def bstRRR : BST := .n 70928163668480 147 6 0 T bstRRRL bstRRRR
private def bstRR : BST := .n 13821204758528 100 0 0 F bstRRL bstRRR
private def bstR : BST := .n 2147484168 22 19 1 F bstRL bstRR
private def bst : BST := .n 268435522 50 19 17 F bstL bstR
private theorem bstLLLL_valid : bstLLLL.valid canonTree = true := rfl
private theorem bstLLLR_valid : bstLLLR.valid canonTree = true := rfl
private theorem bstLLL_valid : bstLLL.valid canonTree = true := by unfold bstLLL BST.valid; rw [bstLLLL_valid, bstLLLR_valid]; rfl
private theorem bstLLRL_valid : bstLLRL.valid canonTree = true := rfl
private theorem bstLLRR_valid : bstLLRR.valid canonTree = true := rfl
private theorem bstLLR_valid : bstLLR.valid canonTree = true := by unfold bstLLR BST.valid; rw [bstLLRL_valid, bstLLRR_valid]; rfl
private theorem bstLL_valid : bstLL.valid canonTree = true := by unfold bstLL BST.valid; rw [bstLLL_valid, bstLLR_valid]; rfl
private theorem bstLRLL_valid : bstLRLL.valid canonTree = true := rfl
private theorem bstLRLR_valid : bstLRLR.valid canonTree = true := rfl
private theorem bstLRL_valid : bstLRL.valid canonTree = true := by unfold bstLRL BST.valid; rw [bstLRLL_valid, bstLRLR_valid]; rfl
private theorem bstLRRL_valid : bstLRRL.valid canonTree = true := rfl
private theorem bstLRRR_valid : bstLRRR.valid canonTree = true := rfl
private theorem bstLRR_valid : bstLRR.valid canonTree = true := by unfold bstLRR BST.valid; rw [bstLRRL_valid, bstLRRR_valid]; rfl
private theorem bstLR_valid : bstLR.valid canonTree = true := by unfold bstLR BST.valid; rw [bstLRL_valid, bstLRR_valid]; rfl
private theorem bstL_valid : bstL.valid canonTree = true := by unfold bstL BST.valid; rw [bstLL_valid, bstLR_valid]; rfl
private theorem bstRLLL_valid : bstRLLL.valid canonTree = true := rfl
private theorem bstRLLR_valid : bstRLLR.valid canonTree = true := rfl
private theorem bstRLL_valid : bstRLL.valid canonTree = true := by unfold bstRLL BST.valid; rw [bstRLLL_valid, bstRLLR_valid]; rfl
private theorem bstRLRL_valid : bstRLRL.valid canonTree = true := rfl
private theorem bstRLRR_valid : bstRLRR.valid canonTree = true := rfl
private theorem bstRLR_valid : bstRLR.valid canonTree = true := by unfold bstRLR BST.valid; rw [bstRLRL_valid, bstRLRR_valid]; rfl
private theorem bstRL_valid : bstRL.valid canonTree = true := by unfold bstRL BST.valid; rw [bstRLL_valid, bstRLR_valid]; rfl
private theorem bstRRLL_valid : bstRRLL.valid canonTree = true := rfl
private theorem bstRRLR_valid : bstRRLR.valid canonTree = true := rfl
private theorem bstRRL_valid : bstRRL.valid canonTree = true := by unfold bstRRL BST.valid; rw [bstRRLL_valid, bstRRLR_valid]; rfl
private theorem bstRRRL_valid : bstRRRL.valid canonTree = true := rfl
private theorem bstRRRR_valid : bstRRRR.valid canonTree = true := rfl
private theorem bstRRR_valid : bstRRR.valid canonTree = true := by unfold bstRRR BST.valid; rw [bstRRRL_valid, bstRRRR_valid]; rfl
private theorem bstRR_valid : bstRR.valid canonTree = true := by unfold bstRR BST.valid; rw [bstRRL_valid, bstRRR_valid]; rfl
private theorem bstR_valid : bstR.valid canonTree = true := by unfold bstR BST.valid; rw [bstRL_valid, bstRR_valid]; rfl
private theorem bst_valid : bst.valid canonTree = true := by unfold bst BST.valid; rw [bstL_valid, bstR_valid]; rfl
private abbrev okD (ws fa : LP) (sp : LS) : Prop := (accWDiag bst ws fa).eqTree (fromSparse sp) = true
private abbrev okC (ws fa fb : LP) (sp : LS) : Prop := (accWCross bst ws fa fb).eqTree (fromSparse sp) = true
private lemma dE (X : Matrix (Fin 4) (Fin 4) ℝ) {ws fa : LP} {sp : LS}
    (hws : deg1 ws) (hfa : deg2 fa) (heq : okD ws fa sp)
    (hlt : sp.all (fun x => x.1 < 206) = true) :
    (fromSparse sp).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 =
      avg X (fun Y => evalPoly Y ws * (evalPoly Y fa) ^ 2) :=
  fromSparse_evalSum_diag X bst canonTree bst_valid ws fa sp hws hfa heq hlt
private lemma cE (X : Matrix (Fin 4) (Fin 4) ℝ) {ws fa fb : LP} {sp : LS}
    (hws : deg1 ws) (hfa : deg2 fa) (hfb : deg2 fb) (heq : okC ws fa fb sp)
    (hlt : sp.all (fun x => x.1 < 206) = true) :
    (fromSparse sp).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 =
      avg X (fun Y => evalPoly Y ws * (2 * evalPoly Y fa * evalPoly Y fb)) :=
  fromSparse_evalSum_cross X bst canonTree bst_valid ws fa fb sp hws hfa hfb heq hlt

/-! ## Section 8: Exact rational degree-6 Schmüdgen SOS certificate (20 positive terms + 163 zero-line-sum relations) -/

private def D_scale : Int := 4766065411813147213202793441606789543009008704911360
private def targetTree : BTree Int :=
  addHit bst (-(7 * D_scale)) 35185445863425
    (addHit bst (-(6 * D_scale)) 1073774593
      (addHit bst (-(3 * (D_scale / 2))) 32769 (BTree.zero 8)))
private theorem targetTree_miss : BTree.getInt 8 255 targetTree = 0 := rfl

private def w0_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem w0_0d : deg1 w0_0 := rfl
private def w0_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem w0_1d : deg1 w0_1 := rfl
private def w0_2 : LP := [(4,32768),(16,32769),(16,32776),(64,32777)]
private theorem w0_2d : deg1 w0_2 := rfl
private def w0_3 : LP := [(16,36864),(64,36865),(64,36872),(256,36873)]
private theorem w0_3d : deg1 w0_3 := rfl
private theorem w0e : w0_0 ++ w0_1 ++ w0_2 ++ w0_3 = expandW [0,1,4,5] := rfl
private def f0_0 : LP := [(1,1)]
private theorem f0_0d : deg2 f0_0 := rfl
private def b0_0_0_0 : LS := [(0,1),(3,4),(4,4),(11,16)]
private theorem b0_0_0_0k : okD w0_0 f0_0 b0_0_0_0 := rfl
private def b0_1_0_0 : LS := [(4,4),(11,16),(15,16),(37,64)]
private theorem b0_1_0_0k : okD w0_1 f0_0 b0_1_0_0 := rfl
private def b0_2_0_0 : LS := [(7,4),(16,16),(17,16),(39,64)]
private theorem b0_2_0_0k : okD w0_2 f0_0 b0_2_0_0 := rfl
private def b0_3_0_0 : LS := [(16,16),(39,64),(53,64),(116,256)]
private theorem b0_3_0_0k : okD w0_3 f0_0 b0_3_0_0 := rfl
private def t0 : LS := [(0,1),(3,4),(4,8),(7,4),(11,32),(15,16),(16,32),(17,16),(37,64),(39,128),(53,64),(116,256)]
private theorem t0k : (((fromSparse b0_0_0_0).addTree (fromSparse b0_1_0_0)).addTree ((fromSparse b0_2_0_0).addTree (fromSparse b0_3_0_0))).eqTree (fromSparse t0) = true := rfl
private lemma t0_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t0).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t0k]
  simp only [evalSum_addTree8]
  rw [dE X w0_0d f0_0d b0_0_0_0k rfl,
      dE X w0_1d f0_0d b0_1_0_0k rfl,
      dE X w0_2d f0_0d b0_2_0_0k rfl,
      dE X w0_3d f0_0d b0_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4,5] (by decide) (by decide)
    (fun Y => evalPoly Y f0_0)) ?_
  congr 1; funext Y
  rw [← w0e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def w1_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem w1_0d : deg1 w1_0 := rfl
private def w1_1 : LP := [(4,64),(16,65),(16,72),(64,73)]
private theorem w1_1d : deg1 w1_1 := rfl
private def w1_2 : LP := [(4,512),(16,513),(16,520),(64,521)]
private theorem w1_2d : deg1 w1_2 := rfl
private def w1_3 : LP := [(16,576),(64,577),(64,584),(256,585)]
private theorem w1_3d : deg1 w1_3 := rfl
private theorem w1e : w1_0 ++ w1_1 ++ w1_2 ++ w1_3 = expandW [0,1,2,3] := rfl
private def f1_0 : LP := [(1,1)]
private theorem f1_0d : deg2 f1_0 := rfl
private def b1_0_0_0 : LS := [(0,1),(3,4),(4,4),(11,16)]
private theorem b1_0_0_0k : okD w1_0 f1_0 b1_0_0_0 := rfl
private def b1_1_0_0 : LS := [(4,4),(11,16),(13,16),(34,64)]
private theorem b1_1_0_0k : okD w1_1 f1_0 b1_1_0_0 := rfl
private def b1_2_0_0 : LS := [(4,4),(11,16),(13,16),(34,64)]
private theorem b1_2_0_0k : okD w1_2 f1_0 b1_2_0_0 := rfl
private def b1_3_0_0 : LS := [(13,16),(34,64),(36,64),(85,256)]
private theorem b1_3_0_0k : okD w1_3 f1_0 b1_3_0_0 := rfl
private def t1 : LS := [(0,1),(3,4),(4,12),(11,48),(13,48),(34,192),(36,64),(85,256)]
private theorem t1k : (((fromSparse b1_0_0_0).addTree (fromSparse b1_1_0_0)).addTree ((fromSparse b1_2_0_0).addTree (fromSparse b1_3_0_0))).eqTree (fromSparse t1) = true := rfl
private lemma t1_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t1).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t1k]
  simp only [evalSum_addTree8]
  rw [dE X w1_0d f1_0d b1_0_0_0k rfl,
      dE X w1_1d f1_0d b1_1_0_0k rfl,
      dE X w1_2d f1_0d b1_2_0_0k rfl,
      dE X w1_3d f1_0d b1_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,2,3] (by decide) (by decide)
    (fun Y => evalPoly Y f1_0)) ?_
  congr 1; funext Y
  rw [← w1e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def w2_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem w2_0d : deg1 w2_0 := rfl
private def w2_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem w2_1d : deg1 w2_1 := rfl
private def w2_2 : LP := [(4,32768),(16,32769),(16,32776),(64,32777)]
private theorem w2_2d : deg1 w2_2 := rfl
private def w2_3 : LP := [(16,36864),(64,36865),(64,36872),(256,36873)]
private theorem w2_3d : deg1 w2_3 := rfl
private theorem w2e : w2_0 ++ w2_1 ++ w2_2 ++ w2_3 = expandW [0,1,4,5] := rfl
private def f2_0 : LP := [(1,1),(1,8),(1,4096),(1,32768)]
private theorem f2_0d : deg2 f2_0 := rfl
private def b2_0_0_0 : LS := [(0,4),(1,8),(2,4),(3,8),(4,48),(6,48),(7,24),(11,32),(12,32),(15,64),(16,96),(23,32)]
private theorem b2_0_0_0k : okD w2_0 f2_0 b2_0_0_0 := rfl
private def b2_1_0_0 : LS := [(3,4),(4,24),(6,24),(7,12),(11,32),(12,32),(15,96),(16,224),(17,32),(21,32),(23,64),(37,64),(38,256),(39,128),(47,128),(53,448)]
private theorem b2_1_0_0k : okD w2_1 f2_0 b2_1_0_0 := rfl
private def b2_2_0_0 : LS := [(3,4),(4,24),(6,24),(7,12),(11,32),(12,32),(15,96),(16,224),(17,32),(21,32),(23,64),(37,64),(38,256),(39,128),(47,128),(53,448)]
private theorem b2_2_0_0k : okD w2_2 f2_0 b2_2_0_0 := rfl
private def b2_3_0_0 : LS := [(11,32),(12,32),(15,64),(16,96),(23,32),(37,128),(38,512),(39,256),(47,256),(53,896),(116,1024),(117,2048),(128,1024)]
private theorem b2_3_0_0k : okD w2_3 f2_0 b2_3_0_0 := rfl
private def t2 : LS := [(0,4),(1,8),(2,4),(3,16),(4,96),(6,96),(7,48),(11,128),(12,128),(15,320),(16,640),(17,64),(21,64),(23,192),(37,256),(38,1024),(39,512),(47,512),(53,1792),(116,1024),(117,2048),(128,1024)]
private theorem t2k : (((fromSparse b2_0_0_0).addTree (fromSparse b2_1_0_0)).addTree ((fromSparse b2_2_0_0).addTree (fromSparse b2_3_0_0))).eqTree (fromSparse t2) = true := rfl
private lemma t2_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t2).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t2k]
  simp only [evalSum_addTree8]
  rw [dE X w2_0d f2_0d b2_0_0_0k rfl,
      dE X w2_1d f2_0d b2_1_0_0k rfl,
      dE X w2_2d f2_0d b2_2_0_0k rfl,
      dE X w2_3d f2_0d b2_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4,5] (by decide) (by decide)
    (fun Y => evalPoly Y f2_0)) ?_
  congr 1; funext Y
  rw [← w2e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def w3_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem w3_0d : deg1 w3_0 := rfl
private theorem w3e : w3_0 = expandW [0,1] := rfl
private def f3_0 : LP := [(3,2),(-2,9),(-1,4097),(-1,16777217),(3,16),(-1,32776)]
private theorem f3_0d : deg2 f3_0 := rfl
private def f3_1 : LP := [(-1,134217736),(1,128)]
private theorem f3_1d : deg2 f3_1 := rfl
private def b3_0_0_0 : LS := [(10,18),(11,-42),(12,25),(13,2),(15,12),(16,-18),(23,2),(24,2),(31,72),(32,-96),(33,92),(34,8),(37,-24),(38,-12),(39,-72),(41,8),(53,16),(54,16),(79,288),(80,-384),(81,352),(87,-288),(88,240),(89,-288),(92,32),(117,32),(129,32)]
private theorem b3_0_0_0k : okD w3_0 f3_0 b3_0_0_0 := rfl
private def b3_0_0_1 : LS := [(11,-6),(12,12),(13,-2),(15,4),(16,-12),(23,2),(24,2),(32,-24),(33,48),(34,8),(35,16),(37,-8),(38,-32),(39,-24),(41,8),(42,-24),(53,16),(54,16),(83,192),(84,-64),(87,-96),(88,64),(89,-96),(92,32),(93,-96),(117,32),(129,32)]
private theorem b3_0_0_1k : okC w3_0 f3_0 f3_1 b3_0_0_1 := rfl
private def b3_0_1_1 : LS := [(10,1),(12,1),(16,-2),(32,8),(33,4),(38,-4),(42,-8),(82,16),(88,16),(93,-32)]
private theorem b3_0_1_1k : okD w3_0 f3_1 b3_0_1_1 := rfl
private def t3 : LS := [(10,19),(11,-48),(12,38),(15,16),(16,-32),(23,4),(24,4),(31,72),(32,-112),(33,144),(34,16),(35,16),(37,-32),(38,-48),(39,-96),(41,16),(42,-32),(53,32),(54,32),(79,288),(80,-384),(81,352),(82,16),(83,192),(84,-64),(87,-384),(88,320),(89,-384),(92,64),(93,-128),(117,64),(129,64)]
private theorem t3k : ((fromSparse b3_0_0_0).addTree ((fromSparse b3_0_0_1).addTree (fromSparse b3_0_1_1))).eqTree (fromSparse t3) = true := rfl
private lemma t3_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t3).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t3k]
  simp only [evalSum_addTree8]
  rw [dE X w3_0d f3_0d b3_0_0_0k rfl,
      cE X w3_0d f3_0d f3_1d b3_0_0_1k rfl,
      dE X w3_0d f3_1d b3_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide)
    (fun Y => evalPoly Y f3_0 + evalPoly Y f3_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w3e]
  exact (sq_blocks_2 (evalPoly Y w3_0) (evalPoly Y f3_0) (evalPoly Y f3_1)).symm

private def w4_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem w4_0d : deg1 w4_0 := rfl
private def w4_1 : LP := [(4,64),(16,65),(16,72),(64,73)]
private theorem w4_1d : deg1 w4_1 := rfl
private def w4_2 : LP := [(4,512),(16,513),(16,520),(64,521)]
private theorem w4_2d : deg1 w4_2 := rfl
private def w4_3 : LP := [(16,576),(64,577),(64,584),(256,585)]
private theorem w4_3d : deg1 w4_3 := rfl
private theorem w4e : w4_0 ++ w4_1 ++ w4_2 ++ w4_3 = expandW [0,1,2,3] := rfl
private def f4_0 : LP := [(3,4096),(-5,32768),(2,262144),(-3,16777216),(5,134217728),(-2,1073741824)]
private theorem f4_0d : deg2 f4_0 := rfl
private def b4_0_0_0 : LS := [(0,76),(1,-152),(2,76),(4,272),(5,-272),(6,-544),(7,336),(8,144),(9,64),(16,1088),(18,-1088),(22,128),(23,-960),(24,704),(26,-128),(27,256)]
private theorem b4_0_0_0k : okD w4_0 f4_0 b4_0_0_0 := rfl
private def b4_1_0_0 : LS := [(4,32),(5,-32),(6,-64),(7,272),(8,-448),(9,240),(16,1344),(18,-1344),(22,1088),(23,-256),(24,-1920),(26,-1088),(27,2176),(49,4864),(55,-4864),(59,-4864),(63,4864)]
private theorem b4_1_0_0k : okD w4_1 f4_0 b4_1_0_0 := rfl
private def b4_2_0_0 : LS := [(7,304),(8,-608),(9,304),(16,1088),(18,-1088),(22,1344),(24,-2176),(25,-256),(26,-1344),(27,2176),(29,256),(49,4352),(51,512),(55,-3840),(57,-1024),(59,-4352),(61,-512),(63,3840),(66,1024)]
private theorem b4_2_0_0k : okD w4_2 f4_0 b4_2_0_0 := rfl
private def b4_3_0_0 : LS := [(16,128),(18,-128),(22,1088),(24,-256),(25,-960),(26,-1088),(27,256),(29,960),(49,5376),(51,4352),(55,-1024),(57,-8704),(59,-5376),(61,-4352),(63,1024),(66,8704),(109,19456),(124,-19456),(142,-19456),(153,19456)]
private theorem b4_3_0_0k : okD w4_3 f4_0 b4_3_0_0 := rfl
private def t4 : LS := [(0,76),(1,-152),(2,76),(4,304),(5,-304),(6,-608),(7,912),(8,-912),(9,608),(16,3648),(18,-3648),(22,3648),(23,-1216),(24,-3648),(25,-1216),(26,-3648),(27,4864),(29,1216),(49,14592),(51,4864),(55,-9728),(57,-9728),(59,-14592),(61,-4864),(63,9728),(66,9728),(109,19456),(124,-19456),(142,-19456),(153,19456)]
private theorem t4k : (((fromSparse b4_0_0_0).addTree (fromSparse b4_1_0_0)).addTree ((fromSparse b4_2_0_0).addTree (fromSparse b4_3_0_0))).eqTree (fromSparse t4) = true := rfl
private lemma t4_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t4).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t4k]
  simp only [evalSum_addTree8]
  rw [dE X w4_0d f4_0d b4_0_0_0k rfl,
      dE X w4_1d f4_0d b4_1_0_0k rfl,
      dE X w4_2d f4_0d b4_2_0_0k rfl,
      dE X w4_3d f4_0d b4_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,2,3] (by decide) (by decide)
    (fun Y => evalPoly Y f4_0)) ?_
  congr 1; funext Y
  rw [← w4e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def w5_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w5_0d : deg1 w5_0 := rfl
private theorem w5e : w5_0 = expandW [0,5] := rfl
private def f5_0 : LP := [(-3,1),(-3,32768),(1,1073741824),(-3,2),(1,65),(-8,32769)]
private theorem f5_0d : deg2 f5_0 := rfl
private def f5_1 : LP := [(3,262145),(1,16777217),(3,134217729),(6,16),(-1,4104),(-1,1073741832)]
private theorem f5_1d : deg2 f5_1 := rfl
private def f5_2 : LP := [(6,128),(3,32832),(-2,134217792),(-3,1073741888),(6,8192),(-1,1073745920)]
private theorem f5_2d : deg2 f5_2 := rfl
private def f5_3 : LP := [(-3,65536),(1,294912),(3,16809984),(1,134250496),(6,524288),(-2,17039360)]
private theorem f5_3d : deg2 f5_3 := rfl
private def f5_4 : LP := [(-3,1074003968),(6,33554432),(-3,1090519040),(6,268435456),(-3,1207959552),(-4,2147483648)]
private theorem f5_4d : deg2 f5_4 := rfl
private def b5_0_0_0 : LS := [(0,19),(2,6),(3,90),(4,-6),(6,2),(7,284),(8,-6),(9,-64),(10,81),(11,-30),(12,1),(16,8),(17,840),(19,-64),(21,808),(22,-24),(27,8),(28,-328),(31,36),(32,-24),(33,4),(40,516),(43,-184),(44,4),(48,2528),(50,-160),(64,32),(65,-96),(71,-256),(91,144),(95,-96),(97,16),(104,768),(107,-256),(111,1024)]
private theorem b5_0_0_0k : okD w5_0 f5_0 b5_0_0_0 := rfl
private def b5_0_0_1 : LS := [(4,-78),(6,14),(7,-26),(8,-18),(9,-2),(11,-30),(12,-324),(13,12),(15,-328),(16,14),(17,-180),(18,-4),(19,-52),(22,-376),(23,64),(27,104),(32,-24),(33,-144),(35,48),(37,32),(38,-2064),(39,24),(40,-144),(41,40),(42,-8),(43,-136),(50,-1120),(52,-1104),(53,344),(55,-8),(56,24),(60,24),(62,200),(63,-8),(64,376),(69,160),(73,-32),(89,-576),(93,192),(95,-96),(102,-1536),(107,-256),(113,-1536),(115,-576),(116,96),(119,-32),(122,96),(128,256),(140,96),(146,32),(149,-32),(150,96),(168,256)]
private theorem b5_0_0_1k : okC w5_0 f5_0 f5_1 b5_0_0_1 := rfl
private def b5_0_0_2 : LS := [(4,-102),(6,14),(7,-44),(8,42),(11,12),(12,-504),(15,-342),(16,78),(17,-72),(19,-190),(21,-144),(22,-112),(24,-34),(26,128),(27,280),(33,-240),(38,-2040),(39,72),(43,48),(44,-1096),(50,-1488),(52,-480),(54,40),(60,672),(62,360),(64,800),(68,-72),(69,544),(89,-576),(97,-384),(102,-1536),(107,-288),(108,-1440),(113,-768),(129,192),(140,192),(141,-64),(144,512),(148,-96),(150,384),(167,768),(168,256),(173,-32)]
private theorem b5_0_0_2k : okC w5_0 f5_0 f5_2 b5_0_0_2 := rfl
private def b5_0_0_3 : LS := [(3,18),(4,-36),(7,-42),(10,72),(11,-48),(12,-144),(15,48),(16,28),(17,96),(19,-446),(21,-90),(22,-234),(24,-34),(26,130),(27,46),(28,-24),(40,480),(43,-344),(44,-960),(47,48),(48,480),(50,-2048),(52,-552),(54,32),(56,16),(60,704),(62,216),(64,64),(65,-96),(68,-80),(69,120),(104,768),(107,-800),(108,-1536),(111,288),(113,-1632),(131,192),(132,32),(140,192),(144,544),(158,-64),(165,96)]
private theorem b5_0_0_3k : okC w5_0 f5_0 f5_3 b5_0_0_3 := rfl
private def b5_0_0_4 : LS := [(3,-8),(4,-66),(6,54),(7,-24),(8,54),(12,-324),(15,96),(16,166),(17,-64),(18,-6),(19,-744),(21,-108),(22,264),(23,-6),(24,-6),(27,576),(28,256),(33,-144),(38,48),(39,72),(44,-2064),(47,-32),(48,-48),(49,-24),(50,-2016),(52,144),(53,-24),(56,-24),(60,48),(62,384),(63,-24),(64,1240),(65,-128),(68,-24),(69,1584),(71,1376),(73,-24),(97,-576),(108,-3072),(113,-576),(144,192),(148,192),(150,288),(159,-96),(160,-96),(161,576),(167,2304),(168,-128),(169,384),(177,-96),(183,1024)]
private theorem b5_0_0_4k : okC w5_0 f5_0 f5_4 b5_0_0_4 := rfl
private def b5_0_1_1 : LS := [(10,36),(12,1),(15,36),(16,18),(17,-24),(18,-2),(19,42),(21,20),(24,-20),(26,-6),(28,20),(32,288),(33,4),(38,192),(39,-72),(41,136),(43,-72),(44,148),(47,8),(48,72),(50,80),(54,136),(55,-56),(63,-24),(64,16),(65,72),(68,-32),(69,72),(87,576),(97,16),(105,576),(113,288),(116,-192),(119,-32),(120,576),(122,96),(128,16),(129,192),(130,-192),(140,96),(146,-192),(159,-96),(160,-96),(161,288),(165,16),(173,-32),(177,32)]
private theorem b5_0_1_1k : okD w5_0 f5_1 b5_0_1_1 := rfl
private def b5_0_1_2 : LS := [(12,72),(13,12),(15,72),(16,-18),(17,-12),(18,-20),(19,60),(21,72),(22,-12),(23,-2),(24,-22),(26,12),(27,4),(28,-20),(35,336),(38,768),(39,-96),(41,96),(42,-200),(44,288),(47,576),(49,-48),(50,-48),(53,-24),(54,56),(55,8),(60,216),(62,24),(63,-72),(64,-176),(68,-136),(69,40),(73,-24),(93,1344),(105,1152),(116,-192),(120,1152),(121,-192),(128,1152),(130,-96),(132,288),(138,-384),(141,576),(144,96),(147,-768),(148,192),(149,-32),(157,128),(158,-64),(159,-384),(160,-576),(165,96),(176,96),(177,-448),(185,32)]
private theorem b5_0_1_2k : okC w5_0 f5_1 f5_2 b5_0_1_2 := rfl
private def b5_0_1_3 : LS := [(12,-36),(13,12),(15,6),(16,12),(17,36),(18,-6),(19,-4),(21,72),(22,-6),(24,12),(26,14),(27,8),(28,12),(33,-144),(35,48),(37,24),(38,-96),(41,32),(42,-56),(43,24),(44,200),(47,288),(48,144),(50,192),(52,-24),(53,24),(54,112),(55,-40),(56,112),(60,72),(62,48),(63,24),(64,-72),(68,-48),(69,48),(71,144),(89,-576),(93,192),(108,288),(113,-96),(116,96),(119,-64),(120,576),(121,-192),(129,192),(130,-96),(131,1152),(132,320),(141,-64),(144,320),(149,-32),(150,96),(157,64),(158,-192),(160,-288),(165,192),(167,576),(173,-416),(188,64)]
private theorem b5_0_1_3k : okC w5_0 f5_1 f5_3 b5_0_1_3 := rfl
private def b5_0_1_4 : LS := [(11,12),(12,72),(15,18),(16,-26),(17,44),(18,-24),(19,-72),(21,24),(22,-72),(24,-24),(27,-18),(28,44),(33,48),(35,288),(38,408),(41,-48),(42,-240),(43,192),(44,144),(47,304),(48,144),(49,-72),(50,-432),(52,64),(54,-48),(56,-408),(60,-144),(62,-168),(63,-24),(64,-80),(68,-24),(69,-80),(71,144),(73,-144),(93,1152),(97,192),(107,576),(120,576),(121,-384),(131,1344),(141,576),(147,-768),(148,-96),(158,-1344),(159,-288),(160,-192),(161,128),(165,-1344),(167,-192),(168,-128),(176,288),(185,-448)]
private theorem b5_0_1_4k : okC w5_0 f5_1 f5_4 b5_0_1_4 := rfl
private def b5_0_2_2 : LS := [(10,72),(11,-36),(12,9),(16,12),(19,12),(21,86),(22,-48),(26,-6),(27,4),(28,-24),(32,432),(37,-144),(38,36),(40,144),(43,-192),(44,180),(47,288),(48,180),(50,244),(52,-96),(54,144),(56,-72),(60,-240),(62,-72),(64,-192),(68,8),(87,576),(95,576),(107,576),(113,144),(120,576),(131,1152),(140,-384),(144,-128),(146,-768),(148,144),(158,-576),(165,-272),(173,-384),(188,64)]
private theorem b5_0_2_2k : okD w5_0 f5_2 b5_0_2_2 := rfl
private def b5_0_2_3 : LS := [(12,108),(13,-24),(15,36),(16,30),(17,-18),(18,4),(19,-28),(21,-36),(22,30),(23,4),(24,-18),(26,8),(27,-42),(28,54),(33,-144),(35,336),(38,1056),(39,24),(40,-72),(41,-192),(42,-152),(43,96),(44,-16),(47,48),(48,-144),(49,-24),(50,-96),(54,-24),(55,80),(56,-24),(60,104),(63,-8),(64,-120),(65,72),(68,-80),(69,72),(71,144),(73,-72),(89,-576),(93,1344),(105,576),(113,-576),(115,-288),(120,576),(122,96),(129,1344),(131,192),(138,-384),(140,288),(141,-64),(144,192),(147,-768),(149,-32),(150,96),(157,64),(158,-64),(159,-192),(160,-480),(161,576),(167,576),(173,-800),(176,192),(185,-288),(188,128)]
private theorem b5_0_2_3k : okC w5_0 f5_2 f5_3 b5_0_2_3 := rfl
private def b5_0_2_4 : LS := [(11,24),(12,24),(13,-18),(15,40),(16,-192),(17,-16),(18,6),(19,-18),(21,168),(22,-36),(24,-18),(27,-18),(28,36),(35,288),(38,96),(39,96),(41,-192),(42,-288),(44,-48),(47,576),(49,-24),(50,384),(52,-32),(53,-216),(54,-448),(55,96),(56,-384),(60,-24),(62,72),(63,24),(64,-336),(68,-72),(69,-72),(71,432),(73,-72),(93,1152),(131,1152),(140,-384),(141,576),(144,1152),(147,-1920),(148,-768),(149,288),(150,384),(158,-1728),(159,-96),(160,-192),(161,128),(165,-768),(167,192),(168,1152),(173,160),(176,384),(177,-864),(185,-288)]
private theorem b5_0_2_4k : okC w5_0 f5_2 f5_4 b5_0_2_4 := rfl
private def b5_0_3_3 : LS := [(10,45),(12,-34),(15,2),(16,18),(17,-42),(19,50),(21,13),(22,-12),(24,-4),(31,36),(32,96),(33,-88),(37,8),(38,48),(39,24),(40,108),(43,-24),(44,-8),(48,36),(50,20),(52,-168),(54,-16),(56,24),(60,152),(62,8),(64,48),(68,-16),(91,144),(95,384),(97,-352),(113,144),(115,-288),(122,96),(140,-96),(141,512),(144,-128),(146,32),(148,192),(158,-64)]
private theorem b5_0_3_3k : okD w5_0 f5_3 b5_0_3_3 := rfl
private def b5_0_3_4 : LS := [(11,-24),(12,-84),(15,40),(16,-4),(17,12),(18,-12),(19,-66),(21,132),(22,30),(23,-12),(24,-24),(33,-96),(37,-144),(38,-48),(39,144),(43,-48),(44,-336),(47,272),(48,96),(49,-96),(50,312),(52,-24),(53,-192),(54,176),(55,48),(56,-144),(60,48),(62,-120),(63,-48),(64,-208),(68,-96),(69,72),(71,384),(73,-48),(97,-384),(107,576),(113,-576),(120,576),(131,192),(140,-384),(144,1344),(146,-576),(148,-768),(150,576),(158,-192),(159,-384),(160,-384),(161,288),(165,-288),(167,-384),(168,896),(169,384),(173,-128),(176,192),(177,-768)]
private theorem b5_0_3_4k : okC w5_0 f5_3 f5_4 b5_0_3_4 := rfl
private def b5_0_4_4 : LS := [(10,88),(12,3),(13,-54),(15,36),(16,-72),(32,288),(37,-288),(38,300),(39,288),(40,416),(41,-288),(42,-144),(44,-276),(53,-72),(56,-144),(62,72),(64,-144),(95,1152),(129,1152),(146,-1152),(147,-1152),(148,-1104),(149,288),(150,1152),(151,256),(158,-576),(173,288),(177,-288)]
private theorem b5_0_4_4k : okD w5_0 f5_4 b5_0_4_4 := rfl
private def t5 : LS := [(0,19),(2,6),(3,100),(4,-288),(6,84),(7,148),(8,72),(9,-66),(10,394),(11,-120),(12,-1160),(13,-60),(15,-240),(16,72),(17,600),(18,-64),(19,-1520),(21,1017),(22,-608),(23,48),(24,-192),(26,280),(27,952),(28,26),(31,72),(32,1056),(33,-944),(35,1344),(37,-512),(38,-1296),(39,576),(40,1448),(41,-416),(42,-1088),(43,-640),(44,-3840),(47,2376),(48,3488),(49,-288),(50,-6176),(52,-2272),(53,-160),(54,160),(55,128),(56,-1024),(60,1632),(62,1024),(63,-160),(64,1248),(65,-176),(68,-672),(69,2560),(71,2368),(73,-416),(87,1152),(89,-2304),(91,288),(93,5376),(95,1920),(97,-1472),(102,-3072),(104,1536),(105,2304),(107,128),(108,-5760),(111,1312),(113,-5184),(115,-1152),(116,-192),(119,-128),(120,4608),(121,-768),(122,384),(128,1424),(129,3072),(130,-384),(131,5376),(132,640),(138,-768),(140,-384),(141,2048),(144,4096),(146,-2624),(147,-5376),(148,-2112),(149,448),(150,3072),(151,256),(157,256),(158,-4864),(159,-1536),(160,-2304),(161,1984),(165,-2272),(167,3840),(168,2304),(169,768),(173,-1344),(176,1152),(177,-2432),(183,1024),(185,-992),(188,256)]
private theorem t5k : ((((fromSparse b5_0_0_0).addTree ((fromSparse b5_0_0_1).addTree (fromSparse b5_0_0_2))).addTree (((fromSparse b5_0_0_3).addTree (fromSparse b5_0_0_4)).addTree ((fromSparse b5_0_1_1).addTree (fromSparse b5_0_1_2)))).addTree ((((fromSparse b5_0_1_3).addTree (fromSparse b5_0_1_4)).addTree ((fromSparse b5_0_2_2).addTree (fromSparse b5_0_2_3))).addTree (((fromSparse b5_0_2_4).addTree (fromSparse b5_0_3_3)).addTree ((fromSparse b5_0_3_4).addTree (fromSparse b5_0_4_4))))).eqTree (fromSparse t5) = true := rfl
private lemma t5_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t5).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t5k]
  simp only [evalSum_addTree8]
  rw [dE X w5_0d f5_0d b5_0_0_0k rfl,
      cE X w5_0d f5_0d f5_1d b5_0_0_1k rfl,
      cE X w5_0d f5_0d f5_2d b5_0_0_2k rfl,
      cE X w5_0d f5_0d f5_3d b5_0_0_3k rfl,
      cE X w5_0d f5_0d f5_4d b5_0_0_4k rfl,
      dE X w5_0d f5_1d b5_0_1_1k rfl,
      cE X w5_0d f5_1d f5_2d b5_0_1_2k rfl,
      cE X w5_0d f5_1d f5_3d b5_0_1_3k rfl,
      cE X w5_0d f5_1d f5_4d b5_0_1_4k rfl,
      dE X w5_0d f5_2d b5_0_2_2k rfl,
      cE X w5_0d f5_2d f5_3d b5_0_2_3k rfl,
      cE X w5_0d f5_2d f5_4d b5_0_2_4k rfl,
      dE X w5_0d f5_3d b5_0_3_3k rfl,
      cE X w5_0d f5_3d f5_4d b5_0_3_4k rfl,
      dE X w5_0d f5_4d b5_0_4_4k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f5_0 + evalPoly Y f5_1 + evalPoly Y f5_2 + evalPoly Y f5_3 + evalPoly Y f5_4)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w5e]
  exact (sq_blocks_5 (evalPoly Y w5_0) (evalPoly Y f5_0) (evalPoly Y f5_1) (evalPoly Y f5_2) (evalPoly Y f5_3) (evalPoly Y f5_4)).symm

private def w6_0 : LP := [(1,0),(4,1)]
private theorem w6_0d : deg1 w6_0 := rfl
private theorem w6e : w6_0 = expandW [0] := rfl
private def f6_0 : LP := [(5,1),(-5,16),(1,72),(1,134217736),(-5,128),(1,262208),(1,1073741888),(-5,8192)]
private theorem f6_0d : deg2 f6_0 := rfl
private def f6_1 : LP := [(1,16781312),(1,65536),(-1,1073774592),(1,524288),(-1,134479872),(-5,33554432),(1,150994944),(1,1090519040)]
private theorem f6_1d : deg2 f6_1 := rfl
private def f6_2 : LP := [(1,268435456),(1,2147483648)]
private theorem f6_2d : deg2 f6_2 := rfl
private def b6_0_0_0 : LS := [(0,25),(3,100),(4,-150),(5,10),(6,30),(10,75),(11,-50),(12,-546),(13,42),(15,6),(16,80),(21,100),(22,-30),(23,2),(24,2),(32,300),(34,-80),(35,204),(37,-120),(38,12),(41,32),(42,-120),(47,400),(49,-40),(53,-40),(55,8),(56,-80),(63,8)]
private theorem b6_0_0_0k : okD w6_0 f6_0 b6_0_0_0 := rfl
private def b6_0_0_1 : LS := [(4,-50),(5,10),(6,20),(7,20),(9,-20),(11,-8),(12,-190),(13,44),(15,4),(16,26),(19,54),(21,160),(22,-56),(24,6),(26,4),(28,-80),(34,-40),(35,200),(38,-160),(39,8),(42,-64),(47,400),(49,-104),(50,-80),(53,-144),(55,64),(56,-112),(59,8),(62,240),(63,-40),(64,-24),(68,8),(69,16)]
private theorem b6_0_0_1k : okC w6_0 f6_0 f6_1 b6_0_0_1 := rfl
private def b6_0_0_2 : LS := [(7,20),(11,4),(12,-20),(13,2),(16,8),(21,40),(22,2),(38,-80),(39,16),(42,8),(49,16),(50,-160),(56,16),(69,8)]
private theorem b6_0_0_2k : okC w6_0 f6_0 f6_2 b6_0_0_2 := rfl
private def b6_0_1_1 : LS := [(10,27),(11,-30),(12,5),(13,2),(16,8),(17,-4),(18,-4),(19,16),(21,-18),(22,4),(23,2),(24,-4),(32,100),(34,-40),(35,4),(37,-80),(38,8),(40,8),(41,24),(44,8),(49,16),(50,-80),(56,16),(62,64),(63,-32),(64,-16),(65,-16),(69,16),(71,8),(73,8)]
private theorem b6_0_1_1k : okD w6_0 f6_1 b6_0_1_1 := rfl
private def b6_0_1_2 : LS := [(11,4),(12,-16),(13,4),(15,-4),(16,4),(17,-4),(21,4),(38,-80),(39,16),(42,16),(44,16),(49,16),(62,-16),(65,-16),(71,16)]
private theorem b6_0_1_2k : okC w6_0 f6_1 f6_2 b6_0_1_2 := rfl
private def b6_0_2_2 : LS := [(10,2),(12,2),(40,8),(44,8)]
private theorem b6_0_2_2k : okD w6_0 f6_2 b6_0_2_2 := rfl
private def t6 : LS := [(0,25),(3,100),(4,-200),(5,20),(6,50),(7,40),(9,-20),(10,104),(11,-80),(12,-765),(13,94),(15,6),(16,126),(17,-8),(18,-4),(19,70),(21,286),(22,-80),(23,4),(24,4),(26,4),(28,-80),(32,400),(34,-160),(35,408),(37,-200),(38,-300),(39,40),(40,16),(41,56),(42,-160),(44,32),(47,800),(49,-96),(50,-320),(53,-184),(55,72),(56,-160),(59,8),(62,288),(63,-64),(64,-40),(65,-32),(68,8),(69,40),(71,24),(73,8)]
private theorem t6k : (((fromSparse b6_0_0_0).addTree ((fromSparse b6_0_0_1).addTree (fromSparse b6_0_0_2))).addTree ((fromSparse b6_0_1_1).addTree ((fromSparse b6_0_1_2).addTree (fromSparse b6_0_2_2)))).eqTree (fromSparse t6) = true := rfl
private lemma t6_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t6).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t6k]
  simp only [evalSum_addTree8]
  rw [dE X w6_0d f6_0d b6_0_0_0k rfl,
      cE X w6_0d f6_0d f6_1d b6_0_0_1k rfl,
      cE X w6_0d f6_0d f6_2d b6_0_0_2k rfl,
      dE X w6_0d f6_1d b6_0_1_1k rfl,
      cE X w6_0d f6_1d f6_2d b6_0_1_2k rfl,
      dE X w6_0d f6_2d b6_0_2_2k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0] (by decide) (by decide)
    (fun Y => evalPoly Y f6_0 + evalPoly Y f6_1 + evalPoly Y f6_2)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w6e]
  exact (sq_blocks_3 (evalPoly Y w6_0) (evalPoly Y f6_0) (evalPoly Y f6_1) (evalPoly Y f6_2)).symm

private def w7_0 : LP := [(1,0)]
private theorem w7_0d : deg1 w7_0 := rfl
private theorem w7e : w7_0 = expandW [] := rfl
private def f7_0 : LP := [(2,9),(-2,65),(-3,4097),(-10,32769),(6,262145),(3,16777217),(12,134217729),(-9,1073741825),(1,16),(-10,4104)]
private theorem f7_0d : deg2 f7_0 := rfl
private def f7_1 : LP := [(-6,32776),(3,262152),(12,16777224),(8,134217736),(-3,1073741832),(-1,128),(6,4160),(3,32832),(9,262208),(-9,16777280)]
private theorem f7_1d : deg2 f7_1 := rfl
private def f7_2 : LP := [(-3,134217792),(-12,1073741888),(-1,8192),(-12,36864),(8,266240),(-2,134221824),(2,1073745920),(-2,65536),(3,294912),(-2,16809984)]
private theorem f7_2d : deg2 f7_2 := rfl
private def f7_3 : LP := [(-2,134250496),(3,524288),(2,17039360),(2,1074003968),(1,33554432),(9,150994944),(-6,1090519040),(1,268435456),(-3,1207959552),(-2,2147483648)]
private theorem f7_3d : deg2 f7_3 := rfl
private def b7_0_0_0 : LS := [(10,1),(11,4),(12,26),(13,-30),(15,4),(16,82),(17,-20),(18,-20),(19,-68),(21,461),(22,-684),(23,200),(24,-360),(27,180),(28,324)]
private theorem b7_0_0_0k : okD w7_0 f7_0 b7_0_0_0 := rfl
private def b7_0_0_1 : LS := [(11,8),(12,-2),(13,-4),(15,-16),(16,600),(17,24),(18,-468),(19,-162),(22,-390),(23,552),(24,-1824),(26,162),(27,1020),(28,60)]
private theorem b7_0_0_1k : okC w7_0 f7_0 f7_1 b7_0_0_1 := rfl
private def b7_0_0_2 : LS := [(11,6),(12,-4),(13,-6),(15,114),(16,754),(17,60),(18,-598),(19,-270),(21,-2),(22,-64),(23,-152),(24,-500),(26,138),(27,944)]
private theorem b7_0_0_2k : okC w7_0 f7_0 f7_2 b7_0_0_2 := rfl
private def b7_0_0_3 : LS := [(11,6),(12,2),(13,-10),(15,24),(16,312),(17,96),(18,-330),(19,-358),(21,4),(22,40),(23,60),(24,-536),(26,-6),(27,428),(28,168)]
private theorem b7_0_0_3k : okC w7_0 f7_0 f7_3 b7_0_0_3 := rfl
private def b7_0_1_1 : LS := [(10,1),(11,-18),(12,181),(13,-96),(16,284),(18,-6),(19,-246),(21,288),(22,-378),(23,-90),(26,144),(27,402),(28,18)]
private theorem b7_0_1_1k : okD w7_0 f7_1 b7_0_1_1 := rfl
private def b7_0_1_2 : LS := [(11,48),(13,-248),(15,294),(16,308),(17,-18),(18,-452),(19,-528),(21,6),(22,20),(23,-174),(24,-768),(26,140),(27,446),(28,2)]
private theorem b7_0_1_2k : okC w7_0 f7_1 f7_2 b7_0_1_2 := rfl
private def b7_0_1_3 : LS := [(11,70),(12,-2),(13,-24),(15,204),(16,308),(17,36),(18,-450),(19,-418),(21,-4),(22,46),(24,-112),(26,234),(27,176),(28,156)]
private theorem b7_0_1_3k : okC w7_0 f7_1 f7_3 b7_0_1_3 := rfl
private def b7_0_2_2 : LS := [(10,5),(11,44),(12,365),(13,-254),(15,12),(16,200),(17,8),(18,-296),(19,-136),(21,21),(22,64),(23,8),(24,-26),(26,288),(27,120),(28,18)]
private theorem b7_0_2_2k : okD w7_0 f7_2 b7_0_2_2 := rfl
private def b7_0_2_3 : LS := [(11,122),(12,-24),(13,-192),(15,312),(16,-178),(17,-22),(18,-296),(19,-42),(21,6),(22,92),(23,-322),(24,346),(26,-12)]
private theorem b7_0_2_3k : okC w7_0 f7_2 f7_3 b7_0_2_3 := rfl
private def b7_0_3_3 : LS := [(10,15),(11,54),(12,116),(13,-180),(15,-68),(16,-70),(17,16),(18,48),(19,40),(21,16),(22,54),(23,-8),(24,-8)]
private theorem b7_0_3_3k : okD w7_0 f7_3 b7_0_3_3 := rfl
private def t7 : LS := [(10,22),(11,344),(12,658),(13,-1044),(15,880),(16,2600),(17,180),(18,-2868),(19,-2188),(21,796),(22,-1200),(23,74),(24,-3788),(26,1088),(27,3716),(28,746)]
private theorem t7k : ((((fromSparse b7_0_0_0).addTree (fromSparse b7_0_0_1)).addTree ((fromSparse b7_0_0_2).addTree ((fromSparse b7_0_0_3).addTree (fromSparse b7_0_1_1)))).addTree (((fromSparse b7_0_1_2).addTree (fromSparse b7_0_1_3)).addTree ((fromSparse b7_0_2_2).addTree ((fromSparse b7_0_2_3).addTree (fromSparse b7_0_3_3))))).eqTree (fromSparse t7) = true := rfl
private lemma t7_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t7).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t7k]
  simp only [evalSum_addTree8]
  rw [dE X w7_0d f7_0d b7_0_0_0k rfl,
      cE X w7_0d f7_0d f7_1d b7_0_0_1k rfl,
      cE X w7_0d f7_0d f7_2d b7_0_0_2k rfl,
      cE X w7_0d f7_0d f7_3d b7_0_0_3k rfl,
      dE X w7_0d f7_1d b7_0_1_1k rfl,
      cE X w7_0d f7_1d f7_2d b7_0_1_2k rfl,
      cE X w7_0d f7_1d f7_3d b7_0_1_3k rfl,
      dE X w7_0d f7_2d b7_0_2_2k rfl,
      cE X w7_0d f7_2d f7_3d b7_0_2_3k rfl,
      dE X w7_0d f7_3d b7_0_3_3k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [] (by decide) (by decide)
    (fun Y => evalPoly Y f7_0 + evalPoly Y f7_1 + evalPoly Y f7_2 + evalPoly Y f7_3)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w7e]
  exact (sq_blocks_4 (evalPoly Y w7_0) (evalPoly Y f7_0) (evalPoly Y f7_1) (evalPoly Y f7_2) (evalPoly Y f7_3)).symm

private def w8_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem w8_0d : deg1 w8_0 := rfl
private def w8_1 : LP := [(4,32768),(16,32769),(16,32776),(64,32777)]
private theorem w8_1d : deg1 w8_1 := rfl
private def w8_2 : LP := [(4,262144),(16,262145),(16,262152),(64,262153)]
private theorem w8_2d : deg1 w8_2 := rfl
private def w8_3 : LP := [(16,294912),(64,294913),(64,294920),(256,294921)]
private theorem w8_3d : deg1 w8_3 := rfl
private theorem w8e : w8_0 ++ w8_1 ++ w8_2 ++ w8_3 = expandW [0,1,5,6] := rfl
private def f8_0 : LP := [(2,1),(-3,8),(-1,64),(1,4096),(3,32768),(-2,262144)]
private theorem f8_0d : deg2 f8_0 := rfl
private def b8_0_0_0 : LS := [(0,28),(1,-30),(2,2),(3,52),(4,-44),(5,8),(6,-48),(7,112),(8,-80),(11,208),(12,-192),(13,48),(15,-224),(16,256),(18,-64),(19,64),(22,64),(23,96),(24,-256)]
private theorem b8_0_0_0k : okD w8_0 f8_0 b8_0_0_0 := rfl
private def b8_1_0_0 : LS := [(3,36),(4,-40),(5,-16),(6,32),(7,44),(8,-56),(11,288),(12,-288),(15,-32),(16,32),(17,208),(18,-96),(19,-176),(21,192),(22,-224),(23,32),(24,64),(37,576),(38,-1920),(39,832),(41,384),(42,-192),(47,768),(49,-384),(53,320),(55,-128),(56,-256)]
private theorem b8_1_0_0k : okD w8_1 f8_0 b8_1_0_0 := rfl
private def b8_2_0_0 : LS := [(3,16),(4,-4),(5,24),(6,-80),(7,68),(8,-24),(15,192),(16,-320),(17,336),(18,224),(19,-272),(21,64),(22,160),(23,-128),(24,-256),(41,64),(42,128),(43,832),(44,-768),(49,256),(50,256),(52,256),(54,-256),(55,-128),(56,-640)]
private theorem b8_2_0_0k : okD w8_2 f8_0 b8_2_0_0 := rfl
private def b8_3_0_0 : LS := [(11,208),(12,-192),(13,48),(15,-224),(16,256),(18,-64),(19,64),(22,64),(23,96),(24,-256),(37,576),(38,-1920),(39,832),(41,448),(42,-64),(43,832),(44,-768),(47,768),(49,-128),(50,256),(52,256),(53,320),(54,-256),(55,-256),(56,-896),(118,4608),(119,3584),(120,-6144),(121,-2048),(122,2048),(129,-4608),(130,-1024),(131,6144),(132,-2048),(136,-512)]
private theorem b8_3_0_0k : okD w8_3 f8_0 b8_3_0_0 := rfl
private def t8 : LS := [(0,28),(1,-30),(2,2),(3,104),(4,-88),(5,16),(6,-96),(7,224),(8,-160),(11,704),(12,-672),(13,96),(15,-288),(16,224),(17,544),(19,-320),(21,256),(22,64),(23,96),(24,-704),(37,1152),(38,-3840),(39,1664),(41,896),(42,-128),(43,1664),(44,-1536),(47,1536),(49,-256),(50,512),(52,512),(53,640),(54,-512),(55,-512),(56,-1792),(118,4608),(119,3584),(120,-6144),(121,-2048),(122,2048),(129,-4608),(130,-1024),(131,6144),(132,-2048),(136,-512)]
private theorem t8k : (((fromSparse b8_0_0_0).addTree (fromSparse b8_1_0_0)).addTree ((fromSparse b8_2_0_0).addTree (fromSparse b8_3_0_0))).eqTree (fromSparse t8) = true := rfl
private lemma t8_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t8).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t8k]
  simp only [evalSum_addTree8]
  rw [dE X w8_0d f8_0d b8_0_0_0k rfl,
      dE X w8_1d f8_0d b8_1_0_0k rfl,
      dE X w8_2d f8_0d b8_2_0_0k rfl,
      dE X w8_3d f8_0d b8_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,5,6] (by decide) (by decide)
    (fun Y => evalPoly Y f8_0)) ?_
  congr 1; funext Y
  rw [← w8e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def w9_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w9_0d : deg1 w9_0 := rfl
private theorem w9e : w9_0 = expandW [0,5] := rfl
private def f9_0 : LP := [(4,2),(-2,9),(-2,4097),(2,32776),(-1,128),(2,36864)]
private theorem f9_0d : deg2 f9_0 := rfl
private def f9_1 : LP := [(-4,65536),(1,524288),(-1,33554432),(1,268435456)]
private theorem f9_1d : deg2 f9_1 := rfl
private def b9_0_0_0 : LS := [(10,17),(11,-32),(12,8),(13,4),(16,32),(22,-4),(23,-16),(31,64),(32,-124),(33,32),(35,16),(37,64),(38,-48),(40,68),(44,-32),(47,112),(50,-16),(53,-64),(89,256),(90,-512),(91,256),(95,16),(96,64),(97,-128),(102,-256),(103,512),(106,-64),(116,256),(120,64),(128,-256),(132,-64)]
private theorem b9_0_0_0k : okD w9_0 f9_0 b9_0_0_0 := rfl
private def b9_0_0_1 : LS := [(11,-32),(12,-10),(13,12),(16,32),(21,-8),(22,-12),(32,-128),(33,-32),(35,48),(38,32),(44,-32),(47,88),(48,-160),(50,32),(71,8),(90,-512),(96,192),(97,-128),(103,512),(106,-192),(111,-512),(113,384),(120,192),(129,-32),(132,-192),(144,-32),(168,32)]
private theorem b9_0_0_1k : okC w9_0 f9_0 f9_1 b9_0_0_1 := rfl
private def b9_0_1_1 : LS := [(10,19),(12,-18),(21,8),(31,64),(32,12),(33,-64),(38,-16),(40,76),(44,-64),(47,8),(48,32),(50,16),(71,8),(91,256),(95,48),(97,-256),(113,128),(129,-32),(144,-32),(168,32)]
private theorem b9_0_1_1k : okD w9_0 f9_1 b9_0_1_1 := rfl
private def t9 : LS := [(10,36),(11,-64),(12,-20),(13,16),(16,64),(22,-16),(23,-16),(31,128),(32,-240),(33,-64),(35,64),(37,64),(38,-32),(40,144),(44,-128),(47,208),(48,-128),(50,32),(53,-64),(71,16),(89,256),(90,-1024),(91,512),(95,64),(96,256),(97,-512),(102,-256),(103,1024),(106,-256),(111,-512),(113,512),(116,256),(120,256),(128,-256),(129,-64),(132,-256),(144,-64),(168,64)]
private theorem t9k : ((fromSparse b9_0_0_0).addTree ((fromSparse b9_0_0_1).addTree (fromSparse b9_0_1_1))).eqTree (fromSparse t9) = true := rfl
private lemma t9_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t9).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t9k]
  simp only [evalSum_addTree8]
  rw [dE X w9_0d f9_0d b9_0_0_0k rfl,
      cE X w9_0d f9_0d f9_1d b9_0_0_1k rfl,
      dE X w9_0d f9_1d b9_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f9_0 + evalPoly Y f9_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w9e]
  exact (sq_blocks_2 (evalPoly Y w9_0) (evalPoly Y f9_0) (evalPoly Y f9_1)).symm

private def w10_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem w10_0d : deg1 w10_0 := rfl
private def w10_1 : LP := [(4,32768),(16,32769),(16,32776),(64,32777)]
private theorem w10_1d : deg1 w10_1 := rfl
private def w10_2 : LP := [(4,262144),(16,262145),(16,262152),(64,262153)]
private theorem w10_2d : deg1 w10_2 := rfl
private def w10_3 : LP := [(16,294912),(64,294913),(64,294920),(256,294921)]
private theorem w10_3d : deg1 w10_3 := rfl
private theorem w10e : w10_0 ++ w10_1 ++ w10_2 ++ w10_3 = expandW [0,1,5,6] := rfl
private def f10_0 : LP := [(-3,1),(1,64),(-1,4096),(3,262144)]
private theorem f10_0d : deg2 f10_0 := rfl
private def b10_0_0_0 : LS := [(0,20),(2,-20),(3,36),(4,48),(5,-24),(6,40),(7,4),(8,-104),(11,144),(13,-80),(15,96),(16,16),(18,64),(19,-288),(22,144),(24,-96)]
private theorem b10_0_0_0k : okD w10_0 f10_0 b10_0_0_0 := rfl
private def b10_1_0_0 : LS := [(4,40),(5,-24),(6,48),(7,40),(8,-104),(15,16),(16,416),(17,144),(18,-288),(19,64),(22,-288),(23,192),(24,-256),(39,576),(42,-320),(53,448),(55,-128),(56,-576)]
private theorem b10_1_0_0k : okD w10_1 f10_0 b10_1_0_0 := rfl
private def b10_2_0_0 : LS := [(3,36),(4,8),(6,-8),(7,-36),(15,48),(16,96),(17,432),(18,-96),(19,64),(21,-288),(22,-288),(23,-32),(24,64),(41,64),(42,-384),(43,576),(49,384),(50,-1152),(52,576),(54,448),(55,-128),(56,-384)]
private theorem b10_2_0_0k : okD w10_2 f10_0 b10_2_0_0 := rfl
private def b10_3_0_0 : LS := [(11,144),(13,-80),(15,96),(16,16),(18,64),(19,-288),(22,144),(24,-96),(39,576),(41,64),(42,-704),(43,576),(49,384),(50,-1152),(52,576),(53,448),(54,448),(55,-256),(56,-960),(119,512),(121,-3072),(122,4608),(130,3072),(132,-4608),(136,-512)]
private theorem b10_3_0_0k : okD w10_3 f10_0 b10_3_0_0 := rfl
private def t10 : LS := [(0,20),(2,-20),(3,72),(4,96),(5,-48),(6,80),(7,8),(8,-208),(11,288),(13,-160),(15,256),(16,544),(17,576),(18,-256),(19,-448),(21,-288),(22,-288),(23,160),(24,-384),(39,1152),(41,128),(42,-1408),(43,1152),(49,768),(50,-2304),(52,1152),(53,896),(54,896),(55,-512),(56,-1920),(119,512),(121,-3072),(122,4608),(130,3072),(132,-4608),(136,-512)]
private theorem t10k : (((fromSparse b10_0_0_0).addTree (fromSparse b10_1_0_0)).addTree ((fromSparse b10_2_0_0).addTree (fromSparse b10_3_0_0))).eqTree (fromSparse t10) = true := rfl
private lemma t10_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t10).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t10k]
  simp only [evalSum_addTree8]
  rw [dE X w10_0d f10_0d b10_0_0_0k rfl,
      dE X w10_1d f10_0d b10_1_0_0k rfl,
      dE X w10_2d f10_0d b10_2_0_0k rfl,
      dE X w10_3d f10_0d b10_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,5,6] (by decide) (by decide)
    (fun Y => evalPoly Y f10_0)) ?_
  congr 1; funext Y
  rw [← w10e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def w11_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w11_0d : deg1 w11_0 := rfl
private theorem w11e : w11_0 = expandW [0,5] := rfl
private def f11_0 : LP := [(-1,9),(-1,4097),(1,32776),(-1,128),(1,36864),(1,524288)]
private theorem f11_0d : deg2 f11_0 := rfl
private def f11_1 : LP := [(-1,33554432),(1,268435456)]
private theorem f11_1d : deg2 f11_1 := rfl
private def b11_0_0_0 : LS := [(10,2),(12,2),(13,4),(22,-4),(23,-4),(32,8),(33,16),(35,16),(37,16),(38,-16),(40,8),(47,-16),(50,-16),(53,-16),(89,64),(95,32),(96,64),(102,-64),(106,-64),(116,64),(120,64),(128,-64),(129,-32),(132,-64)]
private theorem b11_0_0_0k : okD w11_0 f11_0 b11_0_0_0 := rfl
private def b11_0_0_1 : LS := [(13,4),(22,-4),(35,16),(38,16),(50,-48),(71,16),(96,64),(106,-64),(120,64),(132,-64),(144,-64),(168,64)]
private theorem b11_0_0_1k : okC w11_0 f11_0 f11_1 b11_0_0_1 := rfl
private def b11_0_1_1 : LS := [(10,2),(12,-2),(32,8),(38,-16),(40,8),(95,32),(129,-32)]
private theorem b11_0_1_1k : okD w11_0 f11_1 b11_0_1_1 := rfl
private def t11 : LS := [(10,4),(13,8),(22,-8),(23,-4),(32,16),(33,16),(35,32),(37,16),(38,-16),(40,16),(47,-16),(50,-64),(53,-16),(71,16),(89,64),(95,64),(96,128),(102,-64),(106,-128),(116,64),(120,128),(128,-64),(129,-64),(132,-128),(144,-64),(168,64)]
private theorem t11k : ((fromSparse b11_0_0_0).addTree ((fromSparse b11_0_0_1).addTree (fromSparse b11_0_1_1))).eqTree (fromSparse t11) = true := rfl
private lemma t11_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t11).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t11k]
  simp only [evalSum_addTree8]
  rw [dE X w11_0d f11_0d b11_0_0_0k rfl,
      cE X w11_0d f11_0d f11_1d b11_0_0_1k rfl,
      dE X w11_0d f11_1d b11_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f11_0 + evalPoly Y f11_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w11e]
  exact (sq_blocks_2 (evalPoly Y w11_0) (evalPoly Y f11_0) (evalPoly Y f11_1)).symm

private def w12_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w12_0d : deg1 w12_0 := rfl
private theorem w12e : w12_0 = expandW [0,5] := rfl
private def f12_0 : LP := [(-5,1),(-2,8),(2,64),(-2,4096),(-5,32768),(2,262144)]
private theorem f12_0d : deg2 f12_0 := rfl
private def f12_1 : LP := [(2,16777216),(2,134217728),(1,1073741824),(3,2),(-2,65),(-8,32769)]
private theorem f12_1d : deg2 f12_1 := rfl
private def f12_2 : LP := [(3,262145),(-2,16777217),(3,134217729),(1,16),(-12,4104),(3,262152)]
private theorem f12_2d : deg2 f12_2 := rfl
private def f12_3 : LP := [(3,16777224),(-3,1073741832),(7,128),(3,4160),(3,32832),(1,262208)]
private theorem f12_3d : deg2 f12_3 := rfl
private def f12_4 : LP := [(3,16777280),(-2,134217792),(-3,1073741888),(1,8192),(3,134221824),(-3,1073745920)]
private theorem f12_4d : deg2 f12_4 := rfl
private def f12_5 : LP := [(3,65536),(-2,294912),(3,16809984),(-2,134250496),(7,524288),(-2,17039360)]
private theorem f12_5d : deg2 f12_5 := rfl
private def f12_6 : LP := [(3,134479872),(-3,1074003968),(7,33554432),(1,150994944),(-3,1090519040),(7,268435456)]
private theorem f12_6d : deg2 f12_6 := rfl
private def f12_7 : LP := [(-3,1207959552),(-1,2147483648)]
private theorem f12_7d : deg2 f12_7 := rfl
private def b12_0_0_0 : LS := [(0,66),(1,32),(2,2),(3,200),(4,256),(5,-64),(6,320),(7,472),(8,-384),(15,128),(16,1280),(17,800),(18,-256),(19,-512),(21,800),(22,-640),(23,128),(24,-128)]
private theorem b12_0_0_0k : okD w12_0 f12_0 b12_0_0_0 := rfl
private def b12_0_0_1 : LS := [(1,-48),(2,-52),(3,-30),(4,-160),(5,-56),(6,32),(7,-98),(8,-332),(9,-16),(10,-120),(11,32),(12,-32),(13,32),(15,32),(16,384),(17,448),(18,-224),(19,-720),(21,520),(22,-768),(24,-256),(26,256),(27,256),(28,-320),(39,-384),(40,-480),(42,128),(43,512),(44,-128),(47,1024),(48,2080),(50,-704),(52,192),(54,128),(56,-128)]
private theorem b12_0_0_1k : okC w12_0 f12_0 f12_1 b12_0_0_1 := rfl
private def b12_0_0_2 : LS := [(3,-4),(4,4),(5,8),(6,210),(7,48),(8,-198),(9,12),(11,48),(12,-80),(13,48),(15,776),(16,704),(17,-240),(18,-448),(19,-264),(21,48),(22,-352),(23,1008),(24,-688),(26,16),(27,16),(28,48),(37,-64),(38,-320),(41,64),(42,128),(43,320),(49,-384),(50,-448),(52,-960),(53,5312),(54,-480),(55,-1536),(56,-480),(60,64),(62,-128),(69,192)]
private theorem b12_0_0_2k : okC w12_0 f12_0 f12_2 b12_0_0_2 := rfl
private def b12_0_0_3 : LS := [(3,28),(4,-62),(6,-88),(7,-116),(8,-66),(9,24),(11,112),(12,-280),(13,-112),(15,-96),(16,-208),(17,-8),(18,-128),(19,-680),(21,-232),(22,-304),(23,16),(24,-752),(26,-48),(27,480),(42,-448),(43,448),(44,-1120),(49,-192),(50,-1408),(52,-480),(54,-768),(55,-320),(56,-1536),(62,192),(64,960),(73,192)]
private theorem b12_0_0_3k : okC w12_0 f12_0 f12_3 b12_0_0_3 := rfl
private def b12_0_0_4 : LS := [(3,-4),(4,-28),(5,-12),(6,-22),(7,4),(8,80),(9,2),(11,-32),(12,-80),(13,16),(15,-352),(16,104),(18,-128),(19,264),(22,88),(24,-272),(26,160),(27,464),(28,-72),(37,-64),(38,-320),(41,64),(53,-64),(54,-608),(55,-192),(56,-480),(59,128),(60,512),(62,-480),(63,-384),(64,1632),(68,384),(73,192)]
private theorem b12_0_0_4k : okC w12_0 f12_0 f12_4 b12_0_0_4 := rfl
private def b12_0_0_5 : LS := [(3,-2),(4,-50),(5,16),(6,-4),(7,-154),(8,34),(9,20),(10,-120),(11,224),(12,-312),(13,-48),(15,144),(16,-288),(17,-200),(18,80),(19,-248),(21,-400),(22,-176),(24,-48),(26,176),(27,48),(28,48),(39,-384),(40,-480),(42,-192),(43,1280),(44,-1248),(48,-480),(49,-192),(50,-960),(52,-288),(54,704),(56,-768),(59,128),(60,576),(62,-128),(69,192)]
private theorem b12_0_0_5k : okC w12_0 f12_0 f12_5 b12_0_0_5 := rfl
private def b12_0_0_6 : LS := [(4,-208),(5,-12),(6,2),(7,-72),(8,80),(9,-30),(12,-560),(13,-224),(15,-168),(16,-16),(18,-128),(19,-944),(21,-560),(22,240),(23,-80),(24,96),(26,96),(27,176),(28,152),(42,-896),(44,-2240),(50,-2240),(55,-128),(56,-1216),(60,896),(62,-672),(63,-192),(64,2048),(68,512),(69,480),(73,-192)]
private theorem b12_0_0_6k : okC w12_0 f12_0 f12_6 b12_0_0_6 := rfl
private def b12_0_0_7 : LS := [(4,-8),(6,18),(7,28),(8,42),(16,88),(18,48),(19,-32),(21,80),(22,184),(23,-48),(26,48),(27,192),(28,80),(63,192),(64,352),(69,608),(71,320),(73,-192)]
private theorem b12_0_0_7k : okC w12_0 f12_0 f12_7 b12_0_0_7 := rfl
private def b12_0_1_1 : LS := [(0,9),(1,16),(4,44),(6,84),(7,58),(8,-40),(9,-16),(10,9),(11,36),(12,4),(15,-32),(16,-16),(17,24),(19,-80),(21,64),(22,-208),(24,128),(26,-32),(27,80),(28,-88),(31,36),(32,-48),(33,16),(40,-156),(43,272),(44,16),(48,320),(50,-896),(52,192),(60,-128),(62,-128),(64,-64),(65,96),(71,-256),(91,144),(95,-192),(97,64),(104,-768),(107,512),(111,1024)]
private theorem b12_0_1_1k : okD w12_0 f12_1 b12_0_1_1 := rfl
private def b12_0_1_2 : LS := [(4,-4),(7,18),(8,-54),(11,-12),(12,-26),(13,12),(15,-64),(16,4),(17,36),(18,-300),(19,134),(21,48),(22,-48),(23,192),(24,-392),(26,72),(27,32),(28,48),(32,-48),(33,24),(35,-16),(37,-256),(38,-104),(39,-48),(40,144),(41,240),(42,-48),(43,104),(44,-128),(50,-64),(52,-240),(53,1248),(54,-128),(55,-1392),(56,-104),(60,144),(62,64),(63,192),(64,-64),(68,288),(69,384),(73,-384),(89,96),(93,-64),(95,-192),(102,-256),(107,512),(113,-1536),(115,576),(116,-1152),(119,768),(121,-192),(122,96),(128,3072),(131,-768),(140,-192),(146,128)]
private theorem b12_0_1_2k : okC w12_0 f12_1 f12_2 b12_0_1_2 := rfl
private def b12_0_1_3 : LS := [(4,14),(5,2),(7,62),(8,38),(9,24),(11,-28),(12,42),(15,88),(16,154),(18,64),(19,92),(22,88),(23,48),(24,-128),(26,48),(27,296),(28,160),(33,56),(37,144),(38,-64),(39,24),(41,-48),(42,48),(43,-112),(44,-328),(50,-616),(52,-192),(54,-256),(55,192),(56,-344),(60,640),(62,224),(63,32),(64,760),(68,320),(69,192),(97,224),(107,288),(108,-1984),(113,-768),(118,576),(120,-256),(122,96),(131,-1536),(132,-256),(147,-192),(149,192),(150,-288),(168,768)]
private theorem b12_0_1_3k : okC w12_0 f12_1 f12_3 b12_0_1_3 := rfl
private def b12_0_1_4 : LS := [(4,-2),(6,-22),(7,16),(8,-2),(12,6),(13,16),(15,30),(16,54),(19,-28),(22,-32),(23,24),(24,-220),(26,8),(27,28),(28,48),(33,24),(37,72),(38,-120),(39,-72),(41,64),(43,-48),(44,32),(54,-96),(55,192),(56,72),(60,112),(62,-88),(63,-192),(64,480),(68,-288),(69,-96),(73,-96),(89,96),(102,-256),(122,288),(129,-64),(131,-768),(140,-192),(141,128),(144,512),(146,288),(150,-576),(158,-192),(165,-768),(167,768),(168,768),(173,192)]
private theorem b12_0_1_4k : okC w12_0 f12_1 f12_4 b12_0_1_4 := rfl
private def b12_0_1_5 : LS := [(4,18),(6,-16),(7,78),(8,-10),(11,48),(12,-32),(15,24),(16,68),(17,24),(19,126),(21,108),(22,68),(24,-32),(26,8),(27,-84),(28,136),(40,-192),(43,472),(44,-576),(47,-112),(48,120),(50,-96),(52,-144),(54,-80),(56,128),(60,464),(62,48),(64,320),(65,96),(68,-160),(69,48),(104,-768),(107,1312),(108,-1792),(111,288),(113,-672),(131,-448),(132,128),(140,-192),(144,640),(158,128),(165,-192)]
private theorem b12_0_1_5k : okC w12_0 f12_1 f12_5 b12_0_1_5 := rfl
private def b12_0_1_6 : LS := [(3,56),(4,68),(5,-10),(6,-18),(7,12),(8,12),(11,224),(12,42),(15,320),(16,216),(17,224),(18,-68),(19,-208),(21,42),(22,-46),(23,-12),(24,-68),(27,60),(28,66),(33,168),(38,-112),(39,-48),(43,896),(44,-728),(48,168),(49,48),(50,-840),(52,-72),(53,48),(54,1008),(56,-104),(60,-112),(62,64),(63,-112),(64,152),(65,72),(68,-64),(69,192),(73,-48),(97,672),(108,-3584),(113,672),(122,96),(132,-256),(144,-448),(148,-448),(150,-288),(158,-64),(159,192),(160,-192),(165,-768),(167,1536),(177,192)]
private theorem b12_0_1_6k : okC w12_0 f12_1 f12_6 b12_0_1_6 := rfl
private def b12_0_1_7 : LS := [(3,-2),(4,-26),(5,-12),(15,-48),(16,-52),(17,-16),(18,-96),(19,-104),(21,-6),(22,-18),(24,12),(27,48),(28,16),(47,16),(48,-24),(52,-72),(56,48),(62,-192),(63,-192),(64,-16),(65,-32),(68,48),(69,120),(71,104),(160,192),(161,-288),(167,768),(168,64),(169,-96),(183,256)]
private theorem b12_0_1_7k : okC w12_0 f12_1 f12_7 b12_0_1_7 := rfl
private def b12_0_2_2 : LS := [(10,1),(12,4),(15,6),(16,-16),(17,-18),(18,48),(19,-6),(21,171),(22,-54),(24,-144),(27,6),(28,18),(32,8),(33,16),(38,8),(39,-216),(41,216),(43,-24),(44,40),(47,1188),(48,72),(49,-288),(50,180),(54,-568),(55,-384),(56,-264),(60,-48),(62,-48),(63,72),(64,72),(65,72),(68,-48),(69,72),(87,16),(97,64),(105,96),(113,288),(116,-384),(118,96),(119,768),(120,96),(122,-192),(128,2304),(129,-64),(130,-3456),(131,144),(132,288),(140,-192),(158,-192),(159,288),(161,288)]
private theorem b12_0_2_2k : okD w12_0 f12_2 b12_0_2_2 := rfl
private def b12_0_2_3 : LS := [(12,14),(15,90),(16,-26),(18,-12),(19,-120),(22,-162),(23,54),(24,-70),(27,30),(28,90),(35,56),(38,88),(39,24),(41,144),(42,-640),(43,-24),(44,168),(47,24),(49,-552),(53,416),(54,-40),(55,-120),(56,-1296),(60,168),(62,96),(63,-120),(64,632),(68,128),(69,-48),(93,224),(105,96),(118,96),(119,800),(120,480),(121,-2688),(130,-2496),(131,96),(132,288),(136,-96),(141,672),(144,288),(146,-96),(147,-192),(148,-448),(158,224),(159,-288),(160,-192),(165,-192),(173,480),(177,1152)]
private theorem b12_0_2_3k : okC w12_0 f12_2 f12_3 b12_0_2_3 := rfl
private def b12_0_2_4 : LS := [(13,-4),(15,2),(16,-18),(17,-24),(18,-36),(19,24),(21,2),(22,-66),(23,12),(24,-4),(26,-72),(27,126),(28,66),(35,-16),(38,-24),(39,-192),(41,-24),(42,48),(44,24),(47,16),(49,-360),(50,24),(53,48),(54,224),(55,-168),(56,-360),(59,-288),(60,-120),(62,24),(63,600),(64,504),(68,-16),(73,120),(93,-64),(105,96),(116,-384),(119,192),(120,96),(121,-192),(128,32),(130,-1152),(132,288),(138,-64),(144,-192),(148,-192),(149,192),(157,-576),(158,704),(159,-288),(160,-768),(176,1152),(177,1248)]
private theorem b12_0_2_4k : okC w12_0 f12_2 f12_4 b12_0_2_4 := rfl
private def b12_0_2_5 : LS := [(12,6),(13,-4),(15,-54),(16,-16),(17,84),(18,84),(19,-154),(21,14),(22,-52),(24,-46),(26,26),(27,30),(28,26),(33,24),(35,-16),(37,-216),(38,-40),(39,168),(41,320),(42,-672),(43,312),(44,-88),(47,56),(48,168),(50,-152),(52,120),(53,-288),(54,-208),(55,96),(56,-512),(60,80),(62,-24),(63,336),(64,40),(68,24),(69,-144),(71,168),(89,96),(93,-64),(107,1248),(108,-576),(113,-192),(116,-1152),(118,288),(119,1536),(120,-96),(121,-2688),(122,672),(129,-64),(130,-1152),(131,224),(132,416),(141,128),(144,-224),(147,-192),(157,768),(158,288),(160,-384),(165,-384),(167,672),(173,-64)]
private theorem b12_0_2_5k : okC w12_0 f12_2 f12_5 b12_0_2_5 := rfl
private def b12_0_2_6 : LS := [(11,-28),(12,14),(15,50),(16,-20),(17,42),(18,-18),(19,-282),(21,14),(22,6),(24,-30),(26,-72),(27,108),(28,120),(33,-112),(35,56),(38,256),(42,-1144),(43,56),(44,168),(47,-32),(48,168),(50,-16),(53,8),(54,-8),(55,-192),(56,-1416),(59,-288),(60,48),(63,528),(64,624),(68,96),(69,168),(71,312),(73,-48),(93,224),(97,-448),(107,672),(119,32),(120,608),(121,-5376),(131,-128),(136,-384),(141,672),(147,96),(148,192),(149,672),(157,-1152),(158,-480),(160,480),(165,-288),(167,1248),(176,2400),(185,-288),(188,-288)]
private theorem b12_0_2_6k : okC w12_0 f12_2 f12_6 b12_0_2_6 := rfl
private def b12_0_2_7 : LS := [(16,-2),(18,12),(19,-36),(21,-2),(24,-18),(27,54),(28,24),(42,-24),(47,16),(49,48),(50,-136),(54,-24),(55,-72),(56,-24),(60,-24),(62,-72),(63,336),(64,-32),(68,216),(69,120),(73,-72),(147,-96),(159,192),(160,-96),(165,-320),(167,-192),(168,64),(176,864),(185,96)]
private theorem b12_0_2_7k : okC w12_0 f12_2 f12_7 b12_0_2_7 := rfl
private def b12_0_3_3 : LS := [(10,49),(11,14),(12,1),(15,-42),(16,12),(17,84),(18,-6),(19,42),(21,36),(24,-18),(26,18),(27,6),(32,196),(37,56),(38,8),(39,224),(40,196),(41,-168),(42,168),(43,168),(47,96),(48,204),(49,24),(50,252),(52,168),(53,24),(54,-144),(55,-24),(56,-72),(59,48),(60,-72),(63,-48),(64,240),(73,24),(95,784),(107,672),(113,144),(118,224),(122,672),(129,16),(130,96),(131,384),(132,288),(147,-672),(149,672),(157,192),(158,-288),(165,144),(176,-192)]
private theorem b12_0_3_3k : okD w12_0 f12_3 b12_0_3_3 := rfl
private def b12_0_3_4 : LS := [(11,-42),(13,-6),(16,20),(17,20),(18,-6),(19,-64),(21,14),(22,6),(23,12),(24,-30),(26,-18),(27,-12),(28,78),(37,-168),(39,192),(41,-24),(42,8),(43,-256),(44,24),(47,56),(49,216),(50,-64),(52,-112),(53,8),(54,-168),(55,24),(56,-16),(59,-24),(60,-432),(62,-16),(63,-168),(64,312),(65,168),(68,-288),(69,408),(71,72),(73,24),(118,96),(119,128),(120,96),(131,224),(136,288),(140,-448),(144,-192),(146,-672),(147,-96),(150,672),(157,-96),(158,-1024),(159,864),(160,192),(165,-288),(167,288),(173,384),(176,-1056),(177,-96),(185,288)]
private theorem b12_0_3_4k : okC w12_0 f12_3 f12_4 b12_0_3_4 := rfl
private def b12_0_3_5 : LS := [(11,14),(12,98),(15,80),(16,-34),(17,18),(18,-12),(19,-68),(21,42),(22,-10),(24,-4),(26,-18),(28,90),(37,56),(38,936),(39,32),(40,72),(41,168),(42,-48),(43,24),(47,-112),(48,168),(50,128),(52,72),(53,168),(54,-208),(55,-144),(56,176),(60,-400),(62,-112),(63,72),(64,152),(65,72),(68,-64),(69,192),(71,168),(113,672),(115,288),(118,224),(119,672),(120,608),(121,-384),(122,480),(129,1568),(131,-448),(132,288),(140,-192),(144,-448),(149,192),(150,-288),(157,-192),(158,-1184),(159,288),(160,96),(161,288),(167,672),(173,-256),(188,192)]
private theorem b12_0_3_5k : okC w12_0 f12_3 f12_5 b12_0_3_5 := rfl
private def b12_0_3_6 : LS := [(13,-48),(16,-36),(17,42),(18,-48),(19,108),(21,196),(22,42),(24,-18),(26,2),(27,12),(28,84),(39,168),(41,-192),(42,-24),(44,168),(47,392),(49,-48),(50,784),(52,168),(53,24),(54,-312),(55,-264),(56,480),(59,-96),(60,72),(62,168),(63,72),(64,384),(68,-176),(69,264),(71,560),(73,96),(119,672),(122,672),(130,96),(141,672),(144,1568),(147,-1440),(149,672),(157,-384),(159,-288),(160,2016),(167,672),(168,1568),(173,96),(177,-672),(185,-288),(188,-256)]
private theorem b12_0_3_6k : okC w12_0 f12_3 f12_6 b12_0_3_6 := rfl
private def b12_0_3_7 : LS := [(12,-14),(13,-2),(16,-24),(17,6),(18,-24),(19,-18),(24,-18),(27,-18),(38,-56),(42,-16),(44,-56),(49,72),(50,-24),(52,48),(54,-168),(55,-96),(56,-216),(59,-72),(60,-48),(63,-24),(64,-24),(68,-216),(148,-224),(149,-32),(157,-288),(158,-672),(159,288),(160,-480),(161,96),(167,-96),(176,-96),(188,-288)]
private theorem b12_0_3_7k : okC w12_0 f12_3 f12_7 b12_0_3_7 := rfl
private def b12_0_4_4 : LS := [(10,1),(12,9),(16,-6),(19,24),(21,31),(22,-36),(24,-18),(27,12),(28,-16),(32,8),(38,36),(39,24),(42,24),(43,-24),(44,36),(47,72),(50,140),(53,-72),(54,48),(55,-72),(56,-24),(60,-24),(62,24),(63,72),(64,-152),(68,-120),(69,-96),(71,36),(73,72),(87,16),(118,96),(131,144),(144,64),(146,-96),(147,96),(148,144),(158,-192),(160,-96),(165,144),(168,144),(173,-64),(177,-288),(188,-96)]
private theorem b12_0_4_4k : okD w12_0 f12_4 b12_0_4_4 := rfl
private def b12_0_4_5 : LS := [(12,20),(13,-46),(15,-22),(16,-16),(18,24),(19,34),(22,-30),(23,30),(24,2),(26,8),(27,-54),(28,36),(33,24),(35,40),(37,72),(38,40),(41,-408),(42,48),(43,-120),(44,32),(49,48),(52,-72),(53,72),(54,-144),(55,168),(56,48),(60,-16),(62,168),(63,-24),(64,-88),(65,72),(68,48),(69,-120),(71,72),(73,-72),(89,96),(93,160),(105,96),(118,288),(120,-192),(129,-64),(130,288),(138,-64),(140,-192),(141,128),(147,-1536),(149,864),(150,-288),(158,800),(159,-96),(160,-576),(167,288),(173,-256),(176,192),(185,-288),(188,128)]
private theorem b12_0_4_5k : okC w12_0 f12_4 f12_5 b12_0_4_5 := rfl
private def b12_0_4_6 : LS := [(12,14),(13,18),(15,18),(16,-70),(17,56),(18,-42),(19,-20),(21,14),(22,6),(24,-36),(26,18),(35,56),(38,56),(39,336),(42,128),(43,-112),(47,56),(49,240),(50,56),(52,56),(53,32),(54,-640),(55,-312),(56,80),(59,-96),(60,-168),(62,248),(63,-72),(64,-328),(65,168),(69,24),(93,224),(119,704),(122,672),(130,96),(131,224),(140,-448),(147,-768),(149,288),(150,672),(157,-384),(158,-736),(159,864),(160,-192),(173,-352),(176,-864),(177,-672),(188,288)]
private theorem b12_0_4_6k : okC w12_0 f12_4 f12_6 b12_0_4_6 := rfl
private def b12_0_4_7 : LS := [(11,6),(15,16),(16,12),(17,6),(18,-18),(19,-6),(21,-2),(22,-6),(39,24),(43,24),(50,-16),(52,48),(53,-24),(54,152),(55,-72),(56,72),(60,-48),(62,-24),(63,-72),(150,96),(158,-192),(160,192),(161,96),(165,-32),(173,352),(176,-288),(177,-96)]
private theorem b12_0_4_7k : okC w12_0 f12_4 f12_7 b12_0_4_7 := rfl
private def b12_0_5_5 : LS := [(10,58),(11,-52),(12,50),(15,8),(16,-40),(17,-10),(19,26),(21,13),(22,-12),(24,8),(31,36),(32,100),(33,88),(37,32),(38,-112),(39,-48),(40,304),(43,-416),(44,400),(48,36),(50,20),(52,-40),(54,32),(56,-48),(60,56),(62,32),(64,-112),(68,32),(91,144),(95,400),(97,352),(113,144),(115,288),(122,-192),(140,-832),(141,800),(144,-128),(146,128),(148,-448),(158,128)]
private theorem b12_0_5_5k : okD w12_0 f12_5 b12_0_5_5 := rfl
private def b12_0_5_6 : LS := [(11,-70),(12,42),(15,68),(16,-104),(17,56),(18,12),(19,-50),(21,238),(22,-44),(23,12),(24,8),(33,56),(37,-96),(38,-8),(39,120),(43,-224),(44,168),(47,304),(48,336),(49,48),(50,768),(52,-184),(53,48),(54,-64),(56,-80),(60,-112),(62,32),(63,48),(64,-392),(65,168),(68,32),(69,-64),(71,392),(73,48),(97,224),(107,672),(113,672),(120,608),(122,96),(131,-352),(140,-448),(144,1120),(146,-384),(148,-640),(150,384),(158,-128),(159,192),(160,-64),(161,-288),(165,-288),(168,1568),(173,-448),(177,192)]
private theorem b12_0_5_6k : okC w12_0 f12_5 f12_6 b12_0_5_6 := rfl
private def b12_0_5_7 : LS := [(12,-14),(15,16),(16,-52),(18,-6),(19,-6),(21,-6),(23,12),(38,-8),(39,-72),(44,-56),(47,32),(48,-24),(49,-72),(50,-24),(53,-120),(54,32),(55,48),(62,48),(63,-24),(64,-232),(71,-24),(73,48),(148,-32),(150,-288),(159,-288),(167,-96),(168,128),(169,-96),(173,64),(176,192),(177,-480)]
private theorem b12_0_5_7k : okC w12_0 f12_5 f12_7 b12_0_5_7 := rfl
private def b12_0_6_6 : LS := [(10,98),(11,-14),(12,117),(13,-48),(15,18),(16,-102),(17,42),(18,-24),(19,48),(21,9),(32,392),(37,-56),(38,864),(39,280),(40,392),(41,-192),(42,-192),(43,-168),(44,72),(47,36),(53,-240),(55,-96),(62,168),(63,-96),(64,-216),(65,168),(71,36),(95,1568),(118,448),(129,1584),(146,-672),(147,-768),(148,288),(150,672),(168,144),(173,384),(176,-384),(177,-960)]
private theorem b12_0_6_6k : okD w12_0 f12_6 b12_0_6_6 := rfl
private def b12_0_6_7 : LS := [(11,-30),(12,-28),(13,-32),(15,12),(16,-18),(37,-168),(38,-112),(39,48),(41,-192),(42,-64),(43,-120),(44,-112),(53,-24),(62,48),(64,-72),(146,-672),(147,-768),(148,-448),(149,256),(150,192),(177,-96)]
private theorem b12_0_6_7k : okC w12_0 f12_6 f12_7 b12_0_6_7 := rfl
private def b12_0_7_7 : LS := [(10,1),(11,6),(12,9),(38,36),(39,24),(40,8),(43,24),(44,36),(148,144),(150,96),(151,16)]
private theorem b12_0_7_7k : okD w12_0 f12_7 b12_0_7_7 := rfl
private def t12 : LS := [(0,75),(2,-50),(3,242),(4,-144),(5,-140),(6,496),(7,356),(8,-800),(9,20),(10,-23),(11,456),(12,-966),(13,-432),(15,1048),(16,1920),(17,1496),(18,-1656),(19,-3728),(21,1296),(22,-2336),(23,1408),(24,-3184),(26,700),(27,2392),(28,938),(31,72),(32,608),(33,384),(35,160),(37,-656),(38,928),(39,224),(40,-192),(41,32),(42,-3680),(43,3264),(44,-5424),(47,3128),(48,3312),(49,-1344),(50,-6352),(52,-1792),(53,6624),(54,-2784),(55,-4864),(56,-8384),(59,-560),(60,2080),(62,-464),(63,832),(64,7872),(65,1120),(68,688),(69,3088),(71,1960),(73,-288),(87,32),(89,384),(91,288),(93,640),(95,2368),(97,1152),(102,-512),(104,-1536),(105,384),(107,5888),(108,-7936),(111,1312),(113,-576),(115,1152),(116,-3072),(118,2432),(119,6272),(120,2048),(121,-11520),(122,3456),(128,5408),(129,2912),(130,-7680),(131,-3008),(132,1472),(136,-192),(138,-128),(140,-3328),(141,3200),(144,2560),(146,-2048),(147,-6528),(148,-2112),(149,3968),(150,768),(151,16),(157,-2112),(158,-3072),(159,1920),(160,128),(161,192),(165,-3232),(167,6528),(168,5216),(169,-192),(173,512),(176,1920),(177,-576),(183,256),(185,-480),(188,-320)]
private theorem t12k : ((((((fromSparse b12_0_0_0).addTree (fromSparse b12_0_0_1)).addTree ((fromSparse b12_0_0_2).addTree (fromSparse b12_0_0_3))).addTree (((fromSparse b12_0_0_4).addTree (fromSparse b12_0_0_5)).addTree ((fromSparse b12_0_0_6).addTree ((fromSparse b12_0_0_7).addTree (fromSparse b12_0_1_1))))).addTree ((((fromSparse b12_0_1_2).addTree (fromSparse b12_0_1_3)).addTree ((fromSparse b12_0_1_4).addTree (fromSparse b12_0_1_5))).addTree (((fromSparse b12_0_1_6).addTree (fromSparse b12_0_1_7)).addTree ((fromSparse b12_0_2_2).addTree ((fromSparse b12_0_2_3).addTree (fromSparse b12_0_2_4)))))).addTree (((((fromSparse b12_0_2_5).addTree (fromSparse b12_0_2_6)).addTree ((fromSparse b12_0_2_7).addTree (fromSparse b12_0_3_3))).addTree (((fromSparse b12_0_3_4).addTree (fromSparse b12_0_3_5)).addTree ((fromSparse b12_0_3_6).addTree ((fromSparse b12_0_3_7).addTree (fromSparse b12_0_4_4))))).addTree ((((fromSparse b12_0_4_5).addTree (fromSparse b12_0_4_6)).addTree ((fromSparse b12_0_4_7).addTree (fromSparse b12_0_5_5))).addTree (((fromSparse b12_0_5_6).addTree (fromSparse b12_0_5_7)).addTree ((fromSparse b12_0_6_6).addTree ((fromSparse b12_0_6_7).addTree (fromSparse b12_0_7_7))))))).eqTree (fromSparse t12) = true := rfl
private lemma t12_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t12).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t12k]
  simp only [evalSum_addTree8]
  rw [dE X w12_0d f12_0d b12_0_0_0k rfl,
      cE X w12_0d f12_0d f12_1d b12_0_0_1k rfl,
      cE X w12_0d f12_0d f12_2d b12_0_0_2k rfl,
      cE X w12_0d f12_0d f12_3d b12_0_0_3k rfl,
      cE X w12_0d f12_0d f12_4d b12_0_0_4k rfl,
      cE X w12_0d f12_0d f12_5d b12_0_0_5k rfl,
      cE X w12_0d f12_0d f12_6d b12_0_0_6k rfl,
      cE X w12_0d f12_0d f12_7d b12_0_0_7k rfl,
      dE X w12_0d f12_1d b12_0_1_1k rfl,
      cE X w12_0d f12_1d f12_2d b12_0_1_2k rfl,
      cE X w12_0d f12_1d f12_3d b12_0_1_3k rfl,
      cE X w12_0d f12_1d f12_4d b12_0_1_4k rfl,
      cE X w12_0d f12_1d f12_5d b12_0_1_5k rfl,
      cE X w12_0d f12_1d f12_6d b12_0_1_6k rfl,
      cE X w12_0d f12_1d f12_7d b12_0_1_7k rfl,
      dE X w12_0d f12_2d b12_0_2_2k rfl,
      cE X w12_0d f12_2d f12_3d b12_0_2_3k rfl,
      cE X w12_0d f12_2d f12_4d b12_0_2_4k rfl,
      cE X w12_0d f12_2d f12_5d b12_0_2_5k rfl,
      cE X w12_0d f12_2d f12_6d b12_0_2_6k rfl,
      cE X w12_0d f12_2d f12_7d b12_0_2_7k rfl,
      dE X w12_0d f12_3d b12_0_3_3k rfl,
      cE X w12_0d f12_3d f12_4d b12_0_3_4k rfl,
      cE X w12_0d f12_3d f12_5d b12_0_3_5k rfl,
      cE X w12_0d f12_3d f12_6d b12_0_3_6k rfl,
      cE X w12_0d f12_3d f12_7d b12_0_3_7k rfl,
      dE X w12_0d f12_4d b12_0_4_4k rfl,
      cE X w12_0d f12_4d f12_5d b12_0_4_5k rfl,
      cE X w12_0d f12_4d f12_6d b12_0_4_6k rfl,
      cE X w12_0d f12_4d f12_7d b12_0_4_7k rfl,
      dE X w12_0d f12_5d b12_0_5_5k rfl,
      cE X w12_0d f12_5d f12_6d b12_0_5_6k rfl,
      cE X w12_0d f12_5d f12_7d b12_0_5_7k rfl,
      dE X w12_0d f12_6d b12_0_6_6k rfl,
      cE X w12_0d f12_6d f12_7d b12_0_6_7k rfl,
      dE X w12_0d f12_7d b12_0_7_7k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f12_0 + evalPoly Y f12_1 + evalPoly Y f12_2 + evalPoly Y f12_3 + evalPoly Y f12_4 + evalPoly Y f12_5 + evalPoly Y f12_6 + evalPoly Y f12_7)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w12e]
  exact (sq_blocks_8 (evalPoly Y w12_0) (evalPoly Y f12_0) (evalPoly Y f12_1) (evalPoly Y f12_2) (evalPoly Y f12_3) (evalPoly Y f12_4) (evalPoly Y f12_5) (evalPoly Y f12_6) (evalPoly Y f12_7)).symm

private def w13_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem w13_0d : deg1 w13_0 := rfl
private def w13_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem w13_1d : deg1 w13_1 := rfl
private def w13_2 : LP := [(4,32768),(16,32769),(16,32776),(64,32777)]
private theorem w13_2d : deg1 w13_2 := rfl
private def w13_3 : LP := [(16,36864),(64,36865),(64,36872),(256,36873)]
private theorem w13_3d : deg1 w13_3 := rfl
private theorem w13e : w13_0 ++ w13_1 ++ w13_2 ++ w13_3 = expandW [0,1,4,5] := rfl
private def f13_0 : LP := [(-5,64),(-5,262144),(-5,16777216),(-5,134217728),(-12,1073741824)]
private theorem f13_0d : deg2 f13_0 := rfl
private def b13_0_0_0 : LS := [(0,244),(1,580),(2,200),(4,400),(6,3120),(7,1552),(8,2720),(9,400),(13,400),(16,800),(18,4320),(22,2704),(23,800),(24,3840),(26,1920),(27,1600)]
private theorem b13_0_0_0k : okD w13_0 f13_0 b13_0_0_0 := rfl
private def b13_1_0_0 : LS := [(4,200),(6,1560),(7,776),(8,1360),(9,200),(13,400),(16,800),(18,4320),(19,1600),(22,2704),(23,800),(24,5440),(26,3520),(27,10880),(28,2304),(42,3200),(55,6400),(56,3200),(59,3200),(63,21760),(68,18560),(69,9216)]
private theorem b13_1_0_0k : okD w13_1 f13_0 b13_1_0_0 := rfl
private def b13_2_0_0 : LS := [(4,200),(6,1560),(7,776),(8,1360),(9,200),(13,400),(16,800),(18,4320),(19,1600),(22,2704),(23,800),(24,5440),(26,3520),(27,10880),(28,2304),(42,3200),(55,6400),(56,3200),(59,3200),(63,21760),(68,18560),(69,9216)]
private theorem b13_2_0_0k : okD w13_2 f13_0 b13_2_0_0 := rfl
private def b13_3_0_0 : LS := [(13,400),(16,800),(18,4320),(22,2704),(23,800),(24,3840),(26,1920),(27,1600),(42,6400),(55,12800),(56,6400),(59,6400),(63,43520),(68,37120),(69,18432),(121,25600),(136,25600),(157,51200),(176,122880),(185,36864)]
private theorem b13_3_0_0k : okD w13_3 f13_0 b13_3_0_0 := rfl
private def t13 : LS := [(0,244),(1,580),(2,200),(4,800),(6,6240),(7,3104),(8,5440),(9,800),(13,1600),(16,3200),(18,17280),(19,3200),(22,10816),(23,3200),(24,18560),(26,10880),(27,24960),(28,4608),(42,12800),(55,25600),(56,12800),(59,12800),(63,87040),(68,74240),(69,36864),(121,25600),(136,25600),(157,51200),(176,122880),(185,36864)]
private theorem t13k : (((fromSparse b13_0_0_0).addTree (fromSparse b13_1_0_0)).addTree ((fromSparse b13_2_0_0).addTree (fromSparse b13_3_0_0))).eqTree (fromSparse t13) = true := rfl
private lemma t13_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t13).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t13k]
  simp only [evalSum_addTree8]
  rw [dE X w13_0d f13_0d b13_0_0_0k rfl,
      dE X w13_1d f13_0d b13_1_0_0k rfl,
      dE X w13_2d f13_0d b13_2_0_0k rfl,
      dE X w13_3d f13_0d b13_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4,5] (by decide) (by decide)
    (fun Y => evalPoly Y f13_0)) ?_
  congr 1; funext Y
  rw [← w13e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def w14_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w14_0d : deg1 w14_0 := rfl
private theorem w14e : w14_0 = expandW [0,5] := rfl
private def f14_0 : LP := [(-7,1),(-2,8),(3,64),(-2,4096),(-7,32768),(3,262144)]
private theorem f14_0d : deg2 f14_0 := rfl
private def f14_1 : LP := [(3,16777216),(3,134217728),(1,1073741824),(-1,2),(-1,65),(8,32769)]
private theorem f14_1d : deg2 f14_1 := rfl
private def f14_2 : LP := [(-1,262145),(-1,16777217),(-1,134217729),(2,1073741825),(2,16),(1,72)]
private theorem f14_2d : deg2 f14_2 := rfl
private def f14_3 : LP := [(-12,4104),(3,262152),(3,16777224),(1,134217736),(-3,1073741832),(10,128)]
private theorem f14_3d : deg2 f14_3 := rfl
private def f14_4 : LP := [(3,4160),(-1,32832),(4,16777280),(-2,134217792),(-4,1073741888),(2,8192)]
private theorem f14_4d : deg2 f14_4 := rfl
private def f14_5 : LP := [(1,266240),(1,16781312),(3,134221824),(-3,1073745920),(-1,65536),(-1,294912)]
private theorem f14_5d : deg2 f14_5 := rfl
private def f14_6 : LP := [(-1,16809984),(-1,134250496),(2,1073774592),(10,524288),(-2,17039360),(4,134479872)]
private theorem f14_6d : deg2 f14_6 := rfl
private def f14_7 : LP := [(-4,1074003968),(10,33554432),(-4,1090519040),(10,268435456),(-4,1207959552)]
private theorem f14_7d : deg2 f14_7 := rfl
private def b14_0_0_0 : LS := [(0,124),(1,22),(2,-2),(3,392),(4,248),(5,-96),(6,464),(7,912),(8,-768),(15,128),(16,1792),(17,1568),(18,-384),(19,-1056),(21,1568),(22,-1344),(23,128),(24,-96)]
private theorem b14_0_0_0k : okD w14_0 f14_0 b14_0_0_0 := rfl
private def b14_0_0_1 : LS := [(1,-96),(2,-72),(3,14),(4,-326),(5,-92),(6,-66),(7,-664),(8,-386),(9,32),(10,56),(11,64),(12,-24),(13,16),(15,16),(16,-504),(17,-808),(18,-368),(19,-896),(21,-840),(22,-928),(24,-392),(26,576),(27,640),(28,-448),(39,128),(40,224),(42,64),(43,128),(44,-96),(47,-1024),(48,-3360),(50,1760),(52,-96),(54,64),(56,-96)]
private theorem b14_0_0_1k : okC w14_0 f14_0 f14_1 b14_0_0_1 := rfl
private def b14_0_0_2 : LS := [(3,-8),(4,-28),(5,-10),(6,4),(7,-2),(8,30),(9,-34),(11,-8),(12,-224),(13,16),(15,-200),(16,8),(18,-56),(19,168),(21,-24),(22,328),(23,24),(24,8),(26,-48),(27,-16),(28,-360),(37,-128),(38,-896),(41,128),(42,-64),(43,224),(49,-96),(50,576),(52,448),(53,-128),(54,256),(55,32),(56,32),(60,-192),(62,-96),(64,-64),(65,-448),(69,96),(71,-448)]
private theorem b14_0_0_2k : okC w14_0 f14_0 f14_2 b14_0_0_2 := rfl
private def b14_0_0_3 : LS := [(3,60),(4,-124),(5,-14),(6,244),(7,-78),(8,-166),(9,30),(11,240),(12,-560),(13,-232),(15,1232),(16,608),(17,240),(18,-656),(19,-1120),(21,-560),(22,-88),(23,1416),(24,-1504),(26,-72),(27,672),(41,-64),(42,-864),(43,960),(44,-2240),(49,-224),(50,-2240),(53,6912),(54,-768),(55,-2464),(56,-1696),(59,96),(62,192),(63,96),(64,1344),(73,192)]
private theorem b14_0_0_3k : okC w14_0 f14_0 f14_3 b14_0_0_3 := rfl
private def b14_0_0_4 : LS := [(3,-8),(4,-68),(5,-24),(6,-2),(7,30),(8,72),(9,-48),(11,-64),(12,-224),(13,48),(15,-664),(16,320),(17,56),(18,-152),(19,-40),(21,-24),(22,360),(23,72),(24,-216),(26,288),(27,-16),(28,-128),(37,-128),(38,-896),(41,192),(49,64),(50,128),(52,224),(53,-128),(54,-672),(55,96),(56,-416),(59,128),(60,704),(62,-1280),(63,-640),(64,1280),(68,576)]
private theorem b14_0_0_4k : okC w14_0 f14_0 f14_4 b14_0_0_4 := rfl
private def b14_0_0_5 : LS := [(3,14),(4,8),(5,-24),(6,-78),(7,8),(8,42),(9,30),(10,56),(11,64),(12,-24),(13,-104),(15,-184),(16,-128),(17,88),(18,-192),(19,280),(21,56),(22,32),(23,24),(24,-568),(26,-72),(27,672),(39,128),(40,224),(41,-128),(42,-288),(43,128),(44,-96),(48,224),(49,-448),(50,224),(52,-96),(54,-800),(55,-224),(56,-768),(59,96),(62,192),(63,96),(64,1344),(73,192)]
private theorem b14_0_0_5k : okC w14_0 f14_0 f14_5 b14_0_0_5 := rfl
private def b14_0_0_6 : LS := [(3,60),(4,-106),(5,4),(6,-34),(7,-182),(8,52),(9,-82),(11,296),(12,-560),(13,-144),(15,8),(16,80),(17,184),(18,-32),(19,-872),(21,-560),(22,8),(24,80),(26,176),(27,-480),(28,-488),(42,-576),(43,1184),(44,-2240),(49,64),(50,-1792),(52,224),(54,1024),(56,-576),(59,128),(60,512),(62,-992),(63,-512),(64,320),(65,-448),(68,320),(69,-800),(71,-448)]
private theorem b14_0_0_6k : okC w14_0 f14_0 f14_6 b14_0_0_6 := rfl
private def b14_0_0_7 : LS := [(4,-384),(5,-24),(6,120),(7,-120),(8,216),(12,-1120),(13,-320),(15,-96),(16,512),(19,-1856),(21,-1120),(22,832),(23,-192),(26,192),(27,1152),(28,480),(42,-1280),(44,-4480),(50,-4480),(56,-1280),(60,1920),(62,-384),(63,384),(64,4608),(69,2688),(73,-768)]
private theorem b14_0_0_7k : okC w14_0 f14_0 f14_7 b14_0_0_7 := rfl
private def b14_0_1_1 : LS := [(0,19),(1,30),(4,66),(6,184),(7,72),(8,138),(9,16),(10,1),(11,-22),(12,1),(15,-24),(16,-8),(17,-48),(19,608),(21,64),(22,360),(24,288),(26,-24),(27,160),(28,136),(31,4),(32,8),(33,4),(40,-60),(43,-152),(44,4),(48,448),(50,1472),(52,-96),(60,-96),(62,-96),(64,-32),(65,-32),(71,256),(91,16),(95,32),(97,16),(104,-256),(107,-256),(111,1024)]
private theorem b14_0_1_1k : okD w14_0 f14_1 b14_0_1_1 := rfl
private def b14_0_1_2 : LS := [(4,6),(6,6),(7,14),(8,8),(9,-6),(11,2),(12,-28),(13,40),(15,82),(16,38),(18,96),(19,-6),(21,-8),(24,-40),(26,-24),(27,72),(28,24),(32,8),(33,-16),(34,-8),(35,-24),(37,8),(38,240),(39,-8),(41,176),(42,48),(43,-48),(44,-96),(49,64),(50,-288),(52,-112),(54,192),(56,-184),(59,96),(60,-88),(62,72),(63,128),(64,144),(65,112),(69,32),(71,192),(89,-64),(93,-64),(94,-32),(95,32),(96,-32),(102,512),(106,256),(107,-256),(113,-512),(115,64),(122,32),(140,32),(146,32),(150,-64),(151,-64),(169,512)]
private theorem b14_0_1_2k : okC w14_0 f14_1 f14_2 b14_0_1_2 := rfl
private def b14_0_1_3 : LS := [(4,26),(6,8),(7,132),(8,-132),(9,-6),(11,-20),(12,-20),(13,24),(15,98),(16,334),(18,-440),(19,480),(22,264),(23,-96),(24,-568),(26,-24),(27,-24),(28,240),(33,-160),(37,72),(39,-8),(41,72),(42,152),(43,-80),(44,560),(49,56),(50,640),(53,-1440),(54,360),(55,-1848),(56,648),(59,-8),(60,960),(62,320),(63,32),(64,600),(68,192),(69,-96),(73,-384),(97,-640),(106,256),(108,2560),(112,-32),(116,384),(118,-96),(119,384),(121,-96),(122,-96),(128,-3072),(131,1536),(139,-32),(147,-96),(149,96),(150,96),(168,-768)]
private theorem b14_0_1_3k : okC w14_0 f14_1 f14_3 b14_0_1_3 := rfl
private def b14_0_1_4 : LS := [(4,4),(6,-44),(7,28),(8,28),(9,12),(12,-4),(13,48),(15,74),(16,102),(18,72),(19,-12),(22,-72),(23,-64),(24,-104),(26,-32),(27,168),(28,72),(33,-16),(37,-56),(38,200),(39,32),(41,192),(43,24),(44,24),(50,-48),(52,-64),(54,344),(56,168),(60,-512),(62,320),(63,288),(68,128),(69,-128),(73,-256),(89,-64),(102,512),(107,32),(108,32),(113,-256),(118,-96),(120,-96),(129,-64),(131,768),(140,64),(141,64),(144,-512),(146,-128),(150,128),(165,1024),(167,-1024)]
private theorem b14_0_1_4k : okC w14_0 f14_1 f14_4 b14_0_1_4 := rfl
private def b14_0_1_5 : LS := [(6,8),(7,4),(8,-12),(11,-24),(13,22),(15,-24),(16,86),(17,-48),(18,142),(19,-64),(21,2),(22,4),(23,94),(24,-48),(26,-72),(27,-62),(28,-8),(34,-8),(39,-8),(40,-64),(41,-8),(42,216),(43,-160),(48,-48),(49,120),(50,-48),(52,-80),(53,-8),(54,216),(55,376),(56,472),(59,96),(60,-96),(62,-120),(63,-136),(64,-392),(65,-32),(68,-192),(69,-96),(94,-32),(104,-256),(106,512),(107,-256),(111,32),(112,-32),(113,64),(122,-96),(130,-32),(131,768),(132,32),(147,-32),(150,96),(158,-96),(168,-768),(173,96)]
private theorem b14_0_1_5k : okC w14_0 f14_1 f14_5 b14_0_1_5 := rfl
private def b14_0_1_6 : LS := [(4,14),(6,2),(7,130),(8,22),(12,-24),(15,80),(16,308),(19,374),(21,-28),(22,218),(23,32),(24,-28),(26,-30),(27,214),(28,372),(43,-40),(44,544),(47,-80),(48,-80),(50,352),(52,-56),(54,-64),(56,-192),(60,544),(62,584),(64,1456),(65,80),(68,112),(69,376),(71,176),(73,128),(107,-224),(108,2560),(113,-544),(131,-320),(140,64),(144,-480),(158,64),(160,-128),(161,-128),(165,1056),(167,-64),(169,448)]
private theorem b14_0_1_6k : okC w14_0 f14_1 f14_6 b14_0_1_6 := rfl
private def b14_0_1_7 : LS := [(3,120),(4,88),(5,-48),(6,-48),(11,480),(12,-20),(15,448),(16,372),(17,480),(18,-376),(19,192),(21,-20),(22,-4),(23,-88),(24,-184),(27,-288),(33,-80),(38,-80),(39,32),(43,1920),(44,1200),(48,-80),(49,32),(50,1120),(52,64),(53,32),(54,1920),(56,32),(60,-80),(62,-128),(63,-736),(64,-1200),(68,-352),(69,-704),(73,-352),(97,-320),(108,5120),(113,-320),(144,-320),(148,-320),(150,128),(159,128),(160,128),(161,256),(167,-3072),(177,128)]
private theorem b14_0_1_7k : okC w14_0 f14_1 f14_7 b14_0_1_7 := rfl
private def b14_0_2_2 : LS := [(10,4),(11,4),(12,2),(15,-4),(16,-6),(18,-2),(19,6),(21,6),(22,-8),(28,2),(32,32),(33,4),(34,16),(35,4),(37,16),(38,-28),(39,-8),(41,-24),(43,8),(44,20),(48,24),(50,8),(52,-32),(54,-32),(55,-8),(56,8),(59,-8),(60,8),(62,32),(63,8),(64,-16),(65,8),(69,-24),(71,16),(87,64),(92,64),(93,16),(97,16),(105,-64),(113,32),(120,-64),(121,-32),(122,32),(129,-64),(139,-32),(140,32),(147,-32),(148,128),(149,64),(150,-64),(161,-96),(169,64)]
private theorem b14_0_2_2k : okD w14_0 f14_2 b14_0_2_2 := rfl
private def b14_0_2_3 : LS := [(11,24),(12,40),(15,22),(16,-28),(17,-36),(18,24),(19,-38),(22,-18),(23,-8),(24,76),(26,18),(27,-68),(34,96),(35,160),(37,16),(38,136),(39,-208),(41,112),(42,-80),(44,-80),(47,-8),(50,-72),(53,-8),(54,64),(55,256),(56,-8),(60,-8),(62,-56),(63,8),(64,-112),(68,96),(69,-48),(73,-192),(92,64),(93,640),(94,320),(106,-32),(116,-768),(118,384),(119,96),(120,-416),(130,640),(132,-96),(138,32),(141,-320),(146,-192),(148,320),(158,-192),(159,32),(160,288),(167,-192),(173,288),(177,-768)]
private theorem b14_0_2_3k : okC w14_0 f14_2 f14_3 b14_0_2_3 := rfl
private def b14_0_2_4 : LS := [(13,-4),(15,-24),(16,-46),(18,2),(19,46),(21,8),(22,8),(23,18),(24,2),(26,2),(27,-4),(35,-16),(38,-64),(41,-168),(42,80),(44,16),(47,-8),(49,32),(50,16),(53,72),(54,-64),(55,-24),(56,56),(60,32),(62,80),(63,8),(64,-64),(68,-8),(69,-8),(73,96),(93,-64),(105,-128),(106,-32),(119,192),(120,-64),(121,96),(128,128),(130,-32),(132,32),(138,-128),(139,-64),(144,96),(147,-224),(149,128),(158,-288),(159,128),(160,64),(165,32),(167,-64),(168,-256),(173,192),(177,384)]
private theorem b14_0_2_4k : okC w14_0 f14_2 f14_4 b14_0_2_4 := rfl
private def b14_0_2_5 : LS := [(12,-4),(13,-2),(16,-8),(18,-2),(19,18),(22,-8),(23,-2),(24,12),(26,22),(27,-10),(28,-16),(33,-16),(35,-8),(38,-32),(39,-8),(42,24),(43,16),(44,8),(47,-8),(49,24),(50,-40),(52,8),(53,-8),(54,32),(55,-24),(56,48),(59,-8),(60,88),(62,8),(63,72),(64,-144),(65,-16),(68,56),(69,-56),(71,-16),(89,-64),(96,-32),(106,-32),(107,64),(108,32),(112,-32),(113,32),(119,192),(121,-128),(129,-64),(130,96),(132,-96),(136,32),(139,-64),(144,32),(149,160),(157,128),(159,32),(160,288),(165,32),(167,-256),(169,-64),(176,-96),(177,-192)]
private theorem b14_0_2_5k : okC w14_0 f14_2 f14_5 b14_0_2_5 := rfl
private def b14_0_2_6 : LS := [(13,-4),(16,20),(17,-20),(18,-2),(19,68),(21,40),(22,-16),(24,8),(26,2),(27,-12),(28,-36),(35,-16),(41,-16),(42,56),(43,-80),(44,48),(47,160),(48,-80),(49,80),(50,272),(53,80),(54,-16),(55,32),(56,16),(59,-8),(60,-32),(62,264),(63,24),(64,-312),(68,-48),(69,-8),(71,-80),(73,48),(93,-64),(107,-320),(108,64),(120,-64),(130,320),(131,640),(132,64),(139,-32),(141,64),(144,-224),(147,256),(148,128),(157,128),(159,32),(160,-192),(165,672),(167,-896),(173,-128),(176,-64),(183,128),(185,256)]
private theorem b14_0_2_6k : okC w14_0 f14_2 f14_6 b14_0_2_6 := rfl
private def b14_0_2_7 : LS := [(11,-20),(12,40),(15,28),(16,-32),(17,-20),(18,8),(19,4),(21,40),(22,-12),(23,-8),(24,8),(27,16),(28,-20),(33,-80),(35,160),(38,272),(42,16),(43,-160),(44,-80),(47,16),(48,-80),(49,224),(50,256),(54,-224),(55,-128),(56,-64),(59,-32),(60,-208),(62,416),(63,64),(64,-272),(68,32),(69,144),(71,-80),(73,64),(93,640),(97,-320),(107,-320),(120,-320),(131,320),(139,320),(141,-320),(147,-256),(148,768),(157,-256),(158,-512),(159,576),(160,256),(165,896),(167,-832),(168,-256),(176,-128),(185,256)]
private theorem b14_0_2_7k : okC w14_0 f14_2 f14_7 b14_0_2_7 := rfl
private def b14_0_3_3 : LS := [(10,100),(12,1),(16,20),(19,-198),(21,171),(22,-180),(28,90),(32,400),(35,4),(38,4),(40,400),(42,-712),(47,1224),(49,-496),(50,144),(53,264),(54,-360),(56,-1680),(60,-144),(62,24),(64,960),(93,16),(95,1600),(119,672),(121,-3840),(128,2304),(130,-2304),(131,288),(139,320),(147,-960),(149,960),(158,-576),(165,144),(173,288),(177,1152)]
private theorem b14_0_3_3k : okD w14_0 f14_3 b14_0_3_3 := rfl
private def b14_0_3_4 : LS := [(11,-80),(16,20),(17,32),(18,-26),(19,24),(21,40),(22,-44),(23,-2),(24,-16),(26,-78),(27,150),(28,-12),(37,-320),(39,176),(42,72),(43,-560),(47,160),(48,-80),(49,-96),(50,160),(52,80),(53,-24),(54,192),(55,-104),(56,-152),(59,-416),(63,776),(64,-120),(65,320),(68,-192),(69,96),(73,96),(107,-320),(116,-768),(119,384),(122,960),(130,-800),(131,640),(136,288),(139,-96),(140,-640),(146,-1280),(150,1280),(157,-960),(159,768),(176,864),(177,-192)]
private theorem b14_0_3_4k : okC w14_0 f14_3 f14_4 b14_0_3_4 := rfl
private def b14_0_3_5 : LS := [(13,-2),(15,18),(16,-6),(18,22),(19,-90),(21,-20),(22,-52),(24,26),(26,20),(27,-66),(28,150),(34,-8),(37,72),(38,-24),(41,88),(42,-128),(47,-80),(48,-80),(49,-128),(50,-80),(53,176),(54,-512),(55,256),(56,-264),(59,80),(60,-240),(62,-24),(63,-200),(64,840),(68,-208),(69,464),(94,-32),(113,-320),(116,384),(118,-96),(119,-384),(120,-96),(121,288),(122,-96),(130,-832),(131,-320),(136,320),(147,-32),(150,96),(157,512),(158,-1056),(159,320),(160,960),(173,96),(176,-1152),(177,1152),(185,288)]
private theorem b14_0_3_5k : okC w14_0 f14_3 f14_5 b14_0_3_5 := rfl
private def b14_0_3_6 : LS := [(12,200),(13,-2),(17,60),(18,20),(19,-212),(22,6),(24,12),(26,-78),(27,26),(28,16),(35,-8),(38,1600),(39,240),(41,72),(42,-928),(49,176),(50,8),(52,240),(54,-256),(55,64),(56,-664),(59,-384),(60,-248),(62,264),(63,480),(64,-64),(68,-288),(69,272),(71,-80),(73,-112),(96,-32),(119,384),(121,-3968),(122,960),(129,3200),(130,384),(132,-96),(144,-320),(147,-96),(149,288),(157,-768),(158,224),(159,704),(160,864),(165,640),(167,-512),(173,-448),(176,-64),(177,-768),(188,192)]
private theorem b14_0_3_6k : okC w14_0 f14_3 f14_6 b14_0_3_6 := rfl
private def b14_0_3_7 : LS := [(11,20),(13,-80),(15,-8),(16,-116),(17,60),(18,-32),(19,-480),(21,400),(24,-32),(27,240),(28,60),(34,80),(39,320),(41,-352),(42,-2000),(47,800),(49,176),(50,1600),(52,240),(54,-1024),(55,-256),(56,-1952),(59,-128),(60,-240),(63,1152),(64,160),(68,640),(69,240),(71,800),(94,320),(119,960),(121,-7680),(122,960),(130,320),(144,3200),(147,-2368),(149,960),(157,-512),(158,-3008),(159,384),(160,1728),(168,3200),(176,4096),(177,-1280),(188,-768)]
private theorem b14_0_3_7k : okC w14_0 f14_3 f14_7 b14_0_3_7 := rfl
private def b14_0_4_4 : LS := [(10,4),(12,16),(16,-16),(17,12),(19,-4),(21,30),(22,-10),(28,-28),(32,32),(38,64),(39,48),(42,64),(43,48),(44,48),(47,100),(48,4),(49,96),(50,96),(53,-128),(54,-48),(56,-88),(60,-144),(62,96),(64,-272),(69,-16),(71,32),(87,64),(113,16),(118,192),(120,-64),(131,144),(132,-96),(144,128),(147,256),(148,256),(158,-384),(159,384),(160,-448),(165,128),(167,-128),(168,256),(173,-128),(177,-512)]
private theorem b14_0_4_4k : okD w14_0 f14_4 b14_0_4_4 := rfl
private def b14_0_4_5 : LS := [(11,8),(12,-4),(13,-4),(16,8),(17,2),(18,-8),(19,36),(22,-10),(24,-20),(26,6),(27,-12),(28,-2),(33,-16),(34,32),(35,-16),(37,32),(38,-16),(39,56),(40,8),(41,-16),(42,48),(43,-56),(49,32),(52,40),(53,24),(54,16),(55,-160),(56,8),(59,-32),(60,64),(63,120),(64,88),(65,-32),(68,-240),(69,-48),(73,64),(89,-64),(92,128),(93,-64),(115,32),(118,192),(119,96),(121,-128),(122,-64),(140,64),(146,-192),(147,96),(149,128),(158,-320),(159,96),(160,160),(173,288),(176,-256),(188,-192)]
private theorem b14_0_4_5k : okC w14_0 f14_4 f14_5 b14_0_4_5 := rfl
private def b14_0_4_6 : LS := [(12,40),(13,-80),(15,28),(16,-4),(18,-16),(19,54),(22,-36),(24,-20),(26,52),(27,36),(28,-6),(35,160),(38,48),(41,-160),(42,-256),(43,8),(44,48),(50,-64),(52,-16),(53,240),(54,-288),(55,-112),(56,192),(60,72),(62,392),(63,-40),(64,-280),(65,8),(68,312),(69,-40),(71,-32),(73,192),(93,640),(105,-64),(119,960),(120,-320),(129,-64),(138,-128),(140,32),(141,64),(147,-1024),(148,128),(157,-192),(158,1056),(159,-96),(160,-320),(161,-32),(167,-384),(173,-640),(176,128),(185,384),(188,640)]
private theorem b14_0_4_6k : okC w14_0 f14_4 f14_6 b14_0_4_6 := rfl
private def b14_0_4_7 : LS := [(12,40),(13,32),(15,64),(16,-208),(17,40),(18,-48),(19,80),(21,40),(22,-16),(24,-16),(27,-16),(28,40),(35,160),(38,160),(39,320),(42,368),(43,-160),(44,-80),(47,160),(49,32),(50,160),(52,-160),(53,-320),(54,-288),(55,-320),(56,32),(59,-96),(60,-144),(62,448),(63,-96),(64,-208),(65,320),(68,-256),(69,272),(71,-80),(73,32),(93,640),(131,640),(140,-640),(141,-320),(147,-512),(149,1472),(150,1280),(157,-384),(159,128),(160,1088),(167,-320),(173,-128),(176,-896),(177,-1280),(185,128),(188,-384)]
private theorem b14_0_4_7k : okC w14_0 f14_4 f14_7 b14_0_4_7 := rfl
private def b14_0_5_5 : LS := [(10,1),(11,2),(12,3),(13,-4),(15,-4),(16,-8),(18,-2),(19,12),(21,18),(22,-18),(31,4),(32,8),(33,4),(34,-8),(37,-24),(38,8),(39,-8),(40,4),(41,-8),(43,32),(44,4),(47,36),(49,-8),(50,108),(53,24),(54,-72),(56,-72),(59,-8),(60,-72),(62,24),(64,24),(91,16),(93,32),(94,-32),(95,32),(96,-32),(97,16),(112,-32),(118,-96),(119,96),(131,144),(138,32),(139,-32),(147,-192),(149,96),(150,96),(158,-288),(165,144)]
private theorem b14_0_5_5k : okD w14_0 f14_5 b14_0_5_5 := rfl
private def b14_0_5_6 : LS := [(11,2),(12,-20),(15,-66),(16,-8),(17,-2),(19,78),(22,12),(23,4),(32,8),(33,-160),(34,80),(37,-24),(38,-56),(39,64),(40,-8),(41,-248),(42,320),(43,-48),(44,-64),(47,-8),(49,144),(50,-48),(52,8),(53,-32),(54,-168),(55,-48),(56,16),(59,-8),(60,40),(62,-24),(63,32),(64,224),(65,-16),(68,-24),(69,48),(94,320),(95,32),(97,-640),(106,-32),(115,32),(120,-96),(130,-128),(139,160),(140,96),(141,64),(146,-96),(147,-992),(148,-128),(149,1152),(150,-64),(151,-64),(157,128),(159,544),(167,-192),(173,288),(176,-384)]
private theorem b14_0_5_6k : okC w14_0 f14_5 f14_6 b14_0_5_6 := rfl
private def b14_0_5_7 : LS := [(11,20),(12,-20),(15,-8),(16,84),(17,60),(18,-32),(19,-60),(21,-20),(22,8),(23,-8),(24,-24),(33,-80),(34,80),(38,-48),(39,384),(41,-64),(42,80),(44,-80),(48,-80),(49,432),(50,-160),(52,272),(53,352),(54,-640),(55,-384),(56,320),(59,-128),(60,-320),(62,32),(64,-16),(68,-96),(69,112),(73,32),(94,320),(97,-320),(113,-320),(119,960),(122,960),(130,320),(139,320),(144,-320),(147,-1216),(148,-192),(150,256),(157,-768),(158,-1344),(159,1088),(160,512),(161,128),(176,-512),(177,128)]
private theorem b14_0_5_7k : okC w14_0 f14_5 f14_7 b14_0_5_7 := rfl
private def b14_0_6_6 : LS := [(10,100),(12,1),(15,40),(16,-30),(17,40),(19,-20),(21,25),(22,-16),(23,16),(24,-12),(32,400),(33,4),(38,48),(39,312),(40,400),(43,-160),(44,-76),(47,64),(48,20),(50,52),(52,-176),(53,64),(54,-16),(56,-88),(60,-64),(62,160),(64,-128),(65,320),(68,-48),(69,-80),(71,80),(73,64),(95,1600),(97,16),(113,16),(122,32),(140,-640),(141,-320),(144,128),(148,192),(150,1216),(158,-64),(160,-384),(161,-64),(168,256),(169,64),(177,256)]
private theorem b14_0_6_6k : okD w14_0 f14_6 b14_0_6_6 := rfl
private def b14_0_6_7 : LS := [(11,-100),(15,28),(16,-244),(17,20),(19,72),(21,400),(23,8),(24,8),(33,-80),(37,-320),(38,112),(39,320),(43,-640),(47,592),(48,-80),(49,64),(50,1728),(52,-160),(53,-544),(54,-512),(55,-64),(56,160),(62,704),(64,-928),(65,320),(68,32),(71,800),(73,32),(97,-320),(107,-320),(120,-320),(131,-320),(140,-640),(144,3200),(146,-1280),(148,768),(150,1280),(158,512),(159,256),(160,128),(165,768),(167,-256),(168,2688),(173,-640),(176,-256),(177,-2176)]
private theorem b14_0_6_7k : okC w14_0 f14_6 f14_7 b14_0_6_7 := rfl
private def b14_0_7_7 : LS := [(10,200),(11,-160),(12,248),(13,-128),(15,64),(16,-160),(32,800),(37,-640),(38,1792),(40,800),(41,-640),(42,-384),(43,-640),(44,192),(53,-192),(54,-64),(56,-320),(62,128),(64,-320),(95,3200),(129,3200),(146,-2560),(147,-2560),(148,768),(149,512),(158,-1280),(173,512),(177,-768)]
private theorem b14_0_7_7k : okD w14_0 f14_7 b14_0_7_7 := rfl
private def t14 : LS := [(0,143),(1,-44),(2,-74),(3,644),(4,-576),(5,-328),(6,768),(7,284),(8,-856),(9,-56),(10,522),(11,728),(12,-2248),(13,-864),(15,1152),(16,3152),(17,1960),(18,-2440),(19,-4424),(21,-316),(22,-440),(23,1368),(24,-3360),(26,800),(27,3144),(28,130),(31,8),(32,1696),(33,-688),(34,352),(35,560),(37,-1424),(38,2544),(39,2304),(40,1928),(41,-864),(42,-5952),(43,1696),(44,-6992),(47,2096),(48,-3328),(49,416),(50,1520),(52,704),(53,5280),(54,-2208),(55,-5056),(56,-8352),(59,-544),(60,2016),(62,1552),(63,1408),(64,8448),(65,464),(68,544),(69,2688),(71,1088),(73,-832),(87,128),(89,-256),(91,32),(92,256),(93,2368),(94,1152),(95,6528),(96,-128),(97,-2496),(102,1024),(104,-512),(105,-256),(106,896),(107,-2176),(108,10368),(111,1056),(112,-128),(113,-2112),(115,128),(116,-768),(118,384),(119,4992),(120,-1920),(121,-15488),(122,3584),(128,-640),(129,6144),(130,-2048),(131,4928),(132,-256),(136,640),(138,-192),(139,768),(140,-2176),(141,-1024),(144,4608),(146,-5696),(147,-9984),(148,2816),(149,6016),(150,5760),(151,-128),(157,-2944),(158,-7552),(159,5504),(160,4992),(161,64),(165,5536),(167,-8192),(168,4352),(169,1024),(173,-64),(176,1280),(177,-4736),(183,128),(185,1312),(188,-512)]
private theorem t14k : ((((((fromSparse b14_0_0_0).addTree (fromSparse b14_0_0_1)).addTree ((fromSparse b14_0_0_2).addTree (fromSparse b14_0_0_3))).addTree (((fromSparse b14_0_0_4).addTree (fromSparse b14_0_0_5)).addTree ((fromSparse b14_0_0_6).addTree ((fromSparse b14_0_0_7).addTree (fromSparse b14_0_1_1))))).addTree ((((fromSparse b14_0_1_2).addTree (fromSparse b14_0_1_3)).addTree ((fromSparse b14_0_1_4).addTree (fromSparse b14_0_1_5))).addTree (((fromSparse b14_0_1_6).addTree (fromSparse b14_0_1_7)).addTree ((fromSparse b14_0_2_2).addTree ((fromSparse b14_0_2_3).addTree (fromSparse b14_0_2_4)))))).addTree (((((fromSparse b14_0_2_5).addTree (fromSparse b14_0_2_6)).addTree ((fromSparse b14_0_2_7).addTree (fromSparse b14_0_3_3))).addTree (((fromSparse b14_0_3_4).addTree (fromSparse b14_0_3_5)).addTree ((fromSparse b14_0_3_6).addTree ((fromSparse b14_0_3_7).addTree (fromSparse b14_0_4_4))))).addTree ((((fromSparse b14_0_4_5).addTree (fromSparse b14_0_4_6)).addTree ((fromSparse b14_0_4_7).addTree (fromSparse b14_0_5_5))).addTree (((fromSparse b14_0_5_6).addTree (fromSparse b14_0_5_7)).addTree ((fromSparse b14_0_6_6).addTree ((fromSparse b14_0_6_7).addTree (fromSparse b14_0_7_7))))))).eqTree (fromSparse t14) = true := rfl
private lemma t14_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t14).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t14k]
  simp only [evalSum_addTree8]
  rw [dE X w14_0d f14_0d b14_0_0_0k rfl,
      cE X w14_0d f14_0d f14_1d b14_0_0_1k rfl,
      cE X w14_0d f14_0d f14_2d b14_0_0_2k rfl,
      cE X w14_0d f14_0d f14_3d b14_0_0_3k rfl,
      cE X w14_0d f14_0d f14_4d b14_0_0_4k rfl,
      cE X w14_0d f14_0d f14_5d b14_0_0_5k rfl,
      cE X w14_0d f14_0d f14_6d b14_0_0_6k rfl,
      cE X w14_0d f14_0d f14_7d b14_0_0_7k rfl,
      dE X w14_0d f14_1d b14_0_1_1k rfl,
      cE X w14_0d f14_1d f14_2d b14_0_1_2k rfl,
      cE X w14_0d f14_1d f14_3d b14_0_1_3k rfl,
      cE X w14_0d f14_1d f14_4d b14_0_1_4k rfl,
      cE X w14_0d f14_1d f14_5d b14_0_1_5k rfl,
      cE X w14_0d f14_1d f14_6d b14_0_1_6k rfl,
      cE X w14_0d f14_1d f14_7d b14_0_1_7k rfl,
      dE X w14_0d f14_2d b14_0_2_2k rfl,
      cE X w14_0d f14_2d f14_3d b14_0_2_3k rfl,
      cE X w14_0d f14_2d f14_4d b14_0_2_4k rfl,
      cE X w14_0d f14_2d f14_5d b14_0_2_5k rfl,
      cE X w14_0d f14_2d f14_6d b14_0_2_6k rfl,
      cE X w14_0d f14_2d f14_7d b14_0_2_7k rfl,
      dE X w14_0d f14_3d b14_0_3_3k rfl,
      cE X w14_0d f14_3d f14_4d b14_0_3_4k rfl,
      cE X w14_0d f14_3d f14_5d b14_0_3_5k rfl,
      cE X w14_0d f14_3d f14_6d b14_0_3_6k rfl,
      cE X w14_0d f14_3d f14_7d b14_0_3_7k rfl,
      dE X w14_0d f14_4d b14_0_4_4k rfl,
      cE X w14_0d f14_4d f14_5d b14_0_4_5k rfl,
      cE X w14_0d f14_4d f14_6d b14_0_4_6k rfl,
      cE X w14_0d f14_4d f14_7d b14_0_4_7k rfl,
      dE X w14_0d f14_5d b14_0_5_5k rfl,
      cE X w14_0d f14_5d f14_6d b14_0_5_6k rfl,
      cE X w14_0d f14_5d f14_7d b14_0_5_7k rfl,
      dE X w14_0d f14_6d b14_0_6_6k rfl,
      cE X w14_0d f14_6d f14_7d b14_0_6_7k rfl,
      dE X w14_0d f14_7d b14_0_7_7k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f14_0 + evalPoly Y f14_1 + evalPoly Y f14_2 + evalPoly Y f14_3 + evalPoly Y f14_4 + evalPoly Y f14_5 + evalPoly Y f14_6 + evalPoly Y f14_7)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w14e]
  exact (sq_blocks_8 (evalPoly Y w14_0) (evalPoly Y f14_0) (evalPoly Y f14_1) (evalPoly Y f14_2) (evalPoly Y f14_3) (evalPoly Y f14_4) (evalPoly Y f14_5) (evalPoly Y f14_6) (evalPoly Y f14_7)).symm

private def w15_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w15_0d : deg1 w15_0 := rfl
private theorem w15e : w15_0 = expandW [0,5] := rfl
private def f15_0 : LP := [(1,1),(-1,64),(-1,32768),(1,262144),(-1,16777216),(1,134217728)]
private theorem f15_0d : deg2 f15_0 := rfl
private def f15_1 : LP := [(-11,2),(-1,9),(6,65),(-1,4097),(5,262145),(6,16777217)]
private theorem f15_1d : deg2 f15_1 := rfl
private def f15_2 : LP := [(5,134217729),(-12,1073741825),(-2,72),(1,32776),(-3,262152),(3,16777224)]
private theorem f15_2d : deg2 f15_2 := rfl
private def f15_3 : LP := [(2,134217736),(1,128),(3,4160),(-5,32832),(-3,16777280),(-2,1073741888)]
private theorem f15_3d : deg2 f15_3 := rfl
private def f15_4 : LP := [(1,36864),(2,266240),(-2,16781312),(-3,134221824),(11,65536),(-6,294912)]
private theorem f15_4d : deg2 f15_4 := rfl
private def f15_5 : LP := [(-5,16809984),(-6,134250496),(12,1073774592),(-1,524288),(3,134479872),(2,1074003968)]
private theorem f15_5d : deg2 f15_5 := rfl
private def f15_6 : LP := [(1,33554432),(-2,1090519040),(-1,268435456),(2,1207959552)]
private theorem f15_6d : deg2 f15_6 := rfl
private def b15_0_0_0 : LS := [(0,6),(1,-12),(2,6),(3,8),(4,-16),(6,-16),(7,40),(8,-32),(9,16),(17,32),(19,-64),(21,-32),(22,128),(24,-64),(26,-64),(27,64)]
private theorem b15_0_0_0k : okD w15_0 f15_0 b15_0_0_0 := rfl
private def b15_0_0_1 : LS := [(3,-22),(4,40),(5,4),(6,-6),(7,-2),(8,-24),(9,10),(10,-88),(11,256),(12,-96),(13,16),(15,-80),(16,56),(17,-136),(19,120),(21,128),(22,-272),(24,56),(26,56),(27,-56),(28,40),(39,-64),(40,-352),(42,64),(43,1088),(44,-384),(47,64),(48,352),(49,-64),(50,-384),(52,-544),(54,64),(56,160),(60,224),(62,-384),(69,160)]
private theorem b15_0_0_1k : okC w15_0 f15_0 f15_1 b15_0_0_1 := rfl
private def b15_0_0_2 : LS := [(4,2),(5,-2),(6,60),(7,-16),(8,-90),(9,46),(11,-8),(13,8),(15,56),(16,136),(17,-56),(18,-32),(19,-96),(21,40),(22,-240),(23,32),(24,-40),(26,-40),(27,104),(28,136),(39,-32),(42,32),(47,32),(49,32),(52,160),(54,224),(55,128),(56,-576),(59,-64),(60,-160),(63,-128),(64,768),(65,-384),(68,192),(69,-608),(71,384)]
private theorem b15_0_0_2k : okC w15_0 f15_0 f15_2 b15_0_0_2 := rfl
private def b15_0_0_3 : LS := [(3,-2),(4,12),(5,-8),(6,-12),(7,24),(8,-36),(9,22),(11,-8),(12,8),(15,24),(17,32),(18,-64),(19,-40),(21,32),(23,24),(24,-120),(26,-40),(27,48),(28,104),(43,-32),(44,32),(49,64),(50,-32),(52,160),(54,128),(55,32),(56,-352),(59,-64),(60,-128),(62,-32),(63,-96),(64,96),(68,-160),(69,320),(73,64)]
private theorem b15_0_0_3k : okC w15_0 f15_0 f15_3 b15_0_0_3 := rfl
private def b15_0_0_4 : LS := [(3,-22),(4,50),(5,-6),(6,6),(7,-28),(8,-6),(9,6),(10,-88),(11,216),(12,-48),(13,8),(15,-16),(16,88),(17,-176),(18,-64),(19,144),(21,88),(22,-248),(23,-8),(24,48),(26,48),(27,8),(39,-32),(40,-352),(42,32),(43,896),(44,-192),(47,32),(48,352),(49,96),(50,-192),(52,-704),(54,128),(55,-32),(56,-32),(59,-128),(60,192),(62,-192),(63,32),(68,96)]
private theorem b15_0_0_4k : okC w15_0 f15_0 f15_4 b15_0_0_4 := rfl
private def b15_0_0_5 : LS := [(3,-2),(4,8),(5,-4),(6,28),(7,6),(8,-76),(9,40),(11,40),(12,-40),(15,-48),(16,232),(17,-64),(18,-32),(19,-16),(21,32),(22,-216),(23,16),(24,-72),(26,8),(27,-40),(28,200),(43,160),(44,-160),(50,-224),(52,160),(54,32),(56,32),(60,64),(62,-224),(63,-64),(64,864),(65,-384),(68,-256),(69,-448),(71,384),(73,64)]
private theorem b15_0_0_5k : okC w15_0 f15_0 f15_5 b15_0_0_5 := rfl
private def b15_0_0_6 : LS := [(3,-4),(4,16),(5,-8),(6,-8),(7,-4),(8,8),(11,-16),(12,16),(15,48),(16,-32),(17,-16),(18,-64),(19,48),(21,-16),(22,48),(23,32),(24,-64),(27,32),(28,-16),(43,-64),(44,64),(50,-64),(54,64),(60,64),(62,128),(63,-128),(64,-192),(68,-128),(69,128),(73,128)]
private theorem b15_0_0_6k : okC w15_0 f15_0 f15_6 b15_0_0_6 := rfl
private def b15_0_1_1 : LS := [(10,121),(11,-220),(12,74),(13,-24),(15,50),(16,50),(17,-110),(19,50),(21,25),(31,484),(32,-880),(33,296),(34,-96),(37,200),(38,8),(39,376),(40,44),(42,-96),(43,-856),(44,288),(48,100),(49,-40),(50,100),(52,-440),(53,8),(54,-96),(56,200),(60,240),(62,288),(89,32),(90,704),(91,1936),(94,-384),(95,-4224),(97,1152),(112,-160),(113,400),(115,-1760),(116,32),(118,-384),(122,800),(140,960),(146,1152)]
private theorem b15_0_1_1k : okD w15_0 f15_1 b15_0_1_1 := rfl
private def b15_0_1_2 : LS := [(13,24),(15,-68),(16,-230),(17,154),(18,-34),(19,170),(22,-150),(23,-2),(24,28),(27,-6),(28,50),(34,176),(35,-80),(37,-264),(38,104),(39,-1040),(40,616),(41,56),(42,-96),(43,656),(44,24),(47,-88),(49,8),(50,-120),(52,-920),(53,-16),(54,-152),(55,-208),(56,576),(60,240),(62,-24),(63,48),(64,-960),(65,1256),(68,-24),(69,-280),(93,64),(94,704),(96,-384),(102,-32),(103,-352),(106,192),(112,-160),(115,-1760),(118,-1056),(119,-32),(120,672),(121,-896),(122,1856),(128,-32),(129,-96),(130,96),(131,352),(132,-480),(140,960),(147,192),(150,-3840),(151,4224),(158,-96),(161,-1120)]
private theorem b15_0_1_2k : okC w15_0 f15_1 f15_2 b15_0_1_2 := rfl
private def b15_0_1_3 : LS := [(11,12),(12,-22),(13,-2),(15,-18),(16,-32),(18,60),(19,50),(23,30),(24,-70),(27,-40),(33,-40),(35,-8),(38,-200),(41,152),(42,144),(43,488),(44,-328),(49,-216),(50,200),(53,120),(54,-328),(55,176),(56,-224),(59,96),(62,-72),(63,208),(64,16),(68,-104),(69,-240),(73,-96),(96,-32),(97,-160),(105,-64),(106,160),(107,1760),(108,-960),(112,-704),(118,-1056),(119,-96),(120,704),(129,-96),(130,800),(131,160),(132,-800),(139,384),(146,1056),(147,768),(148,-1344),(149,64),(150,704),(158,-480),(165,-960),(173,64),(177,-384)]
private theorem b15_0_1_3k : okC w15_0 f15_1 f15_3 b15_0_1_3 := rfl
private def b15_0_1_4 : LS := [(13,24),(15,-6),(16,-90),(18,-18),(19,122),(21,-242),(22,396),(23,22),(24,-46),(26,-72),(27,-66),(34,176),(35,-80),(38,-32),(39,-440),(41,-80),(42,168),(43,704),(44,-216),(47,-184),(48,-1936),(49,-40),(50,1784),(52,1584),(53,80),(54,128),(55,-24),(56,-216),(59,16),(60,-576),(62,-144),(63,-216),(64,-120),(68,-144),(93,64),(94,704),(96,-384),(102,-32),(103,-1056),(105,-64),(106,864),(107,1760),(108,-960),(111,-3872),(112,-704),(113,6336),(119,64),(120,96),(121,-576),(122,1056),(128,-32),(130,416),(131,384),(132,-1152),(139,64),(144,-1152),(147,-384),(158,-576),(159,-480)]
private theorem b15_0_1_4k : okC w15_0 f15_1 f15_4 b15_0_1_4 := rfl
private def b15_0_1_5 : LS := [(16,-10),(17,-10),(18,46),(19,70),(21,22),(22,78),(24,-30),(26,-126),(27,300),(28,-300),(42,96),(43,400),(44,-240),(47,-40),(48,48),(49,184),(50,856),(52,352),(54,40),(56,-400),(60,-1040),(62,-400),(63,32),(64,1608),(65,-1320),(68,368),(69,712),(71,-936),(106,384),(107,1600),(108,-960),(113,2464),(131,160),(132,-1120),(144,-2144),(159,128),(160,1472),(161,-1760),(165,-1600),(167,7008),(168,-768),(169,-4224)]
private theorem b15_0_1_5k : okC w15_0 f15_1 f15_5 b15_0_1_5 := rfl
private def b15_0_1_6 : LS := [(11,12),(12,-22),(13,-2),(15,-24),(16,44),(18,28),(19,10),(21,22),(22,-54),(23,-24),(24,4),(26,-4),(27,20),(28,-10),(33,-40),(35,-8),(38,-56),(39,176),(42,16),(43,48),(44,-48),(47,-40),(48,88),(49,96),(50,48),(52,-176),(53,-96),(54,-32),(60,-24),(62,-96),(63,96),(64,184),(68,16),(69,-96),(71,-40),(73,-16),(96,-32),(97,-160),(106,32),(113,352),(120,-32),(131,-192),(132,32),(141,160),(144,-192),(148,-192),(149,64),(150,704),(159,320),(161,-704),(167,-160),(173,64),(177,-384),(185,320)]
private theorem b15_0_1_6k : okC w15_0 f15_1 f15_6 b15_0_1_6 := rfl
private def b15_0_2_2 : LS := [(12,5),(15,-4),(16,6),(18,38),(19,-6),(21,187),(22,-120),(23,30),(24,-72),(26,72),(27,-54),(28,-18),(33,4),(35,16),(38,-20),(41,-16),(42,152),(44,24),(47,72),(48,676),(49,40),(50,172),(52,-480),(53,168),(54,-288),(55,120),(59,-80),(60,288),(62,-48),(63,72),(64,-456),(69,-480),(71,576),(89,16),(93,64),(105,-64),(106,160),(113,400),(119,192),(120,96),(129,-96),(130,480),(131,288),(139,-320),(147,-192),(149,768),(159,-480),(160,1152),(161,-1920),(168,-384),(169,2304),(173,-1440)]
private theorem b15_0_2_2k : okD w15_0 f15_2 b15_0_2_2 := rfl
private def b15_0_2_3 : LS := [(11,-4),(13,4),(15,-30),(16,92),(18,12),(19,4),(22,-18),(23,102),(24,-198),(26,-32),(27,132),(34,-16),(35,16),(38,-96),(39,-56),(41,-40),(42,192),(44,40),(47,360),(49,-112),(53,432),(54,-352),(56,-336),(59,120),(60,-360),(62,-24),(63,-280),(64,600),(68,-344),(69,408),(73,360),(93,64),(94,-64),(106,672),(112,-160),(119,96),(121,-192),(130,576),(136,-288),(138,-128),(141,160),(144,-800),(147,-64),(148,-384),(149,288),(157,480),(159,-1696),(160,-320),(167,1920),(168,768),(173,-1152),(176,96),(177,1152)]
private theorem b15_0_2_3k : okC w15_0 f15_2 f15_3 b15_0_2_3 := rfl
private def b15_0_2_4 : LS := [(11,22),(15,-76),(16,-8),(18,20),(19,152),(22,-30),(23,24),(24,-66),(26,98),(27,80),(28,-264),(32,88),(37,-304),(38,144),(39,-88),(41,-32),(42,16),(43,704),(49,-176),(50,320),(53,104),(54,-280),(55,-232),(56,40),(59,104),(60,288),(62,-384),(63,368),(64,464),(65,-1056),(68,248),(69,336),(71,-1056),(90,352),(107,1760),(112,-704),(116,32),(118,-1248),(119,-128),(120,576),(121,-704),(122,1056),(130,352),(131,160),(132,-480),(136,-416),(149,768),(157,992),(158,-576),(159,-448),(160,1152),(165,-960),(167,2304),(168,-384),(169,-4224)]
private theorem b15_0_2_4k : okC w15_0 f15_2 f15_4 b15_0_2_4 := rfl
private def b15_0_2_5 : LS := [(13,-12),(16,2),(17,6),(18,22),(19,-82),(22,-48),(24,-178),(26,72),(27,412),(28,-274),(34,-48),(38,-8),(39,24),(41,168),(42,-96),(43,56),(44,-240),(49,-56),(50,-456),(52,24),(53,16),(54,-320),(55,-224),(56,-760),(59,64),(60,240),(62,216),(63,80),(64,1576),(68,232),(69,1232),(71,-2224),(73,-136),(94,-192),(108,-960),(120,-32),(121,-576),(122,-64),(130,64),(132,-1280),(139,384),(147,672),(150,384),(157,-320),(158,288),(159,-736),(160,1056),(165,384),(167,5696),(173,-1088),(176,288),(183,-4608),(185,-832),(188,192)]
private theorem b15_0_2_5k : okC w15_0 f15_2 f15_5 b15_0_2_5 := rfl
private def b15_0_2_6 : LS := [(13,-2),(15,-20),(16,52),(17,-4),(18,-4),(19,-10),(22,-2),(23,-8),(24,-4),(26,-4),(27,12),(28,-6),(35,-8),(38,-56),(39,24),(41,-24),(42,48),(43,-40),(47,192),(48,-40),(49,-80),(50,-8),(52,24),(53,-24),(54,-8),(55,-32),(56,8),(59,48),(60,-64),(62,80),(63,-64),(68,64),(69,-40),(96,-32),(107,-160),(119,-96),(120,160),(122,96),(132,32),(139,64),(148,-384),(149,160),(157,64),(158,-192),(159,-384),(160,-160),(165,704),(167,-768),(168,768),(176,-64),(188,192)]
private theorem b15_0_2_6k : okC w15_0 f15_2 f15_6 b15_0_2_6 := rfl
private def b15_0_3_3 : LS := [(10,1),(11,-4),(12,8),(16,16),(17,-10),(18,-20),(19,8),(21,43),(22,-48),(23,-8),(24,-12),(27,12),(28,30),(32,4),(35,16),(37,-16),(38,32),(40,4),(42,-64),(43,-56),(44,16),(47,72),(48,60),(49,-56),(50,96),(52,24),(53,48),(54,-48),(55,-112),(56,-120),(59,-80),(60,-48),(62,80),(63,48),(64,168),(65,-24),(69,-72),(71,156),(93,64),(95,16),(107,-160),(113,400),(122,96),(131,144),(132,-480),(139,-256),(146,-64),(148,64),(150,-96),(157,-128),(158,-192),(159,-288),(165,320),(167,480),(168,144),(177,192)]
private theorem b15_0_3_3k : okD w15_0 f15_3 b15_0_3_3 := rfl
private def b15_0_3_4 : LS := [(13,44),(16,64),(17,-110),(18,-60),(19,50),(21,22),(22,-46),(24,-12),(26,4),(27,110),(28,-90),(34,176),(39,240),(40,-440),(41,-80),(42,-48),(43,224),(44,24),(47,-48),(48,88),(49,96),(50,96),(52,-616),(53,64),(54,-24),(55,-320),(56,424),(60,-16),(62,72),(63,80),(64,80),(65,-264),(68,408),(69,-480),(73,72),(94,704),(113,352),(115,-1760),(119,256),(120,96),(121,-1088),(122,1856),(130,64),(131,-192),(132,32),(136,-128),(147,-576),(149,192),(157,-192),(158,480),(159,544),(160,416),(161,-1760),(173,-288),(176,416),(188,192)]
private theorem b15_0_3_4k : okC w15_0 f15_3 f15_4 b15_0_3_4 := rfl
private def b15_0_3_5 : LS := [(12,-2),(13,-24),(15,4),(18,-4),(19,60),(22,-136),(24,2),(26,54),(27,-64),(28,70),(35,-96),(38,24),(41,8),(42,32),(43,240),(49,-96),(50,-144),(52,-480),(53,-24),(54,-80),(55,-96),(56,144),(59,48),(60,480),(63,-32),(64,-40),(65,200),(68,152),(69,-504),(71,80),(73,-136),(96,-384),(119,-96),(120,160),(121,-320),(129,-32),(140,960),(144,-192),(147,128),(149,832),(157,192),(158,-864),(159,-864),(160,2112),(161,-1120),(165,384),(167,-448),(176,32),(185,-832),(188,-288)]
private theorem b15_0_3_5k : okC w15_0 f15_3 f15_5 b15_0_3_5 := rfl
private def b15_0_3_6 : LS := [(11,-4),(15,8),(16,16),(17,-6),(18,-20),(19,22),(24,-32),(27,32),(28,-16),(34,-16),(39,-40),(41,32),(42,24),(44,40),(47,8),(49,16),(50,-16),(53,64),(55,-128),(56,-24),(59,-32),(60,40),(62,56),(63,-48),(64,-24),(65,-24),(68,-32),(69,56),(71,-32),(73,80),(94,-64),(130,64),(141,160),(144,-32),(147,128),(149,96),(150,-96),(157,-128),(158,224),(160,-416),(167,-160),(168,32),(173,-128),(176,-384),(177,192),(185,320),(188,192)]
private theorem b15_0_3_6k : okC w15_0 f15_3 f15_6 b15_0_3_6 := rfl
private def b15_0_4_4 : LS := [(10,121),(11,-110),(12,45),(13,12),(15,-78),(16,-38),(18,60),(19,-12),(21,9),(31,484),(32,-440),(33,148),(34,128),(35,-48),(37,-264),(38,-4),(39,-88),(40,484),(41,80),(42,128),(43,-528),(44,144),(47,36),(49,-176),(50,36),(53,48),(54,-288),(59,96),(62,-48),(63,144),(89,16),(90,352),(91,1936),(93,192),(94,512),(95,-2112),(96,-384),(97,576),(105,-64),(112,-704),(118,-1056),(119,192),(129,-96),(131,144),(138,-128),(139,384),(147,384)]
private theorem b15_0_4_4k : okD w15_0 f15_4 b15_0_4_4 := rfl
private def b15_0_4_5 : LS := [(11,-124),(12,-22),(13,-2),(15,110),(16,-86),(17,154),(18,14),(19,102),(22,-18),(23,46),(24,-144),(32,-528),(33,-40),(34,-16),(35,-8),(37,504),(38,-96),(39,-456),(40,616),(41,-40),(42,288),(43,-144),(44,-88),(47,80),(49,-96),(52,-440),(53,216),(54,-304),(55,56),(56,-48),(59,-80),(60,240),(62,456),(63,-104),(64,-376),(65,1056),(68,-336),(69,-72),(94,-64),(95,-2112),(96,-32),(97,-160),(106,320),(112,-160),(115,-1760),(118,-192),(120,576),(130,864),(139,-256),(140,960),(146,2208),(147,-160),(148,-960),(149,1120),(150,-1216),(151,4224),(157,-320),(159,-1056),(173,-1152),(176,-192)]
private theorem b15_0_4_5k : okC w15_0 f15_4 f15_5 b15_0_4_5 := rfl
private def b15_0_4_6 : LS := [(11,-4),(12,-22),(15,2),(16,64),(17,6),(18,4),(19,-12),(21,22),(22,-60),(23,-32),(24,32),(33,-88),(34,-16),(38,40),(39,184),(41,8),(42,24),(44,-88),(47,8),(48,88),(49,16),(50,40),(52,-152),(53,-104),(55,-16),(56,72),(59,16),(60,-96),(63,-16),(64,224),(68,144),(69,-192),(73,-96),(94,-64),(97,-352),(106,32),(113,352),(119,-96),(120,-32),(122,96),(130,64),(139,64),(144,-192),(147,128),(148,192),(150,704),(157,-64),(158,-192),(159,-128),(160,384),(161,-704),(173,64),(176,128),(177,-384)]
private theorem b15_0_4_6k : okC w15_0 f15_4 f15_6 b15_0_4_6 := rfl
private def b15_0_5_5 : LS := [(10,1),(11,-4),(12,40),(15,-24),(16,-48),(17,-6),(19,10),(21,178),(22,-120),(23,48),(24,-50),(32,4),(33,144),(37,-16),(38,-176),(39,-360),(40,4),(43,-16),(44,200),(47,228),(48,676),(50,100),(52,-480),(53,240),(54,-120),(56,160),(60,40),(62,-96),(64,-432),(65,-24),(68,-200),(69,-480),(71,612),(73,192),(95,16),(97,576),(113,400),(122,960),(141,160),(146,-64),(148,-704),(150,-2400),(158,-480),(160,-320),(161,-1920),(168,912),(169,2304),(177,960)]
private theorem b15_0_5_5k : okD w15_0 f15_5 b15_0_5_5 := rfl
private def b15_0_5_6 : LS := [(11,12),(15,-38),(16,48),(17,-16),(18,-8),(19,2),(33,48),(38,-152),(39,-24),(43,8),(47,152),(48,-40),(49,16),(50,-32),(53,48),(54,-40),(55,-48),(56,56),(62,40),(63,-32),(64,16),(65,-24),(71,8),(97,192),(107,-160),(120,160),(131,-192),(144,-32),(148,-768),(150,-96),(158,224),(159,64),(165,704),(167,-768),(168,800),(173,-128),(176,-192),(177,192)]
private theorem b15_0_5_6k : okC w15_0 f15_5 f15_6 b15_0_5_6 := rfl
private def b15_0_6_6 : LS := [(10,2),(11,-8),(12,6),(32,8),(37,-32),(38,16),(40,8),(41,32),(42,-32),(43,-32),(44,32),(95,32),(129,-32),(146,-128),(147,128),(148,128),(149,-128)]
private theorem b15_0_6_6k : okD w15_0 f15_6 b15_0_6_6 := rfl
private def t15 : LS := [(0,6),(1,-12),(2,6),(3,-44),(4,112),(5,-24),(6,52),(7,20),(8,-256),(9,140),(10,70),(11,56),(12,-72),(13,72),(15,-228),(16,392),(17,-336),(18,-120),(19,856),(21,560),(22,-1176),(23,324),(24,-1104),(26,30),(27,1040),(28,-364),(31,968),(32,-1744),(33,432),(34,448),(35,-288),(37,-192),(38,-528),(39,-1696),(40,632),(41,224),(42,1024),(43,3904),(44,-1056),(47,936),(48,512),(49,-544),(50,2176),(52,-2944),(53,1392),(54,-1952),(55,-960),(56,-1216),(59,80),(60,128),(62,-752),(64,4064),(65,-992),(68,192),(69,-640),(71,-2088),(73,480),(89,64),(90,1408),(91,3872),(93,512),(94,1792),(95,-8384),(96,-1664),(97,1664),(102,-64),(103,-1408),(105,-256),(106,2816),(107,6400),(108,-3840),(111,-3872),(112,-3456),(113,11456),(115,-7040),(116,64),(118,-4992),(119,256),(120,3200),(121,-4352),(122,7808),(128,-64),(129,-448),(130,3840),(131,1216),(132,-5696),(136,-832),(138,-256),(139,512),(140,3840),(141,640),(144,-4736),(146,4160),(147,1152),(148,-4352),(149,4224),(150,-5248),(151,8448),(157,576),(158,-2432),(159,-5504),(160,6528),(161,-11008),(165,-1024),(167,15104),(168,1888),(169,-3840),(173,-5184),(176,128),(177,1536),(183,-4608),(185,-1024),(188,480)]
private theorem t15k : (((((fromSparse b15_0_0_0).addTree ((fromSparse b15_0_0_1).addTree (fromSparse b15_0_0_2))).addTree (((fromSparse b15_0_0_3).addTree (fromSparse b15_0_0_4)).addTree ((fromSparse b15_0_0_5).addTree (fromSparse b15_0_0_6)))).addTree (((fromSparse b15_0_1_1).addTree ((fromSparse b15_0_1_2).addTree (fromSparse b15_0_1_3))).addTree (((fromSparse b15_0_1_4).addTree (fromSparse b15_0_1_5)).addTree ((fromSparse b15_0_1_6).addTree (fromSparse b15_0_2_2))))).addTree ((((fromSparse b15_0_2_3).addTree ((fromSparse b15_0_2_4).addTree (fromSparse b15_0_2_5))).addTree (((fromSparse b15_0_2_6).addTree (fromSparse b15_0_3_3)).addTree ((fromSparse b15_0_3_4).addTree (fromSparse b15_0_3_5)))).addTree (((fromSparse b15_0_3_6).addTree ((fromSparse b15_0_4_4).addTree (fromSparse b15_0_4_5))).addTree (((fromSparse b15_0_4_6).addTree (fromSparse b15_0_5_5)).addTree ((fromSparse b15_0_5_6).addTree (fromSparse b15_0_6_6)))))).eqTree (fromSparse t15) = true := rfl
private lemma t15_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t15).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t15k]
  simp only [evalSum_addTree8]
  rw [dE X w15_0d f15_0d b15_0_0_0k rfl,
      cE X w15_0d f15_0d f15_1d b15_0_0_1k rfl,
      cE X w15_0d f15_0d f15_2d b15_0_0_2k rfl,
      cE X w15_0d f15_0d f15_3d b15_0_0_3k rfl,
      cE X w15_0d f15_0d f15_4d b15_0_0_4k rfl,
      cE X w15_0d f15_0d f15_5d b15_0_0_5k rfl,
      cE X w15_0d f15_0d f15_6d b15_0_0_6k rfl,
      dE X w15_0d f15_1d b15_0_1_1k rfl,
      cE X w15_0d f15_1d f15_2d b15_0_1_2k rfl,
      cE X w15_0d f15_1d f15_3d b15_0_1_3k rfl,
      cE X w15_0d f15_1d f15_4d b15_0_1_4k rfl,
      cE X w15_0d f15_1d f15_5d b15_0_1_5k rfl,
      cE X w15_0d f15_1d f15_6d b15_0_1_6k rfl,
      dE X w15_0d f15_2d b15_0_2_2k rfl,
      cE X w15_0d f15_2d f15_3d b15_0_2_3k rfl,
      cE X w15_0d f15_2d f15_4d b15_0_2_4k rfl,
      cE X w15_0d f15_2d f15_5d b15_0_2_5k rfl,
      cE X w15_0d f15_2d f15_6d b15_0_2_6k rfl,
      dE X w15_0d f15_3d b15_0_3_3k rfl,
      cE X w15_0d f15_3d f15_4d b15_0_3_4k rfl,
      cE X w15_0d f15_3d f15_5d b15_0_3_5k rfl,
      cE X w15_0d f15_3d f15_6d b15_0_3_6k rfl,
      dE X w15_0d f15_4d b15_0_4_4k rfl,
      cE X w15_0d f15_4d f15_5d b15_0_4_5k rfl,
      cE X w15_0d f15_4d f15_6d b15_0_4_6k rfl,
      dE X w15_0d f15_5d b15_0_5_5k rfl,
      cE X w15_0d f15_5d f15_6d b15_0_5_6k rfl,
      dE X w15_0d f15_6d b15_0_6_6k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f15_0 + evalPoly Y f15_1 + evalPoly Y f15_2 + evalPoly Y f15_3 + evalPoly Y f15_4 + evalPoly Y f15_5 + evalPoly Y f15_6)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w15e]
  exact (sq_blocks_7 (evalPoly Y w15_0) (evalPoly Y f15_0) (evalPoly Y f15_1) (evalPoly Y f15_2) (evalPoly Y f15_3) (evalPoly Y f15_4) (evalPoly Y f15_5) (evalPoly Y f15_6)).symm

private def w16_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w16_0d : deg1 w16_0 := rfl
private theorem w16e : w16_0 = expandW [0,5] := rfl
private def f16_0 : LP := [(6,1),(-2,64),(-6,32768),(2,262144),(-2,16777216),(2,134217728)]
private theorem f16_0d : deg2 f16_0 := rfl
private def f16_1 : LP := [(-12,2),(6,65),(-2,262145),(6,16777217),(-2,134217729),(-2,1073741825)]
private theorem f16_1d : deg2 f16_1 := rfl
private def f16_2 : LP := [(-1,72),(1,134217736),(-3,128),(2,32832),(-2,16777280),(-1,1073741888)]
private theorem f16_2d : deg2 f16_2 := rfl
private def f16_3 : LP := [(1,266240),(-1,16781312),(12,65536),(-6,294912),(2,16809984),(-6,134250496)]
private theorem f16_3d : deg2 f16_3 := rfl
private def f16_4 : LP := [(2,1073774592),(3,524288),(2,134479872),(1,1074003968),(-3,33554432),(-1,1090519040)]
private theorem f16_4d : deg2 f16_4 := rfl
private def f16_5 : LP := [(3,268435456),(1,1207959552)]
private theorem f16_5d : deg2 f16_5 := rfl
private def b16_0_0_0 : LS := [(0,88),(1,-112),(2,24),(3,288),(4,-320),(6,-64),(7,160),(8,-128),(9,64),(17,1152),(19,-1280),(21,-1152),(22,1536),(24,-256),(26,-256),(27,256)]
private theorem b16_0_0_0k : okD w16_0 f16_0 b16_0_0_0 := rfl
private def b16_0_0_1 : LS := [(3,-144),(4,192),(6,32),(7,-40),(8,-48),(9,8),(10,-576),(11,960),(12,-192),(15,-192),(16,320),(17,-672),(19,576),(21,512),(22,-1024),(24,256),(26,256),(27,-256),(28,32),(40,-2304),(43,3840),(44,-768),(48,2304),(50,-1792),(52,-2304),(56,1024),(60,1024),(62,-768),(64,256),(65,-384),(69,-512),(71,384)]
private theorem b16_0_0_1k : okC w16_0 f16_0 f16_1 b16_0_0_1 := rfl
private def b16_0_0_2 : LS := [(3,12),(4,-36),(5,-28),(6,-20),(7,20),(8,36),(9,16),(11,48),(12,-144),(13,-64),(15,-128),(16,176),(17,-48),(18,-96),(19,64),(21,112),(23,-16),(24,-64),(26,32),(27,-48),(28,176),(42,-256),(43,192),(44,-576),(49,384),(50,832),(52,-384),(54,-192),(55,-128),(56,128),(59,-128),(60,-64),(62,-320),(63,64),(64,256),(68,-320),(69,448),(73,64)]
private theorem b16_0_0_2k : okC w16_0 f16_0 f16_2 b16_0_0_2 := rfl
private def b16_0_0_3 : LS := [(3,-144),(4,200),(5,-24),(6,16),(7,16),(8,-56),(9,-8),(10,-576),(11,960),(12,-192),(13,-64),(15,-192),(16,352),(17,-480),(18,-64),(19,480),(21,544),(22,-960),(23,-32),(24,224),(26,224),(27,-192),(28,-32),(40,-2304),(42,-256),(43,3840),(44,-768),(48,2304),(49,384),(50,-2048),(52,-1920),(55,-128),(56,896),(59,-128),(60,896),(62,-768),(63,128),(69,-128)]
private theorem b16_0_0_3k : okC w16_0 f16_0 f16_3 b16_0_0_3 := rfl
private def b16_0_0_4 : LS := [(3,24),(4,-88),(5,-8),(6,-32),(7,64),(8,-8),(9,48),(11,96),(12,-288),(15,-160),(16,32),(18,-64),(19,-64),(21,288),(22,-64),(23,32),(24,-128),(27,-32),(28,352),(43,384),(44,-1152),(50,1152),(54,-384),(60,-384),(62,-256),(63,-128),(64,512),(65,-384),(68,-384),(69,512),(71,384),(73,128)]
private theorem b16_0_0_4k : okC w16_0 f16_0 f16_4 b16_0_0_4 := rfl
private def b16_0_0_5 : LS := [(3,12),(4,-44),(5,-4),(6,-12),(7,36),(8,12),(11,48),(12,-144),(15,-32),(16,-48),(17,48),(18,-32),(19,-32),(21,144),(23,16),(24,-32),(27,16),(28,48),(43,192),(44,-576),(50,576),(54,-192),(60,-192),(62,64),(63,-64),(68,-64),(69,192),(73,64)]
private theorem b16_0_0_5k : okC w16_0 f16_0 f16_5 b16_0_0_5 := rfl
private def b16_0_1_1 : LS := [(10,144),(11,-288),(12,72),(15,72),(16,-96),(17,144),(19,-48),(21,12),(22,16),(28,8),(31,576),(32,-1152),(33,288),(37,288),(39,-384),(40,1152),(43,-1344),(44,288),(48,48),(50,32),(52,448),(56,-192),(60,-192),(62,288),(64,-192),(65,224),(69,96),(71,16),(91,2304),(95,-4608),(97,1152),(113,128),(115,1536),(122,-768),(140,-768),(146,1152),(150,-768),(151,768),(161,384),(169,64)]
private theorem b16_0_1_1k : okD w16_0 f16_1 b16_0_1_1 := rfl
private def b16_0_1_2 : LS := [(11,-36),(12,72),(13,12),(15,60),(16,-84),(18,16),(19,-12),(23,8),(24,8),(26,-8),(27,12),(33,144),(34,96),(35,-48),(37,192),(38,-288),(41,-48),(42,128),(43,-336),(44,432),(49,-80),(50,-96),(53,32),(54,112),(55,64),(56,-64),(59,64),(60,-16),(62,288),(63,-48),(64,-272),(68,80),(69,64),(73,-16),(94,384),(96,-192),(97,576),(106,-64),(107,-768),(108,384),(112,-384),(120,192),(121,64),(130,192),(132,-128),(139,256),(141,192),(144,-128),(146,768),(147,-192),(148,-1344),(149,64),(150,384),(158,256),(159,-64),(160,64),(165,384),(167,-128),(168,64),(177,-64)]
private theorem b16_0_1_2k : okC w16_0 f16_1 f16_2 b16_0_1_2 := rfl
private def b16_0_1_3 : LS := [(13,12),(16,-28),(18,12),(19,-72),(21,-288),(22,576),(23,12),(24,-156),(26,-152),(27,108),(28,-48),(34,96),(35,-48),(39,-96),(41,-48),(42,128),(43,-576),(44,288),(47,-16),(48,-2304),(49,-96),(50,2016),(52,2304),(53,48),(55,64),(56,-1232),(59,64),(60,-1216),(62,288),(63,-64),(64,144),(65,-192),(69,448),(71,-192),(94,384),(96,-192),(106,-64),(107,-2304),(108,1152),(111,-4608),(112,-384),(113,9216),(121,64),(130,192),(132,-2432),(139,256),(144,-2432),(147,-192),(149,64),(159,-128),(165,1152),(167,640),(169,-768)]
private theorem b16_0_1_3k : okC w16_0 f16_1 f16_3 b16_0_1_3 := rfl
private def b16_0_1_4 : LS := [(11,-36),(12,72),(15,12),(16,28),(17,-12),(18,16),(19,-8),(21,-72),(22,12),(23,-12),(24,16),(27,68),(28,-132),(33,144),(38,-96),(39,96),(43,-192),(44,336),(47,160),(48,-336),(49,64),(50,-224),(52,-96),(53,-48),(54,192),(56,64),(60,192),(62,-64),(63,64),(64,160),(65,-384),(68,256),(69,-208),(71,-368),(73,-96),(97,576),(107,-192),(113,-1152),(120,192),(131,576),(141,192),(144,576),(148,-576),(150,384),(159,256),(160,1024),(161,-1152),(165,-256),(168,64),(169,-768),(177,-192),(183,-128),(185,-192)]
private theorem b16_0_1_4k : okC w16_0 f16_1 f16_4 b16_0_1_4 := rfl
private def b16_0_1_5 : LS := [(16,36),(17,-12),(18,12),(19,-20),(21,-72),(22,12),(24,12),(27,-4),(28,-12),(43,-48),(47,144),(48,-336),(49,48),(50,-224),(52,-96),(54,144),(56,48),(60,144),(62,-64),(63,48),(64,-64),(68,48),(69,-112),(71,-48),(73,-16),(107,-192),(113,-1152),(131,576),(144,576),(159,192),(160,192),(161,-384),(165,-256),(167,-256),(185,-64)]
private theorem b16_0_1_5k : okC w16_0 f16_1 f16_5 b16_0_1_5 := rfl
private def b16_0_2_2 : LS := [(10,9),(11,12),(12,3),(16,-6),(18,4),(21,8),(23,-2),(24,-4),(28,-8),(32,36),(34,24),(35,8),(37,24),(38,12),(39,72),(40,36),(41,-8),(42,-8),(43,-24),(44,4),(48,-32),(49,-24),(53,16),(54,8),(55,-32),(59,16),(62,-16),(63,-16),(65,48),(71,-16),(93,32),(94,96),(95,144),(106,-64),(107,-192),(113,64),(138,-32),(139,-32),(146,96),(147,32),(148,16),(149,64),(150,192),(157,-96),(165,-64),(167,-128),(168,64),(177,64)]
private theorem b16_0_2_2k : okD w16_0 f16_2 b16_0_2_2 := rfl
private def b16_0_2_3 : LS := [(13,12),(16,-18),(17,48),(18,18),(19,-20),(21,-72),(22,18),(23,12),(24,6),(26,4),(27,36),(28,-60),(34,96),(35,-48),(39,-192),(40,192),(41,-48),(42,144),(43,-96),(47,144),(48,-288),(49,-48),(50,-144),(52,96),(53,24),(54,144),(55,32),(56,-48),(59,56),(60,48),(63,-48),(64,96),(65,-160),(68,264),(69,-248),(71,-80),(73,-16),(94,384),(96,-192),(112,-384),(113,-1152),(115,768),(121,128),(122,-384),(130,96),(131,576),(136,-64),(139,192),(140,-384),(144,576),(147,-192),(149,64),(157,-32),(159,160),(160,960),(161,-1024),(167,-320),(176,32),(185,-64)]
private theorem b16_0_2_3k : okC w16_0 f16_2 f16_3 b16_0_2_3 := rfl
private def b16_0_2_4 : LS := [(12,-18),(13,-14),(15,14),(16,4),(17,12),(18,-4),(19,-36),(21,18),(22,20),(24,4),(26,-8),(27,-12),(28,-12),(38,-96),(39,48),(41,-48),(42,-32),(47,72),(49,16),(50,-64),(52,32),(53,24),(54,80),(55,-48),(56,-112),(59,-16),(62,-136),(63,-32),(64,16),(65,48),(68,-16),(69,32),(71,24),(73,-48),(120,192),(129,-288),(130,-192),(147,-192),(149,96),(150,192),(157,-128),(158,-256),(159,192),(161,128),(165,-192),(167,-256),(168,288),(176,-64),(177,288),(185,-192),(188,-128)]
private theorem b16_0_2_4k : okC w16_0 f16_2 f16_4 b16_0_2_4 := rfl
private def b16_0_2_5 : LS := [(11,6),(16,-18),(18,-4),(21,-18),(23,-2),(24,4),(34,24),(39,24),(41,8),(42,-24),(44,48),(49,-24),(50,-144),(54,-56),(55,-32),(56,-80),(60,48),(62,-48),(63,-16),(68,16),(94,96),(139,-96),(141,192),(144,-288),(147,32),(157,-32),(158,-384),(160,64),(173,-32),(176,-64)]
private theorem b16_0_2_5k : okC w16_0 f16_2 f16_5 b16_0_2_5 := rfl
private def b16_0_3_3 : LS := [(10,144),(11,-288),(12,74),(13,12),(15,70),(16,-52),(17,48),(18,4),(19,-24),(21,4),(23,12),(31,576),(32,-1152),(33,288),(34,96),(35,-40),(37,288),(38,8),(39,-192),(40,768),(41,-64),(42,96),(43,-1248),(44,288),(47,-16),(48,16),(49,-96),(50,16),(52,192),(53,48),(55,48),(56,-96),(59,64),(60,-96),(62,288),(63,-48),(91,2304),(93,32),(94,384),(95,-4608),(96,-192),(97,1152),(106,-64),(112,-384),(113,64),(115,768),(122,-384),(130,192),(138,-32),(139,256),(140,-384),(146,1152),(147,-192)]
private theorem b16_0_3_3k : okD w16_0 f16_3 b16_0_3_3 := rfl
private def b16_0_3_4 : LS := [(11,-24),(12,72),(15,40),(16,-84),(17,36),(18,16),(19,12),(21,-72),(22,20),(23,-16),(24,16),(33,144),(34,48),(37,192),(38,-384),(39,-48),(40,192),(41,16),(42,-16),(43,-192),(44,336),(47,144),(48,-336),(50,-160),(52,-64),(53,-48),(54,192),(55,-48),(56,48),(60,192),(62,128),(63,32),(64,-416),(65,192),(68,96),(69,-64),(73,-48),(94,192),(97,576),(107,-192),(113,-1152),(131,576),(139,-192),(141,192),(144,576),(146,768),(147,64),(148,-1536),(149,128),(150,-384),(151,768),(157,-128),(158,128),(159,128),(160,256),(161,-256),(165,-64),(177,-192)]
private theorem b16_0_3_4k : okC w16_0 f16_3 f16_4 b16_0_3_4 := rfl
private def b16_0_3_5 : LS := [(11,-36),(12,72),(16,-18),(18,2),(22,6),(23,-12),(24,2),(33,144),(38,-144),(39,96),(43,-144),(44,288),(49,16),(53,-72),(54,48),(59,-8),(62,-48),(63,16),(64,-48),(68,8),(69,24),(73,-48),(97,576),(120,192),(130,-96),(148,-768),(150,384),(157,-32),(159,160),(176,32),(177,-192)]
private theorem b16_0_3_5k : okC w16_0 f16_3 f16_5 b16_0_3_5 := rfl
private def b16_0_4_4 : LS := [(10,18),(11,12),(12,2),(15,10),(16,-4),(17,12),(18,-4),(19,-28),(21,-10),(23,8),(32,72),(37,48),(38,56),(39,48),(40,72),(43,48),(44,8),(47,32),(48,16),(50,-208),(53,48),(54,-64),(55,-16),(56,-96),(62,-48),(63,-16),(64,16),(65,48),(71,32),(73,32),(95,288),(144,-288),(146,192),(148,224),(150,192),(158,-384),(165,-192),(167,-64),(168,128),(169,64),(173,-32),(176,-64),(177,192)]
private theorem b16_0_4_4k : okD w16_0 f16_4 b16_0_4_4 := rfl
private def b16_0_4_5 : LS := [(12,-18),(13,-14),(15,14),(16,20),(17,12),(21,18),(38,-96),(39,48),(41,-48),(42,-64),(47,88),(53,72),(62,56),(64,80),(65,48),(71,72),(129,-288),(147,-192),(148,192),(149,-32),(150,192),(168,352),(177,288)]
private theorem b16_0_4_5k : okC w16_0 f16_4 f16_5 b16_0_4_5 := rfl
private def b16_0_5_5 : LS := [(10,9),(11,6),(12,1),(32,36),(37,24),(38,4),(40,36),(43,24),(44,4),(95,144),(146,96),(148,16)]
private theorem b16_0_5_5k : okD w16_0 f16_5 b16_0_5_5 := rfl
private def t16 : LS := [(0,88),(1,-112),(2,24),(3,48),(4,-96),(5,-64),(6,-80),(7,256),(8,-192),(9,128),(10,-828),(11,1440),(12,-556),(13,-108),(15,-412),(16,512),(17,288),(18,-168),(19,-512),(21,-96),(22,168),(23,8),(24,-92),(26,92),(27,-48),(28,312),(31,1152),(32,-2160),(33,1152),(34,480),(35,-176),(37,1056),(38,-1024),(39,-480),(40,-2160),(41,-288),(42,-160),(43,4320),(44,-1520),(47,752),(48,1056),(49,544),(50,-480),(52,-1792),(53,144),(54,32),(55,-224),(56,288),(59,-16),(60,384),(62,-1136),(63,-128),(64,544),(65,-896),(68,-16),(69,544),(71,208),(91,4608),(93,64),(94,1920),(95,-8640),(96,-768),(97,4608),(106,-256),(107,-3840),(108,1536),(111,-4608),(112,-1536),(113,4864),(115,3072),(120,768),(121,256),(122,-1536),(129,-576),(130,384),(131,2304),(132,-2560),(136,-64),(138,-64),(139,640),(140,-1536),(141,768),(144,-832),(146,4224),(147,-1024),(148,-3776),(149,448),(150,768),(151,1536),(157,-448),(158,-640),(159,896),(160,2560),(161,-2304),(165,512),(167,-512),(168,960),(169,-1408),(173,-64),(176,-128),(177,192),(183,-128),(185,-512),(188,-128)]
private theorem t16k : (((((fromSparse b16_0_0_0).addTree (fromSparse b16_0_0_1)).addTree ((fromSparse b16_0_0_2).addTree ((fromSparse b16_0_0_3).addTree (fromSparse b16_0_0_4)))).addTree (((fromSparse b16_0_0_5).addTree (fromSparse b16_0_1_1)).addTree ((fromSparse b16_0_1_2).addTree ((fromSparse b16_0_1_3).addTree (fromSparse b16_0_1_4))))).addTree ((((fromSparse b16_0_1_5).addTree (fromSparse b16_0_2_2)).addTree ((fromSparse b16_0_2_3).addTree ((fromSparse b16_0_2_4).addTree (fromSparse b16_0_2_5)))).addTree (((fromSparse b16_0_3_3).addTree ((fromSparse b16_0_3_4).addTree (fromSparse b16_0_3_5))).addTree ((fromSparse b16_0_4_4).addTree ((fromSparse b16_0_4_5).addTree (fromSparse b16_0_5_5)))))).eqTree (fromSparse t16) = true := rfl
private lemma t16_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t16).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t16k]
  simp only [evalSum_addTree8]
  rw [dE X w16_0d f16_0d b16_0_0_0k rfl,
      cE X w16_0d f16_0d f16_1d b16_0_0_1k rfl,
      cE X w16_0d f16_0d f16_2d b16_0_0_2k rfl,
      cE X w16_0d f16_0d f16_3d b16_0_0_3k rfl,
      cE X w16_0d f16_0d f16_4d b16_0_0_4k rfl,
      cE X w16_0d f16_0d f16_5d b16_0_0_5k rfl,
      dE X w16_0d f16_1d b16_0_1_1k rfl,
      cE X w16_0d f16_1d f16_2d b16_0_1_2k rfl,
      cE X w16_0d f16_1d f16_3d b16_0_1_3k rfl,
      cE X w16_0d f16_1d f16_4d b16_0_1_4k rfl,
      cE X w16_0d f16_1d f16_5d b16_0_1_5k rfl,
      dE X w16_0d f16_2d b16_0_2_2k rfl,
      cE X w16_0d f16_2d f16_3d b16_0_2_3k rfl,
      cE X w16_0d f16_2d f16_4d b16_0_2_4k rfl,
      cE X w16_0d f16_2d f16_5d b16_0_2_5k rfl,
      dE X w16_0d f16_3d b16_0_3_3k rfl,
      cE X w16_0d f16_3d f16_4d b16_0_3_4k rfl,
      cE X w16_0d f16_3d f16_5d b16_0_3_5k rfl,
      dE X w16_0d f16_4d b16_0_4_4k rfl,
      cE X w16_0d f16_4d f16_5d b16_0_4_5k rfl,
      dE X w16_0d f16_5d b16_0_5_5k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f16_0 + evalPoly Y f16_1 + evalPoly Y f16_2 + evalPoly Y f16_3 + evalPoly Y f16_4 + evalPoly Y f16_5)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w16e]
  exact (sq_blocks_6 (evalPoly Y w16_0) (evalPoly Y f16_0) (evalPoly Y f16_1) (evalPoly Y f16_2) (evalPoly Y f16_3) (evalPoly Y f16_4) (evalPoly Y f16_5)).symm

private def w17_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w17_0d : deg1 w17_0 := rfl
private theorem w17e : w17_0 = expandW [0,5] := rfl
private def f17_0 : LP := [(5,1),(1,8),(1,4096),(5,32768),(-1,1073741824),(9,2)]
private theorem f17_0d : deg2 f17_0 := rfl
private def f17_1 : LP := [(3,9),(-4,65),(3,4097),(-2,262145),(-4,16777217),(-2,134217729)]
private theorem f17_1d : deg2 f17_1 := rfl
private def f17_2 : LP := [(1,1073741825),(-11,16),(12,4104),(3,32776),(-3,262152),(-3,16777224)]
private theorem f17_2d : deg2 f17_2 := rfl
private def f17_3 : LP := [(4,1073741832),(-8,128),(-3,4160),(-2,32832),(-1,262208),(-2,16777280)]
private theorem f17_3d : deg2 f17_3 := rfl
private def f17_4 : LP := [(2,134217792),(4,1073741888),(-11,8192),(3,36864),(-3,134221824),(4,1073745920)]
private theorem f17_4d : deg2 f17_4 := rfl
private def f17_5 : LP := [(9,65536),(-4,294912),(-2,16809984),(-4,134250496),(1,1073774592),(-8,524288)]
private theorem f17_5d : deg2 f17_5 := rfl
private def f17_6 : LP := [(2,17039360),(-2,134479872),(4,1074003968),(-8,33554432),(-1,150994944),(4,1090519040)]
private theorem f17_6d : deg2 f17_6 := rfl
private def f17_7 : LP := [(-8,268435456),(4,1207959552),(9,2147483648)]
private theorem f17_7d : deg2 f17_7 := rfl
private def b17_0_0_0 : LS := [(0,53),(1,40),(2,28),(3,290),(4,212),(6,176),(7,600),(8,-32),(9,-80),(10,441),(11,144),(15,32),(16,784),(17,1448),(21,1160),(23,32),(27,-64),(28,-376),(31,324),(39,576),(40,1764),(48,1440),(65,-288),(91,1296)]
private theorem b17_0_0_0k : okD w17_0 f17_0 b17_0_0_0 := rfl
private def b17_0_0_1 : LS := [(4,-8),(5,-16),(6,64),(7,-40),(8,-132),(11,-116),(12,48),(13,-64),(15,32),(16,752),(17,-232),(18,-96),(19,-880),(22,-608),(23,48),(24,-96),(27,48),(32,-144),(38,192),(39,1392),(40,-288),(42,-256),(43,-1856),(47,960),(49,-128),(50,-1920),(52,-928),(53,192),(54,-256),(56,-128),(64,64),(69,128),(90,1728),(95,-2304),(115,-1152)]
private theorem b17_0_0_1k : okC w17_0 f17_0 f17_1 b17_0_0_1 := rfl
private def b17_0_0_2 : LS := [(3,-22),(4,-184),(6,216),(7,44),(8,-62),(9,-14),(11,-56),(12,-1054),(15,50),(16,574),(17,58),(18,-48),(19,-174),(21,-8),(23,984),(24,-480),(26,48),(27,-200),(28,112),(33,-792),(37,296),(38,-4216),(39,696),(40,72),(43,-216),(47,696),(53,5216),(54,-1368),(55,-192),(56,-1176),(62,352),(64,-32),(65,232),(68,192),(71,128),(73,-384),(89,-3168),(103,864),(116,3456),(118,-864),(122,-864),(151,288)]
private theorem b17_0_0_2k : okC w17_0 f17_0 f17_2 b17_0_0_2 := rfl
private def b17_0_0_3 : LS := [(4,-80),(5,2),(6,-74),(7,-122),(8,22),(9,-12),(12,-464),(13,-64),(15,-226),(16,-266),(17,-80),(18,-72),(19,-396),(21,-320),(22,-272),(24,-336),(26,24),(27,224),(28,-80),(33,-576),(37,-360),(39,-72),(42,-256),(43,144),(44,-1856),(49,-64),(50,-1744),(52,-320),(54,-792),(55,-160),(56,-1192),(62,-80),(63,-96),(64,1568),(68,96),(69,-384),(73,192),(97,-2304),(107,-576),(118,-864),(122,-288),(146,-576),(150,1152)]
private theorem b17_0_0_3k : okC w17_0 f17_0 f17_3 b17_0_0_3 := rfl
private def b17_0_0_4 : LS := [(3,-22),(4,-192),(6,54),(7,-6),(8,132),(9,12),(11,-56),(12,-1054),(15,-952),(16,414),(18,40),(19,574),(22,96),(23,24),(24,-208),(26,216),(27,712),(33,-792),(37,-352),(38,-4216),(39,984),(43,216),(47,696),(53,-256),(54,-576),(55,-96),(56,-696),(59,64),(60,784),(62,480),(63,128),(64,2272),(68,224),(69,512),(73,128),(89,-3168),(103,864),(122,-864),(140,576),(150,2304)]
private theorem b17_0_0_4k : okC w17_0 f17_0 f17_4 b17_0_0_4 := rfl
private def b17_0_0_5 : LS := [(3,90),(4,-124),(5,-16),(6,-4),(7,-36),(8,-96),(9,10),(10,360),(11,-176),(12,-320),(13,-128),(16,64),(17,608),(18,-80),(19,-1332),(21,50),(22,-672),(24,-80),(27,96),(28,58),(39,576),(40,1440),(42,-512),(43,-1424),(44,-1280),(48,2160),(49,-64),(50,-4176),(52,-896),(54,-256),(56,-320),(62,256),(64,320),(65,-56),(69,64),(71,200),(107,-576),(111,2592),(113,-4608),(169,288)]
private theorem b17_0_0_5k : okC w17_0 f17_0 f17_5 b17_0_0_5 := rfl
private def b17_0_0_6 : LS := [(4,-96),(5,2),(6,56),(7,-96),(8,128),(9,-16),(12,-464),(13,-64),(15,-16),(16,102),(18,64),(19,-444),(21,-320),(22,328),(24,16),(26,224),(27,496),(28,-116),(33,-576),(39,216),(42,-256),(43,144),(44,-1856),(50,-1280),(52,288),(55,-64),(56,-648),(59,64),(60,784),(62,-64),(63,160),(64,1312),(65,-144),(68,256),(69,1104),(73,64),(97,-2304),(122,-288),(140,576),(150,1152),(161,576)]
private theorem b17_0_0_6k : okC w17_0 f17_0 f17_6 b17_0_0_6 := rfl
private def b17_0_0_7 : LS := [(3,-18),(4,-88),(6,48),(7,120),(8,48),(12,-320),(13,-64),(15,64),(17,-144),(18,32),(19,-608),(21,418),(22,456),(24,64),(26,32),(27,320),(28,720),(42,-256),(44,-1280),(48,72),(50,-1856),(52,288),(56,-256),(62,256),(63,128),(64,512),(65,-288),(68,128),(69,1504),(71,3528),(113,-2304),(161,1152),(169,2592)]
private theorem b17_0_0_7k : okC w17_0 f17_0 f17_7 b17_0_0_7 := rfl
private def b17_0_1_1 : LS := [(12,50),(13,-48),(15,2),(16,8),(19,8),(21,8),(28,8),(33,200),(34,-192),(37,8),(38,72),(39,32),(42,-192),(43,32),(44,128),(48,32),(49,-96),(50,32),(53,72),(54,-192),(56,32),(60,128),(62,128),(65,32),(69,32),(89,288),(94,-768),(97,512),(112,-384),(113,128),(116,288),(118,-768),(122,128),(140,512),(146,512),(161,128)]
private theorem b17_0_1_1k : okD w17_0 f17_1 b17_0_1_1 := rfl
private def b17_0_1_2 : LS := [(11,-66),(13,88),(15,62),(16,156),(18,-198),(19,38),(22,4),(23,30),(24,-150),(27,48),(33,-264),(35,352),(37,-264),(38,1008),(39,-64),(41,-216),(42,-48),(43,48),(44,104),(49,-144),(50,48),(52,-32),(53,504),(54,-216),(55,-1152),(62,144),(63,144),(64,32),(68,144),(69,-32),(88,-1056),(93,1408),(102,288),(105,704),(106,-576),(117,1248),(119,-3360),(120,800),(121,384),(128,288),(129,1120),(130,-1632),(131,-576),(132,192),(147,384),(150,-64),(158,576),(159,192),(161,-128)]
private theorem b17_0_1_2k : okC w17_0 f17_1 f17_2 b17_0_1_2 := rfl
private def b17_0_1_3 : LS := [(11,64),(13,-48),(15,40),(16,58),(18,-68),(19,72),(23,6),(24,-28),(26,-8),(27,56),(33,256),(35,-192),(38,376),(41,-72),(42,-392),(43,256),(44,288),(47,16),(49,-48),(50,64),(53,24),(54,24),(55,-72),(56,-144),(60,128),(62,304),(63,-192),(64,400),(68,-32),(69,64),(73,96),(96,-768),(97,1024),(106,-192),(108,256),(119,-288),(120,256),(121,-96),(129,-288),(130,96),(131,-128),(132,128),(141,512),(144,128),(148,1920),(149,-512),(158,576),(159,-256),(160,-192),(165,256),(173,-512),(177,384)]
private theorem b17_0_1_3k : okC w17_0 f17_1 f17_3 b17_0_1_3 := rfl
private def b17_0_1_4 : LS := [(11,-66),(13,88),(15,30),(16,22),(18,-24),(19,34),(22,4),(23,-14),(24,-110),(26,-16),(27,64),(33,-264),(35,352),(37,-264),(38,280),(41,528),(42,-32),(44,136),(49,-208),(50,16),(53,-248),(54,144),(55,24),(56,-224),(59,48),(60,-160),(62,208),(63,-112),(64,16),(68,-112),(73,-32),(88,-1056),(93,1408),(102,288),(105,704),(106,-576),(117,-1056),(120,416),(121,384),(128,288),(129,1408),(130,-288),(131,-576),(132,192),(139,192),(141,-256),(144,-128),(148,-128),(149,-128),(158,320),(159,-320),(160,-640),(173,-128),(177,-128)]
private theorem b17_0_1_4k : okC w17_0 f17_1 f17_4 b17_0_1_4 := rfl
private def b17_0_1_5 : LS := [(16,124),(17,32),(18,-60),(19,-24),(22,-128),(24,12),(26,72),(27,36),(28,32),(39,432),(42,-432),(43,-160),(44,192),(47,496),(48,128),(49,-240),(50,-608),(52,-576),(54,16),(56,144),(60,832),(62,192),(64,128),(69,96),(71,128),(103,1728),(106,-1728),(107,-640),(108,768),(113,-2304),(131,64),(132,384),(144,2176),(165,768),(167,128),(168,192)]
private theorem b17_0_1_5k : okC w17_0 f17_1 f17_5 b17_0_1_5 := rfl
private def b17_0_1_6 : LS := [(11,64),(13,-48),(15,8),(16,20),(18,-18),(22,-8),(23,-38),(24,-8),(26,24),(28,16),(33,256),(35,-192),(38,96),(42,-72),(43,256),(44,64),(47,16),(49,-192),(50,-96),(53,-152),(54,240),(55,-48),(56,-288),(59,48),(60,128),(62,-144),(63,-96),(64,336),(68,128),(69,-64),(71,64),(73,-192),(96,-768),(97,1024),(120,-128),(121,-96),(130,-96),(131,64),(139,192),(141,256),(144,-128),(148,512),(149,384),(158,64),(159,-768),(160,64),(165,-256),(167,256),(173,384),(177,-512),(185,-256)]
private theorem b17_0_1_6k : okC w17_0 f17_1 f17_6 b17_0_1_6 := rfl
private def b17_0_1_7 : LS := [(16,-128),(17,32),(18,-32),(19,-88),(22,124),(24,-8),(26,24),(27,-16),(28,32),(42,-192),(43,128),(47,-512),(48,128),(49,-128),(50,144),(54,256),(56,-224),(60,352),(62,-64),(63,-32),(64,-736),(68,-32),(69,368),(71,128),(73,-64),(106,-768),(107,512),(131,1024),(132,-768),(144,1024),(159,-128),(160,-128),(165,-256),(167,1088),(168,-2304),(185,-256)]
private theorem b17_0_1_7k : okC w17_0 f17_1 f17_7 b17_0_1_7 := rfl
private def b17_0_2_2 : LS := [(10,121),(11,-66),(12,9),(16,54),(17,-132),(19,-40),(21,163),(22,-144),(24,-6),(26,-6),(27,30),(28,18),(32,968),(33,-228),(37,-264),(38,252),(39,-1584),(43,528),(44,-160),(47,1224),(48,4),(49,-576),(50,72),(53,288),(54,-168),(56,-576),(60,-24),(62,8),(64,192),(68,-48),(71,4),(73,96),(87,1936),(88,-1056),(89,144),(116,-4224),(117,1152),(118,2112),(120,-288),(128,2304),(129,-288),(130,-2304),(131,288),(148,-352),(160,-96),(168,96),(169,16),(173,192),(177,384)]
private theorem b17_0_2_2k : okD w17_0 f17_2 b17_0_2_2 := rfl
private def b17_0_2_3 : LS := [(12,176),(15,76),(16,-32),(17,-88),(18,-2),(19,-10),(22,-100),(23,2),(24,-78),(26,-30),(27,14),(28,96),(35,704),(38,816),(39,-48),(41,368),(42,-240),(43,-704),(44,96),(47,-192),(49,-272),(50,32),(53,312),(54,-24),(55,-288),(56,-1248),(59,-120),(60,-192),(62,208),(63,64),(64,944),(68,-144),(69,64),(73,56),(93,2816),(105,704),(106,-768),(112,-192),(119,2176),(121,-3072),(130,-2016),(136,-96),(146,-1408),(147,704),(148,128),(149,768),(157,-480),(158,-768),(159,160),(167,64),(173,-96),(176,288),(177,1472)]
private theorem b17_0_2_3k : okC w17_0 f17_2 f17_3 b17_0_2_3 := rfl
private def b17_0_2_4 : LS := [(15,-26),(16,-140),(17,-264),(18,-48),(19,176),(21,242),(22,-64),(24,-20),(26,12),(27,126),(28,8),(37,72),(38,-240),(39,-2112),(41,-496),(42,488),(44,-88),(47,1968),(49,-288),(50,32),(53,-168),(54,368),(55,-360),(56,-176),(59,24),(60,-24),(62,8),(63,576),(64,144),(68,160),(69,32),(73,96),(116,-3936),(117,-960),(119,2592),(128,3872),(130,-1440),(136,288),(138,-704),(139,192),(147,-1408),(148,-352),(157,288),(159,384),(160,-32),(167,128),(168,224),(176,384),(177,512)]
private theorem b17_0_2_4k : okC w17_0 f17_2 f17_4 b17_0_2_4 := rfl
private def b17_0_2_5 : LS := [(11,54),(12,-198),(13,64),(15,138),(16,64),(17,48),(18,-144),(19,-246),(21,176),(22,12),(24,-54),(26,-6),(27,40),(28,68),(32,216),(33,-792),(34,-96),(35,352),(37,552),(38,-536),(39,408),(41,-320),(42,-768),(43,-240),(44,88),(47,704),(50,688),(52,192),(53,864),(55,-864),(56,-1080),(60,-24),(62,88),(63,96),(64,136),(65,72),(68,96),(69,112),(71,88),(73,96),(89,-3168),(90,864),(93,1408),(94,-384),(116,3456),(118,-1248),(119,-3072),(120,320),(121,-2688),(122,-288),(129,1408),(130,-768),(131,2816),(132,192),(147,384),(148,-352),(150,96),(158,576),(160,672),(165,-256),(167,-320),(169,288),(173,-96),(177,384),(183,32)]
private theorem b17_0_2_5k : okC w17_0 f17_2 f17_5 b17_0_2_5 := rfl
private def b17_0_2_6 : LS := [(15,-16),(16,36),(17,48),(18,-20),(19,-188),(21,176),(22,-212),(24,4),(26,-24),(27,218),(28,-20),(38,-64),(39,192),(41,-48),(42,-528),(47,736),(49,64),(50,544),(52,192),(53,112),(54,-96),(55,-216),(56,-1648),(59,-192),(60,-800),(62,160),(63,1168),(64,-192),(68,448),(69,128),(73,56),(119,352),(121,-3168),(122,768),(130,96),(131,2816),(132,-768),(136,-384),(147,512),(148,-256),(158,-3392),(159,160),(160,832),(167,128),(168,128),(173,-320),(176,3360),(185,-64),(188,-768)]
private theorem b17_0_2_6k : okC w17_0 f17_2 f17_6 b17_0_2_6 := rfl
private def b17_0_2_7 : LS := [(12,176),(13,-48),(15,48),(16,-88),(17,18),(19,-260),(21,-198),(22,54),(24,-24),(27,96),(28,216),(35,512),(38,704),(41,192),(42,-1024),(48,72),(50,-1400),(53,192),(54,-352),(55,-192),(56,-1200),(59,-96),(60,-432),(62,-64),(63,480),(64,224),(65,72),(68,288),(69,1944),(93,2816),(96,-768),(119,768),(121,-3072),(147,-1408),(149,1152),(157,-384),(160,-1728),(165,-3424),(167,992),(169,288),(176,1152),(185,3456)]
private theorem b17_0_2_7k : okC w17_0 f17_2 f17_7 b17_0_2_7 := rfl
private def b17_0_3_3 : LS := [(10,64),(11,16),(12,1),(15,-64),(16,10),(17,112),(18,-8),(19,4),(21,33),(22,24),(24,-32),(27,-24),(28,8),(32,256),(37,64),(38,8),(39,384),(40,256),(41,-256),(43,128),(47,68),(48,144),(49,72),(50,228),(52,192),(53,24),(54,-224),(55,-96),(56,-16),(59,-32),(63,-160),(64,48),(65,128),(68,-160),(69,48),(71,48),(95,1024),(107,512),(113,64),(118,256),(122,768),(129,16),(130,96),(131,208),(132,192),(147,-1024),(150,512),(157,-128),(159,-64),(165,256),(167,128),(168,64),(173,64),(176,-640)]
private theorem b17_0_3_3k : okD w17_0 f17_3 b17_0_3_3 := rfl
private def b17_0_3_4 : LS := [(11,-64),(13,-8),(16,38),(17,34),(18,-14),(19,-50),(21,176),(22,-88),(23,16),(24,-16),(26,-16),(27,18),(28,-2),(37,-256),(39,264),(41,-32),(42,208),(43,-168),(44,104),(47,704),(49,128),(50,416),(52,-128),(53,24),(54,-248),(55,8),(56,-256),(59,-32),(60,-544),(62,240),(63,-72),(64,-528),(68,-176),(69,368),(73,168),(118,1056),(119,352),(120,416),(121,-96),(122,-192),(131,2816),(132,-768),(140,-512),(144,-128),(146,-1024),(147,576),(157,128),(158,-1664),(159,320),(160,192),(165,-256),(173,288),(176,-352),(177,-1280),(185,512)]
private theorem b17_0_3_4k : okC w17_0 f17_3 f17_4 b17_0_3_4 := rfl
private def b17_0_3_5 : LS := [(11,16),(12,128),(15,88),(16,62),(17,-36),(18,-10),(19,-14),(21,-144),(22,68),(24,-24),(26,-22),(27,68),(28,12),(37,64),(38,1184),(39,56),(40,-144),(41,192),(42,-32),(43,136),(47,256),(48,-576),(49,-8),(50,-352),(52,-160),(53,192),(54,64),(55,96),(56,-96),(60,-24),(62,160),(63,-88),(64,640),(65,-112),(68,56),(69,-112),(71,160),(73,-16),(113,-2304),(115,-576),(118,256),(119,768),(120,640),(121,384),(122,-896),(129,2048),(131,1024),(140,256),(144,1024),(149,-512),(150,1152),(159,160),(160,224),(161,-512),(165,-256),(167,768),(173,-512),(185,-64)]
private theorem b17_0_3_5k : okC w17_0 f17_3 f17_5 b17_0_3_5 := rfl
private def b17_0_3_6 : LS := [(13,-72),(16,-80),(17,32),(18,-72),(19,52),(21,128),(22,24),(24,-44),(26,10),(27,14),(28,32),(39,128),(41,-288),(42,-96),(47,512),(49,-64),(53,-320),(54,-320),(55,-432),(56,464),(59,-128),(62,112),(63,-136),(64,-112),(65,128),(68,64),(69,32),(71,640),(73,8),(147,-1152),(149,768),(150,512),(157,-704),(158,-448),(159,-256),(160,1344),(167,512),(168,2048),(173,-384),(176,-736),(177,-1280),(185,-256),(188,416)]
private theorem b17_0_3_6k : okC w17_0 f17_3 f17_6 b17_0_3_6 := rfl
private def b17_0_3_7 : LS := [(12,-144),(13,-18),(15,-100),(16,-32),(17,72),(18,-24),(19,-26),(21,128),(22,16),(24,-16),(27,-24),(28,48),(38,-576),(41,-256),(42,-144),(44,-448),(49,128),(50,880),(52,576),(53,-144),(54,-512),(55,-96),(56,-216),(60,-88),(62,-16),(63,-96),(64,48),(68,-256),(69,256),(141,512),(144,2048),(147,-1024),(148,-2304),(149,-288),(158,-512),(159,512),(160,-96),(161,1152),(167,-576),(176,-384),(177,-576),(188,-384)]
private theorem b17_0_3_7k : okC w17_0 f17_3 f17_7 b17_0_3_7 := rfl
private def b17_0_4_4 : LS := [(10,121),(11,-66),(12,25),(16,-2),(17,-22),(19,56),(21,29),(22,-112),(26,24),(27,4),(28,-56),(32,968),(33,-228),(37,-264),(38,28),(39,264),(43,-440),(44,160),(47,36),(50,196),(54,-8),(56,-256),(60,-224),(62,144),(64,-400),(68,80),(69,-48),(87,1936),(88,-1056),(89,144),(118,1056),(129,-288),(131,144),(144,64),(146,-1408),(148,640),(158,-1344),(160,704),(165,256),(173,-704),(188,-128)]
private theorem b17_0_4_4k : okD w17_0 f17_4 b17_0_4_4 := rfl
private def b17_0_4_5 : LS := [(11,54),(12,-22),(13,-48),(15,-98),(16,100),(18,-40),(19,100),(22,80),(23,12),(24,-98),(27,-24),(32,216),(33,-792),(34,-96),(35,864),(37,-312),(38,536),(39,168),(41,112),(42,-480),(43,456),(44,-152),(49,-176),(50,64),(52,288),(53,48),(54,-560),(55,48),(56,-80),(60,80),(62,-88),(63,-224),(64,376),(68,-360),(69,256),(73,-64),(89,-3168),(90,864),(93,4224),(94,-384),(96,-768),(105,704),(112,-192),(118,-1248),(120,384),(129,1408),(130,192),(140,576),(141,-256),(147,-1664),(148,-352),(149,256),(150,1248),(158,-256),(159,-768),(160,-576),(161,1152),(167,256),(173,-1120),(185,-256)]
private theorem b17_0_4_5k : okC w17_0 f17_4 f17_5 b17_0_4_5 := rfl
private def b17_0_4_6 : LS := [(12,176),(13,32),(15,-28),(16,-196),(18,16),(19,8),(22,4),(23,10),(24,-28),(26,8),(35,704),(38,704),(41,-464),(42,-232),(47,-192),(49,328),(53,152),(54,-1088),(55,-136),(56,304),(59,-80),(62,288),(63,192),(64,-384),(68,-96),(69,16),(93,2816),(106,-768),(119,1120),(138,-704),(139,192),(147,-3328),(149,896),(157,-448),(158,-64),(159,1600),(160,-128),(173,-512),(176,-256),(177,-512),(188,128)]
private theorem b17_0_4_6k : okC w17_0 f17_4 f17_6 b17_0_4_6 := rfl
private def b17_0_4_7 : LS := [(11,72),(15,68),(16,-96),(17,88),(19,-110),(21,-22),(22,-34),(24,24),(38,-192),(39,480),(43,160),(47,704),(50,-664),(52,640),(54,96),(56,-824),(60,-792),(68,96),(69,216),(120,-768),(122,768),(131,2816),(140,-512),(150,1152),(158,-3584),(160,-352),(161,1152),(165,-3168),(167,864),(173,1472)]
private theorem b17_0_4_7k : okC w17_0 f17_4 f17_7 b17_0_4_7 := rfl
private def b17_0_5_5 : LS := [(10,145),(11,-80),(12,-112),(15,16),(16,64),(17,-18),(19,48),(21,5),(22,-4),(31,324),(32,-320),(33,-192),(37,128),(38,192),(40,508),(43,-256),(44,-320),(48,20),(50,16),(52,-160),(56,64),(60,192),(62,64),(64,192),(65,72),(69,-16),(71,4),(91,1296),(95,-1280),(97,-768),(113,64),(115,-576),(122,256),(140,256),(141,512),(146,512),(148,768),(150,-256),(151,288),(161,-64),(169,16)]
private theorem b17_0_5_5k : okD w17_0 f17_5 b17_0_5_5 := rfl
private def b17_0_5_6 : LS := [(11,-64),(15,-60),(16,98),(17,32),(18,-34),(19,-4),(21,-16),(22,144),(23,-36),(24,-44),(37,-400),(38,32),(39,344),(43,-112),(44,-64),(47,304),(48,-448),(49,-136),(50,576),(52,160),(53,-144),(54,48),(56,-440),(60,304),(62,-400),(63,-136),(64,480),(65,128),(68,-176),(69,352),(73,-144),(107,512),(113,-2304),(120,128),(122,-288),(131,1088),(140,64),(141,-256),(144,2944),(146,-1600),(150,1664),(158,-1024),(159,-544),(160,-448),(161,1152),(165,-512),(167,128),(168,128),(177,-576)]
private theorem b17_0_5_6k : okC w17_0 f17_5 f17_6 b17_0_5_6 := rfl
private def b17_0_5_7 : LS := [(11,64),(12,-288),(15,-16),(16,-64),(17,18),(18,-16),(19,-36),(21,290),(23,-32),(33,-320),(38,-384),(39,288),(43,256),(44,-1152),(47,-32),(48,720),(49,-64),(50,-144),(53,-384),(54,128),(62,-192),(63,-64),(64,-400),(65,72),(71,1160),(73,-128),(97,-1280),(120,512),(148,-2048),(150,1152),(159,-256),(167,-576),(168,-128),(169,2880),(177,-1536)]
private theorem b17_0_5_7k : okC w17_0 f17_5 f17_7 b17_0_5_7 := rfl
private def b17_0_6_6 : LS := [(10,64),(11,-48),(12,33),(13,-8),(15,32),(16,-48),(17,-32),(18,-24),(19,32),(21,8),(22,-8),(32,256),(37,-192),(38,136),(39,64),(40,256),(41,-32),(42,-32),(43,-384),(44,128),(47,16),(50,32),(52,-128),(53,-64),(54,144),(55,-96),(56,-48),(62,112),(63,-96),(64,-48),(69,-32),(71,16),(95,1024),(118,256),(129,16),(140,-512),(144,64),(146,-1024),(147,-128),(148,512),(158,-64),(160,-128),(168,64),(173,576),(176,-384),(177,-256)]
private theorem b17_0_6_6k : okD w17_0 f17_6 b17_0_6_6 := rfl
private def b17_0_6_7 : LS := [(11,160),(12,-16),(13,-122),(15,32),(16,-80),(17,32),(18,16),(19,-32),(37,64),(38,448),(39,768),(41,-544),(42,-432),(43,576),(44,-576),(53,-336),(54,160),(55,64),(62,-16),(63,64),(64,-448),(65,128),(118,256),(129,2048),(147,-2176),(148,-2304),(149,224),(150,2816),(173,64),(176,256),(177,-1344)]
private theorem b17_0_6_7k : okC w17_0 f17_6 f17_7 b17_0_6_7 := rfl
private def b17_0_7_7 : LS := [(10,145),(11,8),(12,-128),(32,256),(37,-256),(38,-512),(39,288),(40,904),(43,32),(44,-512),(95,1024),(146,-1024),(148,-2048),(150,1152),(151,1296)]
private theorem b17_0_7_7k : okD w17_0 f17_7 b17_0_7_7 := rfl
private def t17 : LS := [(0,53),(1,40),(2,28),(3,318),(4,-560),(5,-28),(6,536),(7,464),(8,8),(9,-100),(10,1461),(11,-208),(12,-3762),(13,-580),(15,-784),(16,2352),(17,1664),(18,-984),(19,-3760),(21,2162),(22,-1016),(23,1044),(24,-1868),(26,590),(27,2376),(28,834),(31,648),(32,2672),(33,-5104),(34,-384),(35,3456),(37,-1936),(38,-3872),(39,5120),(40,4768),(41,-1632),(42,-6208),(43,-2464),(44,-8256),(47,9184),(48,3896),(49,-2176),(50,-10160),(52,-512),(53,6000),(54,-5568),(55,-4320),(56,-12448),(59,-432),(60,384),(62,2784),(63,1600),(64,7104),(65,176),(68,864),(69,7008),(71,6296),(73,32),(87,3872),(88,-4224),(89,-12096),(90,3456),(91,2592),(93,16896),(94,-1536),(95,-512),(96,-3072),(97,-4096),(102,576),(103,3456),(105,2816),(106,-5376),(107,-256),(108,1024),(111,2592),(112,-768),(113,-13568),(115,-2304),(116,-960),(117,384),(118,256),(119,1408),(120,2688),(121,-11136),(122,-1280),(128,6752),(129,8608),(130,-8064),(131,13888),(132,-1024),(136,-192),(138,-1408),(139,768),(140,1280),(141,1024),(144,9088),(146,-7040),(147,-10752),(148,-6016),(149,3008),(150,15744),(151,1872),(157,-1728),(158,-11008),(159,128),(160,-512),(161,5760),(165,-6848),(167,3968),(168,512),(169,6368),(173,-1344),(176,2688),(177,-4864),(183,32),(185,2816),(188,-736)]
private theorem t17k : ((((((fromSparse b17_0_0_0).addTree (fromSparse b17_0_0_1)).addTree ((fromSparse b17_0_0_2).addTree (fromSparse b17_0_0_3))).addTree (((fromSparse b17_0_0_4).addTree (fromSparse b17_0_0_5)).addTree ((fromSparse b17_0_0_6).addTree ((fromSparse b17_0_0_7).addTree (fromSparse b17_0_1_1))))).addTree ((((fromSparse b17_0_1_2).addTree (fromSparse b17_0_1_3)).addTree ((fromSparse b17_0_1_4).addTree (fromSparse b17_0_1_5))).addTree (((fromSparse b17_0_1_6).addTree (fromSparse b17_0_1_7)).addTree ((fromSparse b17_0_2_2).addTree ((fromSparse b17_0_2_3).addTree (fromSparse b17_0_2_4)))))).addTree (((((fromSparse b17_0_2_5).addTree (fromSparse b17_0_2_6)).addTree ((fromSparse b17_0_2_7).addTree (fromSparse b17_0_3_3))).addTree (((fromSparse b17_0_3_4).addTree (fromSparse b17_0_3_5)).addTree ((fromSparse b17_0_3_6).addTree ((fromSparse b17_0_3_7).addTree (fromSparse b17_0_4_4))))).addTree ((((fromSparse b17_0_4_5).addTree (fromSparse b17_0_4_6)).addTree ((fromSparse b17_0_4_7).addTree (fromSparse b17_0_5_5))).addTree (((fromSparse b17_0_5_6).addTree (fromSparse b17_0_5_7)).addTree ((fromSparse b17_0_6_6).addTree ((fromSparse b17_0_6_7).addTree (fromSparse b17_0_7_7))))))).eqTree (fromSparse t17) = true := rfl
private lemma t17_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t17).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t17k]
  simp only [evalSum_addTree8]
  rw [dE X w17_0d f17_0d b17_0_0_0k rfl,
      cE X w17_0d f17_0d f17_1d b17_0_0_1k rfl,
      cE X w17_0d f17_0d f17_2d b17_0_0_2k rfl,
      cE X w17_0d f17_0d f17_3d b17_0_0_3k rfl,
      cE X w17_0d f17_0d f17_4d b17_0_0_4k rfl,
      cE X w17_0d f17_0d f17_5d b17_0_0_5k rfl,
      cE X w17_0d f17_0d f17_6d b17_0_0_6k rfl,
      cE X w17_0d f17_0d f17_7d b17_0_0_7k rfl,
      dE X w17_0d f17_1d b17_0_1_1k rfl,
      cE X w17_0d f17_1d f17_2d b17_0_1_2k rfl,
      cE X w17_0d f17_1d f17_3d b17_0_1_3k rfl,
      cE X w17_0d f17_1d f17_4d b17_0_1_4k rfl,
      cE X w17_0d f17_1d f17_5d b17_0_1_5k rfl,
      cE X w17_0d f17_1d f17_6d b17_0_1_6k rfl,
      cE X w17_0d f17_1d f17_7d b17_0_1_7k rfl,
      dE X w17_0d f17_2d b17_0_2_2k rfl,
      cE X w17_0d f17_2d f17_3d b17_0_2_3k rfl,
      cE X w17_0d f17_2d f17_4d b17_0_2_4k rfl,
      cE X w17_0d f17_2d f17_5d b17_0_2_5k rfl,
      cE X w17_0d f17_2d f17_6d b17_0_2_6k rfl,
      cE X w17_0d f17_2d f17_7d b17_0_2_7k rfl,
      dE X w17_0d f17_3d b17_0_3_3k rfl,
      cE X w17_0d f17_3d f17_4d b17_0_3_4k rfl,
      cE X w17_0d f17_3d f17_5d b17_0_3_5k rfl,
      cE X w17_0d f17_3d f17_6d b17_0_3_6k rfl,
      cE X w17_0d f17_3d f17_7d b17_0_3_7k rfl,
      dE X w17_0d f17_4d b17_0_4_4k rfl,
      cE X w17_0d f17_4d f17_5d b17_0_4_5k rfl,
      cE X w17_0d f17_4d f17_6d b17_0_4_6k rfl,
      cE X w17_0d f17_4d f17_7d b17_0_4_7k rfl,
      dE X w17_0d f17_5d b17_0_5_5k rfl,
      cE X w17_0d f17_5d f17_6d b17_0_5_6k rfl,
      cE X w17_0d f17_5d f17_7d b17_0_5_7k rfl,
      dE X w17_0d f17_6d b17_0_6_6k rfl,
      cE X w17_0d f17_6d f17_7d b17_0_6_7k rfl,
      dE X w17_0d f17_7d b17_0_7_7k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f17_0 + evalPoly Y f17_1 + evalPoly Y f17_2 + evalPoly Y f17_3 + evalPoly Y f17_4 + evalPoly Y f17_5 + evalPoly Y f17_6 + evalPoly Y f17_7)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w17e]
  exact (sq_blocks_8 (evalPoly Y w17_0) (evalPoly Y f17_0) (evalPoly Y f17_1) (evalPoly Y f17_2) (evalPoly Y f17_3) (evalPoly Y f17_4) (evalPoly Y f17_5) (evalPoly Y f17_6) (evalPoly Y f17_7)).symm

private def w18_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w18_0d : deg1 w18_0 := rfl
private theorem w18e : w18_0 = expandW [0,5] := rfl
private def f18_0 : LP := [(-2,1),(-1,8),(1,64),(-1,4096),(-2,32768),(1,262144)]
private theorem f18_0d : deg2 f18_0 := rfl
private def f18_1 : LP := [(1,16777216),(1,134217728),(3,1073741824),(-8,2),(3,65),(12,32769)]
private theorem f18_1d : deg2 f18_1 := rfl
private def f18_2 : LP := [(-2,262145),(3,16777217),(-2,134217729),(-4,1073741825),(1,16),(1,72)]
private theorem f18_2d : deg2 f18_2 := rfl
private def f18_3 : LP := [(-9,4104),(1,262152),(1,16777224),(1,134217736),(-2,1073741832),(2,128)]
private theorem f18_3d : deg2 f18_3 := rfl
private def f18_4 : LP := [(1,4160),(-2,32832),(2,16777280),(-1,134217792),(1,8192),(1,266240)]
private theorem f18_4d : deg2 f18_4 := rfl
private def f18_5 : LP := [(1,16781312),(1,134221824),(-2,1073745920),(-8,65536),(3,294912),(-2,16809984)]
private theorem f18_5d : deg2 f18_5 := rfl
private def f18_6 : LP := [(3,134250496),(-4,1073774592),(2,524288),(-1,17039360),(2,134479872),(2,33554432)]
private theorem f18_6d : deg2 f18_6 := rfl
private def f18_7 : LP := [(2,268435456),(9,2147483648)]
private theorem f18_7d : deg2 f18_7 := rfl
private def b18_0_0_0 : LS := [(0,12),(1,6),(2,-2),(3,32),(4,56),(5,-16),(6,64),(7,72),(8,-80),(15,32),(16,256),(17,128),(18,-64),(19,-96),(21,128),(22,-128),(23,32),(24,-32)]
private theorem b18_0_0_0k : okD w18_0 f18_0 b18_0_0_0 := rfl
private def b18_0_0_1 : LS := [(2,-40),(3,32),(4,-22),(5,-22),(6,-16),(7,-208),(8,-60),(9,-80),(10,128),(11,16),(12,24),(13,-24),(15,-24),(16,-232),(17,-192),(18,-88),(19,-72),(21,-256),(22,-48),(24,-64),(26,64),(27,64),(28,-384),(39,512),(40,512),(42,-96),(43,-448),(44,96),(47,-768),(48,-1024),(50,576),(52,-256),(54,-96),(56,96)]
private theorem b18_0_0_1k : okC w18_0 f18_0 f18_1 b18_0_0_1 := rfl
private def b18_0_0_2 : LS := [(3,-2),(4,-18),(5,-10),(6,-6),(7,28),(8,20),(9,12),(11,-64),(12,-32),(13,-32),(15,-32),(16,-32),(17,128),(18,-24),(19,64),(21,-16),(22,48),(23,8),(24,-16),(26,8),(27,8),(28,176),(37,-32),(38,-128),(42,-128),(43,-192),(49,64),(52,256),(53,-32),(54,-64),(56,64),(60,32),(62,96),(64,128),(65,256),(69,-192),(71,256)]
private theorem b18_0_0_2k : okC w18_0 f18_0 f18_2 b18_0_0_2 := rfl
private def b18_0_0_3 : LS := [(3,4),(4,-10),(5,-4),(6,60),(7,26),(8,-34),(9,6),(11,16),(12,-32),(13,-40),(15,264),(16,248),(17,16),(18,-176),(19,-16),(21,-32),(22,-8),(23,296),(24,-264),(26,-16),(27,128),(41,-32),(42,-128),(43,64),(44,-128),(49,-64),(50,-128),(53,1728),(54,-128),(55,-640),(56,-160),(59,32),(62,64),(64,256),(68,-32),(73,64)]
private theorem b18_0_0_3k : okC w18_0 f18_0 f18_3 b18_0_0_3 := rfl
private def b18_0_0_4 : LS := [(3,-2),(4,-6),(5,-4),(6,-10),(7,6),(8,6),(9,-6),(11,-16),(12,-32),(13,-8),(15,-80),(17,32),(18,-32),(19,40),(21,-16),(22,64),(23,16),(24,-40),(26,32),(27,-72),(28,-16),(37,-32),(38,-128),(42,-32),(50,64),(52,128),(53,-32),(54,-64),(56,-32),(59,32),(60,96),(62,-128),(63,-128),(64,64),(68,64),(69,-128)]
private theorem b18_0_0_4k : okC w18_0 f18_0 f18_4 b18_0_0_4 := rfl
private def b18_0_0_5 : LS := [(3,32),(4,8),(5,-10),(6,-6),(7,26),(8,4),(9,2),(10,128),(11,16),(12,24),(13,-48),(15,-48),(16,144),(17,224),(18,-40),(19,-32),(21,128),(22,-48),(24,-64),(26,-32),(27,112),(28,-16),(39,512),(40,512),(41,-32),(42,-160),(43,-448),(44,96),(48,512),(50,-64),(52,-128),(54,-192),(55,-64),(56,96),(59,32),(60,-64),(62,64),(64,256),(68,-32),(69,-64),(73,64)]
private theorem b18_0_0_5k : okC w18_0 f18_0 f18_5 b18_0_0_5 := rfl
private def b18_0_0_6 : LS := [(3,4),(4,-32),(5,-6),(6,-14),(7,2),(8,4),(9,10),(11,-32),(12,-64),(13,-56),(15,-16),(16,-48),(17,80),(18,-40),(19,-96),(21,-64),(22,-104),(24,-16),(26,56),(27,-48),(28,192),(42,-224),(43,-128),(44,-256),(50,-448),(54,-32),(56,-128),(59,32),(60,256),(62,-32),(63,-128),(64,256),(65,256),(68,64),(69,-256),(71,256)]
private theorem b18_0_0_6k : okC w18_0 f18_0 f18_6 b18_0_0_6 := rfl
private def b18_0_0_7 : LS := [(4,24),(7,-112),(12,-32),(13,-16),(16,128),(19,96),(21,-320),(22,-288),(28,-272),(42,-64),(44,-128),(50,-128),(56,-64),(60,64),(64,640),(69,-576),(71,-1152)]
private theorem b18_0_0_7k : okC w18_0 f18_0 f18_7 b18_0_0_7 := rfl
private def b18_0_1_1 : LS := [(0,11),(1,14),(4,-8),(6,88),(7,16),(8,102),(9,72),(10,64),(11,-112),(12,9),(15,24),(16,72),(17,-448),(19,256),(21,144),(22,128),(24,32),(26,24),(27,288),(28,528),(31,256),(32,-192),(33,36),(40,-512),(43,-160),(44,36),(48,384),(50,1056),(52,-256),(60,96),(62,96),(64,288),(65,-768),(71,1152),(91,1024),(95,-768),(97,144),(104,-3072),(107,1152),(111,2304)]
private theorem b18_0_1_1k : okD w18_0 f18_1 b18_0_1_1 := rfl
private def b18_0_1_2 : LS := [(4,8),(6,20),(7,-20),(8,-34),(9,-4),(11,-48),(12,8),(13,4),(15,50),(16,20),(17,128),(18,72),(19,108),(21,-112),(22,-224),(24,32),(26,-16),(27,-96),(28,-208),(32,-192),(33,-64),(34,-64),(35,48),(37,72),(38,128),(39,-144),(40,512),(41,56),(42,56),(43,48),(44,96),(49,96),(50,-160),(52,-128),(54,32),(56,-16),(59,32),(60,-112),(62,168),(63,128),(64,64),(65,-128),(69,-576),(71,-768),(89,-256),(93,96),(94,-256),(95,-768),(96,96),(102,384),(106,384),(107,1152),(113,-1536),(115,1024),(122,-192),(140,-192),(146,288),(150,-384),(151,1024),(169,-1536)]
private theorem b18_0_1_2k : okC w18_0 f18_1 f18_2 b18_0_1_2 := rfl
private def b18_0_1_3 : LS := [(4,14),(6,6),(7,-2),(8,-26),(9,-52),(11,12),(12,-32),(13,8),(15,176),(16,16),(18,-136),(19,128),(22,-72),(23,-200),(24,-56),(26,32),(27,-456),(28,16),(33,-80),(37,512),(39,-64),(41,-192),(42,128),(43,112),(44,64),(49,32),(50,192),(53,-1152),(54,128),(55,-704),(56,160),(59,24),(60,64),(62,192),(63,40),(64,-192),(68,160),(69,-192),(73,-864),(97,-320),(106,384),(108,768),(112,-256),(116,2304),(118,-256),(119,-864),(121,96),(122,-256),(128,-3456),(131,768),(139,96),(147,96),(149,-192),(150,512),(168,-768)]
private theorem b18_0_1_3k : okC w18_0 f18_1 f18_3 b18_0_1_3 := rfl
private def b18_0_1_4 : LS := [(4,2),(6,14),(7,10),(8,-4),(9,-2),(12,-16),(13,8),(15,-16),(16,32),(18,80),(19,62),(22,-104),(23,54),(24,32),(26,-16),(27,72),(33,-64),(37,-192),(38,224),(39,-64),(41,32),(42,96),(43,192),(44,-72),(49,32),(50,-112),(52,-192),(53,24),(54,88),(55,24),(56,120),(59,32),(60,-248),(62,160),(63,160),(64,112),(68,64),(69,-64),(73,192),(89,-256),(102,384),(106,384),(107,512),(108,-192),(112,-256),(113,-768),(118,-256),(120,96),(129,96),(130,96),(131,384),(140,256),(141,-96),(144,-384),(146,-512),(148,192),(165,768)]
private theorem b18_0_1_4k : okC w18_0 f18_1 f18_4 b18_0_1_4 := rfl
private def b18_0_1_5 : LS := [(4,-14),(6,26),(7,-78),(8,-4),(11,-64),(13,-8),(15,24),(16,72),(17,-448),(18,54),(19,64),(21,112),(22,-344),(23,16),(24,30),(26,32),(27,-6),(28,-192),(34,-64),(40,-768),(41,24),(42,64),(43,224),(48,256),(49,96),(50,-224),(52,-832),(54,48),(55,64),(56,144),(60,96),(62,72),(63,56),(64,32),(65,-768),(68,8),(69,-432),(94,-256),(104,-3072),(106,384),(107,1664),(111,2048),(113,-2304),(122,-256),(131,384),(132,288),(147,96),(150,512),(158,96),(165,-192),(168,-768),(173,-192)]
private theorem b18_0_1_5k : okC w18_0 f18_1 f18_5 b18_0_1_5 := rfl
private def b18_0_1_6 : LS := [(3,4),(4,34),(6,22),(7,-14),(8,-6),(11,16),(12,-8),(15,112),(16,136),(17,16),(19,312),(21,-128),(22,-72),(23,48),(24,-22),(26,-6),(27,100),(28,-128),(33,-128),(38,48),(43,416),(44,352),(47,48),(48,-128),(50,352),(52,-192),(54,88),(56,96),(60,48),(62,576),(64,288),(65,-256),(68,-40),(69,-160),(71,-512),(73,192),(97,-512),(107,1152),(108,1536),(113,-1280),(131,192),(140,256),(144,-96),(148,192),(158,-96),(160,192),(161,-512),(165,768),(167,-384),(169,-512)]
private theorem b18_0_1_6k : okC w18_0 f18_1 f18_6 b18_0_1_6 := rfl
private def b18_0_1_7 : LS := [(3,58),(4,52),(11,16),(15,64),(16,214),(17,448),(19,240),(21,-176),(22,12),(28,216),(43,64),(44,192),(47,216),(48,-704),(50,112),(54,64),(60,48),(62,192),(64,792),(65,864),(71,1152),(108,768),(113,-512),(144,192),(168,864),(169,-2304),(183,3456)]
private theorem b18_0_1_7k : okC w18_0 f18_1 f18_7 b18_0_1_7 := rfl
private def b18_0_2_2 : LS := [(10,1),(11,2),(12,10),(15,-4),(16,-30),(18,-10),(19,-24),(21,24),(22,32),(28,8),(32,8),(33,36),(34,8),(35,4),(37,8),(38,12),(39,-144),(41,8),(42,-64),(43,-48),(44,-12),(48,96),(50,32),(52,128),(54,8),(55,-16),(56,-48),(59,-16),(60,-48),(62,-32),(63,-8),(64,-96),(65,32),(69,160),(71,64),(87,16),(92,32),(93,16),(97,144),(105,-64),(113,128),(120,-64),(121,-64),(122,-192),(129,96),(139,-64),(140,-192),(147,96),(148,-128),(149,-128),(150,-384),(161,640),(169,256)]
private theorem b18_0_2_2k : okD w18_0 f18_2 b18_0_2_2 := rfl
private def b18_0_2_3 : LS := [(11,6),(12,4),(15,-22),(16,12),(17,-18),(18,-54),(19,-24),(22,12),(23,2),(24,52),(27,66),(34,24),(35,16),(37,8),(38,-8),(39,-112),(41,-200),(42,-88),(43,-16),(44,-32),(47,-16),(50,48),(53,16),(54,88),(55,80),(56,8),(60,-32),(62,240),(63,-32),(64,16),(68,-72),(69,64),(73,288),(92,32),(93,64),(94,64),(106,-64),(116,-288),(118,64),(119,-1120),(120,-32),(130,1184),(132,-64),(138,32),(141,-128),(146,-64),(147,-32),(148,-64),(158,32),(159,-128),(167,256),(173,-320),(177,1152)]
private theorem b18_0_2_3k : okC w18_0 f18_2 f18_3 b18_0_2_3 := rfl
private def b18_0_2_4 : LS := [(13,6),(15,-10),(16,2),(18,12),(21,2),(22,8),(23,-20),(24,-20),(26,8),(35,24),(38,16),(42,32),(44,-48),(47,-16),(49,8),(50,16),(53,-80),(54,-128),(56,88),(59,24),(60,80),(62,-80),(63,-24),(64,128),(68,-88),(69,16),(73,-64),(93,96),(105,-128),(106,-128),(119,32),(120,-64),(121,32),(128,32),(132,128),(136,32),(138,-32),(139,64),(144,192),(147,160),(148,64),(149,64),(158,-416),(159,-192),(160,192),(165,-192),(167,256),(173,-128),(177,-256)]
private theorem b18_0_2_4k : okC w18_0 f18_2 f18_4 b18_0_2_4 := rfl
private def b18_0_2_5 : LS := [(12,-16),(13,6),(16,-10),(18,-22),(19,38),(22,-34),(23,6),(24,16),(26,28),(27,-30),(28,60),(33,-64),(35,24),(38,-40),(39,-64),(42,-56),(43,256),(44,-112),(49,-56),(50,16),(52,-192),(53,24),(54,16),(55,32),(56,88),(59,-8),(60,208),(62,-48),(63,-80),(64,-96),(65,256),(68,-8),(69,-16),(71,256),(89,-256),(96,96),(107,1024),(108,-384),(112,-256),(113,-768),(119,32),(120,-64),(121,32),(129,96),(130,128),(132,64),(139,-64),(144,416),(149,-320),(157,64),(165,-192),(167,128),(169,1024),(176,-64),(177,-64)]
private theorem b18_0_2_5k : okC w18_0 f18_2 f18_5 b18_0_2_5 := rfl
private def b18_0_2_6 : LS := [(11,12),(13,6),(15,-24),(16,4),(17,-8),(18,6),(19,-46),(21,8),(22,20),(24,22),(27,-30),(28,6),(33,48),(35,24),(38,-96),(41,24),(42,40),(43,16),(44,-136),(47,32),(48,-32),(49,32),(50,-16),(53,16),(54,-32),(55,16),(56,144),(59,24),(60,8),(62,-192),(63,-24),(64,-112),(68,96),(69,-160),(71,160),(73,-72),(93,96),(97,192),(107,-128),(108,-192),(120,-128),(130,64),(131,128),(132,288),(139,96),(141,-224),(144,256),(147,64),(148,-384),(157,64),(159,-64),(160,384),(165,-448),(167,-640),(173,-32),(176,-32),(183,512),(185,-256)]
private theorem b18_0_2_6k : okC w18_0 f18_2 f18_6 b18_0_2_6 := rfl
private def b18_0_2_7 : LS := [(12,4),(16,88),(17,-80),(19,-88),(21,18),(28,-8),(35,16),(38,16),(42,16),(43,-32),(47,264),(48,-320),(49,88),(50,-208),(54,48),(56,72),(62,-64),(64,-104),(65,-288),(71,-32),(93,64),(107,-128),(131,192),(139,64),(159,288),(165,32),(167,-1280),(168,864),(169,-1152)]
private theorem b18_0_2_7k : okC w18_0 f18_2 f18_7 b18_0_2_7 := rfl
private def b18_0_3_3 : LS := [(10,4),(12,1),(15,-4),(16,2),(19,-48),(21,87),(22,-44),(28,38),(32,16),(35,4),(38,4),(40,16),(41,-16),(42,-184),(47,656),(49,-128),(50,40),(53,24),(54,-120),(56,-320),(60,-32),(62,8),(64,320),(93,16),(95,64),(119,-192),(121,-576),(128,1296),(130,-576),(131,32),(139,64),(147,-160),(149,64),(158,-128),(165,64),(173,32),(177,576)]
private theorem b18_0_3_3k : okD w18_0 f18_3 b18_0_3_3 := rfl
private def b18_0_3_4 : LS := [(16,2),(17,-18),(18,-4),(19,-12),(21,4),(22,-12),(24,38),(26,-32),(27,14),(28,-4),(39,-96),(42,-72),(43,-48),(47,16),(48,-32),(49,-40),(50,16),(54,88),(55,144),(56,-24),(59,-144),(63,176),(64,-48),(65,32),(68,-192),(69,16),(73,16),(107,-128),(116,-288),(119,-224),(121,32),(122,64),(130,320),(131,64),(136,32),(139,-96),(140,-64),(150,128),(157,-96),(159,128),(176,-192),(177,-64)]
private theorem b18_0_3_4k : okC w18_0 f18_3 f18_4 b18_0_3_4 := rfl
private def b18_0_3_5 : LS := [(13,-16),(15,128),(16,18),(18,-52),(19,-6),(21,-32),(22,-18),(24,28),(26,10),(27,-16),(28,40),(34,-64),(37,512),(38,24),(41,-192),(42,-136),(43,64),(47,48),(48,-128),(49,-56),(50,-144),(53,576),(54,-24),(55,-56),(56,-112),(59,8),(62,8),(63,-40),(64,400),(68,-80),(69,96),(71,-32),(94,-256),(113,-512),(116,2304),(118,-256),(119,-1152),(120,96),(122,-256),(130,288),(131,192),(132,-64),(136,64),(147,96),(150,512),(157,64),(158,-96),(159,64),(160,192),(167,-128),(173,-192),(176,-320),(177,576),(185,128)]
private theorem b18_0_3_5k : okC w18_0 f18_3 f18_5 b18_0_3_5 := rfl
private def b18_0_3_6 : LS := [(12,8),(13,6),(16,4),(17,8),(18,-62),(19,-96),(21,8),(22,36),(24,-16),(26,-44),(27,96),(28,4),(35,24),(38,64),(39,32),(41,-192),(42,-304),(47,32),(49,48),(50,48),(52,32),(53,16),(54,-112),(55,-224),(56,-256),(59,-144),(60,-48),(62,256),(63,96),(64,16),(68,-208),(69,112),(71,32),(73,296),(96,96),(119,-864),(121,-1056),(122,128),(129,128),(130,64),(144,192),(147,96),(149,-256),(157,-288),(158,-128),(159,128),(160,-64),(165,-256),(167,256),(168,128),(173,-192),(176,-96),(177,1152),(188,64)]
private theorem b18_0_3_6k : okC w18_0 f18_3 f18_6 b18_0_3_6 := rfl
private def b18_0_3_7 : LS := [(11,4),(12,36),(15,-4),(16,18),(17,-36),(19,4),(21,8),(28,-162),(34,16),(38,144),(39,16),(41,-16),(42,-128),(44,144),(49,72),(50,64),(52,-288),(53,16),(54,-32),(56,72),(60,144),(64,16),(69,-1296),(94,64),(119,64),(121,-576),(144,128),(147,-128),(148,576),(149,64),(159,288),(160,576),(161,-576),(185,-2592)]
private theorem b18_0_3_7k : okC w18_0 f18_3 f18_7 b18_0_3_7 := rfl
private def b18_0_4_4 : LS := [(10,1),(11,2),(12,1),(16,2),(17,2),(18,-4),(21,10),(24,4),(27,-2),(28,-12),(32,8),(34,8),(35,4),(37,8),(38,4),(39,8),(42,8),(43,8),(44,-16),(47,20),(48,16),(49,16),(50,28),(53,8),(54,-16),(56,-32),(60,16),(62,16),(63,8),(64,-56),(69,-8),(71,-16),(73,-8),(87,16),(92,32),(93,16),(113,64),(118,32),(119,32),(120,-64),(121,-64),(131,16),(132,-64),(144,80),(147,64),(157,64),(159,64),(160,-96),(167,-128),(168,64),(173,-32),(176,-32)]
private theorem b18_0_4_4k : okD w18_0 f18_4 b18_0_4_4 := rfl
private def b18_0_4_5 : LS := [(11,2),(12,-16),(13,-4),(15,-2),(16,-16),(17,30),(18,2),(19,8),(22,-4),(24,-14),(26,8),(27,10),(28,-32),(33,-64),(34,-56),(35,48),(37,8),(38,-80),(39,-40),(40,128),(41,24),(42,-16),(43,-24),(52,128),(54,-40),(55,-8),(56,-128),(59,-16),(60,80),(63,-24),(64,24),(65,-96),(68,56),(69,-104),(71,-32),(73,8),(89,-256),(92,32),(93,96),(94,-256),(96,96),(105,-64),(115,512),(118,32),(121,96),(122,-448),(138,32),(139,-64),(140,256),(146,-64),(149,64),(158,-224),(159,-128),(160,352),(161,-384),(167,-128),(173,32),(176,-96),(188,64)]
private theorem b18_0_4_5k : okC w18_0 f18_4 f18_5 b18_0_4_5 := rfl
private def b18_0_4_6 : LS := [(11,4),(12,8),(15,-6),(16,8),(17,8),(18,-2),(19,-14),(22,8),(24,-2),(26,2),(27,10),(28,-8),(34,16),(35,32),(38,24),(39,48),(41,24),(42,24),(43,-48),(44,-56),(49,8),(52,64),(53,16),(54,-72),(55,-8),(56,32),(60,-104),(62,40),(64,32),(65,32),(68,136),(69,-32),(71,-32),(73,-48),(93,128),(94,64),(119,64),(120,-128),(129,96),(138,-32),(139,32),(140,-192),(141,-96),(147,160),(148,-128),(150,128),(157,-32),(158,96),(160,128),(161,256),(167,-128),(173,-128),(176,64),(185,-256),(188,160)]
private theorem b18_0_4_6k : okC w18_0 f18_4 f18_6 b18_0_4_6 := rfl
private def b18_0_4_7 : LS := [(15,18),(16,18),(17,-4),(19,-18),(21,22),(22,4),(28,4),(43,-16),(44,-32),(47,16),(49,88),(50,16),(52,-16),(53,144),(54,-144),(56,176),(60,40),(62,176),(64,-128),(69,32),(131,64),(140,-64),(141,-128),(158,128),(159,352),(160,352),(165,288),(167,-576),(173,-288),(177,576)]
private theorem b18_0_4_7k : okC w18_0 f18_4 f18_7 b18_0_4_7 := rfl
private def b18_0_5_5 : LS := [(10,64),(11,-48),(12,10),(15,-16),(16,-22),(17,32),(19,20),(21,9),(22,-4),(23,-4),(24,8),(31,256),(32,-192),(33,36),(35,4),(37,-64),(38,4),(39,-64),(40,384),(41,24),(42,-48),(43,-112),(44,36),(47,-12),(48,16),(49,-64),(50,52),(52,128),(53,-8),(54,-80),(55,-16),(56,16),(59,24),(60,-64),(63,8),(64,128),(91,1024),(93,16),(95,-768),(97,144),(106,-64),(112,-256),(113,64),(115,512),(118,-256),(119,32),(130,-64),(131,16),(139,96),(140,-192),(147,32),(149,-192),(150,512),(158,-64),(159,128),(165,64)]
private theorem b18_0_5_5k : okD w18_0 f18_5 b18_0_5_5 := rfl
private def b18_0_5_6 : LS := [(11,-32),(12,-32),(15,-26),(16,-16),(17,56),(19,6),(21,-32),(22,52),(23,10),(24,-42),(32,-192),(33,-80),(34,16),(37,-56),(38,72),(39,-128),(40,256),(41,-48),(42,24),(43,-112),(44,-184),(48,-160),(49,24),(52,64),(53,40),(54,-176),(55,32),(56,-56),(60,72),(62,-56),(63,-24),(64,-32),(65,256),(68,-144),(69,144),(94,64),(95,-768),(97,-320),(107,-128),(113,-512),(119,64),(120,96),(122,-192),(130,96),(139,32),(140,256),(141,-224),(144,256),(146,-224),(147,-256),(148,192),(149,64),(150,-384),(151,1024),(157,96),(158,-128),(159,-64),(161,256),(167,256),(173,-320),(176,-128)]
private theorem b18_0_5_6k : okC w18_0 f18_5 f18_6 b18_0_5_6 := rfl
private def b18_0_5_7 : LS := [(12,-32),(15,-8),(16,88),(17,-32),(19,-26),(21,-144),(33,-128),(38,16),(39,16),(44,-128),(47,216),(48,-576),(49,88),(50,-144),(52,-272),(53,16),(54,-64),(56,144),(60,40),(64,120),(71,-576),(97,-512),(120,-128),(122,64),(130,64),(148,192),(158,-128),(159,288),(160,288),(161,-576),(167,-576),(168,864),(169,-2304)]
private theorem b18_0_5_7k : okC w18_0 f18_5 f18_7 b18_0_5_7 := rfl
private def b18_0_6_6 : LS := [(10,8),(12,9),(15,-16),(16,12),(19,-8),(21,29),(22,-4),(23,-16),(24,2),(32,32),(33,36),(38,32),(39,-64),(40,32),(43,-32),(44,36),(47,64),(48,64),(50,8),(52,-32),(53,-64),(54,24),(56,48),(62,-96),(65,32),(68,8),(69,-16),(71,80),(73,-64),(95,128),(97,144),(131,192),(140,-128),(144,144),(148,128),(150,-256),(158,32),(160,64),(165,-256),(168,64),(169,256),(177,-256)]
private theorem b18_0_6_6k : okD w18_0 f18_6 b18_0_6_6 := rfl
private def b18_0_6_7 : LS := [(11,12),(12,80),(15,2),(16,54),(17,-64),(19,-4),(21,8),(33,48),(38,288),(39,32),(43,48),(44,288),(47,248),(48,-288),(53,144),(54,-160),(62,80),(64,200),(65,-256),(71,32),(97,192),(129,128),(148,896),(150,128),(168,992),(169,-1152),(173,-352),(177,576)]
private theorem b18_0_6_7k : okC w18_0 f18_6 f18_7 b18_0_6_7 := rfl
private def b18_0_7_7 : LS := [(10,85),(12,36),(32,16),(38,144),(40,664),(44,144),(95,64),(148,576),(151,1296)]
private theorem b18_0_7_7k : okD w18_0 f18_7 b18_0_7_7 := rfl
private def t18 : LS := [(0,23),(1,20),(2,-42),(3,162),(4,88),(5,-72),(6,248),(7,-248),(8,-112),(9,-42),(10,483),(11,-280),(12,-72),(13,-208),(15,536),(16,1264),(17,-12),(18,-584),(19,720),(21,-579),(22,-1136),(23,248),(24,-372),(26,142),(27,212),(28,-154),(31,512),(32,-688),(33,-432),(34,-160),(35,272),(37,752),(38,784),(39,192),(40,1736),(41,-704),(42,-1440),(43,-352),(44,240),(47,1064),(48,-2048),(49,384),(50,960),(52,-1856),(53,1440),(54,-1056),(55,-1344),(56,288),(59,-32),(60,736),(62,1776),(63,160),(64,3712),(65,-544),(68,-240),(69,-3632),(71,288),(87,32),(89,-1024),(91,2048),(92,128),(93,704),(94,-768),(95,-2816),(96,384),(97,-704),(102,768),(104,-6144),(105,-256),(106,1280),(107,6144),(108,2304),(111,4352),(112,-1024),(113,-7936),(115,2048),(116,4032),(118,-896),(119,-4096),(120,-384),(121,-2048),(122,-1536),(128,-2128),(129,640),(130,1664),(131,2624),(132,576),(136,128),(139,256),(141,-896),(144,1376),(146,-576),(147,384),(148,2304),(149,-768),(150,1024),(151,3344),(157,-64),(158,-1024),(159,1152),(160,2560),(161,-896),(165,448),(167,-2816),(168,2304),(169,-7424),(173,-2112),(176,-896),(177,3968),(183,3968),(185,-2976),(188,288)]
private theorem t18k : ((((((fromSparse b18_0_0_0).addTree (fromSparse b18_0_0_1)).addTree ((fromSparse b18_0_0_2).addTree (fromSparse b18_0_0_3))).addTree (((fromSparse b18_0_0_4).addTree (fromSparse b18_0_0_5)).addTree ((fromSparse b18_0_0_6).addTree ((fromSparse b18_0_0_7).addTree (fromSparse b18_0_1_1))))).addTree ((((fromSparse b18_0_1_2).addTree (fromSparse b18_0_1_3)).addTree ((fromSparse b18_0_1_4).addTree (fromSparse b18_0_1_5))).addTree (((fromSparse b18_0_1_6).addTree (fromSparse b18_0_1_7)).addTree ((fromSparse b18_0_2_2).addTree ((fromSparse b18_0_2_3).addTree (fromSparse b18_0_2_4)))))).addTree (((((fromSparse b18_0_2_5).addTree (fromSparse b18_0_2_6)).addTree ((fromSparse b18_0_2_7).addTree (fromSparse b18_0_3_3))).addTree (((fromSparse b18_0_3_4).addTree (fromSparse b18_0_3_5)).addTree ((fromSparse b18_0_3_6).addTree ((fromSparse b18_0_3_7).addTree (fromSparse b18_0_4_4))))).addTree ((((fromSparse b18_0_4_5).addTree (fromSparse b18_0_4_6)).addTree ((fromSparse b18_0_4_7).addTree (fromSparse b18_0_5_5))).addTree (((fromSparse b18_0_5_6).addTree (fromSparse b18_0_5_7)).addTree ((fromSparse b18_0_6_6).addTree ((fromSparse b18_0_6_7).addTree (fromSparse b18_0_7_7))))))).eqTree (fromSparse t18) = true := rfl
private lemma t18_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t18).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t18k]
  simp only [evalSum_addTree8]
  rw [dE X w18_0d f18_0d b18_0_0_0k rfl,
      cE X w18_0d f18_0d f18_1d b18_0_0_1k rfl,
      cE X w18_0d f18_0d f18_2d b18_0_0_2k rfl,
      cE X w18_0d f18_0d f18_3d b18_0_0_3k rfl,
      cE X w18_0d f18_0d f18_4d b18_0_0_4k rfl,
      cE X w18_0d f18_0d f18_5d b18_0_0_5k rfl,
      cE X w18_0d f18_0d f18_6d b18_0_0_6k rfl,
      cE X w18_0d f18_0d f18_7d b18_0_0_7k rfl,
      dE X w18_0d f18_1d b18_0_1_1k rfl,
      cE X w18_0d f18_1d f18_2d b18_0_1_2k rfl,
      cE X w18_0d f18_1d f18_3d b18_0_1_3k rfl,
      cE X w18_0d f18_1d f18_4d b18_0_1_4k rfl,
      cE X w18_0d f18_1d f18_5d b18_0_1_5k rfl,
      cE X w18_0d f18_1d f18_6d b18_0_1_6k rfl,
      cE X w18_0d f18_1d f18_7d b18_0_1_7k rfl,
      dE X w18_0d f18_2d b18_0_2_2k rfl,
      cE X w18_0d f18_2d f18_3d b18_0_2_3k rfl,
      cE X w18_0d f18_2d f18_4d b18_0_2_4k rfl,
      cE X w18_0d f18_2d f18_5d b18_0_2_5k rfl,
      cE X w18_0d f18_2d f18_6d b18_0_2_6k rfl,
      cE X w18_0d f18_2d f18_7d b18_0_2_7k rfl,
      dE X w18_0d f18_3d b18_0_3_3k rfl,
      cE X w18_0d f18_3d f18_4d b18_0_3_4k rfl,
      cE X w18_0d f18_3d f18_5d b18_0_3_5k rfl,
      cE X w18_0d f18_3d f18_6d b18_0_3_6k rfl,
      cE X w18_0d f18_3d f18_7d b18_0_3_7k rfl,
      dE X w18_0d f18_4d b18_0_4_4k rfl,
      cE X w18_0d f18_4d f18_5d b18_0_4_5k rfl,
      cE X w18_0d f18_4d f18_6d b18_0_4_6k rfl,
      cE X w18_0d f18_4d f18_7d b18_0_4_7k rfl,
      dE X w18_0d f18_5d b18_0_5_5k rfl,
      cE X w18_0d f18_5d f18_6d b18_0_5_6k rfl,
      cE X w18_0d f18_5d f18_7d b18_0_5_7k rfl,
      dE X w18_0d f18_6d b18_0_6_6k rfl,
      cE X w18_0d f18_6d f18_7d b18_0_6_7k rfl,
      dE X w18_0d f18_7d b18_0_7_7k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f18_0 + evalPoly Y f18_1 + evalPoly Y f18_2 + evalPoly Y f18_3 + evalPoly Y f18_4 + evalPoly Y f18_5 + evalPoly Y f18_6 + evalPoly Y f18_7)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w18e]
  exact (sq_blocks_8 (evalPoly Y w18_0) (evalPoly Y f18_0) (evalPoly Y f18_1) (evalPoly Y f18_2) (evalPoly Y f18_3) (evalPoly Y f18_4) (evalPoly Y f18_5) (evalPoly Y f18_6) (evalPoly Y f18_7)).symm

private def w19_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem w19_0d : deg1 w19_0 := rfl
private theorem w19e : w19_0 = expandW [0,5] := rfl
private def f19_0 : LP := [(1,1),(1,8),(-2,64),(1,4096),(1,32768),(-2,262144)]
private theorem f19_0d : deg2 f19_0 := rfl
private def f19_1 : LP := [(-2,16777216),(-2,134217728),(-5,1073741824),(-1,65),(-5,32769),(-1,16777217)]
private theorem f19_1d : deg2 f19_1 := rfl
private def f19_2 : LP := [(7,1073741825),(8,4104),(-2,262152),(-2,16777224),(4,1073741832),(-2,4160)]
private theorem f19_2d : deg2 f19_2 := rfl
private def f19_3 : LP := [(-2,262208),(-6,16777280),(2,134217792),(-2,134221824),(4,1073745920),(-1,294912)]
private theorem f19_3d : deg2 f19_3 := rfl
private def f19_4 : LP := [(-1,134250496),(7,1073774592),(2,17039360),(-6,134479872),(-2,150994944),(-8,2147483648)]
private theorem f19_4d : deg2 f19_4 := rfl
private def b19_0_0_0 : LS := [(0,12),(2,-12),(3,8),(4,48),(5,-32),(6,48),(7,24),(8,-96),(15,32),(16,128),(17,32),(18,-128),(21,32),(22,-128),(23,32)]
private theorem b19_0_0_0k : okD w19_0 f19_0 b19_0_0_0 := rfl
private def b19_0_0_1 : LS := [(1,24),(2,-24),(4,-32),(5,-36),(6,144),(7,-132),(8,72),(9,-16),(11,-16),(12,16),(13,-16),(16,-144),(17,-80),(18,-144),(19,32),(21,-80),(22,16),(24,-128),(26,272),(27,592),(28,-320),(42,-64),(43,-64),(44,64),(47,-320),(48,-320),(50,576),(54,-64),(56,64),(60,64),(62,64)]
private theorem b19_0_0_1k : okC w19_0 f19_0 f19_1 b19_0_0_1 := rfl
private def b19_0_0_2 : LS := [(6,-8),(7,58),(8,-80),(9,30),(15,80),(16,160),(17,56),(18,-272),(19,144),(22,-48),(23,192),(24,-528),(26,-64),(27,112),(28,168),(53,1024),(54,-384),(55,-960),(56,64),(62,128),(63,-128),(64,256),(65,224),(68,-128),(69,-448),(71,224),(73,128)]
private theorem b19_0_0_2k : okC w19_0 f19_0 f19_2 b19_0_0_2 := rfl
private def b19_0_0_3 : LS := [(4,18),(5,-2),(6,-42),(7,20),(8,-2),(9,8),(11,-8),(12,16),(13,-8),(15,-8),(16,128),(18,-152),(19,96),(22,-40),(23,-32),(24,-136),(26,-32),(27,128),(28,48),(42,-32),(43,-32),(44,64),(50,-32),(54,96),(55,-192),(56,-128),(59,64),(62,-64),(63,-512),(64,640),(68,192),(69,-192),(73,128)]
private theorem b19_0_0_3k : okC w19_0 f19_0 f19_3 b19_0_0_3 := rfl
private def b19_0_0_4 : LS := [(4,62),(5,-2),(6,-50),(7,-34),(8,18),(9,6),(11,-8),(13,-8),(15,-40),(16,208),(17,56),(18,-104),(19,368),(21,-128),(22,-408),(23,-32),(24,88),(26,48),(27,-128),(28,88),(42,-32),(43,-32),(50,-32),(54,-32),(55,-128),(56,-128),(59,64),(60,64),(62,-128),(63,-384),(64,1408),(65,224),(68,576),(69,-1152),(71,-288)]
private theorem b19_0_0_4k : okC w19_0 f19_0 f19_4 b19_0_0_4 := rfl
private def b19_0_1_1 : LS := [(0,33),(1,48),(4,36),(6,252),(7,232),(8,204),(9,50),(12,18),(15,18),(16,96),(19,340),(21,25),(22,160),(24,144),(26,16),(27,736),(28,800),(33,8),(37,8),(43,80),(44,72),(48,200),(50,720),(56,64),(60,64),(62,72),(64,320),(71,800),(97,32),(107,320),(111,400),(146,32)]
private theorem b19_0_1_1k : okD w19_0 f19_1 b19_0_1_1 := rfl
private def b19_0_1_2 : LS := [(6,-36),(7,-102),(8,-32),(9,-64),(16,-100),(18,-252),(21,-280),(22,-400),(23,-48),(24,-92),(26,176),(27,-708),(28,-350),(38,32),(39,-112),(41,-96),(42,-16),(53,-640),(54,208),(55,-1008),(56,400),(62,16),(64,-880),(65,-280),(68,944),(69,-1088),(71,-1400),(73,-1280),(119,-512),(120,128),(121,64),(128,-1280),(131,960),(147,128),(149,-128),(150,-448),(158,64),(168,-640),(169,-1120),(173,-128)]
private theorem b19_0_1_2k : okC w19_0 f19_1 f19_2 b19_0_1_2 := rfl
private def b19_0_1_3 : LS := [(5,20),(6,46),(7,-16),(8,40),(15,20),(16,192),(18,124),(19,-10),(22,-320),(23,272),(24,-46),(26,14),(27,448),(28,96),(38,112),(42,-16),(43,40),(44,-16),(50,40),(54,64),(55,144),(56,384),(60,-224),(62,320),(63,32),(64,320),(68,240),(69,-400),(73,960),(107,160),(120,64),(121,64),(131,320),(132,352),(141,-64),(144,-288),(148,384),(149,-128),(158,64),(165,960),(168,-640),(173,-128)]
private theorem b19_0_1_3k : okC w19_0 f19_1 f19_3 b19_0_1_3 := rfl
private def b19_0_1_4 : LS := [(3,80),(4,84),(5,20),(6,26),(7,-54),(8,-12),(12,16),(15,68),(16,392),(17,640),(18,160),(19,246),(21,-280),(22,-144),(23,240),(24,-58),(26,-18),(27,176),(28,-174),(38,16),(43,40),(44,48),(47,128),(50,40),(54,272),(56,240),(60,-288),(62,240),(63,320),(64,1232),(65,1000),(68,32),(69,-320),(71,-760),(73,960),(107,160),(120,64),(132,352),(141,-64),(144,-288),(160,384),(165,960),(167,-448),(168,512),(169,-1120),(183,1280)]
private theorem b19_0_1_4k : okC w19_0 f19_1 f19_4 b19_0_1_4 := rfl
private def b19_0_2_2 : LS := [(21,141),(22,-72),(24,-48),(26,-20),(27,96),(28,72),(47,560),(48,196),(49,-384),(50,400),(54,-224),(55,64),(56,-512),(59,32),(60,-240),(62,448),(63,-64),(64,576),(68,-368),(69,224),(71,196),(73,448),(128,1024),(130,-1536),(131,192),(136,128),(157,128),(158,-512),(160,-448),(165,256),(167,896),(169,784),(173,-768),(176,-256),(177,2816)]
private theorem b19_0_2_2k : okD w19_0 f19_2 b19_0_2_2 := rfl
private def b19_0_2_3 : LS := [(16,20),(18,-56),(22,56),(23,-68),(24,-68),(26,-116),(27,6),(28,96),(38,16),(41,-64),(42,16),(49,16),(50,224),(53,-272),(54,-32),(55,-432),(56,-64),(59,-416),(60,-176),(62,16),(63,16),(64,488),(68,-752),(69,584),(73,-208),(119,-256),(120,64),(121,64),(130,-256),(136,-384),(157,-1152),(158,-192),(159,320),(160,-128),(167,672),(176,-1024),(177,-320),(185,512)]
private theorem b19_0_2_3k : okC w19_0 f19_2 f19_3 b19_0_2_3 := rfl
private def b19_0_2_4 : LS := [(16,8),(17,-176),(18,-60),(19,96),(22,80),(24,-88),(26,-152),(27,130),(28,-46),(41,-48),(42,-16),(48,-448),(49,16),(50,224),(52,-512),(53,32),(54,-112),(55,-592),(56,496),(59,-448),(60,160),(62,464),(63,352),(64,-120),(65,-448),(68,-656),(69,-1160),(71,784),(73,368),(119,-256),(121,64),(130,128),(136,-512),(147,64),(149,-128),(157,-1408),(158,64),(159,-64),(160,832),(161,-1024),(167,672),(169,-1792),(173,-448),(176,256),(177,1792),(183,1568),(185,-3392),(188,256)]
private theorem b19_0_2_4k : okC w19_0 f19_2 f19_4 b19_0_2_4 := rfl
private def b19_0_3_3 : LS := [(12,5),(15,4),(18,-20),(19,16),(21,60),(22,-40),(24,-52),(27,60),(28,-8),(33,4),(38,48),(41,16),(42,-32),(44,4),(47,160),(50,176),(54,96),(55,-256),(56,-192),(59,-64),(60,-64),(62,-32),(63,112),(64,112),(68,-32),(69,-128),(71,144),(73,128),(97,16),(120,64),(129,64),(131,64),(144,64),(147,64),(149,-128),(157,-256),(158,-448),(160,-320),(165,256),(168,576),(173,384),(176,-256),(188,256)]
private theorem b19_0_3_3k : okD w19_0 f19_3 b19_0_3_3 := rfl
private def b19_0_3_4 : LS := [(13,32),(15,66),(16,26),(17,-64),(18,-44),(19,56),(22,32),(23,16),(24,-56),(26,88),(27,-72),(37,8),(38,64),(39,-56),(42,256),(44,-32),(47,64),(49,16),(50,224),(52,-512),(53,416),(54,-176),(55,-160),(59,-64),(60,96),(62,328),(63,-144),(64,296),(68,560),(69,-208),(73,-336),(120,64),(130,128),(141,-128),(146,32),(148,192),(149,512),(150,-224),(157,-128),(158,-128),(159,-64),(160,384),(161,-1024),(167,896),(168,256),(173,-320),(176,-768),(177,1536),(185,-1344),(188,1408)]
private theorem b19_0_3_4k : okC w19_0 f19_3 f19_4 b19_0_3_4 := rfl
private def b19_0_4_4 : LS := [(10,64),(12,5),(13,32),(15,68),(16,14),(17,-112),(18,-28),(19,16),(21,89),(22,-24),(23,-84),(24,24),(33,4),(38,96),(39,-56),(40,512),(42,256),(44,4),(47,208),(48,-252),(49,-112),(50,32),(53,48),(54,-160),(56,-16),(62,352),(63,-112),(64,152),(65,-448),(68,96),(69,-96),(71,340),(73,-336),(97,16),(120,64),(129,64),(144,64),(148,192),(149,512),(150,-224),(151,1024),(158,-192),(159,-448),(160,64),(168,832),(169,-1008),(173,-128),(177,192)]
private theorem b19_0_4_4k : okD w19_0 f19_4 b19_0_4_4 := rfl
private def t19 : LS := [(0,45),(1,72),(2,-36),(3,88),(4,216),(5,-32),(6,380),(7,-4),(8,112),(9,14),(10,64),(11,-32),(12,76),(13,32),(15,308),(16,1128),(17,352),(18,-976),(19,1400),(21,-421),(22,-1280),(23,488),(24,-1044),(26,212),(27,1576),(28,470),(33,16),(37,16),(38,384),(39,-224),(40,512),(41,-192),(42,320),(43,32),(44,208),(47,800),(48,-624),(49,-448),(50,2592),(52,-1024),(53,608),(54,-448),(55,-3520),(56,672),(59,-832),(60,-544),(62,2224),(63,-512),(64,4800),(65,272),(68,704),(69,-4384),(71,40),(73,960),(97,64),(107,640),(111,400),(119,-1024),(120,512),(121,256),(128,-256),(129,128),(130,-1536),(131,1536),(132,704),(136,-768),(141,-256),(144,-448),(146,64),(147,256),(148,768),(149,512),(150,-896),(151,1024),(157,-2816),(158,-1280),(159,-256),(160,768),(161,-2048),(165,2432),(167,2688),(168,896),(169,-4256),(173,-1536),(176,-2048),(177,6016),(183,2848),(185,-4224),(188,1920)]
private theorem t19k : ((((fromSparse b19_0_0_0).addTree ((fromSparse b19_0_0_1).addTree (fromSparse b19_0_0_2))).addTree (((fromSparse b19_0_0_3).addTree (fromSparse b19_0_0_4)).addTree ((fromSparse b19_0_1_1).addTree (fromSparse b19_0_1_2)))).addTree ((((fromSparse b19_0_1_3).addTree (fromSparse b19_0_1_4)).addTree ((fromSparse b19_0_2_2).addTree (fromSparse b19_0_2_3))).addTree (((fromSparse b19_0_2_4).addTree (fromSparse b19_0_3_3)).addTree ((fromSparse b19_0_3_4).addTree (fromSparse b19_0_4_4))))).eqTree (fromSparse t19) = true := rfl
private lemma t19_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse t19).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound t19k]
  simp only [evalSum_addTree8]
  rw [dE X w19_0d f19_0d b19_0_0_0k rfl,
      cE X w19_0d f19_0d f19_1d b19_0_0_1k rfl,
      cE X w19_0d f19_0d f19_2d b19_0_0_2k rfl,
      cE X w19_0d f19_0d f19_3d b19_0_0_3k rfl,
      cE X w19_0d f19_0d f19_4d b19_0_0_4k rfl,
      dE X w19_0d f19_1d b19_0_1_1k rfl,
      cE X w19_0d f19_1d f19_2d b19_0_1_2k rfl,
      cE X w19_0d f19_1d f19_3d b19_0_1_3k rfl,
      cE X w19_0d f19_1d f19_4d b19_0_1_4k rfl,
      dE X w19_0d f19_2d b19_0_2_2k rfl,
      cE X w19_0d f19_2d f19_3d b19_0_2_3k rfl,
      cE X w19_0d f19_2d f19_4d b19_0_2_4k rfl,
      dE X w19_0d f19_3d b19_0_3_3k rfl,
      cE X w19_0d f19_3d f19_4d b19_0_3_4k rfl,
      dE X w19_0d f19_4d b19_0_4_4k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y f19_0 + evalPoly Y f19_1 + evalPoly Y f19_2 + evalPoly Y f19_3 + evalPoly Y f19_4)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← w19e]
  exact (sq_blocks_5 (evalPoly Y w19_0) (evalPoly Y f19_0) (evalPoly Y f19_1) (evalPoly Y f19_2) (evalPoly Y f19_3) (evalPoly Y f19_4)).symm

private def rels_0 : List (Int × Bool × Nat × Nat) := [(-2298149150120181201825500545936197675175775524233348,F,0,35184372088832),(1050810395831855298586822451902483873184937292919236,F,3,35184372088832),(2431683067316637164853837081640201496205059077011792,F,0,70368744177664),(3373845090880527828204076368267585169256620257798784,F,3,70368744177664),(6456080668099437576739684651994885873492367850322064,F,0,39582418599936),(-2963488845780140234794143829634030333610496225271040,F,3,39582418599936),(4985815091623937950388997197238224753807409966883920,T,0,39582418599936),(-13926546828723505778803500737623241954335201245561264,F,0,4406636445696),(4533745823347668299477539179906817775533608640785024,F,0,105553116266496),(4400494029144251169412644138008750757059426009849856,F,3,105553116266496),(32179703237374777787133025419713111043888729691988352,F,0,74766790688768),(-2325877957897014550610422907157644349109053114637824,F,3,74766790688768),(-31583835030342564897586523641456204976170811956498176,T,0,74766790688768),(5769326397408726231048205317047239929899725562864832,T,2,74766790688768),(-12585551091335620118331919586776618014962736221549952,F,0,40132174413824),(10331291420055150908755002589889698350242609979893504,F,3,40132174413824),(-10331291420055150908755002589889698350242609979893504,T,0,40132174413824),(14462516251749943736361217057581550545943071769604928,F,0,39591008534528),(20136995975349194473929396750378095924581894159024512,F,2,39591008534528),(5167938693266058434983945368113723293727009782942464,F,0,8804682956800),(13938834437897904012050357612505423606033826864647168,F,2,8804682956800),(13785029618960492162951780455345829131848102479546304,F,0,4956392259584),(-44435932025387619219483900250940387925730618160099136,F,2,4956392259584),(43579425351501072844596927356445713065690566161230464,T,0,4956392259584),(-33362457882692030492419554091247526801063060934379520,F,0,550831652864),(5205558287144349929826360340196626120627790864077824,F,0,140737488355328),(2546459207009362865425451930057287070797049794607616,F,3,140737488355328),(20638482873211748099375361286659169058305255212649728,F,0,109951162777600),(-3592798534560777824426544383992712579172701366535168,F,3,109951162777600),(-11531166972729311021123014923545427046855468862730240,T,0,109951162777600),(10927398192719683782705053849060616809722528982376192,T,2,109951162777600),(79489844594759560133980205495685275968818030928224384,F,0,79164837199872),(-4584478797466679283609180109640738391238899796337664,F,3,79164837199872),(-62279354673706158098166410636619770226130663677567744,T,0,79164837199872),(-12114866854966911149447922649414513846305312705676032,F,0,75316546502656),(23980912985434468587132063765369835195728887750707200,F,3,75316546502656),(2946599062364104207691499535541783058380114148017664,T,0,75316546502656),(39408501198641596267259715988849185024933376271040768,T,1,75316546502656),(-3070860057369398103377434839964070032229795505965184,F,0,40200893890560),(-6312673963308383369708560772539983733434243288222080,F,3,40200893890560),(8608152160002530238362001074498626697739675975482112,F,0,74775380623360),(-91386084882506421345446956939043855544763268877393408,F,2,74775380623360)]
private theorem rels_0_ok : rels_0.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def relsE_0 : LS := [(0,-1050810395831855298586822451902483873184937292919236),(1,-854282037375384693934966809771253944379036354524360),(2,6894447450360543605476501637808593025527326572700044),(3,-3373845090880527828204076368267585169256620257798784),(4,-6626240648397940179877778527174896336753927399866064),(5,941162599936342519199290462029835913413582483658160),(6,-12912161336198875153479369303989771746984735700644128),(7,-7295049201949911494561511244920604488615177231035376),(8,-16512953623677447039359420457962099736563110173360),(9,27853093657447011557607001475246483908670402491122528),(10,-4400494029144251169412644138008750757059426009849856),(11,-15409349952883407257105048686775425697602833555696768),(12,-3443448439511711680437782409889595580790672448227008),(13,5241716685971141272542361686102398623661088246093312),(15,-32179703237374777787133025419713111043888729691988352),(16,-83563512842848054966257395733738350364203627404254528),(17,-13601237470043004898432617539720453326600825922355072),(18,23294137022256916618634541702748303498945136895044928),(19,25224159923012080683509574716828669547007966702575360),(21,-13938834437897904012050357612505423606033826864647168),(22,11390324456325752760399239657815817419935954647862336),(23,-20136995975349194473929396750378095924581894159024512),(24,34135355848326905754747789943543033456354376232544320),(25,856506673886546374886972894494674860040051998868672),(26,-13785029618960492162951780455345829131848102479546304),(27,-56495091741420871798625995025854759355582348498302464),(28,-10335877386532116869967890736227446587454019565884928),(29,-856506673886546374886972894494674860040051998868672),(30,33362457882692030492419554091247526801063060934379520),(31,-2546459207009362865425451930057287070797049794607616),(32,-9252137373611660701676171746375774753846238881365504),(33,1834357936774452608939850754213572551927971976834304),(34,-5264148943583601917155960073838982990528016154906624),(35,-15922014900871016776139072663687608407782688502212096),(36,-1676816194565039315989320210751683320372028745836544),(37,-20638482873211748099375361286659169058305255212649728),(38,-67593604307012698922513454052326696392872792979055360),(39,-53420677451370799447490522833841019487472842159778304),(40,-15616674861433049789479081020589878361883372592233472),(41,3506714694964380911085921574915887148565636730193920),(42,-93995769885990966502883302667718527382189503401770240),(43,-6683464828235563135381677802682056976044103837108736),(44,27858374831599354026538820918488758740755929176254464),(45,12283440229477592413509739359856280128919182023860736),(46,3275069667874598526373424042789164671164970261623040),(53,91386084882506421345446956939043855544763268877393408),(54,174164017605010312452531912803589084391786861779304704),(62,-17216304320005060476724002148997253395479351950964224)]
private theorem relsE_0_ok : (accRelsChunk bst rels_0).eqTree (fromSparse relsE_0) = true := rfl

private def rels_1 : List (Int × Bool × Nat × Nat) := [(156139451821897783753326038474019179010464586749513472,F,0,43989055045632),(49717659213455208083839029490120982159355216113971200,F,2,43989055045632),(-131326347033445155573494808115258336310353268639282688,T,0,43989055045632),(481879400475298674352929860425154539807326904386048,F,0,13202729467904),(-3960131273862517197278628724644153185083071519346176,F,2,13202729467904),(-7436746981224257329280020829819063057037324070348032,F,0,40140764348416),(-119478814418235262221938715939832629654256450878616320,F,2,40140764348416),(12283440229477592413509739359856280128919182023860736,T,0,40140764348416),(24041609102376948840032628771923755705429865376288000,T,1,40140764348416),(-6550139335749197052746848085578329342329940523246080,F,0,9354438770688),(2540331545952302062291787538039817743789814702310400,F,2,9354438770688),(3275069667874598526373424042789164671164970261623040,T,0,9354438770688),(-3426026695546185499547891577978699440160207995474688,F,0,5025111736320),(40193340387926205578953763950456075259431924634505984,F,2,5025111736320),(7799434470469036026883470228153156715009867324047360,F,0,8813272891392),(6600196169953236158514690730820285825334886550860800,F,2,8813272891392),(11630802427653801177330423161657964829909569927866880,F,0,4964982194176),(-30951912478553119490740660791648393404316931675097856,F,3,4964982194176),(-5815401213826900588665211580828982414954784963933440,T,0,4964982194176),(437177726436839320585647037858610690361740240833536,F,0,39592082276352),(97049057827940896910340234620672309271231048263154048,F,2,39592082276352),(20236700366113317927528098427349275133278921039711744,F,0,35743791579136),(-10118350183056658963764049213674637566639460519855872,T,0,35743791579136),(3196320688599924150366926100967185910926126899705856,F,0,175921860444160),(4746750382374168553105621258888750542815351492419584,F,0,145135534866432),(-2599445926362245139765896683639595360516308420392960,F,3,145135534866432),(1244379285626536834446380008879896692836316610004992,T,0,145135534866432),(1964615517699822633927561399775154196553977357963264,T,2,145135534866432),(5920310567785312550387348554851725439309917177106432,F,0,114349209288704),(-161002607654482841629703939239012903250760243320832,F,3,114349209288704),(-5902079044504561292379986253268776317304159466807296,T,0,114349209288704),(890516205944979410142073227083845798196093940258816,T,2,114349209288704),(8441806317039526597202699602647100180887332770513920,F,0,110500918591488),(3987672276111157834563248326028604614330179035187200,F,3,110500918591488),(-2701263370707402098505099203478078063613970304915456,T,0,110500918591488),(-940581925276155400621861041642866347195347230564352,T,1,110500918591488),(23422017875038062612530708094523342030919966963576832,F,0,79714593013760),(-206380929487090309565610933557906862026392616742912,F,3,79714593013760),(-7299059038086543383176471356185981817669464101490688,T,0,79714593013760),(73742093434272751654271063040664517490877399117824,T,1,79714593013760),(1928937506772693601604533467270661480856823204777984,F,0,75385265979392),(5420855872856401527899131720456206730771906253074432,F,3,75385265979392)]
private theorem rels_1_ok : rels_1.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def relsE_1 : LS := [(39,3960131273862517197278628724644153185083071519346176),(42,107284737931068206733462179343334580604923403262994688),(43,-481879400475298674352929860425154539807326904386048),(45,-12283440229477592413509739359856280128919182023860736),(46,-3275069667874598526373424042789164671164970261623040),(47,-56317855383408444242353720220941267984690102664832000),(48,-2640064896090718961236062006176132640251815031514624),(49,-5708724925109402040646661742538155951891204195799296),(50,30564232130309392548393212127310083984154540898068992),(51,-3426026695546185499547891577978699440160207995474688),(52,7438383147249735720204327588863151830358816134306304),(53,-243815774869337001904519498731465600701817312640279296),(54,-158679783367850085815617826012058996754254401451823872),(55,19943548625338103141993039790679663679897459372969472),(56,29350697060582437343524961596976554247853021709029888),(57,6852053391092370999095783155957398880320415990949376),(59,7436746981224257329280020829819063057037324070348032),(60,-5080663091904604124583575076079635487579629404620800),(61,3426026695546185499547891577978699440160207995474688),(62,6550139335749197052746848085578329342329940523246080),(63,-53446424608418700949033314311558660430064003651591680),(64,-43076070241156059306915612631943356057892695697215488),(65,-963758800950597348705859720850309079614653808772096),(66,-6852053391092370999095783155957398880320415990949376),(68,-40473400732226635855056196854698550266557842079423488),(69,-23261604855307602354660846323315929659819139855733760),(71,-15598868940938072053766940456306313430019734648094720),(73,-874355452873678641171294075717221380723480481667072),(79,-596874762237679010601029417327590550409818479312896),(80,795833016316905347468039223103454067213091305750528),(81,-729513598290496568512369287844832894945333696937984),(82,-33159709013204389477834967629310586133878804406272),(83,-397916508158452673734019611551727033606545652875264),(84,132638836052817557911339870517242344535515217625088),(85,-6707264778260157263957280843006733281488114983346176),(86,-8757127650995570890955312871624731512619862040989696),(87,-4746750382374168553105621258888750542815351492419584),(88,-5920310567785312550387348554851725439309917177106432),(89,-8591859185620250780813568236103262833898198997882880),(90,-10640596935473636454888305458214213132477283566309376),(91,-9588962065799772451100778302901557732778380699117568),(92,-8441806317039526597202699602647100180887332770513920),(93,-46844035750076125225061416189046684061839933927153664),(94,-14061866858250586992539816080365601320188623849334784),(95,-13226638621627947609550382544417191164139652814854144),(96,-23643244155340880867493521283645335583392599160930304),(97,5865615997943058776365261650102878073292644046209024),(98,-1928937506772693601604533467270661480856823204777984),(99,-5786812520318080804813600401811984442570469614333952),(100,-338016204917320301687401992212865990045421855767552),(101,-1524840760778432463001294025965396577911574659104768)]
private theorem relsE_1_ok : (accRelsChunk bst rels_1).eqTree (fromSparse relsE_1) = true := rfl

private def rels_2 : List (Int × Bool × Nat × Nat) := [(-8757127650995570890955312871624731512619862040989696,T,0,75385265979392),(-7887340690551637560195516207424916072377032414643200,F,0,109959752712192),(-10639333609850255498010881682125226768725629542248448,F,2,109959752712192),(15070682390206209620227636629766222761294122441644032,F,0,79173427134464),(21453296493975294149599263275239442432572898737345536,F,2,79173427134464),(-22175897854810412676130908968021374350678091156899840,T,0,79173427134464),(-6671040253238235071697575180753597084256882670119936,T,2,79173427134464),(24798188443140379890704366452138860360464158037707776,F,0,48387101556736),(9905230681558522697837657401922042512995181292402688,F,2,48387101556736),(-12717342297966264792130829286041035279826446544111616,T,0,48387101556736),(6453487598315674000707524134742572785572292227309568,F,0,17600775979008),(-5879340474028728555869898080262135953174447134740480,F,2,17600775979008),(-2644779666012990907777643132944360991764371467882496,F,0,75325136437248),(-56600204406774715649143526983319670161265596507807232,F,2,75325136437248),(-1928937506772693601604533467270661480856823204777984,T,0,75325136437248),(3017467464419598668806709209033120486114443416942592,T,1,75325136437248),(841976904284948034688168686563402945029059155447808,F,0,44538810859520),(-73967417091432994972334757242832968949149153542640640,F,2,44538810859520),(-6923643131700852128330794410767385425992547455162368,T,0,44538810859520),(9502612274892820175897893650306844837232190129506304,T,1,44538810859520),(676032409834640603374803984425731980090843711535104,F,0,13752485281792),(5458887780997534534353172663951010118759525114654720,F,2,13752485281792),(-338016204917320301687401992212865990045421855767552,T,0,13752485281792),(3049681521556864926002588051930793155823149318209536,F,0,9904194584576),(4776168100557621518494649059708238554650583597824000,F,2,9904194584576),(-1524840760778432463001294025965396577911574659104768,T,0,9904194584576),(-13704106782184741998191566311914797760640831981898752,F,0,40209483825152),(-12738660865441359242884718524005737038826800415139840,F,2,40209483825152),(27408213564369483996383132623829595521281663963797504,T,0,40209483825152),(6502654679558378110986710067485683953478017877438464,F,0,9423158247424),(40784623484832618692171458814248670730027673670204928,F,2,9423158247424),(17981120826589541898160656215195864717587893106830336,F,0,43997644980224),(28161581398768032260923327396637706643907885437507584,F,2,43997644980224),(-39797541875540251052419594918198419804811797135728640,F,3,43997644980224),(-3105589913933334113558902412507259747269271376014336,F,0,13211319402496),(4324200686759807955344099941468291802112316259106816,F,2,13211319402496),(1452537192638303263772846858170559388100777002307584,F,3,13211319402496),(1958440342481918043722456364030675212823032713728000,F,0,40149354283008),(-19455038879528202481383865614272605409216947458819072,F,2,40149354283008),(45541417091526460516049096205938725634222684498683392,F,3,40149354283008),(-979220171240959021861228182015337606411516356864000,T,0,40149354283008),(-1753667426298112884779077079703226982304157246064640,F,0,9363028705280)]
private theorem rels_2_ok : rels_2.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def relsE_2 : LS := [(86,8757127650995570890955312871624731512619862040989696),(88,10639333609850255498010881682125226768725629542248448),(89,6671040253238235071697575180753597084256882670119936),(90,5879340474028728555869898080262135953174447134740480),(92,7887340690551637560195516207424916072377032414643200),(93,19158430390390814007324199758988253864563647739957248),(94,12717342297966264792130829286041035279826446544111616),(95,-6453487598315674000707524134742572785572292227309568),(96,-9502612274892820175897893650306844837232190129506304),(98,1928937506772693601604533467270661480856823204777984),(99,5786812520318080804813600401811984442570469614333952),(100,338016204917320301687401992212865990045421855767552),(101,1524840760778432463001294025965396577911574659104768),(102,18344245381564956902820331642958977372238898398383104),(103,-4046008084184415125458336680000180542304362855596032),(104,4426803281390425292097051222091576565073670132432896),(105,-4011895074957954487133205852385278234251210432520192),(106,44498545832871034146915098452156492572739485709900800),(107,-5258372252340806948339963967784869147691807743255552),(108,-4776168100557621518494649059708238554650583597824000),(109,-31823536054844142251303149499917650988984367726679552),(110,-40784623484832618692171458814248670730027673670204928),(111,-4324200686759807955344099941468291802112316259106816),(112,-5343149563612177409320500837866254951247210578888704),(113,-5542811459586281797129297470429323856955361142199296),(115,5305193349741783111032272025781699120776602042171392),(116,734102928291732800173224280203184255730448249845760),(117,-14782256240737059077901688094485845348316016067225600),(118,-1091068313885765868840259544414500869395391653222400),(119,184150358440562827601815102000439188785565903141312512),(120,-30283031334255418660056915701873987623768873513439232),(121,64464804816540174796436863592526124111916963413134336),(122,-12552006846148315137897658181754059864923441155348480),(123,17744518428714790558576601636341660912094746042380288),(124,10807769031954593732271022948187615595198737281622016),(125,-678186746531390283677365974896987084913646342606848),(126,-5120871576080214232665770671738144128714103258887168),(127,-3251327339779189055493355033742841976739008938719232),(128,-28161581398768032260923327396637706643907885437507584),(129,-1728601883729739476832486268259028592780357101404160),(130,38910077759056404962767731228545210818433894917638144),(131,-74304283624125606420007311008471278005403663981845504),(133,20434259050769161503245093796287943015628463815683072),(138,2644779666012990907777643132944360991764371467882496),(139,-2800417246766866078410625050594078157852091869175808),(140,-676032409834640603374803984425731980090843711535104),(141,-3049681521556864926002588051930793155823149318209536),(142,13704106782184741998191566311914797760640831981898752),(143,-6502654679558378110986710067485683953478017877438464),(144,1753667426298112884779077079703226982304157246064640),(146,15098648971268634517016228430424100164663221117751296),(147,-1587352501098163556746300838740921933729203053568000),(148,8111067886094676259801368572648716867121638794092544),(149,-19847201454070588386483955987177092619493439414460416),(150,-24837724700182870800521878316621382141366266698727424),(151,-12906975196631348001415048269485145571144584454619136),(153,-13704106782184741998191566311914797760640831981898752),(159,-3916880684963836087444912728061350425646065427456000),(165,1753667426298112884779077079703226982304157246064640),(167,1753667426298112884779077079703226982304157246064640),(168,-35962241653179083796321312430391729435175786213660672),(169,6211179827866668227117804825014519494538542752028672),(172,1753667426298112884779077079703226982304157246064640)]
private theorem relsE_2_ok : (accRelsChunk bst rels_2).eqTree (fromSparse relsE_2) = true := rfl

private def rels_3 : List (Int × Bool × Nat × Nat) := [(-876833713149056442389538539851613491152078623032320,F,2,9363028705280),(2942848600658958458293687108679749533633828124947456,F,3,9363028705280),(876833713149056442389538539851613491152078623032320,T,0,9363028705280),(-1638105634138500384014127910941789268328715967589376,T,1,9363028705280),(1047718901262810969717639930010224066584412128176128,T,2,9363028705280),(-6502654679558378110986710067485683953478017877438464,F,0,5033701670912),(8747321835718015401947927121802073080094318642654208,F,2,5033701670912),(-18119429272659400253111583188002853228343535744780800,F,3,5033701670912),(9753982019337567166480065101228525930217026816157696,T,0,5033701670912),(-2763566206956327756641878791495079649527829237102592,F,0,4973572128768),(-10129104939196179280268866517549612904858233261205504,F,3,4973572128768),(1381783103478163878320939395747539824763914618551296,T,0,4973572128768),(791431861253176700433597554224229561621612351016960,F,0,74776454365184),(39095565012277760595598245624778339893436175985460224,F,2,74776454365184),(97700166569407512686650970223018016337234877542568960,F,3,74776454365184),(-35489036857429581117153203272683321824189492084760576,F,0,70928163667968),(17744518428714790558576601636341660912094746042380288,T,0,70928163667968),(12773896482199517769940280023954348079972845949122560,T,1,70928163667968),(5792675500460296531841086727454364330884189400553472,F,0,40141838090240),(-15488452852995349845389861091136749948581376601205760,F,2,40141838090240),(-2896337750230148265920543363727182165442094700276736,T,0,40141838090240),(26135743674979883099242158199537156337805685741790208,T,1,40141838090240),(1356373493062780567354731949793974169827292685213696,F,0,36293547393024),(-41258828741793783088808327685426882165859063113535488,F,2,36293547393024),(-678186746531390283677365974896987084913646342606848,T,0,36293547393024),(9192395301612749055655202227431966057011735650741248,F,2,35812511055872),(6502654679558378110986710067485683953478017877438464,F,0,1177894780928),(-3251327339779189055493355033742841976739008938719232,T,0,1177894780928),(-6502654679558378110986710067485683953478017877438464,T,1,1177894780928),(6502654679558378110986710067485683953478017877438464,F,0,9354440867840),(-6502654679558378110986710067485683953478017877438464,T,0,9354440867840),(2643137549399643312581193982690384570009292105207808,F,1,4957468098560),(10362171809717112909392226152280983336946743649669120,F,1,1109177401344),(-1321568774699821656290596991345192285004646052603904,F,1,628141064192),(5181085904858556454696113076140491668473371824834560,F,1,1101661208576),(-5181085904858556454696113076140491668473371824834560,F,1,620624871424),(1321568774699821656290596991345192285004646052603904,F,1,4949012381696)]
private theorem rels_3_ok : rels_3.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def relsE_3 : LS := [(106,-2942848600658958458293687108679749533633828124947456),(107,-3990567501921769428011327038689973600218240253123584),(108,-1304742966520458074279559197737960265305112157358080),(109,18119429272659400253111583188002853228343535744780800),(110,40784623484832618692171458814248670730027673670204928),(112,10129104939196179280268866517549612904858233261205504),(113,21135043591541415002927271574950839300868545145443328),(116,-97700166569407512686650970223018016337234877542568960),(117,-136795731581685273282249215847796356230671053528029184),(119,-196191765000068202073735538000260262236091367436154880),(120,-12773896482199517769940280023954348079972845949122560),(121,-26135743674979883099242158199537156337805685741790208),(123,-17744518428714790558576601636341660912094746042380288),(124,2896337750230148265920543363727182165442094700276736),(125,678186746531390283677365974896987084913646342606848),(126,5120871576080214232665770671738144128714103258887168),(127,3251327339779189055493355033742841976739008938719232),(128,-39095565012277760595598245624778339893436175985460224),(130,-19520723920223732881982318960034875365444993955112960),(131,41087943553680028561480226295268271590426729608391680),(132,43773768089081339915211994136220284925339857704157184),(133,-20434259050769161503245093796287943015628463815683072),(136,-10647290821984533253852297108400406389224309140584448),(140,2763566206956327756641878791495079649527829237102592),(143,6502654679558378110986710067485683953478017877438464),(147,35489036857429581117153203272683321824189492084760576),(157,-11585351000920593063682173454908728661768378801106944),(158,34132663364366800549798471322889347654362199399546880),(159,-1356373493062780567354731949793974169827292685213696),(160,-14361682852179536789328152084765342076783328440090624),(161,5527132413912655513283757582990159299055658474205184),(165,-2095437802525621939435279860020448133168824256352256),(167,-17448132351157225050756196482678388137236055364159488),(172,-1753667426298112884779077079703226982304157246064640),(173,9941243893030545577272643224774625664243800186515456),(176,-63350437949219349355487791091909446146514145094549504),(177,-1582863722506353400867195108448459123243224702033920),(183,-5181085904858556454696113076140491668473371824834560),(185,-11683740584416934565682823143626175621951389702273024),(188,-2643137549399643312581193982690384570009292105207808)]
private theorem relsE_3_ok : (accRelsChunk bst rels_3).eqTree (fromSparse relsE_3) = true := rfl

private theorem global_ok : (targetTree.addTree ((((((fromSparse t0).scale 19988191339889589610525965154778374203687588228000).addTree (((fromSparse t1).scale 26200253040078739312333128292995051880812949153696).addTree ((fromSparse t2).scale 73709011968560708100472965745274983954495463853900))).addTree (((fromSparse t3).scale 2072481813325274342364685476831911633367425275392).addTree (((fromSparse t4).scale 704364041025120374084681656656804983585569078017).addTree ((fromSparse t5).scale 335161556403563236421641887663454738153244367360)))).addTree ((((fromSparse t6).scale 1506544917528555251037769411267215673788684361728).addTree (((fromSparse t7).scale 7196289341157140479144179609135561721811372181888).addTree ((fromSparse t8).scale 501293297050561928360084511118271241656609751276))).addTree (((fromSparse t9).scale 674934258540980575083284463777544318894912930608).addTree (((fromSparse t10).scale 115009251376756443875679118710339164706721537788).addTree ((fromSparse t11).scale 300061156958859802713261090377449463316447226685424))))).addTree (((((fromSparse t12).scale 846050045308930584352074076678114684520362451136).addTree (((fromSparse t13).scale 494771935383834768760539197345392078836341754186).addTree ((fromSparse t14).scale 1410122909175581687408677123477593901438171694976))).addTree (((fromSparse t15).scale 744855731091058590671391079463177344494053713728).addTree (((fromSparse t16).scale 368470495804348413869849959383124374162039574464).addTree ((fromSparse t17).scale 1274199153013501594976380795421333582408448970944)))).addTree ((((fromSparse t18).scale 475275981922832555618923289802169728176665502592).addTree (((fromSparse t19).scale 2104489427771091982469062232204091855780341406336).addTree (fromSparse relsE_0))).addTree ((fromSparse relsE_1).addTree ((fromSparse relsE_2).addTree (fromSparse relsE_3))))))).allZero = true := rfl

private lemma Q_nonneg (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsDoublyStochastic A) :
    0 ≤ avg (A - J 4) (fun Y =>
      (3 / 2 : ℝ) * (Y 0 0 * Y 1 1) + 6 * (Y 0 0 * Y 1 1 * Y 2 2) +
        7 * (Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3)) := by
  set X : Matrix (Fin 4) (Fin 4) ℝ := A - J 4
  have hrow : ∀ i, ∑ j, X i j = 0 := by
    intro i; simp [X, J, Finset.sum_sub_distrib, hA.2.1 i]
  have hcol : ∀ j, ∑ i, X i j = 0 := by
    intro j; simp [X, J, Finset.sum_sub_distrib, hA.2.2 j]
  have hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j := by
    intro i j
    have h0 := hA.1 i j
    have hXij : X i j = A i j - 1 / 4 := by simp [X, J]
    linarith
  have : IsFull8 targetTree :=
    ⟨isFull_addHit bst _ _ (isFull_addHit bst _ _ (isFull_addHit bst _ _ (BTree.isFull_zero 8)))⟩
  have hglob := BTree.evalSum_allZero
    (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 global_ok
  simp only [evalSum_addTree8, BTree.evalSum_scale] at hglob
  rw [targetTree] at hglob
  rw [targetTree_evalSum X bst canonTree bst_valid D_scale rfl targetTree_miss,
fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rels_0 relsE_0 rels_0_ok relsE_0_ok rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rels_1 relsE_1 rels_1_ok relsE_1_ok rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rels_2 relsE_2 rels_2_ok relsE_2_ok rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rels_3 relsE_3 rels_3_ok relsE_3_ok rfl] at hglob
  rw [neg_mul] at hglob
  have hDQeq := neg_add_eq_zero.mp hglob
  have ht0 : 0 ≤ ((19988191339889589610525965154778374203687588228000 : Int) : ℝ) * (fromSparse t0).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 19988191339889589610525965154778374203687588228000)) (t0_nonneg X hXnn)
  have ht1 : 0 ≤ ((26200253040078739312333128292995051880812949153696 : Int) : ℝ) * (fromSparse t1).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 26200253040078739312333128292995051880812949153696)) (t1_nonneg X hXnn)
  have ht2 : 0 ≤ ((73709011968560708100472965745274983954495463853900 : Int) : ℝ) * (fromSparse t2).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 73709011968560708100472965745274983954495463853900)) (t2_nonneg X hXnn)
  have ht3 : 0 ≤ ((2072481813325274342364685476831911633367425275392 : Int) : ℝ) * (fromSparse t3).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 2072481813325274342364685476831911633367425275392)) (t3_nonneg X hXnn)
  have ht4 : 0 ≤ ((704364041025120374084681656656804983585569078017 : Int) : ℝ) * (fromSparse t4).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 704364041025120374084681656656804983585569078017)) (t4_nonneg X hXnn)
  have ht5 : 0 ≤ ((335161556403563236421641887663454738153244367360 : Int) : ℝ) * (fromSparse t5).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 335161556403563236421641887663454738153244367360)) (t5_nonneg X hXnn)
  have ht6 : 0 ≤ ((1506544917528555251037769411267215673788684361728 : Int) : ℝ) * (fromSparse t6).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1506544917528555251037769411267215673788684361728)) (t6_nonneg X hXnn)
  have ht7 : 0 ≤ ((7196289341157140479144179609135561721811372181888 : Int) : ℝ) * (fromSparse t7).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 7196289341157140479144179609135561721811372181888)) (t7_nonneg X hXnn)
  have ht8 : 0 ≤ ((501293297050561928360084511118271241656609751276 : Int) : ℝ) * (fromSparse t8).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 501293297050561928360084511118271241656609751276)) (t8_nonneg X hXnn)
  have ht9 : 0 ≤ ((674934258540980575083284463777544318894912930608 : Int) : ℝ) * (fromSparse t9).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 674934258540980575083284463777544318894912930608)) (t9_nonneg X hXnn)
  have ht10 : 0 ≤ ((115009251376756443875679118710339164706721537788 : Int) : ℝ) * (fromSparse t10).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 115009251376756443875679118710339164706721537788)) (t10_nonneg X hXnn)
  have ht11 : 0 ≤ ((300061156958859802713261090377449463316447226685424 : Int) : ℝ) * (fromSparse t11).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 300061156958859802713261090377449463316447226685424)) (t11_nonneg X hXnn)
  have ht12 : 0 ≤ ((846050045308930584352074076678114684520362451136 : Int) : ℝ) * (fromSparse t12).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 846050045308930584352074076678114684520362451136)) (t12_nonneg X hXnn)
  have ht13 : 0 ≤ ((494771935383834768760539197345392078836341754186 : Int) : ℝ) * (fromSparse t13).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 494771935383834768760539197345392078836341754186)) (t13_nonneg X hXnn)
  have ht14 : 0 ≤ ((1410122909175581687408677123477593901438171694976 : Int) : ℝ) * (fromSparse t14).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1410122909175581687408677123477593901438171694976)) (t14_nonneg X hXnn)
  have ht15 : 0 ≤ ((744855731091058590671391079463177344494053713728 : Int) : ℝ) * (fromSparse t15).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 744855731091058590671391079463177344494053713728)) (t15_nonneg X hXnn)
  have ht16 : 0 ≤ ((368470495804348413869849959383124374162039574464 : Int) : ℝ) * (fromSparse t16).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 368470495804348413869849959383124374162039574464)) (t16_nonneg X hXnn)
  have ht17 : 0 ≤ ((1274199153013501594976380795421333582408448970944 : Int) : ℝ) * (fromSparse t17).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1274199153013501594976380795421333582408448970944)) (t17_nonneg X hXnn)
  have ht18 : 0 ≤ ((475275981922832555618923289802169728176665502592 : Int) : ℝ) * (fromSparse t18).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 475275981922832555618923289802169728176665502592)) (t18_nonneg X hXnn)
  have ht19 : 0 ≤ ((2104489427771091982469062232204091855780341406336 : Int) : ℝ) * (fromSparse t19).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 2104489427771091982469062232204091855780341406336)) (t19_nonneg X hXnn)
  have hDQ : 0 ≤ (D_scale : ℝ) * avg X (fun Y =>
      (3 / 2 : ℝ) * (Y 0 0 * Y 1 1) + 6 * (Y 0 0 * Y 1 1 * Y 2 2) +
        7 * (Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3)) := by
    rw [hDQeq]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) (add_nonneg (ht1) (ht2))) (add_nonneg (ht3) (add_nonneg (ht4) (ht5)))) (add_nonneg (add_nonneg (ht6) (add_nonneg (ht7) (ht8))) (add_nonneg (ht9) (add_nonneg (ht10) (ht11))))) (add_nonneg (add_nonneg (add_nonneg (ht12) (add_nonneg (ht13) (ht14))) (add_nonneg (ht15) (add_nonneg (ht16) (ht17)))) (add_nonneg (add_nonneg (ht18) (add_nonneg (ht19) (le_refl (0 : ℝ)))) (add_nonneg (le_refl (0 : ℝ)) (add_nonneg (le_refl (0 : ℝ)) (le_refl (0 : ℝ))))))
  have hDpos : (0 : ℝ) < (D_scale : ℝ) := by exact_mod_cast (by decide : (0 : Int) < D_scale)
  exact nonneg_of_mul_nonneg_right hDQ hDpos

end LihWangN4Proof

theorem OMA.solution : OMA.R_minc_lih_wang_permanent_convexity_inequality_R1.H1 := by
  intro A hA α hα1 hα2
  exact LihWangN4Proof.h1_of_Q_nonneg A hA α hα1 hα2 (LihWangN4Proof.Q_nonneg A hA)
