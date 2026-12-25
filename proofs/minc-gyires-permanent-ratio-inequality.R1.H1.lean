import OMAReductions.R_minc_gyires_permanent_ratio_inequality_R1

namespace GyiresN4Proof

open Finset Equiv

/-! ## Section 1: Symmetry average `avg`, Binet–Minc, Frobenius bounds, and Gyires `n = 4` reduction -/

private noncomputable def J4 : Matrix (Fin 4) (Fin 4) ℝ := fun _ _ => ((4 : ℕ) : ℝ)⁻¹

private def IsDS (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

private def frobSq (X : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, X i j ^ 2

private lemma J4_apply (i j : Fin 4) : J4 i j = (1 / 4 : ℝ) := by
  simp [J4]

private lemma IsDS.transpose {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDS A) : IsDS A.transpose :=
  ⟨fun i j => hA.1 j i, hA.2.2, hA.2.1⟩

private lemma IsDS.mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDS A) (hB : IsDS B) : IsDS (A * B) := by
  refine ⟨fun i j => by rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j), ?_, ?_⟩
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hB.2.1, mul_one]
    exact hA.2.1 i
  · intro j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hA.2.2, one_mul]
    exact hB.2.2 j

private lemma mul_sub_J4 {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDS A) (hB : IsDS B) :
    A * B - J4 = (A - J4) * (B - J4) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, J4_apply]
  have h1 : ∑ k : Fin 4, (A i k - 1 / 4) * (B k j - 1 / 4) =
      (∑ k : Fin 4, A i k * B k j) - (1 / 4 : ℝ) * (∑ k : Fin 4, A i k) -
        (1 / 4 : ℝ) * (∑ k : Fin 4, B k j) + ∑ _k : Fin 4, (1 / 16 : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, hA.2.1 i, hB.2.2 j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma frobSq_nonneg (X : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ frobSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobSq_eq_zero_iff (X : Matrix (Fin 4) (Fin 4) ℝ) : frobSq X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg (X a b))).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (X i b))).mp hi j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · intro h; subst h; simp [frobSq]

private lemma frobSq_sub_J4 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDS A) :
    frobSq (A - J4) = frobSq A - 1 := by
  unfold frobSq
  have hrow : ∑ i : Fin 4, ∑ j : Fin 4, A i j = 4 := by
    simp_rw [hA.2.1]; simp
  have h1 : ∑ i : Fin 4, ∑ j : Fin 4, (A i j - 1 / 4) ^ 2 =
      (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) - (1 / 2 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, A i j) +
        ∑ _i : Fin 4, ∑ _j : Fin 4, (1 / 16 : ℝ) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [Matrix.sub_apply, J4_apply]
  rw [h1, hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma frobSq_mul_transpose_comm (X : Matrix (Fin 4) (Fin 4) ℝ) :
    frobSq (X.transpose * X) = frobSq (X * X.transpose) := by
  have h1 : ∀ i j : Fin 4, (X.transpose * X) i j ^ 2 =
      ∑ k : Fin 4, ∑ l : Fin 4, X k i * X k j * (X l i * X l j) := by
    intro i j
    rw [sq, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; simp [Matrix.transpose_apply]
  have h2 : ∀ k l : Fin 4, (X * X.transpose) k l ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, X k i * X l i * (X k j * X l j) := by
    intro k l
    rw [sq, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; simp [Matrix.transpose_apply]
  unfold frobSq
  simp_rw [h1, h2]
  calc ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, X k i * X k j * (X l i * X l j)
      = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, X k i * X k j * (X l i * X l j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, X k i * X k j * (X l i * X l j) :=
        Finset.sum_comm
    _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4, X k i * X k j * (X l i * X l j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, X k i * X k j * (X l i * X l j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, X k i * X l i * (X k j * X l j) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring

private lemma frobSq_XXT_le_frobSq_X {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsDS A) :
    frobSq ((A - J4) * (A - J4).transpose) ≤ frobSq (A - J4) := by
  have hM : IsDS (A * A.transpose) := hA.mul hA.transpose
  have hMJ : (A - J4) * (A - J4).transpose = A * A.transpose - J4 := by
    have hJt : J4.transpose = J4 := by ext i j; rfl
    rw [Matrix.transpose_sub, hJt, ← mul_sub_J4 hA hA.transpose]
  rw [hMJ, frobSq_sub_J4 hM, frobSq_sub_J4 hA]
  suffices h : frobSq (A * A.transpose) ≤ frobSq A by linarith
  set M := A * A.transpose
  have hstep : frobSq M = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, M i j * (A i k * A j k) := by
    unfold frobSq
    have h1 : ∀ i j : Fin 4, M i j ^ 2 = ∑ k : Fin 4, M i j * (A i k * A j k) := by
      intro i j
      rw [sq, ← Finset.mul_sum]
      congr 1
    simp_rw [h1]
    calc ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, M i j * (A i k * A j k)
        = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, M i j * (A i k * A j k) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, M i j * (A i k * A j k) := Finset.sum_comm
  rw [hstep]
  have hle : ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, M i j * (A i k * A j k) ≤
      ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, M i j * ((A i k ^ 2 + A j k ^ 2) / 2) := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hab : A i k * A j k ≤ (A i k ^ 2 + A j k ^ 2) / 2 := by
      nlinarith [sq_nonneg (A i k - A j k)]
    exact mul_le_mul_of_nonneg_left hab (hM.1 i j)
  have heq : ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, M i j * ((A i k ^ 2 + A j k ^ 2) / 2) = frobSq A := by
    have hsplit : ∀ k : Fin 4,
        ∑ i : Fin 4, ∑ j : Fin 4, M i j * ((A i k ^ 2 + A j k ^ 2) / 2) =
          ∑ i : Fin 4, A i k ^ 2 := by
      intro k
      have hs : ∑ i : Fin 4, ∑ j : Fin 4, M i j * ((A i k ^ 2 + A j k ^ 2) / 2) =
          (∑ i : Fin 4, (∑ j : Fin 4, M i j) * (A i k ^ 2 / 2)) +
          (∑ j : Fin 4, (∑ i : Fin 4, M i j) * (A j k ^ 2 / 2)) := by
        have h1 : ∀ i j : Fin 4, M i j * ((A i k ^ 2 + A j k ^ 2) / 2) =
            M i j * (A i k ^ 2 / 2) + M i j * (A j k ^ 2 / 2) := fun i j => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
      rw [hs]
      simp_rw [hM.2.1, hM.2.2, one_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hsplit]
    unfold frobSq
    exact Finset.sum_comm
  linarith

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

private lemma avg_one (X : Matrix (Fin 4) (Fin 4) ℝ) : avg X (fun _ => 1) = 1152 := by
  simp [avg, Fintype.card_perm]; norm_num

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

/-- Binet–Minc / Cauchy–Schwarz identity for `4 × 4` permanents. -/
private lemma binet_minc_mul (P Q : Matrix (Fin 4) (Fin 4) ℝ) :
    24 * (P * Q).permanent =
      ∑ f : Fin 4 → Fin 4,
        (∑ τ : Perm (Fin 4), ∏ i : Fin 4, P (τ i) (f i)) *
        (∑ σ : Perm (Fin 4), ∏ i : Fin 4, Q (f i) (σ i)) := by
  rw [← sum_diag_prod_eq_24_permanent (P * Q)]
  have hterm : ∀ τ σ : Perm (Fin 4),
      (P * Q) (τ 0) (σ 0) * (P * Q) (τ 1) (σ 1) * (P * Q) (τ 2) (σ 2) * (P * Q) (τ 3) (σ 3) =
        ∑ f : Fin 4 → Fin 4, (∏ i : Fin 4, P (τ i) (f i)) * (∏ i : Fin 4, Q (f i) (σ i)) := by
    intro τ σ
    rw [← Fin.prod_univ_four (fun i => (P * Q) (τ i) (σ i))]
    simp_rw [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hterm]
  calc ∑ τ : Perm (Fin 4), ∑ σ : Perm (Fin 4), ∑ f : Fin 4 → Fin 4,
        (∏ i : Fin 4, P (τ i) (f i)) * (∏ i : Fin 4, Q (f i) (σ i))
      = ∑ τ : Perm (Fin 4), ∑ f : Fin 4 → Fin 4, ∑ σ : Perm (Fin 4),
          (∏ i : Fin 4, P (τ i) (f i)) * (∏ i : Fin 4, Q (f i) (σ i)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ f : Fin 4 → Fin 4, ∑ τ : Perm (Fin 4), ∑ σ : Perm (Fin 4),
          (∏ i : Fin 4, P (τ i) (f i)) * (∏ i : Fin 4, Q (f i) (σ i)) := Finset.sum_comm
    _ = ∑ f : Fin 4 → Fin 4,
          (∑ τ : Perm (Fin 4), ∏ i : Fin 4, P (τ i) (f i)) *
          (∑ σ : Perm (Fin 4), ∏ i : Fin 4, Q (f i) (σ i)) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul_sum]

private lemma two_per_sq_le_per_AAT_add_ATA (A : Matrix (Fin 4) (Fin 4) ℝ) :
    2 * (A * A).permanent ≤ (A * A.transpose).permanent + (A.transpose * A).permanent := by
  let u : (Fin 4 → Fin 4) → ℝ := fun f => ∑ τ : Perm (Fin 4), ∏ i : Fin 4, A (τ i) (f i)
  let v : (Fin 4 → Fin 4) → ℝ := fun f => ∑ σ : Perm (Fin 4), ∏ i : Fin 4, A (f i) (σ i)
  have hAA : 24 * (A * A).permanent = ∑ f : Fin 4 → Fin 4, u f * v f := binet_minc_mul A A
  have hAAT : 24 * (A * A.transpose).permanent = ∑ f : Fin 4 → Fin 4, u f * u f := by
    simpa [u, Matrix.transpose_apply] using binet_minc_mul A A.transpose
  have hATA : 24 * (A.transpose * A).permanent = ∑ f : Fin 4 → Fin 4, v f * v f := by
    simpa [v, Matrix.transpose_apply] using binet_minc_mul A.transpose A
  have hnn : 0 ≤ ∑ f : Fin 4 → Fin 4, (u f - v f) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ f : Fin 4 → Fin 4, (u f - v f) ^ 2 =
      24 * ((A * A.transpose).permanent + (A.transpose * A).permanent - 2 * (A * A).permanent) := by
    have h1 : ∀ f : Fin 4 → Fin 4, (u f - v f) ^ 2 = u f * u f + v f * v f - 2 * (u f * v f) :=
      fun f => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hAAT, ← hATA, ← hAA]; ring
  linarith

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

private lemma per_J4 : J4.permanent = 3 / 32 := by
  simp only [Matrix.permanent, J4_apply, Finset.prod_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- Expansion of `48 * per (J4 + X)` for any zero-line-sum `4 × 4` matrix `X`. -/
private lemma permanent_J4_add_expansion {X : Matrix (Fin 4) (Fin 4) ℝ}
    (hrow : ∀ i, ∑ j, X i j = 0) (hcol : ∀ j, ∑ i, X i j = 0) :
    48 * (J4 + X).permanent =
      9 / 2 +
      (3 / 8 : ℝ) * avg X (fun Y => Y 0 0 * Y 1 1) +
      avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) +
      avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) := by
  rw [← avg_diag_prod_eq_48_permanent (J4 + X)]
  have hpt : avg (J4 + X) (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) =
      avg X (fun Y =>
        (1 / 4 + Y 0 0) * (1 / 4 + Y 1 1) * (1 / 4 + Y 2 2) * (1 / 4 + Y 3 3)) := by
    simp [avg, J4_apply]
  rw [hpt]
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
      (1 / 4 + Y 0 0) * (1 / 4 + Y 1 1) * (1 / 4 + Y 2 2) * (1 / 4 + Y 3 3)) =
      (fun Y => (1 / 256 : ℝ) * (1 : ℝ)
        + (1 / 64 : ℝ) * Y 0 0 + (1 / 64 : ℝ) * Y 1 1 + (1 / 64 : ℝ) * Y 2 2 + (1 / 64 : ℝ) * Y 3 3
        + (1 / 16 : ℝ) * (Y 0 0 * Y 1 1) + (1 / 16 : ℝ) * (Y 0 0 * Y 2 2)
        + (1 / 16 : ℝ) * (Y 0 0 * Y 3 3) + (1 / 16 : ℝ) * (Y 1 1 * Y 2 2)
        + (1 / 16 : ℝ) * (Y 1 1 * Y 3 3) + (1 / 16 : ℝ) * (Y 2 2 * Y 3 3)
        + (1 / 4 : ℝ) * (Y 0 0 * Y 1 1 * Y 2 2) + (1 / 4 : ℝ) * (Y 0 0 * Y 1 1 * Y 3 3)
        + (1 / 4 : ℝ) * (Y 0 0 * Y 2 2 * Y 3 3) + (1 / 4 : ℝ) * (Y 1 1 * Y 2 2 * Y 3 3)
        + Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) := by
    funext Y; ring
  rw [hexp]
  simp only [avg_add, avg_smul, avg_one, h1 0, h1 1, h1 2, h1 3,
    h2_02, h2_03, h2_12, h2_13, h2_23, h3_013, h3_023, h3_123]
  ring

/-! ### Orbit-counting identities for `frobSq X`, `(frobSq X)^2`, and `frobSq (X * Xᵀ)` -/

private lemma card_perm_1 (a : Fin 4) :
    (Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = a)).card = 6 := by
  fin_cases a <;> decide

private lemma card_perm_2 (a b : Fin 4) (h : a ≠ b) :
    (Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = a ∧ σ 1 = b)).card = 2 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide

private lemma sum_perm_1 (g : Fin 4 → ℝ) :
    ∑ σ : Perm (Fin 4), g (σ 0) = 6 * ∑ a : Fin 4, g a := by
  have hpart : ∑ σ : Perm (Fin 4), g (σ 0) =
      ∑ a : Fin 4, ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = a), g (σ 0) := by
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Perm (Fin 4) => σ 0) (fun _ _ => Finset.mem_univ _)
      (fun σ => g (σ 0))).symm
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = a), g (σ 0) =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = a), g a :=
    Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  rw [hcongr, Finset.sum_const, card_perm_1 a, nsmul_eq_mul]; norm_num

private lemma sum_perm_2 (g : Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Perm (Fin 4), g (σ 0) (σ 1) =
      2 * ∑ a : Fin 4, ∑ b : Fin 4, if a ≠ b then g a b else 0 := by
  have hpart : ∑ σ : Perm (Fin 4), g (σ 0) (σ 1) =
      ∑ p : Fin 4 × Fin 4,
        ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4) => (σ 0, σ 1) = p), g (σ 0) (σ 1) := by
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Perm (Fin 4) => (σ 0, σ 1)) (fun _ _ => Finset.mem_univ _)
      (fun σ => g (σ 0) (σ 1))).symm
  rw [hpart, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    have hemp : Finset.univ.filter (fun σ : Perm (Fin 4) => (σ 0, σ 1) = (a, a)) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Prod.mk.injEq]
      intro ⟨h0, h1⟩
      have h01 : (0 : Fin 4) = 1 := σ.injective (h0.trans h1.symm)
      exact absurd h01 (by decide)
    rw [hemp]; simp
  · simp only [ne_eq, hab, not_false_eq_true, ↓reduceIte]
    have hflt : Finset.univ.filter (fun σ : Perm (Fin 4) => (σ 0, σ 1) = (a, b)) =
        Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = a ∧ σ 1 = b) := by
      ext σ; simp [Prod.mk.injEq]
    rw [hflt]
    have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = a ∧ σ 1 = b),
        g (σ 0) (σ 1) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Perm (Fin 4) => σ 0 = a ∧ σ 1 = b), g a b :=
      Finset.sum_congr rfl fun σ hσ => by
        have h := (Finset.mem_filter.mp hσ).2; rw [h.1, h.2]
    rw [hcongr, Finset.sum_const, card_perm_2 a b hab, nsmul_eq_mul]; norm_num

private lemma avg_sq_eq (X : Matrix (Fin 4) (Fin 4) ℝ) :
    avg X (fun Y => Y 0 0 ^ 2) = 72 * frobSq X := by
  simp only [avg, Finset.sum_add_distrib]
  have h1 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) ^ 2 = 36 * frobSq X := by
    have hin : ∀ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) ^ 2 =
        6 * ∑ j : Fin 4, X (σ 0) j ^ 2 := fun σ => sum_perm_1 (fun j => X (σ 0) j ^ 2)
    simp_rw [hin, ← Finset.mul_sum]
    rw [sum_perm_1 (fun i => ∑ j : Fin 4, X i j ^ 2)]
    unfold frobSq; ring
  have h2 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (τ 0) (σ 0) ^ 2 = 36 * frobSq X := by
    rw [Finset.sum_comm]; exact h1
  rw [h1, h2]; ring

private lemma avg_pow4_eq (X : Matrix (Fin 4) (Fin 4) ℝ) :
    avg X (fun Y => Y 0 0 ^ 4) = 72 * ∑ i : Fin 4, ∑ j : Fin 4, X i j ^ 4 := by
  simp only [avg, Finset.sum_add_distrib]
  have h1 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) ^ 4 =
      36 * ∑ i : Fin 4, ∑ j : Fin 4, X i j ^ 4 := by
    have hin : ∀ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) ^ 4 =
        6 * ∑ j : Fin 4, X (σ 0) j ^ 4 := fun σ => sum_perm_1 (fun j => X (σ 0) j ^ 4)
    simp_rw [hin, ← Finset.mul_sum]
    rw [sum_perm_1 (fun i => ∑ j : Fin 4, X i j ^ 4)]; ring
  have h2 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (τ 0) (σ 0) ^ 4 =
      36 * ∑ i : Fin 4, ∑ j : Fin 4, X i j ^ 4 := by
    rw [Finset.sum_comm]; exact h1
  rw [h1, h2]; ring

private lemma avg_same_line_sq_eq (X : Matrix (Fin 4) (Fin 4) ℝ) :
    avg X (fun Y => Y 0 0 ^ 2 * Y 0 1 ^ 2) =
      12 * ((∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j ^ 2 * X i l ^ 2 else 0) +
            (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0)) := by
  simp only [avg, Finset.sum_add_distrib]
  have h1 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) ^ 2 * X (σ 0) (τ 1) ^ 2 =
      12 * ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j ^ 2 * X i l ^ 2 else 0 := by
    have hin : ∀ σ : Perm (Fin 4),
        ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) ^ 2 * X (σ 0) (τ 1) ^ 2 =
        2 * ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X (σ 0) j ^ 2 * X (σ 0) l ^ 2 else 0 :=
      fun σ => sum_perm_2 (fun j l => X (σ 0) j ^ 2 * X (σ 0) l ^ 2)
    simp_rw [hin, ← Finset.mul_sum]
    rw [sum_perm_1 (fun i => ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j ^ 2 * X i l ^ 2 else 0)]
    ring
  have h2 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (τ 0) (σ 0) ^ 2 * X (τ 1) (σ 0) ^ 2 =
      12 * ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0 := by
    have hin : ∀ σ : Perm (Fin 4),
        ∑ τ : Perm (Fin 4), X (τ 0) (σ 0) ^ 2 * X (τ 1) (σ 0) ^ 2 =
        2 * ∑ i : Fin 4, ∑ k : Fin 4, if i ≠ k then X i (σ 0) ^ 2 * X k (σ 0) ^ 2 else 0 :=
      fun σ => sum_perm_2 (fun i k => X i (σ 0) ^ 2 * X k (σ 0) ^ 2)
    simp_rw [hin, ← Finset.mul_sum]
    rw [sum_perm_1 (fun j => ∑ i : Fin 4, ∑ k : Fin 4, if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0)]
    have hsw : ∑ j : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
        (if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0) =
        ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0 := by
      calc ∑ j : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4, (if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0)
          = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0) :=
            Finset.sum_comm
        _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, (if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]; ring
  rw [h1, h2]; ring

private lemma avg_disj_sq_eq (X : Matrix (Fin 4) (Fin 4) ℝ) :
    avg X (fun Y => Y 0 0 ^ 2 * Y 1 1 ^ 2) =
      8 * ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        if i ≠ k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0 := by
  simp only [avg, Finset.sum_add_distrib]
  have h1 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) ^ 2 * X (σ 1) (τ 1) ^ 2 =
      4 * ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        if i ≠ k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0 := by
    have hin : ∀ σ : Perm (Fin 4),
        ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) ^ 2 * X (σ 1) (τ 1) ^ 2 =
        2 * ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X (σ 0) j ^ 2 * X (σ 1) l ^ 2 else 0 :=
      fun σ => sum_perm_2 (fun j l => X (σ 0) j ^ 2 * X (σ 1) l ^ 2)
    simp_rw [hin, ← Finset.mul_sum]
    rw [sum_perm_2 (fun i k => ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0)]
    have hpush : ∀ i k : Fin 4,
        (if i ≠ k then ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0 else 0) =
        ∑ j : Fin 4, ∑ l : Fin 4, if i ≠ k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0 := by
      intro i k; by_cases hik : i ≠ k <;> simp [hik]
    simp_rw [hpush]; ring
  have h2 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4), X (τ 0) (σ 0) ^ 2 * X (τ 1) (σ 1) ^ 2 =
      4 * ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        if i ≠ k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0 := by
    rw [Finset.sum_comm]; exact h1
  rw [h1, h2]; ring

private lemma avg_rect_eq (X : Matrix (Fin 4) (Fin 4) ℝ) :
    avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 0 * Y 1 1) =
      8 * ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        if i ≠ k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0 := by
  simp only [avg, Finset.sum_add_distrib]
  have h1 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4),
      X (σ 0) (τ 0) * X (σ 0) (τ 1) * X (σ 1) (τ 0) * X (σ 1) (τ 1) =
      4 * ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        if i ≠ k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0 := by
    have hin : ∀ σ : Perm (Fin 4),
        ∑ τ : Perm (Fin 4), X (σ 0) (τ 0) * X (σ 0) (τ 1) * X (σ 1) (τ 0) * X (σ 1) (τ 1) =
        2 * ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X (σ 0) j * X (σ 0) l * X (σ 1) j * X (σ 1) l else 0 :=
      fun σ => sum_perm_2 (fun j l => X (σ 0) j * X (σ 0) l * X (σ 1) j * X (σ 1) l)
    simp_rw [hin, ← Finset.mul_sum]
    rw [sum_perm_2 (fun i k => ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j * X i l * X k j * X k l else 0)]
    have hpush : ∀ i k : Fin 4,
        (if i ≠ k then ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j * X i l * X k j * X k l else 0 else 0) =
        ∑ j : Fin 4, ∑ l : Fin 4, if i ≠ k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0 := by
      intro i k; by_cases hik : i ≠ k <;> simp [hik]
    simp_rw [hpush]; ring
  have h2 : ∑ σ : Perm (Fin 4), ∑ τ : Perm (Fin 4),
      X (τ 0) (σ 0) * X (τ 1) (σ 0) * X (τ 0) (σ 1) * X (τ 1) (σ 1) =
      4 * ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        if i ≠ k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0 := by
    rw [Finset.sum_comm]
    have hpt : ∀ τ σ : Perm (Fin 4),
        X (τ 0) (σ 0) * X (τ 1) (σ 0) * X (τ 0) (σ 1) * X (τ 1) (σ 1) =
        X (τ 0) (σ 0) * X (τ 0) (σ 1) * X (τ 1) (σ 0) * X (τ 1) (σ 1) := fun _ _ => by ring
    simp_rw [hpt]; exact h1
  rw [h1, h2]; ring

private lemma sum4_add (f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, (f i k j l + g i k j l)) =
    (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, f i k j l) +
    (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, g i k j l) := by
  simp only [Finset.sum_add_distrib]

private lemma frobSq_sq_eq_avg (X : Matrix (Fin 4) (Fin 4) ℝ) :
    frobSq X ^ 2 =
      (1 / 72 : ℝ) * avg X (fun Y => Y 0 0 ^ 4) +
      (1 / 12 : ℝ) * avg X (fun Y => Y 0 0 ^ 2 * Y 0 1 ^ 2) +
      (1 / 8 : ℝ) * avg X (fun Y => Y 0 0 ^ 2 * Y 1 1 ^ 2) := by
  rw [avg_pow4_eq, avg_same_line_sq_eq, avg_disj_sq_eq]
  have hLHS : frobSq X ^ 2 =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, X i j ^ 2 * X k l ^ 2 := by
    unfold frobSq
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hLHS]
  have hsplit : ∀ i k j l : Fin 4,
      X i j ^ 2 * X k l ^ 2 =
        (if i = k then (if j = l then X i j ^ 2 * X k l ^ 2 else 0) else 0) +
        (if i = k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0) +
        (if i ≠ k then (if j = l then X i j ^ 2 * X k l ^ 2 else 0) else 0) +
        (if i ≠ k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0) := by
    intro i k j l; by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
  have h4 : (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, X i j ^ 2 * X k l ^ 2) =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        ((if i = k then (if j = l then X i j ^ 2 * X k l ^ 2 else 0) else 0) +
         (if i = k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0) +
         (if i ≠ k then (if j = l then X i j ^ 2 * X k l ^ 2 else 0) else 0) +
         (if i ≠ k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => hsplit i k j l
  rw [h4, sum4_add, sum4_add, sum4_add]
  have hA : (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      if i = k then (if j = l then X i j ^ 2 * X k l ^ 2 else 0) else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4, X i j ^ 4 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk : (∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        if i = k then (if j = l then X i j ^ 2 * X k l ^ 2 else 0) else 0) =
        ∑ j : Fin 4, ∑ l : Fin 4, if j = l then X i j ^ 2 * X i l ^ 2 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro l _ hlj; simp [Ne.symm hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hB : (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      if i = k then (if j ≠ l then X i j ^ 2 * X k l ^ 2 else 0) else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j ^ 2 * X i l ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hC : (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      if i ≠ k then (if j = l then X i j ^ 2 * X k l ^ 2 else 0) else 0) =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => ?_
    by_cases hik : i ≠ k
    · simp only [if_pos hik]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp [hik]
  rw [hA, hB, hC]; ring

private lemma frobSq_XXT_eq_avg (X : Matrix (Fin 4) (Fin 4) ℝ) :
    frobSq (X * X.transpose) =
      (1 / 72 : ℝ) * avg X (fun Y => Y 0 0 ^ 4) +
      (1 / 12 : ℝ) * avg X (fun Y => Y 0 0 ^ 2 * Y 0 1 ^ 2) +
      (1 / 8 : ℝ) * avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 0 * Y 1 1) := by
  rw [avg_pow4_eq, avg_same_line_sq_eq, avg_rect_eq]
  have hLHS : frobSq (X * X.transpose) =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, X i j * X i l * X k j * X k l := by
    unfold frobSq
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hLHS]
  have hsplit : ∀ i k j l : Fin 4,
      X i j * X i l * X k j * X k l =
        (if i = k then (if j = l then X i j * X i l * X k j * X k l else 0) else 0) +
        (if i = k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0) +
        (if i ≠ k then (if j = l then X i j * X i l * X k j * X k l else 0) else 0) +
        (if i ≠ k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0) := by
    intro i k j l; by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
  have h4 : (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, X i j * X i l * X k j * X k l) =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        ((if i = k then (if j = l then X i j * X i l * X k j * X k l else 0) else 0) +
         (if i = k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0) +
         (if i ≠ k then (if j = l then X i j * X i l * X k j * X k l else 0) else 0) +
         (if i ≠ k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => hsplit i k j l
  rw [h4, sum4_add, sum4_add, sum4_add]
  have hA : (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      if i = k then (if j = l then X i j * X i l * X k j * X k l else 0) else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4, X i j ^ 4 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hk : (∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        if i = k then (if j = l then X i j * X i l * X k j * X k l else 0) else 0) =
        ∑ j : Fin 4, ∑ l : Fin 4, if j = l then X i j * X i l * X i j * X i l else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro l _ hlj; simp [Ne.symm hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hB : (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      if i = k then (if j ≠ l then X i j * X i l * X k j * X k l else 0) else 0) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, if j ≠ l then X i j ^ 2 * X i l ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      by_cases hjl : j ≠ l <;> simp [hjl]; ring
    · intro k _ hki; simp [Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hC : (∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
      if i ≠ k then (if j = l then X i j * X i l * X k j * X k l else 0) else 0) =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, if i ≠ k then X i j ^ 2 * X k j ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => ?_
    by_cases hik : i ≠ k
    · simp only [if_pos hik]
      rw [Finset.sum_eq_single j]
      · simp; ring
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp [hik]
  rw [hA, hB, hC]; ring

/-- Master reduction from our 3 degree-4 SOS inequalities (`IneqI`, `L1`, `L2`) to Gyires `n = 4` (`H1`). -/
private lemma gyires_n4_of_certs
    (hIneqI : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, IsDS M →
      M.permanent ≤ 3 / 32 + (5 / 64 : ℝ) * frobSq (M - J4) + (7 / 64 : ℝ) * frobSq (M - J4) ^ 2)
    (hL1 : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, IsDS A →
      3 / 32 + (1 / 1024 : ℝ) * frobSq (A - J4) +
        (15 / 256 : ℝ) * frobSq ((A - J4) * (A - J4).transpose) ≤ A.permanent)
    (hL2 : ∀ A : Matrix (Fin 4) (Fin 4) ℝ, IsDS A →
      15 / 256 + (1 / 8 : ℝ) * frobSq ((A - J4) * (A - J4).transpose) ≤ A.permanent) :
    OMA.R_minc_gyires_permanent_ratio_inequality_R1.H1 := by
  intro A hnn hrow hcol
  have hA : IsDS A := ⟨hnn, hrow, hcol⟩
  have hcoef : ((Nat.factorial 4 : ℝ) / ((4 : ℕ) : ℝ) ^ 4) = 3 / 32 := by
    norm_num [Nat.factorial]
  rw [hcoef]
  set X : Matrix (Fin 4) (Fin 4) ℝ := A - J4
  set s : ℝ := frobSq X
  set y : ℝ := frobSq (X * X.transpose)
  have hs0 : 0 ≤ s := frobSq_nonneg X
  have hy0 : 0 ≤ y := frobSq_nonneg (X * X.transpose)
  have hys : y ≤ s := frobSq_XXT_le_frobSq_X hA
  have hM1 : IsDS (A * A.transpose) := hA.mul hA.transpose
  have hM2 : IsDS (A.transpose * A) := hA.transpose.mul hA
  have hM1_sub : A * A.transpose - J4 = X * X.transpose := by
    have hJt : J4.transpose = J4 := by ext i j; rfl
    rw [mul_sub_J4 hA hA.transpose, Matrix.transpose_sub, hJt]
  have hM2_sub : A.transpose * A - J4 = X.transpose * X := by
    have hJt : J4.transpose = J4 := by ext i j; rfl
    rw [mul_sub_J4 hA.transpose hA, Matrix.transpose_sub, hJt]
  have hP1 : (A * A.transpose).permanent ≤ 3 / 32 + (5 / 64 : ℝ) * y + (7 / 64 : ℝ) * y ^ 2 := by
    have h := hIneqI (A * A.transpose) hM1
    simpa only [hM1_sub, y] using h
  have hP2 : (A.transpose * A).permanent ≤ 3 / 32 + (5 / 64 : ℝ) * y + (7 / 64 : ℝ) * y ^ 2 := by
    have h := hIneqI (A.transpose * A) hM2
    rw [hM2_sub, frobSq_mul_transpose_comm] at h
    exact h
  have hBM := two_per_sq_le_per_AAT_add_ATA A
  have hmain_gap :
      (3 / 32 : ℝ) * (3 / 32 + (5 / 64 : ℝ) * y + (7 / 64 : ℝ) * y ^ 2) ≤ A.permanent ^ 2 ∧
      (0 < s → (3 / 32 : ℝ) * (3 / 32 + (5 / 64 : ℝ) * y + (7 / 64 : ℝ) * y ^ 2) < A.permanent ^ 2) := by
    rcases le_total y (11 / 20 : ℝ) with hyl | hyu
    · have hl := hL1 A hA
      have hl_nn : 0 ≤ (3 / 32 : ℝ) + (1 / 1024 : ℝ) * s + (15 / 256 : ℝ) * y := by linarith
      have hsq : ((3 / 32 : ℝ) + (1 / 1024 : ℝ) * s + (15 / 256 : ℝ) * y) ^ 2 ≤ A.permanent ^ 2 :=
        pow_le_pow_left₀ hl_nn hl 2
      have hpoly : (3 / 32 : ℝ) * (3 / 32 + (5 / 64 : ℝ) * y + (7 / 64 : ℝ) * y ^ 2) +
          (1 / 8192 : ℝ) * s ≤ ((3 / 32 : ℝ) + (1 / 1024 : ℝ) * s + (15 / 256 : ℝ) * y) ^ 2 := by
        nlinarith [sq_nonneg (s - y), mul_nonneg hy0 (sub_nonneg.mpr hyl)]
      exact ⟨by linarith, fun hspos => by linarith⟩
    · have hl := hL2 A hA
      have hl_nn : 0 ≤ (15 / 256 : ℝ) + (1 / 8 : ℝ) * y := by linarith
      have hsq : ((15 / 256 : ℝ) + (1 / 8 : ℝ) * y) ^ 2 ≤ A.permanent ^ 2 :=
        pow_le_pow_left₀ hl_nn hl 2
      have hpoly : (3 / 32 : ℝ) * (3 / 32 + (5 / 64 : ℝ) * y + (7 / 64 : ℝ) * y ^ 2) +
          (1 / 4096 : ℝ) ≤ ((15 / 256 : ℝ) + (1 / 8 : ℝ) * y) ^ 2 := by
        nlinarith [sq_nonneg (y - 11 / 20)]
      exact ⟨by linarith, fun _ => by linarith⟩
  have hineq : 4 * A.permanent ^ 2 ≥
      (3 / 32 : ℝ) * ((A * A.transpose).permanent + (A.transpose * A).permanent +
        2 * (A * A).permanent) := by
    linarith [hmain_gap.1, hP1, hP2, hBM]
  refine ⟨hineq, ⟨?_, ?_⟩⟩
  · intro heq
    by_contra hne
    have hXne : X ≠ 0 := fun hz => hne (sub_eq_zero.mp hz)
    have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm (mt (frobSq_eq_zero_iff X).mp hXne))
    have hstrict := hmain_gap.2 hspos
    linarith [hP1, hP2, hBM]
  · intro hAJ
    have hAJ' : A = J4 := hAJ
    subst hAJ'
    have hJmul : J4 * J4 = J4 := by
      ext i j; simp [Matrix.mul_apply, J4_apply]
    have hJt : J4.transpose = J4 := by ext i j; rfl
    rw [hJt, hJmul, per_J4]; norm_num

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
    (k < 281474976710656) && (gid < 208) && (ri < 24) && (ci < 24) &&
    (applyPack ri ci tr k == BTree.getNat 8 gid ct) && l.valid ct && r.valid ct

private lemma BST.lookup_sound (X : Matrix (Fin 4) (Fin 4) ℝ) (ct : BTree Nat) :
    ∀ {t : BST} {m gid : Nat}, t.valid ct = true → t.lookup m = some gid →
      gid < 208 ∧ avg X (fun Y => evalPack Y m) = avg X (fun Y => evalPack Y (BTree.getNat 8 gid ct))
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
    have hgid : gid < 208 := (BST.lookup_sound 0 ct hv h).1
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
    BTree.isFull 8 t → xs.all (fun x => x.1 < 208) = true →
    BTree.getInt 8 255 (fromSparseSmall xs t) = BTree.getInt 8 255 t
  | [], _, _, _ => rfl
  | (gid, v) :: rest, t, ht, hxs => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hxs
    rw [fromSparseSmall, fromSparseSmall_getInt_255 rest (BTree.isFull_addAt 8 gid v ht) hxs.2,
        BTree.getInt_addAt 8 255 gid v ht (by norm_num) (by omega)]
    have hne : (255 : Nat) ≠ gid := by omega
    simp [hne]

private lemma fromSparse_getInt_255 : ∀ xs,
    xs.all (fun x => x.1 < 208) = true → BTree.getInt 8 255 (fromSparse xs) = 0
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


private lemma evalPack_2 (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    evalPack Y 2 = Y 0 0 ^ 2 := by
  change evalPack Y (pow8 (0 : Fin 16).val + pow8 (0 : Fin 16).val) = _
  rw [evalPack_add Y (fun p => Nat.lt_of_le_of_lt
      (digitsLe_add (digitsLe_pow8 0) (digitsLe_pow8 0) p) (by norm_num)),
    evalPack_pow8 Y 0]
  simp [cellVal, sq]

private lemma evalPack_4 (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    evalPack Y 4 = Y 0 0 ^ 4 := by
  change evalPack Y (2 + 2) = _
  have hd : digitsLe 2 2 = true := rfl
  rw [evalPack_add Y (fun p => Nat.lt_of_le_of_lt
      (digitsLe_add hd hd p) (by norm_num)), evalPack_2]
  ring

private lemma evalPack_18 (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    evalPack Y 18 = Y 0 0 ^ 2 * Y 0 1 ^ 2 := by
  have h1 : (16 : Nat) = pow8 (1 : Fin 16).val + pow8 (1 : Fin 16).val := rfl
  have e16 : evalPack Y 16 = Y 0 1 ^ 2 := by
    rw [h1, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
        (digitsLe_add (digitsLe_pow8 1) (digitsLe_pow8 1) p) (by norm_num)),
      evalPack_pow8 Y 1]
    simp [cellVal, sq]
  have h : (18 : Nat) = 2 + 16 := rfl
  have hd1 : digitsLe 2 2 = true := rfl
  have hd2 : digitsLe 2 16 = true := rfl
  rw [h, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
      (digitsLe_add hd1 hd2 p) (by norm_num)), evalPack_2, e16]

private lemma evalPack_65538 (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    evalPack Y 65538 = Y 0 0 ^ 2 * Y 1 1 ^ 2 := by
  have h1 : (65536 : Nat) = pow8 (5 : Fin 16).val + pow8 (5 : Fin 16).val := rfl
  have e65536 : evalPack Y 65536 = Y 1 1 ^ 2 := by
    rw [h1, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
        (digitsLe_add (digitsLe_pow8 5) (digitsLe_pow8 5) p) (by norm_num)),
      evalPack_pow8 Y 5]
    simp [cellVal, sq]
  have h : (65538 : Nat) = 2 + 65536 := rfl
  have hd1 : digitsLe 2 2 = true := rfl
  have hd2 : digitsLe 2 65536 = true := rfl
  rw [h, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
      (digitsLe_add hd1 hd2 p) (by norm_num)), evalPack_2, e65536]

private lemma evalPack_36873 (Y : Matrix (Fin 4) (Fin 4) ℝ) :
    evalPack Y 36873 = Y 0 0 * Y 0 1 * Y 1 0 * Y 1 1 := by
  have h1 : (9 : Nat) = pow8 (0 : Fin 16).val + pow8 (1 : Fin 16).val := rfl
  have e9 : evalPack Y 9 = Y 0 0 * Y 0 1 := by
    rw [h1, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
        (digitsLe_add (digitsLe_pow8 0) (digitsLe_pow8 1) p) (by norm_num)),
      evalPack_pow8 Y 0, evalPack_pow8 Y 1]; rfl
  have h2 : (4105 : Nat) = 9 + pow8 (4 : Fin 16).val := rfl
  have hd9 : digitsLe 1 9 = true := rfl
  have e4105 : evalPack Y 4105 = Y 0 0 * Y 0 1 * Y 1 0 := by
    rw [h2, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
        (digitsLe_add hd9 (digitsLe_pow8 4) p) (by norm_num)),
      e9, evalPack_pow8 Y 4]; rfl
  have h3 : (36873 : Nat) = 4105 + pow8 (5 : Fin 16).val := rfl
  have hd4105 : digitsLe 1 4105 = true := rfl
  rw [h3, evalPack_add Y (fun p => Nat.lt_of_le_of_lt
      (digitsLe_add hd4105 (digitsLe_pow8 5) p) (by norm_num)),
    e4105, evalPack_pow8 Y 5]; rfl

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
    (hlt : sp.all (fun x => x.1 < 208) = true) :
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
    (hlt : sp.all (fun x => x.1 < 208) = true) :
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
    (hlt : sp.all (fun x => x.1 < 208) = true) :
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


private def addHits (bst : BST) : List (Int × Nat) → BTree Int → BTree Int
  | [], t => t
  | (c, m) :: rest, t => addHits bst rest (addHit bst c m t)

private lemma isFull_addHits (bst : BST) : ∀ xs {t : BTree Int},
    BTree.isFull 8 t → BTree.isFull 8 (addHits bst xs t)
  | [], _, ht => ht
  | (c, m) :: rest, _, ht => isFull_addHits bst rest (isFull_addHit bst c m ht)

local instance (bst : BST) (xs : List (Int × Nat)) (t : BTree Int) [h : IsFull8 t] :
    IsFull8 (addHits bst xs t) :=
  ⟨isFull_addHits bst xs h.full⟩

private lemma addHits_miss_ge (bst : BST) (ct : BTree Nat) (hv : bst.valid ct = true) :
    ∀ xs {t : BTree Int}, BTree.isFull 8 t →
      BTree.getInt 8 255 t ≤ BTree.getInt 8 255 (addHits bst xs t)
  | [], _, _ => le_refl _
  | (c, m) :: rest, _, ht =>
    le_trans (addHit_miss_ge bst ct hv c m ht)
      (addHits_miss_ge bst ct hv rest (isFull_addHit bst c m ht))

private lemma addHits_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) :
    ∀ xs {t : BTree Int}, BTree.isFull 8 t →
      BTree.getInt 8 255 (addHits bst xs t) = BTree.getInt 8 255 t →
      (addHits bst xs t).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
        t.evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 +
          avg X (fun Y => evalPoly Y xs)
  | [], _, _, _ => by simp [addHits, evalPoly, avg_zero]
  | (c, m) :: rest, t, ht, hmiss => by
    simp only [addHits] at hmiss ⊢
    have m1 := addHit_miss_ge bst ct hv c m ht
    have m2 := addHits_miss_ge bst ct hv rest (isFull_addHit bst c m ht)
    have e1 : BTree.getInt 8 255 (addHit bst c m t) = BTree.getInt 8 255 t := by omega
    have e2 : BTree.getInt 8 255 (addHits bst rest (addHit bst c m t)) =
        BTree.getInt 8 255 (addHit bst c m t) := by omega
    rw [addHits_evalSum X bst ct hv rest (isFull_addHit bst c m ht) e2,
        addHit_evalSum X bst ct hv c m ht e1]
    simp only [evalPoly, avg_add, avg_smul]; ring

private lemma addHits_zero_evalSum (X : Matrix (Fin 4) (Fin 4) ℝ) (bst : BST) (ct : BTree Nat)
    (hv : bst.valid ct = true) (xs : List (Int × Nat))
    (hmiss : BTree.getInt 8 255 (addHits bst xs (BTree.zero 8)) = 0) :
    (addHits bst xs (BTree.zero 8)).evalSum
        (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g ct))) 0 1 =
      avg X (fun Y => evalPoly Y xs) := by
  have h := addHits_evalSum X bst ct hv xs (BTree.isFull_zero 8)
    (by rw [BTree.getInt_zero]; exact hmiss)
  simpa [BTree.evalSum_zero] using h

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


/-! ## Section 7: Shared canonical orbit table (208 orbits) and witness BST -/

private abbrev E : BST := .empty
private abbrev F : Bool := false
private abbrev T : Bool := true
private abbrev LP := List (Int × Nat)
private abbrev LS := List (Nat × Int)
private abbrev deg1 (xs : LP) : Prop := xs.all (fun x => digitsLe 1 x.2) = true
private abbrev deg2 (xs : LP) : Prop := xs.all (fun x => digitsLe 2 x.2) = true
private def canonTree : BTree Nat := (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1727650594816)) (.node (.leaf 70919575830528) (.leaf 4475492499456))) (.node (.node (.leaf 68853957120) (.leaf 9355514609664)) (.node (.leaf 48936857370624) (.leaf 0)))) (.node (.node (.node (.leaf 40200893890560) (.leaf 40209485922304)) (.node (.leaf 211106232532992) (.leaf 0))) (.node (.node (.leaf 9423158247424) (.leaf 629214806016)) (.node (.leaf 9431748182016) (.leaf 0))))) (.node (.node (.node (.node (.leaf 39591008534528) (.leaf 5034775412736)) (.node (.leaf 628141064192) (.leaf 39651272557056))) (.node (.node (.leaf 79173427134464) (.leaf 636730998784)) (.node (.leaf 79182017069056) (.leaf 0)))) (.node (.node (.node (.leaf 4964982194176) (.leaf 36834715369472)) (.node (.leaf 79783312490496) (.leaf 0))) (.node (.node (.leaf 70928163667968) (.leaf 628143161344)) (.node (.leaf 106112535756800) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 4406636445696) (.leaf 40150428024832)) (.node (.leaf 35803923218432) (.leaf 1169306944000))) (.node (.node (.leaf 110500918591488) (.leaf 35812513153024)) (.node (.leaf 75393855913984) (.leaf 0)))) (.node (.node (.node (.leaf 40140764348416) (.leaf 106103947919360)) (.node (.leaf 145685290680320) (.leaf 0))) (.node (.node (.leaf 9363028705280) (.leaf 39652348133376)) (.node (.leaf 5042291605504) (.leaf 0))))) (.node (.node (.node (.node (.leaf 140737488355328) (.leaf 75325138534400)) (.node (.leaf 4467976044544) (.leaf 627199705600))) (.node (.node (.leaf 44538810859520) (.leaf 35804996960256)) (.node (.leaf 44547400794112) (.leaf 0)))) (.node (.node (.node (.leaf 4956394356736) (.leaf 36353679032320)) (.node (.leaf 52785148067840) (.leaf 0))) (.node (.node (.leaf 1177894780928) (.leaf 4467978141696)) (.node (.leaf 36843303206912) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 70368744177664) (.leaf 43998718722048)) (.node (.leaf 36284959555584) (.leaf 35803923218944))) (.node (.node (.leaf 145135534866432) (.leaf 5507223912448)) (.node (.leaf 45088566673408) (.leaf 0)))) (.node (.node (.node (.leaf 43989055045632) (.leaf 9363030802432)) (.node (.leaf 149533581377536) (.leaf 0))) (.node (.node (.leaf 13211319402496) (.leaf 40133384470528)) (.node (.leaf 40157944217600) (.leaf 0))))) (.node (.node (.node (.node (.leaf 4956392259584) (.leaf 40141972307968)) (.node (.leaf 620624871424) (.leaf 206292910592))) (.node (.node (.leaf 17600775979008) (.leaf 5499707719680)) (.node (.leaf 17609365913600) (.leaf 0)))) (.node (.node (.node (.leaf 35743791579136) (.leaf 70988295307264)) (.node (.leaf 114357799223296) (.leaf 0))) (.node (.node (.leaf 36293547393024) (.leaf 620626968576)) (.node (.leaf 71477919481856) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 74766790688768) (.leaf 5515811749888)) (.node (.leaf 4957468098560) (.leaf 4467976045056))) (.node (.node (.leaf 75385265979392) (.leaf 1177896878080)) (.node (.leaf 13821204758528) (.leaf 0)))) (.node (.node (.node (.leaf 5025111736320) (.leaf 71469331644416)) (.node (.leaf 80264348827648) (.leaf 0))) (.node (.node (.leaf 4973572128768) (.leaf 5017731858432)) (.node (.leaf 109960826454016) (.leaf 0))))) (.node (.node (.node (.node (.leaf 79164837199872) (.leaf 13752487378944)) (.node (.leaf 35253226045952) (.leaf 137707651584))) (.node (.node (.leaf 9904194584576) (.leaf 1170380685312)) (.node (.leaf 9912784519168) (.leaf 0)))) (.node (.node (.node (.leaf 1100587466752) (.leaf 1238026420224)) (.node (.leaf 110509508526080) (.leaf 0))) (.node (.node (.leaf 9354440867840) (.leaf 4956528836608)) (.node (.leaf 40210557566976) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 35184372088832) (.leaf 1246614257664)) (.node (.leaf 40133250252800) (.leaf 5025113833984))) (.node (.node (.leaf 175921860444160) (.leaf 36293549490176)) (.node (.leaf 18150531792896) (.leaf 0)))) (.node (.node (.node (.leaf 74775380623360) (.leaf 9423160344576)) (.node (.leaf 180319906955264) (.leaf 0))) (.node (.node (.leaf 43997644980224) (.leaf 621698613248)) (.node (.leaf 13219909337088) (.leaf 0))))) (.node (.node (.node (.node (.leaf 8804682956800) (.leaf 1186484715520)) (.node (.leaf 1101661208576) (.leaf 35321945522688))) (.node (.node (.leaf 48387101556736) (.leaf 36286033297408)) (.node (.leaf 48395691491328) (.leaf 0)))) (.node (.node (.node (.leaf 39592082276352) (.leaf 2200099094528)) (.node (.leaf 145144124801024) (.leaf 0))) (.node (.node (.leaf 40141838090240) (.leaf 1101663305728)) (.node (.leaf 75326210179072) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 105553116266496) (.leaf 9364102447104)) (.node (.leaf 1169306943488) (.leaf 620624871936))) (.node (.node (.leaf 79714593013760) (.leaf 5026187575296)) (.node (.leaf 44607530336256) (.leaf 0)))) (.node (.node (.node (.leaf 9354438770688) (.leaf 75317622341632)) (.node (.leaf 114898965102592) (.leaf 0))) (.node (.node (.leaf 5033701670912) (.leaf 8866022555648)) (.node (.leaf 4982162063360) (.leaf 0))))) (.node (.node (.node (.node (.leaf 109951162777600) (.leaf 44538812956672)) (.node (.leaf 619551130112) (.leaf 146163368448))) (.node (.node (.leaf 13752485281792) (.leaf 5018671382528)) (.node (.leaf 13761075216384) (.leaf 0)))) (.node (.node (.node (.leaf 35735203741696) (.leaf 1719062757376)) (.node (.leaf 21998822490112) (.leaf 0))) (.node (.node (.leaf 40140766445568) (.leaf 628141326336)) (.node (.leaf 70996883144704) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 39582418599936) (.leaf 70936753602560)) (.node (.leaf 1650343280640) (.leaf 5017597641216))) (.node (.node (.leaf 114349209288704) (.leaf 1658933215232)) (.node (.leaf 14302241095680) (.leaf 0)))) (.node (.node (.node (.leaf 13202729467904) (.leaf 5033703768064)) (.node (.leaf 118747255799808) (.leaf 0))) (.node (.node (.leaf 40149354283008) (.leaf 9347058892800)) (.node (.leaf 9371618639872) (.leaf 0))))) (.node (.node (.node (.node (.leaf 550831652864) (.leaf 39660935970816)) (.node (.leaf 4949012381696) (.leaf 4475490402816))) (.node (.node (.leaf 75325136437248) (.leaf 1651417022464)) (.node (.leaf 75333726371840) (.leaf 0)))) (.node (.node (.node (.leaf 628138967040) (.leaf 40201969729536)) (.node (.leaf 83571473645568) (.leaf 0))) (.node (.node (.leaf 35812511055872) (.leaf 4949014478848)) (.node (.leaf 40691593904128) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 40132174413824) (.leaf 35821100990464)) (.node (.leaf 1109177401344) (.leaf 70437598134784))) (.node (.node (.leaf 109959752712192) (.leaf 1117767335936)) (.node (.leaf 9972914061312) (.leaf 0)))) (.node (.node (.node (.leaf 8813272891392) (.leaf 40683006066688)) (.node (.leaf 110569638068224) (.leaf 0))) (.node (.node (.leaf 74776454365184) (.leaf 4536695521280)) (.node (.leaf 79174500876288) (.leaf 0))))) (.node (.node (.node (.node (.leaf 75316546502656) (.leaf 9904196681728)) (.node (.leaf 137573433856) (.leaf 618626548224))) (.node (.node (.leaf 40209483825152) (.leaf 4958541840384)) (.node (.leaf 40218073759744) (.leaf 0)))) (.node (.node (.node (.leaf 619551129600) (.leaf 40141840187392)) (.node (.leaf 79723182948352) (.leaf 0))) (.node (.node (.leaf 5025113833472) (.leaf 35261818077184)) (.node (.leaf 36362266869760) (.leaf 0)))))))))
private def bstLLLL : BST := (.n 4160 4 16 13 F (.n 138 37 18 15 F (.n 32 12 18 4 F (.n 12 34 18 22 F (.n 5 33 18 18 F (.n 2 2 18 18 F (.n 1 1 18 18 F (.n 0 0 0 0 F E E) E) (.n 4 12 18 18 F (.n 3 5 18 18 F E E) E)) (.n 10 6 18 22 F (.n 9 3 18 16 F (.n 8 1 18 4 F E E) E) (.n 11 13 18 22 F E E))) (.n 19 35 18 22 F (.n 17 6 18 16 F (.n 16 2 18 4 F (.n 13 81 18 22 F E E) E) (.n 18 14 18 16 F E E)) (.n 26 35 18 16 F (.n 25 13 18 16 F (.n 24 5 18 4 F E E) E) (.n 27 83 18 16 F E E)))) (.n 75 36 18 21 F (.n 66 6 18 19 F (.n 41 81 18 16 F (.n 40 33 18 4 F (.n 33 34 18 16 F E E) E) (.n 65 3 18 13 F (.n 64 1 18 1 F E E) E)) (.n 73 7 18 9 F (.n 72 3 18 3 F (.n 67 13 18 19 F E E) E) (.n 74 15 18 21 F E E))) (.n 129 6 18 13 F (.n 82 37 18 17 F (.n 81 15 18 11 F (.n 80 6 18 5 F E E) E) (.n 128 2 18 1 F E E)) (.n 136 6 18 3 F (.n 131 35 18 19 F (.n 130 14 18 13 F E E) E) (.n 137 15 18 9 F E E))))) (.n 515 13 18 18 F (.n 201 36 18 9 F (.n 153 85 18 11 F (.n 145 37 18 9 F (.n 144 14 18 3 F (.n 139 85 18 21 F E E) E) (.n 152 35 18 5 F (.n 146 86 18 9 F E E) E)) (.n 194 35 18 13 F (.n 193 13 18 13 F (.n 192 5 18 1 F E E) E) (.n 200 13 18 3 F E E))) (.n 257 34 18 13 F (.n 209 85 18 9 F (.n 208 35 18 3 F (.n 202 85 18 15 F E E) E) (.n 256 12 18 1 F E E)) (.n 512 1 18 0 F (.n 265 84 18 9 F (.n 264 34 18 3 F E E) E) (.n 514 6 18 18 F E E)))) (.n 4099 13 22 18 T (.n 586 38 18 18 F (.n 578 15 18 18 F (.n 523 36 18 20 F (.n 522 15 18 20 F E E) E) (.n 579 36 18 18 F E E)) (.n 4097 3 16 18 T (.n 4096 1 4 18 F (.n 587 87 18 18 F E E) E) (.n 4098 6 22 18 T E E))) (.n 4112 9 22 22 F (.n 4106 17 22 22 F (.n 4105 8 22 22 F (.n 4104 4 16 16 F E E) E) (.n 4107 39 22 22 F E E)) (.n 4120 19 22 22 F (.n 4114 40 22 22 F (.n 4113 18 22 22 F E E) E) (.n 4121 41 22 22 F E E)))))) (.n 8321 49 22 19 F (.n 4682 100 22 18 F (.n 4226 40 22 19 F (.n 4170 43 22 21 F (.n 4163 39 22 19 F (.n 4162 17 22 19 F (.n 4161 8 22 19 F E E) E) (.n 4169 20 22 21 F (.n 4168 10 22 21 F E E) E)) (.n 4224 9 22 19 F (.n 4177 44 22 23 F (.n 4176 21 22 23 F E E) E) (.n 4225 18 22 19 F E E))) (.n 4617 20 22 20 F (.n 4609 8 22 18 F (.n 4233 44 22 21 F (.n 4232 21 22 21 F E E) E) (.n 4610 17 22 18 F E E)) (.n 4674 43 22 18 F (.n 4673 20 22 18 F (.n 4618 43 22 20 F E E) E) (.n 4681 47 22 18 F E E)))) (.n 8216 50 22 22 F (.n 8201 18 22 22 T (.n 8194 14 16 18 T (.n 8193 6 16 18 T (.n 8192 2 4 18 F E E) E) (.n 8200 9 16 16 F (.n 8195 35 22 18 T E E) E)) (.n 8208 23 16 16 F (.n 8203 90 22 22 T (.n 8202 40 22 22 T E E) E) (.n 8209 49 22 22 F E E))) (.n 8264 24 22 21 F (.n 8257 18 22 19 T (.n 8256 9 16 13 F (.n 8217 105 22 22 F E E) E) (.n 8258 40 22 19 T E E)) (.n 8273 108 22 23 F (.n 8272 52 22 23 F (.n 8265 51 22 21 F E E) E) (.n 8320 23 16 13 F E E))))) (.n 12360 54 22 21 F (.n 12288 5 4 18 F (.n 8713 51 22 20 F (.n 8704 9 16 12 F (.n 8329 108 22 21 F (.n 8328 52 22 21 F E E) E) (.n 8712 24 22 20 F (.n 8705 18 22 18 T E E) E)) (.n 8776 53 22 18 F (.n 8769 51 22 18 F (.n 8768 24 22 18 F E E) E) (.n 8777 111 22 18 F E E))) (.n 12298 91 22 22 T (.n 12296 19 16 16 F (.n 12290 35 16 18 T (.n 12289 13 16 18 T E E) E) (.n 12297 41 22 22 T E E)) (.n 12352 19 16 13 F (.n 12305 105 22 22 T (.n 12304 50 16 16 F E E) E) (.n 12353 41 22 19 T E E)))) (.n 32772 42 22 16 F (.n 16393 92 22 22 T (.n 16385 34 16 18 T (.n 16384 12 4 18 F (.n 12361 114 22 21 F E E) E) (.n 16392 42 16 16 F E E)) (.n 32770 9 22 16 F (.n 32769 4 16 22 F (.n 32768 1 4 4 F E E) E) (.n 32771 19 22 16 F E E))) (.n 32779 41 22 16 F (.n 32777 8 22 16 F (.n 32776 3 16 4 T (.n 32773 93 22 16 F E E) E) (.n 32778 18 22 16 F E E)) (.n 32786 40 22 16 F (.n 32785 17 22 16 F (.n 32784 6 22 4 T E E) E) (.n 32787 91 22 16 F E E)))))))
private def bstLLLR : BST := (.n 65601 24 22 11 F (.n 36944 56 22 17 F (.n 33024 42 22 5 F (.n 32842 44 22 17 F (.n 32833 10 22 11 F (.n 32800 34 22 4 T (.n 32794 90 22 16 F (.n 32793 39 22 16 F E E) E) (.n 32832 4 16 3 F (.n 32801 89 22 16 F E E) E)) (.n 32840 8 22 5 F (.n 32835 45 22 17 F (.n 32834 21 22 17 F E E) E) (.n 32841 20 22 11 F E E))) (.n 32897 21 22 11 F (.n 32850 95 22 17 F (.n 32849 43 22 11 F (.n 32848 17 22 5 F E E) E) (.n 32896 9 22 5 F E E)) (.n 32904 18 22 5 F (.n 32899 99 22 17 F (.n 32898 46 22 11 F E E) E) (.n 32905 44 22 11 F E E)))) (.n 36881 55 22 16 F (.n 36872 8 16 16 F (.n 36865 8 16 22 F (.n 36864 3 4 16 F (.n 33025 97 22 11 F E E) E) (.n 36867 41 16 22 T (.n 36866 18 16 22 T E E) E)) (.n 36875 118 22 22 F (.n 36874 55 22 22 F (.n 36873 25 16 16 F E E) E) (.n 36880 18 16 16 T E E))) (.n 36929 26 16 21 F (.n 36889 118 22 16 F (.n 36888 41 16 16 T (.n 36882 119 22 16 F E E) E) (.n 36928 10 16 9 F E E)) (.n 36937 57 22 17 F (.n 36936 26 16 11 F (.n 36930 56 22 23 F E E) E) (.n 36938 121 22 23 F E E))))) (.n 45057 39 16 22 F (.n 40969 55 16 22 F (.n 40960 6 4 22 F (.n 36993 58 22 23 F (.n 36992 24 16 9 F (.n 36945 121 22 17 F E E) E) (.n 37001 123 22 17 F (.n 37000 58 22 17 F E E) E)) (.n 40963 91 16 22 T (.n 40962 40 16 22 T (.n 40961 17 16 22 F E E) E) (.n 40968 18 16 16 F E E))) (.n 41025 56 16 21 F (.n 40977 130 16 16 F (.n 40976 49 16 16 F (.n 40970 119 16 22 T E E) E) (.n 41024 21 16 15 F E E)) (.n 41033 132 22 23 F (.n 41032 58 16 11 F (.n 41026 131 16 21 F E E) E) (.n 45056 13 4 22 F E E)))) (.n 65544 6 16 4 T (.n 49153 89 16 22 F (.n 45065 118 16 22 F (.n 45064 41 16 16 F (.n 45058 90 16 22 T E E) E) (.n 49152 34 4 22 F E E)) (.n 65538 23 16 22 F (.n 65537 9 16 22 F (.n 65536 2 4 4 F E E) E) (.n 65539 50 22 16 F E E))) (.n 65553 40 22 16 T (.n 65547 105 22 16 F (.n 65546 49 22 16 F (.n 65545 18 22 16 T E E) E) (.n 65552 14 16 4 T E E)) (.n 65561 90 22 16 T (.n 65560 35 22 4 T (.n 65554 104 22 16 F E E) E) (.n 65600 9 16 3 F E E)))))) (.n 98320 35 16 4 T (.n 69696 21 16 9 F (.n 65673 108 22 11 F (.n 65617 107 22 11 F (.n 65609 51 22 11 F (.n 65608 18 22 5 T (.n 65602 52 22 17 F E E) E) (.n 65616 40 22 5 T (.n 65610 108 22 17 F E E) E)) (.n 65666 110 22 11 F (.n 65665 52 22 11 F (.n 65664 23 16 3 F E E) E) (.n 65672 49 22 5 F E E))) (.n 69640 17 16 16 F (.n 69634 49 16 22 F (.n 69633 18 16 22 F (.n 69632 6 4 16 F E E) E) (.n 69635 105 16 22 T E E)) (.n 69648 40 16 16 T (.n 69642 130 16 22 F (.n 69641 55 16 16 F E E) E) (.n 69649 119 16 16 T E E)))) (.n 73793 122 16 21 F (.n 73729 40 16 22 F (.n 69705 132 22 17 F (.n 69704 56 16 11 F (.n 69697 58 16 21 F E E) E) (.n 73728 14 4 16 F E E)) (.n 73737 119 16 16 F (.n 73736 40 16 16 F (.n 73730 104 16 22 F E E) E) (.n 73792 46 16 9 F E E))) (.n 98306 50 16 22 F (.n 98304 5 4 4 F (.n 77825 90 16 22 F (.n 77824 35 4 22 F E E) E) (.n 98305 19 16 22 F E E)) (.n 98313 41 22 16 T (.n 98312 13 16 4 T (.n 98307 113 16 22 F E E) E) (.n 98314 105 22 16 T E E))))) (.n 262145 4 16 19 F (.n 102408 39 16 16 F (.n 98432 50 16 3 F (.n 98369 54 22 11 F (.n 98368 19 16 3 F (.n 98321 91 22 16 T E E) E) (.n 98377 114 22 11 F (.n 98376 41 22 5 T E E) E)) (.n 102401 41 16 22 F (.n 102400 13 4 16 F (.n 98433 115 22 11 F E E) E) (.n 102402 105 16 22 F E E))) (.n 131073 42 16 22 F (.n 106497 91 16 22 F (.n 106496 35 4 16 F (.n 102409 118 16 16 F E E) E) (.n 131072 12 4 4 F E E)) (.n 163840 33 4 4 F (.n 131081 92 22 16 T (.n 131080 34 16 4 T E E) E) (.n 163841 93 16 22 F E E)))) (.n 262162 46 22 9 F (.n 262153 10 22 9 F (.n 262148 42 22 13 F (.n 262147 19 22 13 F (.n 262146 9 22 13 F E E) E) (.n 262152 4 16 5 F E E)) (.n 262160 9 22 3 F (.n 262155 45 22 15 F (.n 262154 21 22 15 F E E) E) (.n 262161 21 22 9 F E E))) (.n 262210 18 22 13 F (.n 262208 3 16 1 T (.n 262169 45 22 9 F (.n 262168 19 22 3 F E E) E) (.n 262209 8 22 13 F E E)) (.n 262217 20 22 9 F (.n 262216 8 22 3 F (.n 262211 41 22 13 F E E) E) (.n 262218 44 22 15 F E E)))))))
private def bstLLL : BST := .n 32792 13 22 4 T bstLLLL bstLLLR
private def bstLLRL : BST := (.n 299080 57 16 9 F (.n 270409 132 22 21 F (.n 266306 55 22 19 F (.n 266248 10 16 11 F (.n 262281 43 22 9 F (.n 262273 17 22 13 F (.n 262272 6 22 1 T (.n 262225 44 22 9 F E E) E) (.n 262280 17 22 3 F (.n 262274 40 22 13 F E E) E)) (.n 266242 18 16 19 T (.n 266241 8 16 19 F (.n 266240 3 4 13 F E E) E) (.n 266243 41 16 19 T E E))) (.n 266258 122 22 21 F (.n 266256 24 16 11 F (.n 266250 56 22 21 F (.n 266249 26 16 23 F E E) E) (.n 266257 58 22 21 F E E)) (.n 266304 8 16 13 F (.n 266265 124 22 21 F (.n 266264 54 16 11 F E E) E) (.n 266305 25 16 13 F E E)))) (.n 270337 17 16 19 F (.n 266368 18 16 13 T (.n 266314 121 22 21 F (.n 266313 57 22 15 F (.n 266312 26 16 9 F E E) E) (.n 266321 123 22 15 F (.n 266320 58 22 15 F E E) E)) (.n 266377 121 22 15 F (.n 266376 56 22 15 F (.n 266369 55 22 13 F E E) E) (.n 270336 6 4 19 F E E))) (.n 270352 52 16 17 F (.n 270345 56 16 23 F (.n 270344 21 16 17 F (.n 270338 40 16 19 T E E) E) (.n 270346 131 16 23 F E E)) (.n 270401 55 16 19 F (.n 270400 18 16 13 F (.n 270353 133 16 17 F E E) E) (.n 270408 58 16 9 F E E))))) (.n 294979 124 22 9 F (.n 294922 58 22 11 F (.n 294913 10 16 21 F (.n 274440 45 16 17 F (.n 274433 39 16 19 F (.n 274432 13 4 19 F E E) E) (.n 294912 3 4 3 F (.n 274441 120 16 23 F E E) E)) (.n 294920 8 16 5 F (.n 294915 54 16 21 F (.n 294914 24 16 21 F E E) E) (.n 294921 26 16 17 F E E))) (.n 294936 41 16 5 T (.n 294929 56 22 11 F (.n 294928 18 16 5 T (.n 294923 124 22 11 F E E) E) (.n 294930 122 22 11 F E E)) (.n 294977 26 16 15 F (.n 294976 8 16 3 F (.n 294937 120 22 11 F E E) E) (.n 294978 58 22 9 F E E)))) (.n 299008 7 4 9 F (.n 294993 121 22 11 F (.n 294986 123 22 9 F (.n 294985 57 22 9 F (.n 294984 25 16 3 F E E) E) (.n 294992 55 22 5 F E E)) (.n 295048 55 22 3 F (.n 295041 56 22 9 F (.n 295040 18 16 3 T E E) E) (.n 295049 121 22 9 F E E))) (.n 299018 132 16 23 F (.n 299016 20 16 11 F (.n 299010 51 16 21 F (.n 299009 20 16 21 F E E) E) (.n 299017 57 16 17 F E E)) (.n 299072 20 16 9 F (.n 299025 132 16 17 F (.n 299024 51 16 11 F E E) E) (.n 299073 57 16 15 F E E)))))) (.n 524305 52 22 9 F (.n 331777 44 16 23 F (.n 327689 56 16 17 F (.n 303113 121 16 23 F (.n 303105 43 16 21 F (.n 303104 15 4 21 F (.n 299081 138 16 9 F E E) E) (.n 303112 44 16 17 F (.n 303106 107 16 21 F E E) E)) (.n 327682 52 16 23 F (.n 327681 21 16 23 F (.n 327680 6 4 5 F E E) E) (.n 327688 17 16 5 F E E))) (.n 327745 58 16 15 F (.n 327697 131 16 17 F (.n 327696 40 16 5 T (.n 327690 133 16 23 F E E) E) (.n 327744 18 16 3 F E E)) (.n 327753 132 22 11 F (.n 327752 55 16 5 F (.n 327746 134 16 21 F E E) E) (.n 331776 15 4 11 F E E)))) (.n 360513 124 16 15 F (.n 360448 13 4 5 F (.n 335872 37 4 17 F (.n 331785 121 16 17 F (.n 331784 43 16 11 F E E) E) (.n 335873 95 16 23 F E E)) (.n 360457 120 16 17 F (.n 360456 39 16 5 F (.n 360449 45 16 23 F E E) E) (.n 360512 41 16 3 F E E))) (.n 524296 9 16 5 F (.n 524290 23 16 19 F (.n 524289 9 16 19 F (.n 524288 2 4 1 F E E) E) (.n 524291 50 22 13 F E E)) (.n 524299 109 22 15 F (.n 524298 52 22 15 F (.n 524297 24 22 9 F E E) E) (.n 524304 23 16 5 F E E))))) (.n 528394 133 22 15 F (.n 524369 108 22 9 F (.n 524354 49 22 13 F (.n 524313 109 22 9 F (.n 524312 50 22 3 F (.n 524306 110 22 9 F E E) E) (.n 524353 18 22 13 T (.n 524352 6 16 1 T E E) E)) (.n 524362 108 22 15 F (.n 524361 51 22 9 F (.n 524360 18 22 3 T E E) E) (.n 524368 49 22 3 F E E))) (.n 528384 6 4 13 F (.n 524424 40 22 3 T (.n 524417 40 22 13 T (.n 524416 14 16 1 T E E) E) (.n 524425 107 22 9 F E E)) (.n 528392 21 16 11 F (.n 528386 49 16 19 F (.n 528385 18 16 19 F E E) E) (.n 528393 58 16 23 F E E)))) (.n 532489 122 16 23 F (.n 528456 56 16 9 F (.n 528448 17 16 13 F (.n 528401 134 16 17 F (.n 528400 52 16 11 F E E) E) (.n 528449 55 16 13 F E E)) (.n 532481 40 16 19 F (.n 532480 14 4 13 F (.n 528457 132 22 15 F E E) E) (.n 532488 46 16 11 F E E))) (.n 557064 18 16 5 F (.n 557058 52 16 21 F (.n 557057 21 16 21 F (.n 557056 6 4 3 F E E) E) (.n 557059 115 16 21 F E E)) (.n 557072 49 16 5 F (.n 557066 134 16 23 F (.n 557065 58 16 17 F E E) E) (.n 557073 133 22 9 F E E)))))))
private def bstLLRR : BST := (.n 16781449 141 21 21 F (.n 1081345 97 16 21 F (.n 786441 54 22 9 F (.n 589825 46 16 21 F (.n 561152 15 4 9 F (.n 557129 132 22 9 F (.n 557128 55 16 3 F (.n 557121 56 16 15 F E E) E) (.n 557185 131 16 15 F (.n 557184 40 16 3 T E E) E)) (.n 561161 123 16 17 F (.n 561160 44 16 11 F (.n 561153 44 16 21 F E E) E) (.n 589824 14 4 3 F E E))) (.n 622593 99 16 23 F (.n 589833 122 16 17 F (.n 589832 40 16 5 F (.n 589826 110 16 21 F E E) E) (.n 622592 35 4 5 F E E)) (.n 786434 50 16 19 F (.n 786433 19 16 19 F (.n 786432 5 4 1 F E E) E) (.n 786440 19 16 5 F E E)))) (.n 790537 124 16 23 F (.n 786504 41 22 3 T (.n 786449 115 22 9 F (.n 786448 50 16 5 F (.n 786442 115 22 15 F E E) E) (.n 786497 41 22 13 T (.n 786496 13 16 1 T E E) E)) (.n 790529 41 16 19 F (.n 790528 13 4 13 F (.n 786505 114 22 9 F E E) E) (.n 790536 45 16 11 F E E))) (.n 1048576 12 4 1 F (.n 819208 41 16 5 F (.n 819201 45 16 21 F (.n 819200 13 4 3 F E E) E) (.n 819209 124 16 17 F E E)) (.n 1048585 117 22 9 F (.n 1048584 42 16 5 F (.n 1048577 42 16 19 F E E) E) (.n 1081344 34 4 3 F E E))))) (.n 16781313 7 9 18 T (.n 16777280 4 13 13 F (.n 16777226 17 19 22 F (.n 16777218 6 19 18 T (.n 16777217 3 13 18 T (.n 16777216 1 1 18 F E E) E) (.n 16777225 8 19 22 F (.n 16777224 4 13 16 F E E) E)) (.n 16777233 18 19 22 F (.n 16777232 9 19 22 F (.n 16777227 39 19 22 F E E) E) (.n 16777234 40 19 22 F E E))) (.n 16777289 20 19 21 F (.n 16777283 39 19 19 F (.n 16777282 17 19 19 F (.n 16777281 8 19 19 F E E) E) (.n 16777288 10 19 21 F E E)) (.n 16777346 40 19 19 F (.n 16777345 18 19 19 F (.n 16777344 9 19 19 F E E) E) (.n 16781312 3 3 18 T E E)))) (.n 16781337 114 21 22 T (.n 16781322 43 21 22 T (.n 16781320 10 21 22 T (.n 16781315 36 21 18 T (.n 16781314 15 21 18 T E E) E) (.n 16781321 20 21 22 T E E)) (.n 16781329 51 21 22 T (.n 16781328 24 21 22 T (.n 16781323 94 21 22 T E E) E) (.n 16781336 54 21 22 T E E))) (.n 16781392 62 21 23 F (.n 16781384 28 21 21 F (.n 16781377 20 21 19 T (.n 16781376 10 21 19 T E E) E) (.n 16781385 61 21 21 F E E)) (.n 16781441 51 21 19 T (.n 16781440 24 21 19 T (.n 16781393 141 21 23 F E E) E) (.n 16781448 62 21 21 F E E)))))) (.n 16810058 149 23 23 F (.n 16789504 13 5 18 T (.n 16785410 37 17 18 T (.n 16781889 61 21 18 F (.n 16781832 28 21 20 F (.n 16781825 20 21 18 T (.n 16781824 10 21 18 T E E) E) (.n 16781888 28 21 18 F (.n 16781833 61 21 20 F E E) E)) (.n 16785408 6 5 18 T (.n 16781897 144 21 18 F (.n 16781896 63 21 18 F E E) E) (.n 16785409 15 11 18 T E E))) (.n 16785425 108 23 22 T (.n 16785418 95 23 22 T (.n 16785417 44 23 22 T (.n 16785416 21 23 22 T E E) E) (.n 16785424 52 23 22 T E E)) (.n 16785480 62 23 21 T (.n 16785473 44 23 19 T (.n 16785472 21 23 19 T E E) E) (.n 16785481 141 23 21 T E E)))) (.n 16809994 56 23 22 T (.n 16809985 10 11 22 T (.n 16789513 96 23 22 T (.n 16789512 45 23 22 T (.n 16789505 36 11 18 T E E) E) (.n 16809984 4 3 16 F E E)) (.n 16809992 10 9 16 T (.n 16809987 45 17 22 T (.n 16809986 21 17 22 T E E) E) (.n 16809993 26 21 16 T E E))) (.n 16810049 29 23 23 F (.n 16810002 131 21 16 T (.n 16810001 56 21 16 T (.n 16810000 21 15 16 T E E) E) (.n 16810048 11 9 9 F E E)) (.n 16810056 29 21 17 F (.n 16810051 148 23 23 F (.n 16810050 64 23 23 F E E) E) (.n 16810057 65 21 17 F E E))))) (.n 16842753 24 11 22 T (.n 16814096 58 11 16 T (.n 16810121 151 21 17 F (.n 16810112 30 21 17 F (.n 16810065 149 21 17 F (.n 16810064 64 21 17 F E E) E) (.n 16810120 66 21 17 F (.n 16810113 66 23 23 F E E) E)) (.n 16814088 26 11 16 T (.n 16814081 20 11 22 T (.n 16814080 8 5 22 F E E) E) (.n 16814089 57 17 22 T E E))) (.n 16814153 159 23 23 F (.n 16814145 65 17 21 T (.n 16814144 29 17 21 F (.n 16814097 132 23 22 T E E) E) (.n 16814152 70 23 23 F E E)) (.n 16818178 95 17 22 T (.n 16818177 43 11 22 T (.n 16818176 17 5 22 F E E) E) (.n 16842752 9 5 22 F E E)))) (.n 16842824 66 21 17 T (.n 16842768 46 9 16 T (.n 16842761 58 21 16 T (.n 16842760 21 9 16 T (.n 16842754 52 17 22 T E E) E) (.n 16842762 133 17 22 T E E)) (.n 16842817 71 17 21 F (.n 16842816 30 11 15 F (.n 16842769 122 21 16 T E E) E) (.n 16842818 167 17 21 F E E))) (.n 16846857 132 17 22 T (.n 16846849 51 11 22 T (.n 16846848 18 5 22 F (.n 16842825 161 21 17 T E E) E) (.n 16846856 56 11 16 T E E)) (.n 16875584 67 11 15 F (.n 16850945 107 11 22 T (.n 16850944 40 5 22 F E E) E) (.n 16875585 163 17 21 F E E)))))))
private def bstLLR : BST := .n 557120 17 16 3 F bstLLRL bstLLRR
private def bstLL : BST := .n 262224 18 22 3 F bstLLL bstLLR
private def bstLRLL : BST := (.n 33554560 23 13 13 F (.n 17072192 29 11 15 F (.n 17039489 56 21 13 T (.n 17039385 152 23 21 F (.n 17039370 64 23 21 F (.n 17039363 45 17 19 T (.n 17039362 21 17 19 T (.n 17039361 10 11 19 T E E) E) (.n 17039369 29 23 21 F (.n 17039368 11 9 11 F E E) E)) (.n 17039378 150 23 21 F (.n 17039377 66 23 21 F (.n 17039376 30 21 15 F E E) E) (.n 17039384 67 21 15 F E E))) (.n 17039433 65 21 15 F (.n 17039426 56 23 19 T (.n 17039425 26 21 13 T (.n 17039424 10 9 13 T E E) E) (.n 17039432 29 21 15 F E E)) (.n 17039441 151 21 15 F (.n 17039440 66 21 15 F (.n 17039434 149 23 21 F E E) E) (.n 17039488 21 15 13 T E E)))) (.n 17043528 70 23 21 F (.n 17043465 65 17 23 T (.n 17043456 8 5 19 F (.n 17039497 149 21 15 F (.n 17039496 64 21 15 F E E) E) (.n 17043464 29 17 23 F (.n 17043457 20 11 19 T E E) E)) (.n 17043520 26 11 13 T (.n 17043473 161 23 21 F (.n 17043472 71 23 21 F E E) E) (.n 17043521 57 17 19 T E E))) (.n 17072131 142 17 21 T (.n 17072129 28 11 21 F (.n 17072128 10 5 21 F (.n 17043529 159 23 21 F E E) E) (.n 17072130 62 17 21 T E E)) (.n 17072144 66 11 17 T (.n 17072137 70 17 23 F (.n 17072136 29 11 17 F E E) E) (.n 17072145 175 17 23 F E E))))) (.n 17334272 21 5 21 F (.n 17301505 24 11 19 T (.n 17104897 62 11 23 F (.n 17072201 178 23 21 F (.n 17072200 75 17 21 F (.n 17072193 70 17 21 F E E) E) (.n 17104896 21 5 23 F (.n 17076224 20 5 21 F E E) E)) (.n 17137665 142 11 23 F (.n 17137664 45 5 23 F (.n 17104898 146 17 23 F E E) E) (.n 17301504 9 5 19 F E E))) (.n 17301521 169 23 21 F (.n 17301513 71 17 23 F (.n 17301512 30 11 17 F (.n 17301506 52 17 19 T E E) E) (.n 17301520 73 17 23 F E E)) (.n 17301576 66 21 15 T (.n 17301569 58 21 13 T (.n 17301568 21 9 13 T E E) E) (.n 17301577 161 21 15 T E E)))) (.n 33554449 49 19 22 F (.n 33554440 9 13 16 F (.n 33554434 14 13 18 T (.n 33554433 6 13 18 T (.n 33554432 2 1 18 F E E) E) (.n 33554435 35 19 18 T E E)) (.n 33554443 90 19 22 T (.n 33554442 40 19 22 T (.n 33554441 18 19 22 T E E) E) (.n 33554448 23 13 16 F E E))) (.n 33554498 40 19 19 T (.n 33554496 9 13 13 F (.n 33554457 105 19 22 F (.n 33554456 50 19 22 F E E) E) (.n 33554497 18 19 19 T E E)) (.n 33554512 52 19 23 F (.n 33554505 51 19 21 F (.n 33554504 24 19 21 F E E) E) (.n 33554513 108 19 23 F E E)))))) (.n 33587329 170 21 17 F (.n 33558593 44 21 19 T (.n 33555017 111 19 18 F (.n 33554952 24 19 20 F (.n 33554569 108 19 21 F (.n 33554568 52 19 21 F (.n 33554561 49 19 19 F E E) E) (.n 33554945 18 19 18 T (.n 33554944 9 13 12 F E E) E)) (.n 33555009 51 19 18 F (.n 33555008 24 19 18 F (.n 33554953 51 19 20 F E E) E) (.n 33555016 53 19 18 F E E))) (.n 33558537 44 21 22 T (.n 33558530 37 15 18 T (.n 33558529 15 9 18 T (.n 33558528 6 3 18 T E E) E) (.n 33558536 21 21 22 T E E)) (.n 33558545 108 21 22 T (.n 33558544 52 21 22 T (.n 33558538 95 21 22 T E E) E) (.n 33558592 21 21 19 T E E)))) (.n 33587208 24 9 16 T (.n 33562633 98 21 22 T (.n 33562624 14 3 18 T (.n 33558601 141 21 21 T (.n 33558600 62 21 21 T E E) E) (.n 33562632 46 21 22 T (.n 33562625 37 9 18 T E E) E)) (.n 33587202 46 11 22 T (.n 33587201 21 11 22 T (.n 33587200 9 3 16 F E E) E) (.n 33587203 99 17 22 T E E))) (.n 33587264 30 9 9 F (.n 33587216 52 15 16 T (.n 33587210 122 23 22 T (.n 33587209 58 23 22 T E E) E) (.n 33587217 133 15 16 T E E)) (.n 33587273 161 23 23 T (.n 33587272 71 15 11 F (.n 33587265 66 23 23 T E E) E) (.n 33587328 73 15 11 F E E))))) (.n 33816641 58 23 19 T (.n 33652737 115 11 22 T (.n 33619969 52 11 22 T (.n 33591304 58 17 22 T (.n 33591297 44 11 22 T (.n 33591296 18 5 22 T E E) E) (.n 33619968 23 3 16 F (.n 33591305 123 17 22 T E E) E)) (.n 33619977 134 15 16 T (.n 33619976 52 9 16 T (.n 33619970 110 11 22 T E E) E) (.n 33652736 50 5 22 F E E))) (.n 33816585 66 23 21 T (.n 33816578 46 11 19 T (.n 33816577 21 11 19 T (.n 33816576 9 3 13 F E E) E) (.n 33816584 30 9 11 F E E)) (.n 33816593 170 21 15 F (.n 33816592 73 15 9 F (.n 33816586 150 23 21 T E E) E) (.n 33816640 24 9 13 T E E)))) (.n 33849353 162 17 23 T (.n 33820680 66 17 23 T (.n 33820672 18 5 19 T (.n 33816649 161 23 21 T (.n 33816648 71 15 9 F E E) E) (.n 33820673 44 11 19 T E E)) (.n 33849345 62 11 21 T (.n 33849344 24 5 21 F (.n 33820681 151 17 23 T E E) E) (.n 33849352 71 9 11 F E E))) (.n 34111488 52 5 21 F (.n 34078728 73 9 11 F (.n 34078721 52 11 19 T (.n 34078720 23 3 13 F E E) E) (.n 34078729 169 23 21 T E E)) (.n 50331649 13 13 18 T (.n 50331648 5 1 18 F (.n 34111489 146 11 21 F E E) E) (.n 50331650 35 13 18 T E E)))))))
private def bstLRLR : BST := (.n 134250512 15 21 4 T (.n 134221825 10 9 22 T (.n 134217731 19 19 16 F (.n 50335752 45 21 22 T (.n 50331713 41 19 19 T (.n 50331664 50 13 16 F (.n 50331658 91 19 22 T (.n 50331657 41 19 22 T E E) E) (.n 50331712 19 13 13 F (.n 50331665 105 19 22 T E E) E)) (.n 50335744 13 3 18 T (.n 50331721 114 19 21 F (.n 50331720 54 19 21 F E E) E) (.n 50335745 36 9 18 T E E))) (.n 67108873 92 19 22 T (.n 67108865 34 13 18 T (.n 67108864 12 1 18 F (.n 50335753 96 21 22 T E E) E) (.n 67108872 42 13 16 F E E)) (.n 134217729 4 13 22 F (.n 67141633 97 11 22 T (.n 67141632 42 3 16 F E E) E) (.n 134217730 9 19 16 F E E)))) (.n 134217793 10 19 11 F (.n 134217744 6 19 4 T (.n 134217737 8 19 16 F (.n 134217736 3 13 4 T (.n 134217732 42 19 16 F E E) E) (.n 134217739 41 19 16 F (.n 134217738 18 19 16 F E E) E)) (.n 134217752 13 19 4 T (.n 134217746 40 19 16 F (.n 134217745 17 19 16 F E E) E) (.n 134217792 4 13 3 F E E))) (.n 134217856 9 19 5 F (.n 134217800 8 19 5 F (.n 134217795 45 19 17 F (.n 134217794 21 19 17 F E E) E) (.n 134217801 20 19 11 F E E)) (.n 134217864 18 19 5 F (.n 134217858 46 19 11 F (.n 134217857 21 19 11 F E E) E) (.n 134221824 4 3 22 F E E))))) (.n 134225920 9 5 16 F (.n 134221890 64 21 23 F (.n 134221840 21 17 16 T (.n 134221832 10 11 16 T (.n 134221827 45 15 22 T (.n 134221826 21 15 22 T E E) E) (.n 134221834 56 21 22 T (.n 134221833 26 21 22 T E E) E)) (.n 134221888 11 9 15 F (.n 134221842 131 21 22 T (.n 134221841 56 23 16 T E E) E) (.n 134221889 29 21 23 F E E))) (.n 134221905 149 23 17 F (.n 134221898 149 21 23 F (.n 134221897 65 21 23 F (.n 134221896 29 23 17 F E E) E) (.n 134221904 64 23 17 F E E)) (.n 134221960 66 23 17 F (.n 134221953 66 21 23 F (.n 134221952 30 21 23 F E E) E) (.n 134221961 151 21 23 F E E)))) (.n 134225992 71 17 11 F (.n 134225930 122 21 22 T (.n 134225928 24 11 16 T (.n 134225922 46 9 22 T (.n 134225921 21 9 22 T E E) E) (.n 134225929 58 21 22 T E E)) (.n 134225984 30 11 9 F (.n 134225937 133 17 16 T (.n 134225936 52 17 16 T E E) E) (.n 134225985 66 21 23 T E E))) (.n 134250499 54 21 16 T (.n 134250497 10 21 16 T (.n 134250496 3 3 4 T (.n 134225993 161 21 23 T E E) E) (.n 134250498 24 21 16 T E E)) (.n 134250506 51 21 16 T (.n 134250505 20 21 16 T (.n 134250504 7 9 4 T E E) E) (.n 134250507 114 21 16 T E E)))))) (.n 134283330 146 23 17 F (.n 134254602 132 23 16 T (.n 134250570 141 21 17 F (.n 134250561 28 21 11 F (.n 134250520 36 21 4 T (.n 134250514 107 21 16 T (.n 134250513 43 21 16 T E E) E) (.n 134250560 10 21 5 T (.n 134250521 94 21 16 T E E) E)) (.n 134250568 20 21 5 T (.n 134250563 142 21 17 F (.n 134250562 62 21 17 F E E) E) (.n 134250569 61 21 11 F E E))) (.n 134254592 8 5 16 F (.n 134250632 51 21 5 T (.n 134250625 62 21 11 F (.n 134250624 24 21 5 T E E) E) (.n 134250633 141 21 11 F E E)) (.n 134254600 20 11 16 T (.n 134254594 58 11 22 T (.n 134254593 26 11 22 T E E) E) (.n 134254601 57 17 16 T E E)))) (.n 134283264 6 5 4 T (.n 134258688 18 5 16 F (.n 134254664 65 17 11 T (.n 134254657 70 23 17 F (.n 134254656 29 17 11 F E E) E) (.n 134254665 159 23 17 F E E)) (.n 134258696 51 11 16 T (.n 134258690 122 11 22 T (.n 134258689 56 11 22 T E E) E) (.n 134258697 132 17 16 T E E))) (.n 134283274 108 23 16 T (.n 134283272 15 11 4 T (.n 134283266 52 23 16 T (.n 134283265 21 23 16 T E E) E) (.n 134283273 44 23 16 T E E)) (.n 134283328 21 23 5 T (.n 134283281 95 23 16 T (.n 134283280 37 17 4 T E E) E) (.n 134283329 62 23 11 T E E))))) (.n 134479889 64 23 11 F (.n 134316097 142 23 11 T (.n 134316032 13 5 4 T (.n 134287360 17 5 16 F (.n 134283337 141 23 11 T (.n 134283336 44 23 5 T E E) E) (.n 134291457 131 11 22 T (.n 134291456 40 5 16 F E E) E)) (.n 134316041 96 23 16 T (.n 134316040 36 11 4 T (.n 134316033 45 23 16 T E E) E) (.n 134316096 45 23 5 T E E))) (.n 134479880 10 11 5 T (.n 134479874 30 21 9 F (.n 134479873 11 9 21 F (.n 134479872 4 3 3 F E E) E) (.n 134479875 67 21 9 F E E)) (.n 134479883 152 23 11 F (.n 134479882 66 23 11 F (.n 134479881 29 23 11 F E E) E) (.n 134479888 21 17 5 T E E)))) (.n 134480000 21 15 3 T (.n 134479944 26 21 3 T (.n 134479937 29 21 9 F (.n 134479936 10 9 3 T (.n 134479890 150 23 11 F E E) E) (.n 134479938 66 21 9 F E E)) (.n 134479952 56 23 5 T (.n 134479946 151 21 9 F (.n 134479945 65 21 9 F E E) E) (.n 134479953 149 23 11 F E E))) (.n 134483969 29 11 23 F (.n 134480009 149 21 9 F (.n 134480008 56 21 3 T (.n 134480001 64 21 9 F E E) E) (.n 134483968 10 5 11 F E E)) (.n 134483977 70 17 17 F (.n 134483976 28 11 11 F (.n 134483970 66 11 23 T E E) E) (.n 134483978 175 17 17 F E E)))))))
private def bstLRL : BST := .n 50331656 19 13 16 F bstLRLL bstLRLR
private def bstLRRL : BST := (.n 151027776 29 15 11 F (.n 150994946 18 13 22 T (.n 134545408 17 5 5 F (.n 134512656 44 17 5 T (.n 134512642 71 23 11 F (.n 134484041 178 23 11 F (.n 134484040 70 17 11 F (.n 134484033 75 17 11 F E E) E) (.n 134512641 29 17 17 F (.n 134512640 8 5 5 F E E) E)) (.n 134512649 65 17 17 T (.n 134512648 20 11 5 T (.n 134512643 163 23 11 F E E) E) (.n 134512650 161 23 11 F E E))) (.n 134512713 159 23 11 F (.n 134512705 70 23 11 F (.n 134512704 26 11 3 T (.n 134512657 149 23 11 T E E) E) (.n 134512712 57 17 5 T E E)) (.n 134516744 61 11 11 F (.n 134516737 65 11 23 F (.n 134516736 20 5 11 F E E) E) (.n 134516745 159 17 17 F E E)))) (.n 134742080 21 9 3 T (.n 134742017 30 11 23 F (.n 134578176 39 5 5 F (.n 134545410 167 23 11 F (.n 134545409 64 17 17 F E E) E) (.n 134742016 9 5 5 F (.n 134578177 148 17 17 F E E) E)) (.n 134742025 71 17 17 F (.n 134742024 24 11 5 T (.n 134742018 73 17 17 F E E) E) (.n 134742026 169 23 11 F E E))) (.n 134774785 66 17 17 F (.n 134742089 161 21 9 T (.n 134742088 58 21 3 T (.n 134742081 66 21 9 T E E) E) (.n 134774784 18 5 5 F E E)) (.n 150994944 3 1 16 F (.n 134774793 161 17 17 F (.n 134774792 51 11 5 T E E) E) (.n 150994945 8 13 22 F E E))))) (.n 150999041 20 9 22 T (.n 150995016 26 13 11 F (.n 150994961 55 19 16 F (.n 150994953 25 13 16 F (.n 150994952 8 13 16 F (.n 150994947 41 13 22 T E E) E) (.n 150994960 18 13 16 T (.n 150994954 55 19 22 F E E) E)) (.n 150995009 26 13 21 F (.n 150995008 10 13 9 F (.n 150994962 119 19 16 F E E) E) (.n 150995010 56 19 23 F E E))) (.n 150995072 24 13 9 F (.n 150995024 56 19 17 F (.n 150995018 121 19 23 F (.n 150995017 57 19 17 F E E) E) (.n 150995025 121 19 17 F E E)) (.n 150995081 123 19 17 F (.n 150995080 58 19 17 F (.n 150995073 58 19 23 F E E) E) (.n 150999040 8 3 22 F E E)))) (.n 151003137 44 9 22 T (.n 150999104 29 15 21 F (.n 150999056 58 9 16 T (.n 150999049 57 15 22 T (.n 150999048 26 9 16 T E E) E) (.n 150999057 132 21 22 T E E)) (.n 150999113 159 21 23 F (.n 150999112 70 21 23 F (.n 150999105 65 15 21 T E E) E) (.n 151003136 18 3 22 T E E))) (.n 151027714 58 9 22 T (.n 151027712 8 3 16 F (.n 151003145 123 15 22 T (.n 151003144 58 15 22 T E E) E) (.n 151027713 26 9 22 T E E)) (.n 151027721 57 15 16 T (.n 151027720 20 9 16 T (.n 151027715 124 9 22 T E E) E) (.n 151027722 132 21 16 T E E)))))) (.n 167772162 40 13 22 T (.n 151257104 66 9 11 T (.n 151060488 44 9 16 T (.n 151031816 57 9 16 T (.n 151027785 159 21 17 F (.n 151027784 65 15 11 T (.n 151027777 70 21 17 F E E) E) (.n 151031809 57 9 22 T (.n 151031808 25 3 16 F E E) E)) (.n 151060481 58 15 16 T (.n 151060480 18 3 16 T (.n 151031817 138 9 16 T E E) E) (.n 151060482 134 11 22 T E E))) (.n 151257089 29 9 21 F (.n 151093249 124 15 16 T (.n 151093248 41 3 16 T (.n 151060489 123 15 16 T E E) E) (.n 151257088 10 3 9 F E E)) (.n 151257097 75 15 9 F (.n 151257096 29 9 11 F (.n 151257090 66 9 21 T E E) E) (.n 151257098 179 21 15 F E E)))) (.n 151289856 26 3 11 F (.n 151257161 178 21 9 F (.n 151257153 70 15 15 F (.n 151257152 28 9 9 F (.n 151257105 179 21 9 F E E) E) (.n 151257160 70 15 9 F E E)) (.n 151261192 70 11 17 F (.n 151261185 65 9 21 T (.n 151261184 26 3 21 F E E) E) (.n 151261193 178 11 23 T E E))) (.n 151519233 71 11 23 F (.n 151289865 178 11 17 T (.n 151289864 65 9 11 T (.n 151289857 70 11 23 F E E) E) (.n 151519232 24 3 9 F E E)) (.n 167772160 6 1 22 F (.n 151519241 187 15 9 F (.n 151519240 71 11 17 F E E) E) (.n 167772161 17 13 22 F E E))))) (.n 268435458 23 13 22 F (.n 167804929 56 9 22 T (.n 167772224 21 13 15 F (.n 167772170 119 13 22 T (.n 167772169 55 13 22 F (.n 167772168 18 13 16 F E E) E) (.n 167772177 130 13 16 F (.n 167772176 49 13 16 F E E) E)) (.n 167772233 132 19 23 F (.n 167772232 58 13 11 F (.n 167772225 56 13 21 F E E) E) (.n 167804928 18 3 16 F E E))) (.n 184549377 39 13 22 F (.n 168034304 21 3 15 F (.n 167804937 132 15 16 T (.n 167804936 51 9 16 T E E) E) (.n 184549376 13 1 22 F E E)) (.n 268435456 2 1 4 F (.n 184549385 118 13 22 F (.n 184549384 41 13 16 F E E) E) (.n 268435457 9 13 22 F E E)))) (.n 268435520 9 13 3 F (.n 268435467 105 19 16 F (.n 268435465 18 19 16 T (.n 268435464 6 13 4 T (.n 268435459 50 19 16 F E E) E) (.n 268435466 49 19 16 F E E)) (.n 268435480 35 19 4 T (.n 268435473 40 19 16 T (.n 268435472 14 13 4 T E E) E) (.n 268435481 90 19 16 T E E))) (.n 268435530 108 19 17 F (.n 268435528 18 19 5 T (.n 268435522 52 19 17 F (.n 268435521 24 19 11 F E E) E) (.n 268435529 51 19 11 F E E)) (.n 268435592 49 19 5 F (.n 268435585 52 19 11 F (.n 268435584 23 13 3 F E E) E) (.n 268435593 108 19 11 F E E)))))))
private def bstLRRR : BST := (.n 285216777 132 15 22 T (.n 268697600 9 3 3 F (.n 268468233 44 21 16 T (.n 268439625 161 23 17 T (.n 268439568 46 11 16 T (.n 268439560 21 11 16 T (.n 268439554 52 15 22 T (.n 268439553 24 9 22 T E E) E) (.n 268439562 133 15 22 T (.n 268439561 58 23 16 T E E) E)) (.n 268439617 71 15 21 F (.n 268439616 30 9 15 F (.n 268439569 122 23 16 T E E) E) (.n 268439624 66 23 17 T E E))) (.n 268468224 6 3 4 T (.n 268443656 52 11 16 T (.n 268443649 52 9 22 T (.n 268443648 23 3 22 F E E) E) (.n 268443657 134 15 22 T E E)) (.n 268468227 115 21 16 T (.n 268468226 52 21 16 T (.n 268468225 21 21 16 T E E) E) (.n 268468232 15 9 4 T E E)))) (.n 268472321 58 17 16 T (.n 268468296 44 21 5 T (.n 268468241 95 21 16 T (.n 268468240 37 15 4 T (.n 268468234 108 21 16 T E E) E) (.n 268468289 62 21 11 T (.n 268468288 21 21 5 T E E) E)) (.n 268468353 146 21 11 F (.n 268468352 52 21 5 T (.n 268468297 141 21 11 T E E) E) (.n 268472320 18 5 16 T E E))) (.n 268500994 110 21 16 T (.n 268500992 14 3 4 T (.n 268472329 123 17 16 T (.n 268472328 44 11 16 T E E) E) (.n 268500993 46 21 16 T E E)) (.n 268533760 35 5 4 T (.n 268501001 98 21 16 T (.n 268501000 37 9 4 T E E) E) (.n 268533761 99 23 16 T E E))))) (.n 268959745 73 9 21 F (.n 268697673 161 23 11 T (.n 268697616 46 11 5 T (.n 268697608 21 11 5 T (.n 268697602 73 15 15 F (.n 268697601 30 9 21 F E E) E) (.n 268697610 170 21 9 F (.n 268697609 66 23 11 T E E) E)) (.n 268697665 71 15 15 F (.n 268697664 24 9 3 T (.n 268697617 150 23 11 T E E) E) (.n 268697672 58 23 5 T E E))) (.n 268730368 18 5 5 T (.n 268701704 62 11 11 T (.n 268701697 71 9 21 F (.n 268701696 24 5 11 F E E) E) (.n 268701705 162 17 17 T E E)) (.n 268730377 151 17 17 T (.n 268730376 44 11 5 T (.n 268730369 66 17 17 T E E) E) (.n 268959744 23 3 3 F E E)))) (.n 285212682 130 13 22 F (.n 285212672 6 1 16 F (.n 268992512 49 5 5 F (.n 268959753 169 23 11 T (.n 268959752 52 11 5 T E E) E) (.n 268992513 170 11 23 F E E)) (.n 285212680 17 13 16 F (.n 285212674 49 13 22 F (.n 285212673 18 13 22 F E E) E) (.n 285212681 55 13 16 F E E))) (.n 285212744 56 13 11 F (.n 285212736 21 13 9 F (.n 285212689 119 13 16 T (.n 285212688 40 13 16 T E E) E) (.n 285212737 58 13 21 F E E)) (.n 285216769 51 9 22 T (.n 285216768 18 3 22 F (.n 285212745 132 19 17 F E E) E) (.n 285216776 56 9 16 T E E)))))) (.n 1073741834 21 19 15 F (.n 402685953 45 21 16 T (.n 402653192 13 13 4 T (.n 302022656 40 3 16 F (.n 301989889 40 13 22 F (.n 301989888 14 1 16 F (.n 285245440 17 3 16 F E E) E) (.n 301989897 119 13 16 F (.n 301989896 40 13 16 F E E) E)) (.n 402653185 19 13 22 F (.n 402653184 5 1 4 F (.n 302022657 131 9 22 T E E) E) (.n 402653186 50 13 22 F E E))) (.n 402653248 19 13 3 F (.n 402653200 35 13 4 T (.n 402653194 105 19 16 T (.n 402653193 41 19 16 T E E) E) (.n 402653201 91 19 16 T E E)) (.n 402653257 114 19 11 F (.n 402653256 41 19 5 T (.n 402653249 54 19 11 F E E) E) (.n 402685952 13 3 4 T E E)))) (.n 536870921 92 19 16 T (.n 419430408 39 13 16 F (.n 419430400 13 1 16 F (.n 402685961 96 21 16 T (.n 402685960 36 9 4 T E E) E) (.n 419430401 41 13 22 F E E)) (.n 536870913 42 13 22 F (.n 536870912 12 1 4 F (.n 419430409 118 13 16 F E E) E) (.n 536870920 34 13 4 T E E))) (.n 1073741826 9 19 13 F (.n 1073741824 1 1 1 F (.n 536903681 97 21 16 T (.n 536903680 34 3 4 T E E) E) (.n 1073741825 4 13 19 F E E)) (.n 1073741832 4 13 5 F (.n 1073741828 42 19 13 F (.n 1073741827 19 19 13 F E E) E) (.n 1073741833 10 19 9 F E E))))) (.n 1073742016 13 19 1 T (.n 1073741896 8 19 3 F (.n 1073741849 45 19 9 F (.n 1073741841 21 19 9 F (.n 1073741840 9 19 3 F (.n 1073741835 45 19 15 F E E) E) (.n 1073741848 19 19 3 F (.n 1073741842 46 19 9 F E E) E)) (.n 1073741890 18 19 13 F (.n 1073741889 8 19 13 F (.n 1073741888 3 13 1 T E E) E) (.n 1073741891 41 19 13 F E E))) (.n 1073741952 6 19 1 T (.n 1073741904 18 19 3 F (.n 1073741898 44 19 15 F (.n 1073741897 20 19 9 F E E) E) (.n 1073741905 44 19 9 F E E)) (.n 1073741960 17 19 3 F (.n 1073741954 40 19 13 F (.n 1073741953 17 19 13 F E E) E) (.n 1073741961 43 19 9 F E E)))) (.n 1073745938 150 21 21 F (.n 1073745928 11 9 17 F (.n 1073745922 21 15 19 T (.n 1073745921 10 9 19 T (.n 1073745920 4 3 19 F E E) E) (.n 1073745923 45 15 19 T E E)) (.n 1073745936 30 21 21 F (.n 1073745930 64 21 21 F (.n 1073745929 29 21 21 F E E) E) (.n 1073745937 66 21 21 F E E))) (.n 1073745986 56 21 19 T (.n 1073745984 10 11 13 T (.n 1073745945 152 21 21 F (.n 1073745944 67 21 21 F E E) E) (.n 1073745985 26 21 19 T E E)) (.n 1073745994 149 21 21 F (.n 1073745993 65 21 21 F (.n 1073745992 29 23 15 F E E) E) (.n 1073746000 66 23 15 F E E)))))))
private def bstLRR : BST := .n 268439552 9 3 22 F bstLRRL bstLRRR
private def bstLR : BST := .n 134484032 29 11 9 F bstLRL bstLRR
private def bstL : BST := .n 17039360 4 3 13 F bstLL bstLR
private def bstRLLL : BST := (.n 1074003969 10 21 13 T (.n 1073778689 29 11 21 F (.n 1073774600 10 9 5 T (.n 1073750032 73 17 9 F (.n 1073750017 21 9 19 T (.n 1073746056 64 23 15 F (.n 1073746049 56 23 13 T (.n 1073746048 21 17 13 T E E) E) (.n 1073750016 9 5 13 F (.n 1073746057 149 23 15 F E E) E)) (.n 1073750025 66 21 21 T (.n 1073750024 30 11 11 F (.n 1073750018 46 9 19 T E E) E) (.n 1073750026 150 21 21 T E E))) (.n 1073750089 161 21 21 T (.n 1073750081 58 21 19 T (.n 1073750080 24 11 13 T (.n 1073750033 170 23 15 F E E) E) (.n 1073750088 71 17 9 F E E)) (.n 1073774594 30 21 11 F (.n 1073774593 11 9 23 F (.n 1073774592 4 3 5 F E E) E) (.n 1073774595 67 21 11 F E E)))) (.n 1073774665 65 21 11 F (.n 1073774610 150 21 11 F (.n 1073774603 152 21 11 F (.n 1073774602 66 21 11 F (.n 1073774601 29 21 11 F E E) E) (.n 1073774609 64 21 11 F (.n 1073774608 21 15 5 T E E) E)) (.n 1073774658 66 23 9 F (.n 1073774657 29 23 9 F (.n 1073774656 10 11 3 T E E) E) (.n 1073774664 26 21 5 T E E))) (.n 1073774721 64 23 9 F (.n 1073774673 149 21 11 F (.n 1073774672 56 21 5 T (.n 1073774666 151 21 11 F E E) E) (.n 1073774720 21 17 3 T E E)) (.n 1073774729 149 23 9 F (.n 1073774728 56 23 3 T (.n 1073774722 150 23 9 F E E) E) (.n 1073778688 10 5 9 F E E))))) (.n 1073807368 21 9 5 T (.n 1073778761 178 23 9 F (.n 1073778704 66 11 11 T (.n 1073778696 29 11 11 F (.n 1073778691 152 11 21 T (.n 1073778690 66 11 21 T E E) E) (.n 1073778698 179 23 15 F (.n 1073778697 75 17 9 F E E) E)) (.n 1073778753 70 17 15 F (.n 1073778752 28 11 9 F (.n 1073778705 179 23 9 F E E) E) (.n 1073778760 70 17 9 F E E))) (.n 1073782786 150 11 21 T (.n 1073782784 21 5 15 F (.n 1073778817 160 17 15 T (.n 1073778816 62 17 9 T E E) E) (.n 1073782785 64 11 21 F E E)) (.n 1073807362 73 17 15 F (.n 1073807361 30 11 21 F (.n 1073807360 9 5 3 F E E) E) (.n 1073807363 171 23 9 F E E)))) (.n 1073807489 167 17 15 F (.n 1073807424 24 11 3 T (.n 1073807376 46 9 5 T (.n 1073807370 170 23 9 F (.n 1073807369 66 21 11 T E E) E) (.n 1073807377 150 21 11 T E E)) (.n 1073807433 161 21 11 T (.n 1073807432 58 21 5 T (.n 1073807425 71 17 15 F E E) E) (.n 1073807488 52 17 3 T E E))) (.n 1073840129 67 11 21 F (.n 1073815552 46 5 9 F (.n 1073811457 66 11 21 F (.n 1073811456 21 5 9 F E E) E) (.n 1073815553 150 11 21 F E E)) (.n 1073844225 152 11 21 F (.n 1073844224 45 5 9 F (.n 1073840130 171 17 15 F E E) E) (.n 1074003968 3 3 1 T E E)))))) (.n 1074036752 58 11 5 T (.n 1074004104 43 21 3 T (.n 1074004032 7 9 1 T (.n 1074003984 24 21 3 T (.n 1074003977 28 21 9 F (.n 1074003971 54 21 13 T (.n 1074003970 24 21 13 T E E) E) (.n 1074003979 142 21 15 F (.n 1074003978 62 21 15 F E E) E)) (.n 1074003992 54 21 3 T (.n 1074003986 143 21 9 F (.n 1074003985 62 21 9 F E E) E) (.n 1074003993 142 21 9 F E E))) (.n 1074004042 141 21 15 F (.n 1074004040 20 21 3 T (.n 1074004034 51 21 13 T (.n 1074004033 20 21 13 T E E) E) (.n 1074004041 61 21 9 F E E)) (.n 1074004096 15 21 1 T (.n 1074004049 141 21 9 F (.n 1074004048 51 21 3 T E E) E) (.n 1074004097 43 21 13 T E E)))) (.n 1074008129 57 17 13 T (.n 1074008073 70 23 15 F (.n 1074008065 26 11 19 T (.n 1074008064 8 5 13 F (.n 1074004105 140 21 9 F E E) E) (.n 1074008072 29 17 9 F (.n 1074008066 58 11 19 T E E) E)) (.n 1074008081 162 23 15 F (.n 1074008080 71 23 15 F (.n 1074008074 160 23 15 F E E) E) (.n 1074008128 20 11 13 T E E))) (.n 1074036737 29 17 15 F (.n 1074012160 18 5 13 F (.n 1074008137 159 23 15 F (.n 1074008136 65 17 9 T E E) E) (.n 1074036736 8 5 3 F E E)) (.n 1074036745 70 23 9 F (.n 1074036744 26 11 5 T (.n 1074036738 71 23 9 F E E) E) (.n 1074036746 162 23 9 F E E))))) (.n 1074270209 56 17 13 T (.n 1074266120 21 23 3 T (.n 1074040832 20 5 9 F (.n 1074036801 65 17 15 T (.n 1074036800 20 11 3 T (.n 1074036753 160 23 9 F E E) E) (.n 1074036809 159 23 9 F (.n 1074036808 57 17 3 T E E) E)) (.n 1074266113 21 23 13 T (.n 1074266112 6 5 1 T (.n 1074069504 18 5 3 F E E) E) (.n 1074266114 52 23 13 T E E))) (.n 1074266176 15 11 1 T (.n 1074266128 52 23 3 T (.n 1074266122 146 23 15 F (.n 1074266121 62 23 9 T E E) E) (.n 1074266129 146 23 9 F E E)) (.n 1074266185 141 23 9 T (.n 1074266184 44 23 3 T (.n 1074266177 44 23 13 T E E) E) (.n 1074270208 17 5 13 F E E)))) (.n 1090519041 8 13 19 F (.n 1074302977 149 17 15 F (.n 1074298882 167 23 9 F (.n 1074298881 64 17 15 F (.n 1074298880 17 5 3 F E E) E) (.n 1074302976 43 5 9 F E E)) (.n 1074528256 13 5 1 T (.n 1074331649 150 17 15 F (.n 1074331648 40 5 3 F E E) E) (.n 1090519040 3 1 13 F E E))) (.n 1090519050 56 19 21 F (.n 1090519048 10 13 11 F (.n 1090519043 41 13 19 T (.n 1090519042 18 13 19 T E E) E) (.n 1090519049 26 13 23 F E E)) (.n 1090519058 122 19 21 F (.n 1090519057 58 19 21 F (.n 1090519056 24 13 11 F E E) E) (.n 1090519064 54 13 11 F E E)))))))
private def bstRLLR : BST := (.n 1107329024 21 3 17 F (.n 1090584577 71 11 21 F (.n 1090523208 70 21 21 F (.n 1090519176 56 19 15 F (.n 1090519114 121 19 21 F (.n 1090519106 55 19 19 F (.n 1090519105 25 13 13 F (.n 1090519104 8 13 13 F E E) E) (.n 1090519113 57 19 15 F (.n 1090519112 26 13 9 F E E) E)) (.n 1090519168 18 13 13 T (.n 1090519121 123 19 15 F (.n 1090519120 58 19 15 F E E) E) (.n 1090519169 55 19 13 F E E))) (.n 1090523145 65 15 23 T (.n 1090523137 20 9 19 T (.n 1090523136 8 3 19 F (.n 1090519177 121 19 15 F E E) E) (.n 1090523144 29 15 23 F E E)) (.n 1090523200 26 9 13 T (.n 1090523153 161 21 21 F (.n 1090523152 71 21 21 F E E) E) (.n 1090523201 57 15 19 T E E)))) (.n 1090551818 175 15 17 F (.n 1090551808 10 3 11 F (.n 1090527233 44 9 19 T (.n 1090527232 18 3 19 T (.n 1090523209 159 21 21 F E E) E) (.n 1090527241 151 15 23 T (.n 1090527240 66 15 23 T E E) E)) (.n 1090551816 28 9 11 F (.n 1090551810 66 9 23 T (.n 1090551809 29 9 23 F E E) E) (.n 1090551817 70 15 17 F E E))) (.n 1090555904 26 3 23 F (.n 1090551880 70 15 11 F (.n 1090551873 75 15 11 F (.n 1090551872 29 9 9 F E E) E) (.n 1090551881 178 21 11 F E E)) (.n 1090555913 178 9 23 T (.n 1090555912 70 9 17 F (.n 1090555905 65 9 23 T E E) E) (.n 1090584576 24 3 11 F E E))))) (.n 1090813960 70 9 11 F (.n 1090781248 20 9 13 T (.n 1090781192 29 15 9 F (.n 1090781184 8 3 13 F (.n 1090584585 162 15 17 T (.n 1090584584 62 9 11 T E E) E) (.n 1090781186 58 9 19 T (.n 1090781185 26 9 19 T E E) E)) (.n 1090781200 71 21 15 F (.n 1090781194 160 21 15 F (.n 1090781193 70 21 15 F E E) E) (.n 1090781201 162 21 15 F E E))) (.n 1090785281 57 9 19 T (.n 1090781257 159 21 15 F (.n 1090781256 65 15 9 T (.n 1090781249 57 15 13 T E E) E) (.n 1090785280 25 3 13 F E E)) (.n 1090813952 26 3 9 F (.n 1090785289 178 21 21 T (.n 1090785288 75 9 11 F E E) E) (.n 1090813953 70 11 21 F E E)))) (.n 1107296265 56 13 23 F (.n 1091043337 162 21 15 T (.n 1091043329 58 15 13 T (.n 1091043328 18 3 13 T (.n 1090813961 190 9 17 F E E) E) (.n 1091043336 66 15 9 T E E)) (.n 1107296258 40 13 19 T (.n 1107296257 17 13 19 F (.n 1107296256 6 1 19 F E E) E) (.n 1107296264 21 13 17 F E E))) (.n 1107296321 55 13 19 F (.n 1107296273 133 13 17 F (.n 1107296272 52 13 17 F (.n 1107296266 131 13 23 F E E) E) (.n 1107296320 18 13 13 F E E)) (.n 1107300352 17 3 19 F (.n 1107296329 132 19 21 F (.n 1107296328 58 13 9 F E E) E) (.n 1107300353 43 9 19 T E E)))))) (.n 1207963712 29 9 15 F (.n 1207959569 56 19 11 F (.n 1124073481 120 13 23 F (.n 1107361793 167 11 21 F (.n 1107333120 56 3 23 F (.n 1107329026 150 9 23 T (.n 1107329025 64 9 23 F E E) E) (.n 1107361792 52 3 17 F (.n 1107333121 149 9 23 T E E) E)) (.n 1124073473 39 13 19 F (.n 1124073472 13 1 19 F (.n 1107558400 18 3 13 F E E) E) (.n 1124073480 45 13 17 F E E))) (.n 1207959560 8 13 5 F (.n 1207959554 24 13 21 F (.n 1207959553 10 13 21 F (.n 1207959552 3 1 3 F E E) E) (.n 1207959555 54 13 21 F E E)) (.n 1207959563 124 19 11 F (.n 1207959562 58 19 11 F (.n 1207959561 26 13 17 F E E) E) (.n 1207959568 18 13 5 T E E)))) (.n 1207959680 18 13 3 T (.n 1207959624 25 13 3 F (.n 1207959617 26 13 15 F (.n 1207959616 8 13 3 F (.n 1207959570 122 19 11 F E E) E) (.n 1207959618 58 19 9 F E E)) (.n 1207959632 55 19 5 F (.n 1207959626 123 19 9 F (.n 1207959625 57 19 9 F E E) E) (.n 1207959633 121 19 11 F E E))) (.n 1207963649 28 9 21 F (.n 1207959689 121 19 9 F (.n 1207959688 55 19 3 F (.n 1207959681 56 19 9 F E E) E) (.n 1207963648 10 3 21 F E E)) (.n 1207963664 66 9 17 T (.n 1207963657 70 15 23 F (.n 1207963656 29 9 17 F E E) E) (.n 1207963665 175 15 23 F E E))))) (.n 1207996425 178 9 17 T (.n 1207992328 20 9 5 T (.n 1207967752 71 11 11 F (.n 1207963721 178 21 21 F (.n 1207963720 75 15 21 F (.n 1207963713 70 15 21 F E E) E) (.n 1207967745 62 9 21 T (.n 1207967744 24 3 21 F E E) E)) (.n 1207992321 29 15 17 F (.n 1207992320 8 3 5 F (.n 1207967753 162 15 23 T E E) E) (.n 1207992322 71 21 11 F E E))) (.n 1207992392 57 15 5 T (.n 1207992384 26 9 3 T (.n 1207992330 161 21 11 F (.n 1207992329 65 15 17 T E E) E) (.n 1207992385 70 21 11 F E E)) (.n 1207996417 70 9 23 F (.n 1207996416 26 3 17 F (.n 1207992393 159 21 11 F E E) E) (.n 1207996424 65 9 17 T E E)))) (.n 1208221706 162 21 9 F (.n 1208221696 8 3 3 F (.n 1208025096 44 9 5 T (.n 1208025089 66 15 17 T (.n 1208025088 18 3 5 T E E) E) (.n 1208025097 151 15 17 T E E)) (.n 1208221704 26 9 5 T (.n 1208221698 71 21 9 F (.n 1208221697 29 15 15 F E E) E) (.n 1208221705 70 21 9 F E E))) (.n 1208221768 57 15 3 T (.n 1208221760 20 9 3 T (.n 1208221713 160 21 9 F (.n 1208221712 58 9 5 T E E) E) (.n 1208221761 65 15 15 T E E)) (.n 1208225793 70 9 21 F (.n 1208225792 26 3 15 F (.n 1208221769 159 21 9 F E E) E) (.n 1208225800 70 11 11 F E E)))))))
private def bstRLL : BST := .n 1090519065 124 19 21 F bstRLLL bstRLLR
private def bstRLRL : BST := (.n 2147487744 9 3 19 F (.n 1342210048 17 3 5 F (.n 1224740864 20 3 21 F (.n 1224736770 51 13 21 F (.n 1208483841 66 15 15 T (.n 1208254472 57 9 5 T (.n 1208254465 75 9 21 F (.n 1208254464 25 3 3 F E E) E) (.n 1208483840 18 3 3 T (.n 1208254473 178 21 11 T E E) E)) (.n 1224736768 7 1 9 F (.n 1208483849 162 21 9 T (.n 1208483848 58 15 3 T E E) E) (.n 1224736769 20 13 21 F E E))) (.n 1224736785 132 13 17 F (.n 1224736778 132 13 23 F (.n 1224736777 57 13 17 F (.n 1224736776 20 13 11 F E E) E) (.n 1224736784 51 13 11 F E E)) (.n 1224736840 57 13 9 F (.n 1224736833 57 13 15 F (.n 1224736832 20 13 9 F E E) E) (.n 1224736841 138 13 9 F E E)))) (.n 1342177289 56 13 17 F (.n 1241513993 121 13 23 F (.n 1241513984 15 1 21 F (.n 1224998912 20 3 9 F (.n 1224769536 20 3 11 F E E) E) (.n 1241513992 44 13 17 F (.n 1241513985 43 13 21 F E E) E)) (.n 1342177282 52 13 23 F (.n 1342177281 21 13 23 F (.n 1342177280 6 1 5 F E E) E) (.n 1342177288 17 13 5 F E E))) (.n 1342177345 58 13 15 F (.n 1342177297 131 13 17 F (.n 1342177296 40 13 5 T (.n 1342177290 133 13 23 F E E) E) (.n 1342177344 18 13 3 F E E)) (.n 1342181376 21 3 23 F (.n 1342177353 132 19 11 F (.n 1342177352 55 13 5 F E E) E) (.n 1342181377 62 9 23 F E E))))) (.n 2147483657 24 19 9 F (.n 1358954505 121 13 17 F (.n 1342242817 150 15 17 T (.n 1342214144 56 3 17 F (.n 1342210050 167 21 11 F (.n 1342210049 64 15 17 F E E) E) (.n 1342242816 40 3 5 T (.n 1342214145 160 9 23 F E E) E)) (.n 1358954497 44 13 23 F (.n 1358954496 15 1 11 F (.n 1342439424 18 3 3 F E E) E) (.n 1358954504 43 13 11 F E E))) (.n 2147483648 2 1 1 F (.n 1476395016 39 13 5 F (.n 1476395009 45 13 23 F (.n 1476395008 13 1 5 F E E) E) (.n 1476395017 120 13 17 F E E)) (.n 2147483651 50 19 13 F (.n 2147483650 23 13 19 F (.n 2147483649 9 13 19 F E E) E) (.n 2147483656 9 13 5 F E E)))) (.n 2147483714 49 19 13 F (.n 2147483666 110 19 9 F (.n 2147483664 23 13 5 F (.n 2147483659 109 19 15 F (.n 2147483658 52 19 15 F E E) E) (.n 2147483665 52 19 9 F E E)) (.n 2147483712 6 13 1 T (.n 2147483673 109 19 9 F (.n 2147483672 50 19 3 F E E) E) (.n 2147483713 18 19 13 T E E))) (.n 2147483729 108 19 9 F (.n 2147483722 108 19 15 F (.n 2147483721 51 19 9 F (.n 2147483720 18 19 3 T E E) E) (.n 2147483728 49 19 3 F E E)) (.n 2147483784 40 19 3 T (.n 2147483777 40 19 13 T (.n 2147483776 14 13 1 T E E) E) (.n 2147483785 107 19 9 F E E)))))) (.n 2147745792 6 3 1 T (.n 2147516426 169 21 11 F (.n 2147491840 23 3 19 F (.n 2147487761 169 21 21 F (.n 2147487752 30 9 17 F (.n 2147487746 52 15 19 T (.n 2147487745 24 9 19 T E E) E) (.n 2147487760 73 15 23 F (.n 2147487753 71 15 23 F E E) E)) (.n 2147487816 66 23 15 T (.n 2147487809 58 23 13 T (.n 2147487808 21 11 13 T E E) E) (.n 2147487817 161 23 15 T E E))) (.n 2147516417 30 9 23 F (.n 2147491849 169 21 21 T (.n 2147491848 73 9 17 F (.n 2147491841 52 9 19 T E E) E) (.n 2147516416 9 3 5 F E E)) (.n 2147516424 24 9 5 T (.n 2147516419 171 21 11 F (.n 2147516418 73 15 17 F E E) E) (.n 2147516425 71 15 17 F E E)))) (.n 2147520521 187 17 9 F (.n 2147516544 46 11 3 T (.n 2147516488 58 23 3 T (.n 2147516481 66 23 9 T (.n 2147516480 21 11 3 T E E) E) (.n 2147516489 161 23 9 T E E)) (.n 2147520513 71 9 23 F (.n 2147520512 24 5 9 F (.n 2147516545 150 23 9 T E E) E) (.n 2147520520 71 9 17 F E E))) (.n 2147549186 185 9 23 F (.n 2147549184 23 3 5 F (.n 2147524609 167 9 23 F (.n 2147524608 52 5 15 F E E) E) (.n 2147549185 73 9 23 F E E)) (.n 2147581952 50 5 3 F (.n 2147549193 169 21 11 T (.n 2147549192 52 9 5 T E E) E) (.n 2147581953 171 11 21 F E E))))) (.n 2148007937 46 21 13 T (.n 2147745865 141 21 9 T (.n 2147745808 52 21 3 T (.n 2147745800 21 21 3 T (.n 2147745794 52 21 13 T (.n 2147745793 21 21 13 T E E) E) (.n 2147745802 146 21 15 F (.n 2147745801 62 21 9 T E E) E)) (.n 2147745857 44 21 13 T (.n 2147745856 15 9 1 T (.n 2147745809 146 21 9 F E E) E) (.n 2147745864 44 21 3 T E E))) (.n 2147778560 18 5 3 T (.n 2147749896 66 17 9 T (.n 2147749889 58 17 13 T (.n 2147749888 18 5 13 T E E) E) (.n 2147749897 162 23 15 T E E)) (.n 2147778569 162 23 9 T (.n 2147778568 58 17 3 T (.n 2147778561 66 17 15 T E E) E) (.n 2148007936 14 3 1 T E E)))) (.n 2164260874 133 19 15 F (.n 2164260864 6 1 13 F (.n 2148040704 40 5 3 T (.n 2148007945 143 21 9 T (.n 2148007944 46 21 3 T E E) E) (.n 2148040705 150 17 15 T E E)) (.n 2164260872 21 13 11 F (.n 2164260866 49 13 19 F (.n 2164260865 18 13 19 F E E) E) (.n 2164260873 58 13 23 F E E))) (.n 2164260936 56 13 9 F (.n 2164260928 17 13 13 F (.n 2164260881 134 13 17 F (.n 2164260880 52 13 11 F E E) E) (.n 2164260929 55 13 13 F E E)) (.n 2164523008 17 3 13 F (.n 2164264960 18 3 19 F (.n 2164260937 132 19 15 F E E) E) (.n 2181038080 14 1 13 F E E)))))))
private def bstRLRR : BST := (.n 8589938697 29 21 20 F (.n 3221229569 54 9 19 T (.n 2298478600 44 13 11 F (.n 2281701392 49 13 5 F (.n 2281701377 21 13 21 F (.n 2181070848 46 3 11 F (.n 2181038089 122 13 23 F (.n 2181038088 46 13 11 F E E) E) (.n 2281701376 6 1 3 F (.n 2181070849 150 9 23 F E E) E)) (.n 2281701385 58 13 17 F (.n 2281701384 18 13 5 F (.n 2281701378 52 13 21 F E E) E) (.n 2281701386 134 13 23 F E E))) (.n 2281701449 132 19 9 F (.n 2281701441 56 13 15 F (.n 2281701440 17 13 3 F (.n 2281701393 133 19 9 F E E) E) (.n 2281701448 55 13 3 F E E)) (.n 2298478592 15 1 9 F (.n 2281963520 17 3 3 F (.n 2281705472 21 3 21 F E E) E) (.n 2298478593 44 13 21 F E E)))) (.n 3221225480 19 13 5 F (.n 2415951872 40 3 5 F (.n 2415919105 46 13 21 F (.n 2415919104 14 1 3 F (.n 2298478601 123 13 17 F E E) E) (.n 2415919113 122 13 17 F (.n 2415919112 40 13 5 F E E) E)) (.n 3221225473 19 13 19 F (.n 3221225472 5 1 1 F (.n 2415951873 150 15 17 F E E) E) (.n 3221225474 50 13 19 F E E))) (.n 3221225536 13 13 1 T (.n 3221225488 50 13 5 F (.n 3221225482 115 19 15 F (.n 3221225481 54 19 9 F E E) E) (.n 3221225489 115 19 9 F E E)) (.n 3221225545 114 19 9 F (.n 3221225544 41 19 3 T (.n 3221225537 41 19 13 T E E) E) (.n 3221229568 19 3 19 F E E))))) (.n 8589934603 45 19 14 F (.n 4294967296 12 1 1 F (.n 3238002697 124 13 23 F (.n 3238002688 13 1 13 F (.n 3221262337 163 9 23 F (.n 3221262336 54 5 9 F E E) E) (.n 3238002696 45 13 11 F (.n 3238002689 41 13 19 F E E) E)) (.n 3355443208 41 13 5 F (.n 3355443201 45 13 21 F (.n 3355443200 13 1 3 F E E) E) (.n 3355443209 124 13 17 F E E))) (.n 4295000065 153 9 23 F (.n 4294967305 117 19 9 F (.n 4294967304 42 13 5 F (.n 4294967297 42 13 19 F E E) E) (.n 4295000064 42 3 5 F E E)) (.n 8589934601 10 19 8 F (.n 8589934595 19 19 12 F (.n 8589934594 9 19 12 F E E) E) (.n 8589934602 21 19 14 F E E)))) (.n 8589934666 48 19 12 F (.n 8589934617 45 19 8 F (.n 8589934610 46 19 8 F (.n 8589934609 21 19 8 F (.n 8589934608 9 19 2 F E E) E) (.n 8589934616 19 19 2 F E E)) (.n 8589934664 10 19 0 F (.n 8589934658 21 19 12 F (.n 8589934657 10 19 6 F E E) E) (.n 8589934665 22 19 0 F E E))) (.n 8589934728 21 19 0 F (.n 8589934720 9 19 0 F (.n 8589934673 48 19 2 F (.n 8589934672 21 19 2 F E E) E) (.n 8589934721 21 19 6 F E E)) (.n 8589938690 21 15 18 T (.n 8589938689 10 9 18 T (.n 8589934729 48 19 0 F E E) E) (.n 8589938696 11 9 16 F E E)))))) (.n 8606711881 59 19 18 F (.n 8589967432 29 21 4 F (.n 8589942793 66 21 20 T (.n 8589938760 31 21 18 F (.n 8589938705 66 21 20 F (.n 8589938704 30 21 20 F (.n 8589938698 64 21 20 F E E) E) (.n 8589938753 29 21 18 F (.n 8589938752 11 9 13 F E E) E)) (.n 8589942785 21 9 18 T (.n 8589942784 9 5 12 F (.n 8589938761 68 21 18 F E E) E) (.n 8589942792 30 11 10 F E E))) (.n 8589967370 66 21 10 F (.n 8589967368 10 9 4 T (.n 8589967362 30 21 10 F (.n 8589967361 11 9 22 F E E) E) (.n 8589967369 29 21 10 F E E)) (.n 8589967424 11 9 3 F (.n 8589967377 64 21 10 F (.n 8589967376 21 15 4 T E E) E) (.n 8589967425 31 21 4 F E E)))) (.n 8606711809 8 13 18 F (.n 8589971465 75 17 8 F (.n 8589971457 29 11 20 F (.n 8589971456 10 5 8 F (.n 8589967433 68 21 4 F E E) E) (.n 8589971464 29 11 10 F E E)) (.n 8590000136 21 9 4 T (.n 8590000129 30 11 20 F (.n 8590000128 9 5 2 F E E) E) (.n 8590000137 66 21 10 T E E))) (.n 8606711824 24 13 10 F (.n 8606711817 26 13 22 F (.n 8606711816 10 13 10 F (.n 8606711810 18 13 18 T E E) E) (.n 8606711818 56 19 20 F E E)) (.n 8606711873 26 13 19 F (.n 8606711872 10 13 7 F (.n 8606711825 58 19 20 F E E) E) (.n 8606711880 27 13 3 F E E))))) (.n 8724152385 27 13 13 F (.n 8623489032 21 13 16 F (.n 8606744577 29 9 22 F (.n 8606715912 29 15 22 F (.n 8606715905 20 9 18 T (.n 8606715904 8 3 18 F E E) E) (.n 8606744576 10 3 10 F (.n 8606715913 65 15 22 T E E) E)) (.n 8623489024 6 1 18 F (.n 8606744585 70 15 16 F (.n 8606744584 28 9 10 F E E) E) (.n 8623489025 17 13 18 F E E))) (.n 8724152329 26 13 16 F (.n 8724152322 24 13 20 F (.n 8724152321 10 13 20 F (.n 8623489033 56 13 22 F E E) E) (.n 8724152328 8 13 4 F E E)) (.n 8724152337 56 19 10 F (.n 8724152336 18 13 4 T (.n 8724152330 58 19 10 F E E) E) (.n 8724152384 10 13 1 F E E)))) (.n 8724185097 65 15 16 T (.n 8724156424 29 9 16 F (.n 8724156416 10 3 20 F (.n 8724152393 59 19 4 F (.n 8724152392 26 13 5 F E E) E) (.n 8724156417 28 9 20 F E E)) (.n 8724185089 29 15 16 F (.n 8724185088 8 3 4 F (.n 8724156425 70 15 22 F E E) E) (.n 8724185096 20 9 4 T E E))) (.n 8858370048 6 1 4 F (.n 8740929544 20 13 10 F (.n 8740929537 20 13 20 F (.n 8740929536 7 1 8 F E E) E) (.n 8740929545 57 13 16 F E E)) (.n 8858370057 56 13 16 F (.n 8858370056 17 13 4 F (.n 8858370049 21 13 22 F E E) E) (.n 9663676418 24 13 18 F E E)))))))
private def bstRLR : BST := .n 2181038081 40 13 19 F bstRLRL bstRLRR
private def bstRL : BST := .n 1208225801 190 9 23 F bstRLL bstRLR
private def bstRRLL : BST := (.n 9797894146 53 13 18 F (.n 9663709193 72 15 16 F (.n 9663676553 125 19 1 F (.n 9663676481 26 13 13 F (.n 9663676433 60 19 0 F (.n 9663676426 60 19 6 F (.n 9663676425 27 13 16 F (.n 9663676424 10 13 4 F E E) E) (.n 9663676432 24 13 4 F (.n 9663676427 128 19 6 F E E) E)) (.n 9663676441 128 19 0 F (.n 9663676440 54 13 4 F (.n 9663676434 129 19 0 F E E) E) (.n 9663676480 8 13 1 F E E))) (.n 9663676496 58 19 1 F (.n 9663676489 59 19 1 F (.n 9663676488 26 13 3 F (.n 9663676482 58 19 7 F E E) E) (.n 9663676490 127 19 7 F E E)) (.n 9663676545 56 19 7 F (.n 9663676544 18 13 1 T (.n 9663676497 127 19 1 F E E) E) (.n 9663676552 56 19 1 F E E)))) (.n 9663680584 76 15 21 F (.n 9663680522 168 15 22 F (.n 9663680514 62 15 18 T (.n 9663680513 28 9 18 F (.n 9663680512 10 3 18 F E E) E) (.n 9663680521 72 15 22 F (.n 9663680520 31 9 16 F E E) E)) (.n 9663680576 29 9 13 F (.n 9663680529 176 15 22 F (.n 9663680528 74 15 22 F E E) E) (.n 9663680577 70 15 19 F E E))) (.n 9663684617 184 15 22 F (.n 9663684609 62 9 18 T (.n 9663684608 24 3 18 F (.n 9663680585 180 21 19 F E E) E) (.n 9663684616 74 9 16 F E E)) (.n 9663709186 74 15 16 F (.n 9663709185 31 9 22 F (.n 9663709184 10 3 4 F E E) E) (.n 9663709192 28 9 4 F E E))))) (.n 9680453648 53 13 4 F (.n 9663713289 189 9 16 F (.n 9663709256 70 15 5 F (.n 9663709201 168 15 16 F (.n 9663709200 62 15 4 T (.n 9663709194 176 15 16 F E E) E) (.n 9663709249 76 15 11 F (.n 9663709248 29 9 3 F E E) E)) (.n 9663713281 72 9 22 F (.n 9663713280 27 3 16 F (.n 9663709257 180 21 5 F E E) E) (.n 9663713288 72 9 16 F E E))) (.n 9680453633 20 13 18 F (.n 9663741960 62 9 4 T (.n 9663741953 74 9 22 F (.n 9663741952 24 3 4 F E E) E) (.n 9663741961 184 15 16 F E E)) (.n 9680453641 59 13 22 F (.n 9680453640 22 13 4 F (.n 9680453634 51 13 18 F E E) E) (.n 9680453642 135 13 22 F E E)))) (.n 9680486400 22 3 4 F (.n 9680453705 139 13 15 F (.n 9680453697 57 13 13 F (.n 9680453696 20 13 7 F (.n 9680453649 136 13 16 F E E) E) (.n 9680453704 59 13 3 F E E)) (.n 9680457736 68 15 22 F (.n 9680457729 61 9 18 F (.n 9680457728 20 3 18 F E E) E) (.n 9680457737 164 15 22 F E E))) (.n 9697230849 43 13 18 F (.n 9680486409 165 15 16 F (.n 9680486408 63 9 4 F (.n 9680486401 68 9 22 F E E) E) (.n 9697230848 15 1 18 F E E)) (.n 9797894144 7 1 0 F (.n 9697230857 125 13 22 F (.n 9697230856 48 13 16 F E E) E) (.n 9797894145 22 13 18 F E E)))))) (.n 10737451016 62 9 5 F (.n 9814671369 126 13 16 F (.n 9797898241 63 9 18 F (.n 9797894208 20 13 1 F (.n 9797894154 136 13 22 F (.n 9797894153 59 13 16 F (.n 9797894152 20 13 4 F E E) E) (.n 9797894161 135 13 16 F (.n 9797894160 51 13 4 F E E) E)) (.n 9797894217 139 13 9 F (.n 9797894216 57 13 3 F (.n 9797894209 59 13 13 F E E) E) (.n 9797898240 22 3 18 F E E))) (.n 9797926920 61 9 4 F (.n 9797926912 20 3 4 F (.n 9797898249 165 15 22 F (.n 9797898248 68 9 16 F E E) E) (.n 9797926913 68 15 16 F E E)) (.n 9814671361 47 13 18 F (.n 9814671360 16 1 0 F (.n 9797926921 164 15 16 F E E) E) (.n 9814671368 47 13 4 F E E)))) (.n 10737418304 17 13 1 F (.n 10737418241 21 13 19 F (.n 9932111880 43 13 4 F (.n 9932111873 48 13 22 F (.n 9932111872 15 1 4 F E E) E) (.n 10737418240 6 1 1 F (.n 9932111881 125 13 16 F E E) E)) (.n 10737418256 52 13 5 F (.n 10737418249 60 13 17 F (.n 10737418248 21 13 5 F E E) E) (.n 10737418257 137 13 17 F E E))) (.n 10737422337 62 9 19 F (.n 10737418313 135 19 1 F (.n 10737418312 56 13 3 F (.n 10737418305 56 13 13 F E E) E) (.n 10737422336 21 3 19 F E E)) (.n 10737451008 21 3 5 F (.n 10737422345 166 15 23 F (.n 10737422344 69 9 17 F E E) E) (.n 10737451009 69 9 23 F E E))))) (.n 628138967552 72 6 0 F (.n 550831652872 31 3 4 T (.n 11811160064 13 1 1 F (.n 10871635969 48 13 19 F (.n 10871635968 15 1 1 F (.n 10737451017 166 15 17 F E E) E) (.n 10871635977 127 13 17 F (.n 10871635976 44 13 5 F E E) E)) (.n 11811160073 128 13 17 F (.n 11811160072 45 13 5 F (.n 11811160065 45 13 19 F E E) E) (.n 550831652865 32 0 18 F E E))) (.n 620625133568 184 2 1 F (.n 620624875520 188 2 13 F (.n 550831653376 31 0 0 T (.n 550831652928 31 2 1 T E E) E) (.n 620624904192 188 2 3 F E E)) (.n 628138967048 72 7 16 F (.n 628138967041 72 7 22 F (.n 620626968576 186 0 0 F E E) E) (.n 628138967104 72 6 1 F E E)))) (.n 1109177434112 162 3 4 T (.n 1101661212672 186 4 3 F (.n 628141326336 189 0 0 F (.n 628141096960 192 0 2 F (.n 628141068288 192 0 12 F E E) E) (.n 628143161344 184 0 0 F E E)) (.n 1101663305728 185 0 0 F (.n 1101661470720 169 4 3 T (.n 1101661241344 169 5 5 T E E) E) (.n 1109177405440 188 3 10 F E E))) (.n 1177894780992 166 6 1 F (.n 1177894780929 176 7 22 F (.n 1109179498496 169 1 2 T (.n 1109177663488 187 3 4 F E E) E) (.n 1177894780936 168 7 16 F E E)) (.n 1177894813696 168 1 16 F (.n 1177894785024 176 1 22 F (.n 1177894781440 166 6 0 F E E) E) (.n 1177911558144 136 1 16 F E E)))))))
private def bstRRLR : BST := (.n 9354440871936 166 2 12 F (.n 5025245954048 59 0 4 F (.n 4957468360704 178 0 1 T (.n 4956392259585 31 6 18 F (.n 4406636446208 10 6 0 T (.n 4406636445697 11 6 18 F (.n 1727650594816 128 0 0 F (.n 1246614257664 129 0 0 F E E) E) (.n 4406636445760 10 7 1 T (.n 4406636445704 11 6 4 F E E) E)) (.n 4949012643840 178 4 3 T (.n 4949012414464 178 4 5 T (.n 4949012385792 189 4 3 F E E) E) (.n 4949014478848 187 0 0 F E E))) (.n 4956409036800 27 0 12 F (.n 4956392260096 28 6 0 F (.n 4956392259648 29 6 1 F (.n 4956392259592 29 6 4 F E E) E) (.n 4956392263680 31 0 18 F E E)) (.n 4957468102656 192 2 6 F (.n 4957466001408 26 0 1 F (.n 4956526477312 26 0 4 F E E) E) (.n 4957468131328 190 0 2 F E E)))) (.n 4973572128832 163 7 3 F (.n 4964982194688 62 6 0 T (.n 4964982194177 74 6 18 F (.n 4964982194176 24 0 0 F (.n 4957470195712 162 0 0 T E E) E) (.n 4964982194240 71 7 3 F (.n 4964982194184 71 7 5 F E E) E)) (.n 4973572128769 177 6 18 F (.n 4964998971392 60 1 3 F (.n 4964982198272 74 0 18 F E E) E) (.n 4973572128776 163 7 5 F E E))) (.n 5025111736321 68 6 18 F (.n 4973588905984 128 1 3 F (.n 4973572132864 177 0 18 F (.n 4973572129280 142 6 0 T E E) E) (.n 5025111736320 22 0 0 F E E)) (.n 5025111736832 63 6 0 F (.n 5025111736384 68 6 1 F (.n 5025111736328 68 6 4 F E E) E) (.n 5025128513536 59 0 18 F E E))))) (.n 8804817174528 24 1 1 F (.n 5042291605504 116 0 0 F (.n 5033701671424 147 6 0 F (.n 5033701670913 172 6 18 F (.n 5033701670912 53 0 0 F (.n 5026185478144 59 0 1 F E E) E) (.n 5033701670976 172 6 1 F (.n 5033701670920 172 6 4 F E E) E)) (.n 5033835888640 136 0 2 F (.n 5033718448128 136 0 12 F (.n 5033701675008 172 0 18 F E E) E) (.n 5034775412736 136 0 0 F E E))) (.n 8804682956801 30 6 18 F (.n 5523327942656 115 0 2 F (.n 5514738008064 52 0 2 F (.n 5102421147648 112 0 12 F E E) E) (.n 5583457484800 112 0 2 F E E)) (.n 8804682957312 24 6 0 T (.n 8804682956864 21 7 1 T (.n 8804682956808 30 6 4 F E E) E) (.n 8804699734016 24 1 7 F E E)))) (.n 8821862825984 50 1 1 F (.n 8813272891456 52 7 1 T (.n 8813272891393 73 6 18 F (.n 8813272891392 23 0 0 F (.n 8805756698624 18 1 1 T E E) E) (.n 8813272891400 73 6 4 F E E)) (.n 8813407109120 52 1 1 F (.n 8813289668608 52 1 7 F (.n 8813272891904 52 6 0 T E E) E) (.n 8814346633216 49 1 1 F E E))) (.n 9354438774784 69 0 18 F (.n 9354438770752 64 6 1 F (.n 9354438770696 66 6 4 F (.n 9354438770689 69 6 18 F E E) E) (.n 9354438771200 62 6 0 F E E)) (.n 9354440867904 168 12 0 T (.n 9354440867848 184 12 2 T (.n 9354440867841 196 12 12 F E E) E) (.n 9354440868352 147 0 0 T E E)))))) (.n 13202746245120 54 1 7 F (.n 9423158247936 145 6 0 F (.n 9363028738048 169 0 4 F (.n 9363028705281 174 6 18 F (.n 9354572988416 58 0 4 F (.n 9354457645056 166 0 12 F (.n 9354455547904 60 0 12 F E E) E) (.n 9363028705280 52 0 0 F (.n 9355512512512 56 0 1 F E E) E)) (.n 9363028705792 146 6 0 F (.n 9363028705344 167 7 3 F (.n 9363028705288 169 6 4 F E E) E) (.n 9363028709376 174 0 18 F E E))) (.n 9371618639872 115 0 0 F (.n 9363162923008 134 0 2 F (.n 9363045482496 137 0 12 F (.n 9363028967424 167 1 3 F E E) E) (.n 9364102447104 133 0 0 F E E)) (.n 9423158247432 156 6 4 F (.n 9423158247425 156 6 18 F (.n 9423158247424 48 0 0 F E E) E) (.n 9423158247488 154 6 1 F E E)))) (.n 9904194588672 158 0 18 F (.n 9431748182016 112 0 0 F (.n 9423292465152 127 0 4 F (.n 9423175024640 127 0 18 F (.n 9423160344576 145 0 0 F E E) E) (.n 9424231989248 125 0 1 F E E)) (.n 9904194584640 150 6 1 F (.n 9904194584584 150 6 4 F (.n 9904194584577 158 6 18 F E E) E) (.n 9904194585088 143 6 0 F E E))) (.n 9972914061312 103 0 0 F (.n 9905268326400 122 0 1 F (.n 9904328802304 122 0 4 F (.n 9904211361792 129 0 12 F E E) E) (.n 9912784519168 110 0 0 F E E)) (.n 13202729467968 45 7 1 T (.n 13202729467912 67 6 4 F (.n 13202729467905 67 6 18 F E E) E) (.n 13202729468416 54 6 0 T E E))))) (.n 13761075216384 109 0 0 F (.n 13219909337088 113 0 0 F (.n 13211319402560 109 7 1 T (.n 13211319402496 50 0 0 F (.n 13203803209728 41 1 1 T (.n 13202863685632 54 1 1 F E E) E) (.n 13211319402504 171 6 4 F (.n 13211319402497 171 6 18 F E E) E)) (.n 13211453620224 115 1 1 F (.n 13211336179712 115 1 7 F (.n 13211319403008 115 6 0 T E E) E) (.n 13212393144320 105 1 1 T E E))) (.n 13752485282304 142 6 0 F (.n 13752485281800 152 6 4 F (.n 13752485281793 157 6 18 F (.n 13280038879232 109 0 6 F E E) E) (.n 13752485281856 148 6 1 F E E)) (.n 13752619499520 124 0 4 F (.n 13752502059008 128 0 12 F (.n 13752485285888 157 0 18 F E E) E) (.n 13753559023616 120 0 1 F E E)))) (.n 35184372088833 4 12 18 F (.n 17600775979520 117 6 0 T (.n 17600775979016 153 6 4 F (.n 17600775979009 153 6 18 F (.n 13821204758528 102 0 0 F E E) E) (.n 17600775979072 97 7 1 T E E)) (.n 17601849720832 92 1 1 T (.n 17600910196736 117 1 1 F (.n 17600792756224 117 1 7 F E E) E) (.n 17609365913600 106 0 0 F E E))) (.n 35253091565568 3 0 12 F (.n 35184372089344 3 12 0 T (.n 35184372088896 4 12 1 F (.n 35184372088840 4 12 4 F E E) E) (.n 35185445863425 32 0 23 F E E)) (.n 35743791579144 70 7 4 F (.n 35743791579137 76 6 18 F (.n 35734127902720 3 0 2 F E E) E) (.n 35743791579200 70 6 1 F E E)))))))
private def bstRRL : BST := .n 1178028998656 135 1 16 F bstRRLL bstRRLR
private def bstRRRL : BST := (.n 40200893890560 16 0 0 F (.n 39592099053568 57 1 6 F (.n 36294621134848 134 0 1 F (.n 35813584797696 136 0 1 F (.n 35812511055936 165 6 1 F (.n 35812511055872 59 0 0 F (.n 35743808356352 59 1 2 F (.n 35743791583232 76 0 18 F E E) E) (.n 35812511055880 180 6 4 F (.n 35812511055873 180 6 18 F E E) E)) (.n 35812527833088 139 0 12 F (.n 35812511059968 180 0 18 F (.n 35812511056384 164 6 0 F E E) E) (.n 35812645273600 139 0 2 F E E))) (.n 36293547393088 162 6 1 F (.n 36293547393025 183 6 18 F (.n 35881230532608 127 0 6 F (.n 35821100990464 135 0 0 F E E) E) (.n 36293547393032 160 7 4 T E E)) (.n 36293564170240 136 1 4 F (.n 36293547397120 183 0 18 F (.n 36293547393536 161 6 0 F E E) E) (.n 36293681610752 132 1 4 F E E)))) (.n 39591008534536 29 12 2 F (.n 39582418600000 8 12 1 F (.n 39582418599936 3 0 0 F (.n 36362266869760 127 0 0 F (.n 36302137327616 133 1 4 F E E) E) (.n 39582418599944 10 12 4 F (.n 39582418599937 10 12 18 F E E) E)) (.n 39582435377152 10 0 18 F (.n 39582418604032 10 2 18 F (.n 39582418600448 8 12 0 F E E) E) (.n 39591008534529 29 12 12 F E E))) (.n 39592082276352 25 0 0 F (.n 39591025311744 26 0 12 F (.n 39591008535040 20 6 0 T (.n 39591008534592 26 6 1 T E E) E) (.n 39591142752256 26 0 2 F E E)) (.n 39592082276416 57 6 1 T (.n 39592082276360 75 6 4 F (.n 39592082276353 75 6 18 F E E) E) (.n 39592082276864 57 6 0 T E E))))) (.n 40141838090240 57 0 0 F (.n 40132174417920 22 2 18 F (.n 40132174413824 7 0 0 F (.n 39599598469120 18 0 0 T (.n 39593156018176 55 1 1 F (.n 39592216494080 57 1 0 F E E) E) (.n 39651138076672 7 0 6 F (.n 39600672210944 55 1 0 F E E) E)) (.n 40132174413888 20 12 1 F (.n 40132174413832 20 12 4 F (.n 40132174413825 22 12 18 F E E) E) (.n 40132174414336 20 12 0 F E E))) (.n 40140764348928 61 6 0 F (.n 40140764348424 65 6 4 F (.n 40140764348417 68 12 12 F (.n 40132191191040 22 0 18 F E E) E) (.n 40140764348480 65 6 1 F E E)) (.n 40140781125632 59 0 12 F (.n 40140764381184 65 0 4 F (.n 40140764352512 68 2 12 F E E) E) (.n 40140898566144 57 0 2 F E E)))) (.n 40149354283008 51 0 0 F (.n 40141838094336 182 0 18 F (.n 40141838090304 159 6 1 F (.n 40141838090248 178 6 4 F (.n 40141838090241 182 6 18 F E E) E) (.n 40141838090752 159 6 0 F E E)) (.n 40141972307968 138 0 0 F (.n 40141854867456 139 0 6 F (.n 40141838123008 178 0 4 F E E) E) (.n 40142911832064 132 0 1 F E E))) (.n 40149354287104 173 0 18 F (.n 40149354283072 161 12 0 T (.n 40149354283016 161 12 2 T (.n 40149354283009 173 6 18 F E E) E) (.n 40149354283520 141 6 0 T E E)) (.n 40150428024832 132 0 0 F (.n 40149488500736 132 0 2 F (.n 40149371060224 135 0 12 F E E) E) (.n 40157944217600 114 0 0 F E E)))))) (.n 44066364456960 108 0 6 F (.n 40750649704448 38 0 4 F (.n 40209500602368 126 0 12 F (.n 40209483825153 155 6 18 F (.n 40200893890624 47 12 1 F (.n 40200893890568 47 12 4 F (.n 40200893890561 47 12 18 F E E) E) (.n 40209483825152 47 0 0 F (.n 40200893891072 47 12 0 F E E) E)) (.n 40209483825664 144 6 0 F (.n 40209483825216 155 6 1 F (.n 40209483825160 155 6 4 F E E) E) (.n 40209483829248 155 0 18 F E E))) (.n 40278203301888 101 0 12 F (.n 40218073759744 111 0 0 F (.n 40210557566976 126 0 0 F (.n 40209618042880 126 0 2 F E E) E) (.n 40269613367296 38 0 18 F E E)) (.n 40691593904128 123 0 0 F (.n 40690520162304 44 0 2 F (.n 40681930227712 15 0 4 F E E) E) (.n 40699110096896 108 0 2 F E E)))) (.n 43997644980224 49 0 0 F (.n 43989055046144 51 6 0 T (.n 43989055045640 66 12 2 F (.n 43989055045633 66 12 12 F (.n 43980465111040 6 0 1 F E E) E) (.n 43989055045696 56 6 1 T E E)) (.n 43989189263360 58 0 2 F (.n 43989071822848 58 0 12 F (.n 43989055049728 66 2 12 F E E) E) (.n 43990128787456 55 0 1 F E E))) (.n 43997661757440 133 1 7 F (.n 43997644980288 133 7 1 T (.n 43997644980232 170 6 4 F (.n 43997644980225 170 6 18 F E E) E) (.n 43997644980736 108 6 0 T E E)) (.n 44006234914816 105 0 0 T (.n 43998718722048 130 0 0 F (.n 43997779197952 133 1 1 F E E) E) (.n 44057774522368 44 0 6 F E E))))) (.n 48387235774464 124 0 2 F (.n 44547400794112 108 0 0 F (.n 44538810863616 156 2 12 F (.n 44538810859528 151 6 4 F (.n 44538810859521 156 12 12 F (.n 44530220924928 15 0 1 F E E) E) (.n 44538810860032 141 6 0 F (.n 44538810859584 149 6 1 F E E) E)) (.n 44538945077248 123 0 2 F (.n 44538827636736 127 0 12 F (.n 44538810892288 151 0 4 F E E) E) (.n 44539884601344 121 0 1 F E E))) (.n 48387101556744 152 12 2 F (.n 45088566673408 98 0 0 F (.n 44607530336256 101 0 0 F (.n 44598940401664 38 0 1 F E E) E) (.n 48387101556737 152 12 12 F E E)) (.n 48387101560832 152 2 12 F (.n 48387101557248 114 6 0 T (.n 48387101556800 120 6 1 T E E) E) (.n 48387118333952 124 0 12 F E E)))) (.n 70918499991552 6 0 2 F (.n 70368744177665 9 12 18 F (.n 48455821033472 96 0 6 F (.n 48395691491328 105 0 0 F (.n 48388175298560 118 0 1 F E E) E) (.n 70368744177664 2 0 0 F E E)) (.n 70368744178176 6 12 0 T (.n 70368744177728 9 12 1 F (.n 70368744177672 9 12 4 F E E) E) (.n 70437463654400 6 0 12 F E E))) (.n 70928163672064 181 0 18 F (.n 70928163668032 160 6 1 F (.n 70928163667976 175 7 4 F (.n 70928163667969 181 6 18 F E E) E) (.n 70928163668480 149 6 0 T E E)) (.n 70928297885696 132 1 2 F (.n 70928180445184 135 1 2 F (.n 70928163700736 175 1 4 F E E) E) (.n 70996883144704 125 0 0 F E E)))))))
private def bstRRRR : BST := (.n 79714593017856 103 2 18 F (.n 75325136470016 149 2 2 F (.n 74776471142400 132 1 6 F (.n 74775380623368 64 12 2 F (.n 74766790692864 21 2 18 F (.n 74766790688776 21 12 4 F (.n 74766790688769 21 12 18 F (.n 74766790688768 6 0 0 F E E) E) (.n 74766790689280 17 12 0 F (.n 74766790688832 18 12 1 F E E) E)) (.n 74767864430592 18 0 1 F (.n 74766807465984 21 0 18 F (.n 74766790950912 18 2 1 F E E) E) (.n 74775380623361 64 12 12 F E E))) (.n 74776454365184 55 0 0 F (.n 74775397400576 56 0 12 F (.n 74775380623872 43 6 0 T (.n 74775380623424 56 12 0 T E E) E) (.n 74775514841088 56 0 2 F E E)) (.n 74776454365248 132 6 1 T (.n 74776454365192 179 6 4 F (.n 74776454365185 179 6 18 F E E) E) (.n 74776454365696 121 6 0 T E E)))) (.n 75316546503168 43 12 0 F (.n 74845173841920 121 0 6 F (.n 74783970557952 40 0 0 T (.n 74777528107008 130 0 1 F (.n 74776588582912 132 1 0 F E E) E) (.n 74835510165504 15 0 6 F (.n 74785044299776 119 0 0 T E E) E)) (.n 75316546502664 44 12 4 F (.n 75316546502657 48 12 18 F (.n 75316546502656 15 0 0 F E E) E) (.n 75316546502720 44 12 1 F E E))) (.n 75325136437249 154 12 12 F (.n 75316563279872 48 0 18 F (.n 75316546535424 44 2 4 F (.n 75316546506752 48 2 18 F E E) E) (.n 75316680720384 44 0 4 F E E)) (.n 75325136437760 140 6 0 F (.n 75325136437312 149 12 0 F (.n 75325136437256 149 12 2 F E E) E) (.n 75325136441344 154 2 12 F E E))))) (.n 79164837200384 40 12 0 F (.n 75385282756608 101 0 18 F (.n 75385265979393 101 12 18 F (.n 75326210179072 121 0 0 F (.n 75325270654976 121 0 2 F (.n 75325153214464 125 0 12 F E E) E) (.n 75385265979392 38 0 0 F (.n 75333726371840 107 0 0 F E E) E)) (.n 75385265979904 100 12 0 F (.n 75385265979456 101 12 1 F (.n 75385265979400 101 12 4 F E E) E) (.n 75385265983488 101 2 18 F E E))) (.n 75935021793280 88 0 2 F (.n 75866302316544 37 0 2 F (.n 75453985456128 88 0 12 F (.n 75393855913984 100 0 0 F E E) E) (.n 75874892251136 95 0 2 F E E)) (.n 79164837199880 46 12 4 F (.n 79164837199873 46 12 18 F (.n 79164837199872 14 0 0 F E E) E) (.n 79164837199936 40 12 1 F E E)))) (.n 79173561352192 122 0 2 F (.n 79173427134528 131 6 1 T (.n 79173427134465 150 12 12 F (.n 79164853977088 46 0 18 F (.n 79164837203968 46 2 18 F E E) E) (.n 79173427134472 150 12 2 F E E)) (.n 79173427396608 131 0 1 T (.n 79173427138560 150 2 12 F (.n 79173427134976 107 6 0 T E E) E) (.n 79173443911680 122 0 12 F E E))) (.n 79714593013760 37 0 0 F (.n 79233556676608 37 0 6 F (.n 79182017069056 104 0 0 F (.n 79174500876288 119 0 0 F E E) E) (.n 79242146611200 95 0 6 F E E)) (.n 79714593013824 95 12 1 F (.n 79714593013768 98 12 4 F (.n 79714593013761 103 12 18 F E E) E) (.n 79714593014272 95 12 0 F E E)))))) (.n 110500935368704 102 0 18 F (.n 109951162781696 45 2 18 F (.n 105553116266504 19 12 4 F (.n 83562883710976 35 0 1 F (.n 79714727231488 98 0 4 F (.n 79714609790976 103 0 18 F (.n 79714593046528 98 2 4 F E E) E) (.n 80264348827648 86 0 0 F (.n 79783312490496 88 0 0 F E E) E)) (.n 105553116266496 5 0 0 F (.n 84112639524864 85 0 1 F (.n 83571473645568 91 0 0 F E E) E) (.n 105553116266497 19 12 18 F E E))) (.n 109951162777600 13 0 0 F (.n 105621835743232 13 0 12 F (.n 105553116267008 13 12 0 T (.n 105553116266560 19 12 1 F E E) E) (.n 106102872080384 13 0 2 F E E)) (.n 109951162777664 41 12 1 F (.n 109951162777608 45 12 4 F (.n 109951162777601 45 12 18 F E E) E) (.n 109951162778112 39 12 0 F E E)))) (.n 109960826454016 118 0 0 F (.n 109959752712200 148 12 2 F (.n 109952236519424 41 0 1 F (.n 109951179554816 45 0 18 F (.n 109951163039744 41 2 1 F E E) E) (.n 109959752712193 148 12 12 F E E)) (.n 109959769489408 120 0 12 F (.n 109959752712704 94 6 0 T (.n 109959752712256 120 12 0 T E E) E) (.n 109959886929920 120 0 2 F E E))) (.n 110500918591496 96 12 4 F (.n 110500918591488 36 0 0 F (.n 110019882254336 36 0 6 F (.n 109968342646784 90 0 0 T E E) E) (.n 110500918591489 102 12 18 F E E)) (.n 110500918595584 102 2 18 F (.n 110500918592000 94 12 0 F (.n 110500918591552 96 12 1 F E E) E) (.n 110500918624256 96 2 4 F E E))))) (.n 140806207832064 34 0 12 F (.n 114349226065920 99 0 18 F (.n 114349209288712 99 12 4 F (.n 111050674405376 85 0 2 F (.n 110569638068224 87 0 0 F (.n 110501052809216 96 0 4 F E E) E) (.n 114349209288705 99 12 18 F (.n 114349209288704 35 0 0 F E E) E)) (.n 114349209292800 99 2 18 F (.n 114349209289216 90 12 0 F (.n 114349209288768 91 12 1 F E E) E) (.n 114349209550848 91 2 1 F E E))) (.n 140737488355328 12 0 0 F (.n 114898965102592 85 0 0 F (.n 114417928765440 85 0 6 F (.n 114350283030528 91 0 1 F E E) E) (.n 118747255799808 83 0 0 F E E)) (.n 140737488355392 42 12 1 F (.n 140737488355336 42 12 4 F (.n 140737488355329 42 12 18 F E E) E) (.n 140737488355840 34 12 0 T E E)))) (.n 145136608608256 92 0 1 F (.n 145135534866496 92 12 1 F (.n 145135534866433 97 12 18 F (.n 145135534866432 34 0 0 F (.n 141287244169216 34 0 2 F E E) E) (.n 145135534866440 97 12 4 F E E)) (.n 145135535128576 92 2 1 F (.n 145135534870528 97 2 18 F (.n 145135534866944 89 12 0 F E E) E) (.n 145135551643648 97 0 18 F E E))) (.n 175921860444161 93 12 18 F (.n 149533581377536 82 0 0 F (.n 145685290680320 84 0 0 F (.n 145204254343168 84 0 6 F E E) E) (.n 175921860444160 33 0 0 F E E)) (.n 175921860444672 81 12 0 T (.n 175921860444224 93 12 1 F (.n 175921860444168 93 12 4 F E E) E) (.n 180319906955264 81 0 0 F E E)))))))
private def bstRRR : BST := .n 71477919481856 122 0 0 F bstRRRL bstRRRR
private def bstRR : BST := .n 35743791579648 65 6 0 T bstRRL bstRRR
private def bstR : BST := .n 9663676419 54 13 18 F bstRL bstRR
private def bst : BST := .n 1073746001 151 21 21 F bstL bstR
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
    (hlt : sp.all (fun x => x.1 < 208) = true) :
    (fromSparse sp).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 =
      avg X (fun Y => evalPoly Y ws * (evalPoly Y fa) ^ 2) :=
  fromSparse_evalSum_diag X bst canonTree bst_valid ws fa sp hws hfa heq hlt
private lemma cE (X : Matrix (Fin 4) (Fin 4) ℝ) {ws fa fb : LP} {sp : LS}
    (hws : deg1 ws) (hfa : deg2 fa) (hfb : deg2 fb) (heq : okC ws fa fb sp)
    (hlt : sp.all (fun x => x.1 < 208) = true) :
    (fromSparse sp).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 =
      avg X (fun Y => evalPoly Y ws * (2 * evalPoly Y fa * evalPoly Y fb)) :=
  fromSparse_evalSum_cross X bst canonTree bst_valid ws fa fb sp hws hfa hfb heq hlt

/-! ## Certificate I (IneqI) -/

private def D_I : Int := 95007375360
private def tList_I : LP := [(-103089600,2),(-144325440,4),(-865952640,18),(-1298928960,65538),(742245120,32769),(1979320320,1073774593),(1979320320,35185445863425)]
private def targ_I : BTree Int := addHits bst tList_I (BTree.zero 8)
private theorem targ_I_miss : BTree.getInt 8 255 targ_I = 0 := rfl

private def wI0_0 : LP := [(1,0)]
private theorem wI0_0d : deg1 wI0_0 := rfl
private theorem wI0e : wI0_0 = expandW [] := rfl
private def fI0_0 : LP := [(1,4096),(1,32768),(-2,262144),(-1,16777216),(-1,134217728),(2,1073741824),(3,4097),(-3,16777217),(2,32776),(-2,134217736)]
private theorem fI0_0d : deg2 fI0_0 := rfl
private def fI0_1 : LP := [(-5,262208),(5,1073741888),(-5,8192),(5,36864),(-2,266240),(-3,65536),(-3,294912),(8,524288),(5,33554432),(-5,150994944)]
private theorem fI0_1d : deg2 fI0_1 := rfl
private def fI0_2 : LP := [(2,1090519040),(3,268435456),(3,1207959552),(-8,2147483648)]
private theorem fI0_2d : deg2 fI0_2 := rfl
private def bI0_0_0_0 : LS := [(2,12),(3,-24),(4,12),(6,20),(7,-20),(8,-20),(10,20),(14,26),(15,-26),(25,24),(26,-24)]
private theorem bI0_0_0_0k : okD wI0_0 fI0_0 bI0_0_0_0 := rfl
private def bI0_0_0_1 : LS := [(5,-58),(6,206),(7,-90),(8,-90),(9,-58),(10,90),(13,-72),(15,72),(17,76),(18,22),(20,-102),(24,-22),(25,-100),(26,100),(28,26)]
private theorem bI0_0_0_1k : okC wI0_0 fI0_0 fI0_1 bI0_0_0_1 := rfl
private def bI0_0_0_2 : LS := [(5,-38),(6,86),(7,-10),(8,-10),(9,-38),(10,10),(13,-12),(15,12),(17,-24),(18,62),(20,-2),(24,-62),(28,26)]
private theorem bI0_0_0_2k : okC wI0_0 fI0_0 fI0_2 bI0_0_0_2 := rfl
private def bI0_0_1_1 : LS := [(12,123),(13,-252),(14,-35),(15,114),(17,50),(18,240),(20,-150),(23,50),(24,-240),(25,-50),(26,50),(28,100)]
private theorem bI0_0_1_1k : okD wI0_0 fI0_1 bI0_0_1_1 := rfl
private def bI0_0_1_2 : LS := [(13,-90),(14,-196),(15,140),(17,50),(18,164),(20,-50),(23,146),(24,-164),(25,-26),(26,26)]
private theorem bI0_0_1_2k : okC wI0_0 fI0_1 fI0_2 bI0_0_1_2 := rfl
private def bI0_0_2_2 : LS := [(12,73),(13,-62),(14,-35),(15,24)]
private theorem bI0_0_2_2k : okD wI0_0 fI0_2 bI0_0_2_2 := rfl
private def tI0 : LS := [(2,12),(3,-24),(4,12),(5,-96),(6,312),(7,-120),(8,-120),(9,-96),(10,120),(12,196),(13,-488),(14,-240),(15,336),(17,152),(18,488),(20,-304),(23,196),(24,-488),(25,-152),(26,152),(28,152)]
private theorem tI0k : (((fromSparse bI0_0_0_0).addTree ((fromSparse bI0_0_0_1).addTree (fromSparse bI0_0_0_2))).addTree ((fromSparse bI0_0_1_1).addTree ((fromSparse bI0_0_1_2).addTree (fromSparse bI0_0_2_2)))).eqTree (fromSparse tI0) = true := rfl
private lemma tI0_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tI0).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tI0k]
  simp only [evalSum_addTree8]
  rw [dE X wI0_0d fI0_0d bI0_0_0_0k rfl,
      cE X wI0_0d fI0_0d fI0_1d bI0_0_0_1k rfl,
      cE X wI0_0d fI0_0d fI0_2d bI0_0_0_2k rfl,
      dE X wI0_0d fI0_1d bI0_0_1_1k rfl,
      cE X wI0_0d fI0_1d fI0_2d bI0_0_1_2k rfl,
      dE X wI0_0d fI0_2d bI0_0_2_2k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [] (by decide) (by decide)
    (fun Y => evalPoly Y fI0_0 + evalPoly Y fI0_1 + evalPoly Y fI0_2)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wI0e]
  exact (sq_blocks_3 (evalPoly Y wI0_0) (evalPoly Y fI0_0) (evalPoly Y fI0_1) (evalPoly Y fI0_2)).symm

private def wI1_0 : LP := [(1,0)]
private theorem wI1_0d : deg1 wI1_0 := rfl
private theorem wI1e : wI1_0 = expandW [] := rfl
private def fI1_0 : LP := [(6,4097),(-6,32776),(-4,1073741832),(5,134221824)]
private theorem fI1_0d : deg2 fI1_0 := rfl
private def tI1 : LS := [(14,72),(20,-60),(21,108),(23,41),(25,-72),(29,-88)]
private theorem tI1k : okD wI1_0 fI1_0 tI1 := rfl
private lemma tI1_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tI1).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wI1_0d fI1_0d tI1k rfl, wI1e]
  exact avg_expandW_sq_nonneg X hXnn [] (by decide) (by decide) (fun Y => evalPoly Y fI1_0)

private def wI2_0 : LP := [(1,0)]
private theorem wI2_0d : deg1 wI2_0 := rfl
private theorem wI2e : wI2_0 = expandW [] := rfl
private def fI2_0 : LP := [(1,9),(-1,4097),(-1,134217736),(1,266240),(-1,1074003968)]
private theorem fI2_0d : deg2 fI2_0 := rfl
private def tI2 : LS := [(14,5),(17,-8),(26,8),(28,-4)]
private theorem tI2k : okD wI2_0 fI2_0 tI2 := rfl
private lemma tI2_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tI2).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wI2_0d fI2_0d tI2k rfl, wI2e]
  exact avg_expandW_sq_nonneg X hXnn [] (by decide) (by decide) (fun Y => evalPoly Y fI2_0)

private def wI3_0 : LP := [(1,0)]
private theorem wI3_0d : deg1 wI3_0 := rfl
private theorem wI3e : wI3_0 = expandW [] := rfl
private def fI3_0 : LP := [(3,16777217),(6,32776),(-5,134217736),(3,1073774592)]
private theorem fI3_0d : deg2 fI3_0 := rfl
private def tI3 : LS := [(14,70),(15,-60),(20,-30),(21,36),(23,9),(25,-30),(26,36),(29,18)]
private theorem tI3k : okD wI3_0 fI3_0 tI3 := rfl
private lemma tI3_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tI3).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wI3_0d fI3_0d tI3k rfl, wI3e]
  exact avg_expandW_sq_nonneg X hXnn [] (by decide) (by decide) (fun Y => evalPoly Y fI3_0)

private def wI4_0 : LP := [(1,0)]
private theorem wI4_0d : deg1 wI4_0 := rfl
private theorem wI4e : wI4_0 = expandW [] := rfl
private def fI4_0 : LP := [(1,4096),(-1,32768),(-1,16777216),(1,134217728),(1,9),(-1,65),(2,4097),(-2,16777217),(-1,16),(-2,32776)]
private theorem fI4_0d : deg2 fI4_0 := rfl
private def fI4_1 : LP := [(2,134217736),(1,128),(-1,1073741888),(-3,8192),(-1,36864),(2,266240),(4,65536),(-2,294912),(-1,134250496),(-1,524288)]
private theorem fI4_1d : deg2 fI4_1 := rfl
private def fI4_2 : LP := [(1,1074003968),(3,33554432),(-2,1090519040),(-3,268435456),(2,1207959552)]
private theorem fI4_2d : deg2 fI4_2 := rfl
private def bI4_0_0_0 : LS := [(2,4),(3,-8),(4,4),(6,12),(7,-12),(8,-12),(10,12),(12,1),(13,2),(14,14),(15,-8),(17,-4),(20,4),(25,-8),(26,8)]
private theorem bI4_0_0_0k : okD wI4_0 fI4_0 bI4_0_0_0 := rfl
private def bI4_0_0_1 : LS := [(5,-14),(6,40),(7,-12),(8,-12),(9,-14),(10,12),(13,-34),(14,-10),(15,12),(17,22),(18,42),(20,-28),(23,8),(24,-26),(25,-10),(26,14),(28,10)]
private theorem bI4_0_0_1k : okC wI4_0 fI4_0 fI4_1 bI4_0_0_1 := rfl
private def bI4_0_0_2 : LS := [(5,-12),(6,32),(7,-8),(8,-8),(9,-12),(10,8),(13,-12),(14,6),(15,24),(17,8),(18,2),(20,-26),(23,-6),(24,-16),(25,4),(26,-8),(28,18)]
private theorem bI4_0_0_2k : okC wI4_0 fI4_0 fI4_2 bI4_0_0_2 := rfl
private def bI4_0_1_1 : LS := [(12,27),(13,-40),(14,-13),(15,36),(17,6),(18,12),(20,-16),(23,2),(24,-22),(25,-4),(26,2),(28,10)]
private theorem bI4_0_1_1k : okD wI4_0 fI4_1 bI4_0_1_1 := rfl
private def bI4_0_1_2 : LS := [(13,-8),(14,-42),(17,4),(18,60),(20,-6),(23,42),(24,-52),(25,-18),(26,20)]
private theorem bI4_0_1_2k : okC wI4_0 fI4_1 fI4_2 bI4_0_1_2 := rfl
private def bI4_0_2_2 : LS := [(12,18),(13,-24),(14,-9),(15,16)]
private theorem bI4_0_2_2k : okD wI4_0 fI4_2 bI4_0_2_2 := rfl
private def tI4 : LS := [(2,4),(3,-8),(4,4),(5,-26),(6,84),(7,-32),(8,-32),(9,-26),(10,32),(12,46),(13,-116),(14,-54),(15,80),(17,36),(18,116),(20,-72),(23,46),(24,-116),(25,-36),(26,36),(28,38)]
private theorem tI4k : (((fromSparse bI4_0_0_0).addTree ((fromSparse bI4_0_0_1).addTree (fromSparse bI4_0_0_2))).addTree ((fromSparse bI4_0_1_1).addTree ((fromSparse bI4_0_1_2).addTree (fromSparse bI4_0_2_2)))).eqTree (fromSparse tI4) = true := rfl
private lemma tI4_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tI4).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tI4k]
  simp only [evalSum_addTree8]
  rw [dE X wI4_0d fI4_0d bI4_0_0_0k rfl,
      cE X wI4_0d fI4_0d fI4_1d bI4_0_0_1k rfl,
      cE X wI4_0d fI4_0d fI4_2d bI4_0_0_2k rfl,
      dE X wI4_0d fI4_1d bI4_0_1_1k rfl,
      cE X wI4_0d fI4_1d fI4_2d bI4_0_1_2k rfl,
      dE X wI4_0d fI4_2d bI4_0_2_2k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [] (by decide) (by decide)
    (fun Y => evalPoly Y fI4_0 + evalPoly Y fI4_1 + evalPoly Y fI4_2)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wI4e]
  exact (sq_blocks_3 (evalPoly Y wI4_0) (evalPoly Y fI4_0) (evalPoly Y fI4_1) (evalPoly Y fI4_2)).symm

private def wI5_0 : LP := [(1,0)]
private theorem wI5_0d : deg1 wI5_0 := rfl
private theorem wI5e : wI5_0 = expandW [] := rfl
private def fI5_0 : LP := [(1,9),(-1,4097),(-1,134217736),(1,266240),(-1,1074003968),(1,1207959552)]
private theorem fI5_0d : deg2 fI5_0 := rfl
private def tI5 : LS := [(14,6),(17,-12),(26,12),(28,-6)]
private theorem tI5k : okD wI5_0 fI5_0 tI5 := rfl
private lemma tI5_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tI5).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wI5_0d fI5_0d tI5k rfl, wI5e]
  exact avg_expandW_sq_nonneg X hXnn [] (by decide) (by decide) (fun Y => evalPoly Y fI5_0)

private def rI0 : List (Int × Bool × Nat × Nat) := [(251280900,F,0,35184372088832),(-91492020,F,3,35184372088832),(-25514676,F,0,70368744177664),(-76544028,F,3,70368744177664),(-47163492,F,0,39582418599936),(251280900,F,3,39582418599936),(-596888784,T,0,39582418599936),(989660160,F,0,4406636445696),(-7216272,F,3,105553116266496),(-4874098680,F,0,74766790688768),(-323701344,F,3,74766790688768),(3352624512,T,0,74766790688768),(2206475940,T,2,74766790688768),(-923692920,F,0,40132174413824),(-901219376,F,3,40132174413824),(901219376,T,0,40132174413824),(2345181192,F,0,39591008534528),(-337321296,F,2,39591008534528),(-1062657684,F,2,8804682956800),(-2378030544,F,0,4956392259584),(1779965208,F,2,4956392259584),(-1779965208,T,0,4956392259584),(1979320320,F,0,550831652864)]
private theorem rI0k : rI0.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reI0 : LS := [(2,91492020),(3,23195160),(4,-753842700),(5,76544028),(6,-247415040),(7,94326984),(8,94326984),(9,76544028),(10,-94326984),(11,-1979320320),(12,7216272),(13,345350160),(14,-1882774596),(15,-1563696),(17,4874098680),(18,-345350160),(20,425897568),(21,-309676176),(23,1062657684),(24,345350160),(25,337321296),(26,-5230469016),(28,2378030544),(29,65698704),(32,-1979320320)]
private theorem reI0k : (accRelsChunk bst rI0).eqTree (fromSparse reI0) = true := rfl
private theorem glob_I : (targ_I.addTree ((((fromSparse tI0).scale 64431).addTree (((fromSparse tI1).scale 1553076).addTree ((fromSparse tI2).scale 31840620))).addTree ((((fromSparse tI3).scale 3942888).addTree ((fromSparse tI4).scale 2706102)).addTree (((fromSparse tI5).scale 393882242).addTree (fromSparse reI0))))).allZero = true := rfl

private lemma cert_IneqI (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : IsDS M) :
    M.permanent ≤ 3 / 32 + (5 / 64 : ℝ) * frobSq (M - J4) + (7 / 64 : ℝ) * frobSq (M - J4) ^ 2 := by
  set X : Matrix (Fin 4) (Fin 4) ℝ := M - J4
  have hMJ : M = J4 + X := by ext i j; simp [X]
  have hrow : ∀ i, ∑ j, X i j = 0 := by
    intro i; simp [X, J4_apply, Finset.sum_sub_distrib, hM.2.1 i]
  have hcol : ∀ j, ∑ i, X i j = 0 := by
    intro j; simp [X, J4_apply, Finset.sum_sub_distrib, hM.2.2 j]
  have hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j := by
    intro i j; have h0 := hM.1 i j; have hXij : X i j = M i j - 1 / 4 := by simp [X, J4_apply]
    linarith
  have : IsFull8 targ_I := ⟨isFull_addHits bst tList_I (BTree.isFull_zero 8)⟩
  have hglob := BTree.evalSum_allZero (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 glob_I
  simp only [evalSum_addTree8, BTree.evalSum_scale] at hglob
  rw [targ_I] at hglob
  rw [addHits_zero_evalSum X bst canonTree bst_valid tList_I targ_I_miss,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rI0 reI0 rI0k reI0k rfl] at hglob
  have htarg : avg X (fun Y => evalPoly Y tList_I) = -(D_I : ℝ) * (3 / 32 + (5 / 64 : ℝ) * frobSq X + (7 / 64 : ℝ) * frobSq X ^ 2 - M.permanent) := by
    have hc0 : ((-103089600 : Int) : ℝ) * (4608 : ℝ) = -(D_I : ℝ) * (5 : ℝ) := by
      exact_mod_cast (by decide : (-103089600 : Int) * 4608 = -D_I * 5)
    have hc1 : ((-144325440 : Int) : ℝ) * (4608 : ℝ) = -(D_I : ℝ) * (7 : ℝ) := by
      exact_mod_cast (by decide : (-144325440 : Int) * 4608 = -D_I * 7)
    have hc2 : ((-865952640 : Int) : ℝ) * (768 : ℝ) = -(D_I : ℝ) * (7 : ℝ) := by
      exact_mod_cast (by decide : (-865952640 : Int) * 768 = -D_I * 7)
    have hc3 : ((-1298928960 : Int) : ℝ) * (512 : ℝ) = -(D_I : ℝ) * (7 : ℝ) := by
      exact_mod_cast (by decide : (-1298928960 : Int) * 512 = -D_I * 7)
    have hc4 : ((742245120 : Int) : ℝ) * (384 : ℝ) = -(D_I : ℝ) * (-3 : ℝ) := by
      exact_mod_cast (by decide : (742245120 : Int) * 384 = -D_I * -3)
    have hc5 : ((1979320320 : Int) : ℝ) * (48 : ℝ) = -(D_I : ℝ) * (-1 : ℝ) := by
      exact_mod_cast (by decide : (1979320320 : Int) * 48 = -D_I * -1)
    have hc6 : ((1979320320 : Int) : ℝ) * (48 : ℝ) = -(D_I : ℝ) * (-1 : ℝ) := by
      exact_mod_cast (by decide : (1979320320 : Int) * 48 = -D_I * -1)
    dsimp only [tList_I, evalPoly]
    simp only [evalPack_2, evalPack_4, evalPack_18, evalPack_65538, evalPack_target2, evalPack_target3, evalPack_target4, add_zero]
    simp only [avg_add, avg_smul]
    have hper := permanent_J4_add_expansion hrow hcol
    rw [← hMJ] at hper
    have hs1 := avg_sq_eq X
    have hs2 := frobSq_sq_eq_avg X
    linear_combination
      (1 / (64 * 72) : ℝ) * hc0 * avg X (fun Y => Y 0 0 ^ 2) +
      (1 / (64 * 72) : ℝ) * hc1 * avg X (fun Y => Y 0 0 ^ 4) +
      (1 / (64 * 12) : ℝ) * hc2 * avg X (fun Y => Y 0 0 ^ 2 * Y 0 1 ^ 2) +
      (1 / (64 * 8) : ℝ) * hc3 * avg X (fun Y => Y 0 0 ^ 2 * Y 1 1 ^ 2) +
      (1 / (8 * 48) : ℝ) * hc4 * avg X (fun Y => Y 0 0 * Y 1 1) +
      (1 / 48 : ℝ) * hc5 * avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) +
      (1 / 48 : ℝ) * hc6 * avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) -
      ((5 / 4608 : ℝ) * (D_I : ℝ)) * hs1 +
      ((7 / 64 : ℝ) * (D_I : ℝ)) * hs2 -
      ((1 / 48 : ℝ) * (D_I : ℝ)) * hper
  rw [htarg, neg_mul] at hglob
  have hDQeq := neg_add_eq_zero.mp hglob
  have ht0 : 0 ≤ ((64431 : Int) : ℝ) * (fromSparse tI0).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 64431)) (tI0_nn X hXnn)
  have ht1 : 0 ≤ ((1553076 : Int) : ℝ) * (fromSparse tI1).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1553076)) (tI1_nn X hXnn)
  have ht2 : 0 ≤ ((31840620 : Int) : ℝ) * (fromSparse tI2).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 31840620)) (tI2_nn X hXnn)
  have ht3 : 0 ≤ ((3942888 : Int) : ℝ) * (fromSparse tI3).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 3942888)) (tI3_nn X hXnn)
  have ht4 : 0 ≤ ((2706102 : Int) : ℝ) * (fromSparse tI4).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 2706102)) (tI4_nn X hXnn)
  have ht5 : 0 ≤ ((393882242 : Int) : ℝ) * (fromSparse tI5).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 393882242)) (tI5_nn X hXnn)
  have hDQ : 0 ≤ (D_I : ℝ) * (3 / 32 + (5 / 64 : ℝ) * frobSq X + (7 / 64 : ℝ) * frobSq X ^ 2 - M.permanent) := by
    rw [hDQeq]
    exact add_nonneg (add_nonneg (ht0) (add_nonneg (ht1) (ht2))) (add_nonneg (add_nonneg (ht3) (ht4)) (add_nonneg (ht5) (le_refl (0 : ℝ))))
  have hDpos : (0 : ℝ) < (D_I : ℝ) := by exact_mod_cast (by decide : (0 : Int) < D_I)
  have hres := nonneg_of_mul_nonneg_right hDQ hDpos
  linarith

/-! ## Certificate A (L1) -/

private def D_A : Int := 88000918397277197426207704326802636800
private def tList_A : LP := [(-687507174978728104892247690053145600,32769),(-1833352466609941613045993840141721600,1073774593),(-1833352466609941613045993840141721600,35185445863425),(1193588845449180737660152239675600,2),(71615330726950844259609134380536000,4),(429691984361705065557654806283216000,18),(644537976542557598336482209424824000,36873)]
private def targ_A : BTree Int := addHits bst tList_A (BTree.zero 8)
private theorem targ_A_miss : BTree.getInt 8 255 targ_A = 0 := rfl

private def wA0_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wA0_0d : deg1 wA0_0 := rfl
private theorem wA0e : wA0_0 = expandW [0,5] := rfl
private def fA0_0 : LP := [(1,16),(-1,8192)]
private theorem fA0_0d : deg2 fA0_0 := rfl
private def tA0 : LS := [(12,2),(23,-2),(34,16),(49,-16),(89,32),(130,-32)]
private theorem tA0k : okD wA0_0 fA0_0 tA0 := rfl
private lemma tA0_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA0).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wA0_0d fA0_0d tA0k rfl, wA0e]
  exact avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide) (fun Y => evalPoly Y fA0_0)

private def wA1_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA1_0d : deg1 wA1_0 := rfl
private theorem wA1e : wA1_0 = expandW [0,1] := rfl
private def fA1_0 : LP := [(4,4097),(4,16777217),(-4,32776),(-4,134217736),(3,8192),(3,16781312)]
private theorem fA1_0d : deg2 fA1_0 := rfl
private def fA1_1 : LP := [(-3,65536),(-3,134250496),(3,33554432),(-3,268435456)]
private theorem fA1_1d : deg2 fA1_1 := rfl
private def bA1_0_0_0 : LS := [(12,9),(13,42),(14,73),(15,136),(18,-24),(24,-24),(25,-64),(26,-112),(34,36),(35,352),(36,328),(37,324),(40,256),(41,96),(42,36),(43,256),(44,288),(45,72),(46,36),(49,-96),(52,-96),(55,-608),(56,-512),(57,-192),(58,-288),(90,1024),(91,384),(92,144),(94,1024),(95,1152),(96,288),(98,144),(119,-1024),(130,-384),(131,-1024),(132,-768),(133,-384)]
private theorem bA1_0_0_0k : okD wA1_0 fA1_0 bA1_0_0_0 := rfl
private def bA1_0_0_1 : LS := [(13,90),(15,120),(18,-126),(23,-18),(24,-72),(25,-18),(26,-48),(35,288),(36,72),(37,552),(40,-144),(41,288),(44,480),(45,72),(46,72),(49,-288),(51,-216),(52,-432),(55,-288),(56,-216),(57,-336),(58,-480),(91,1152),(95,1920),(96,288),(98,288),(119,-288),(130,-1152),(132,-1632),(133,-1152),(134,-288),(138,-288)]
private theorem bA1_0_0_1k : okC wA1_0 fA1_0 fA1_1 bA1_0_0_1 := rfl
private def bA1_0_1_1 : LS := [(12,27),(13,36),(14,9),(18,-18),(23,-18),(34,108),(36,144),(37,108),(40,-144),(42,108),(45,144),(46,108),(51,-72),(52,-144),(56,-72),(92,432),(96,576),(98,432),(119,-288),(132,-288),(134,-288)]
private theorem bA1_0_1_1k : okD wA1_0 fA1_1 bA1_0_1_1 := rfl
private def tA1 : LS := [(12,36),(13,168),(14,82),(15,256),(18,-168),(23,-36),(24,-96),(25,-82),(26,-160),(34,144),(35,640),(36,544),(37,984),(40,-32),(41,384),(42,144),(43,256),(44,768),(45,288),(46,216),(49,-384),(51,-288),(52,-672),(55,-896),(56,-800),(57,-528),(58,-768),(90,1024),(91,1536),(92,576),(94,1024),(95,3072),(96,1152),(98,864),(119,-1600),(130,-1536),(131,-1024),(132,-2688),(133,-1536),(134,-576),(138,-288)]
private theorem tA1k : ((fromSparse bA1_0_0_0).addTree ((fromSparse bA1_0_0_1).addTree (fromSparse bA1_0_1_1))).eqTree (fromSparse tA1) = true := rfl
private lemma tA1_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA1).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA1k]
  simp only [evalSum_addTree8]
  rw [dE X wA1_0d fA1_0d bA1_0_0_0k rfl,
      cE X wA1_0d fA1_0d fA1_1d bA1_0_0_1k rfl,
      dE X wA1_0d fA1_1d bA1_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide)
    (fun Y => evalPoly Y fA1_0 + evalPoly Y fA1_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA1e]
  exact (sq_blocks_2 (evalPoly Y wA1_0) (evalPoly Y fA1_0) (evalPoly Y fA1_1)).symm

private def wA2_0 : LP := [(1,0)]
private theorem wA2_0d : deg1 wA2_0 := rfl
private theorem wA2e : wA2_0 = expandW [] := rfl
private def fA2_0 : LP := [(1,9),(-1,65),(1,4097),(2,32769),(-1,262145),(-1,16777217),(-1,134217729),(2,4104),(1,32776),(-1,262152)]
private theorem fA2_0d : deg2 fA2_0 := rfl
private def fA2_1 : LP := [(-1,16777224),(1,1073741832),(-1,4160),(-1,32832),(-2,262208),(1,134217792),(1,1073741888),(1,36864),(-1,134221824),(1,1073745920)]
private theorem fA2_1d : deg2 fA2_1 := rfl
private def fA2_2 : LP := [(-1,294912),(-1,16809984),(-1,134250496),(1,17039360),(1,1074003968),(-2,150994944),(1,1090519040),(1,1207959552)]
private theorem fA2_2d : deg2 fA2_2 := rfl
private def bA2_0_0_0 : LS := [(14,5),(15,-4),(17,2),(18,22),(20,-10),(21,-10),(23,11),(24,-10),(25,10),(26,-18),(29,4),(30,2)]
private theorem bA2_0_0_0k : okD wA2_0 fA2_0 bA2_0_0_0 := rfl
private def bA2_0_0_1 : LS := [(17,6),(18,14),(20,-14),(21,2),(24,-18),(25,-2),(26,-44),(28,4),(29,38),(30,10)]
private theorem bA2_0_0_1k : okC wA2_0 fA2_0 fA2_1 bA2_0_0_1 := rfl
private def bA2_0_0_2 : LS := [(15,-2),(18,6),(20,-20),(21,-12),(24,-6),(25,-6),(26,-18),(28,16),(29,40),(30,-2)]
private theorem bA2_0_0_2k : okC wA2_0 fA2_0 fA2_2 bA2_0_0_2 := rfl
private def bA2_0_1_1 : LS := [(14,6),(15,-4),(18,10),(20,-12),(21,-8),(23,7),(24,-6),(25,2),(26,-6),(28,2),(29,10)]
private theorem bA2_0_1_1k : okD wA2_0 fA2_1 bA2_0_1_1 := rfl
private def bA2_0_1_2 : LS := [(15,-4),(17,6),(18,18),(20,-18),(21,-6),(24,2),(26,-12),(28,8),(29,8)]
private theorem bA2_0_1_2k : okC wA2_0 fA2_1 fA2_2 bA2_0_1_2 := rfl
private def bA2_0_2_2 : LS := [(14,9),(15,-6),(17,6),(18,10),(20,-6),(21,-6),(23,2),(24,-2),(25,-4),(26,-2)]
private theorem bA2_0_2_2k : okD wA2_0 fA2_2 bA2_0_2_2 := rfl
private def tA2 : LS := [(14,20),(15,-20),(17,20),(18,80),(20,-80),(21,-40),(23,20),(24,-40),(26,-100),(28,30),(29,100),(30,10)]
private theorem tA2k : (((fromSparse bA2_0_0_0).addTree ((fromSparse bA2_0_0_1).addTree (fromSparse bA2_0_0_2))).addTree ((fromSparse bA2_0_1_1).addTree ((fromSparse bA2_0_1_2).addTree (fromSparse bA2_0_2_2)))).eqTree (fromSparse tA2) = true := rfl
private lemma tA2_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA2).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA2k]
  simp only [evalSum_addTree8]
  rw [dE X wA2_0d fA2_0d bA2_0_0_0k rfl,
      cE X wA2_0d fA2_0d fA2_1d bA2_0_0_1k rfl,
      cE X wA2_0d fA2_0d fA2_2d bA2_0_0_2k rfl,
      dE X wA2_0d fA2_1d bA2_0_1_1k rfl,
      cE X wA2_0d fA2_1d fA2_2d bA2_0_1_2k rfl,
      dE X wA2_0d fA2_2d bA2_0_2_2k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [] (by decide) (by decide)
    (fun Y => evalPoly Y fA2_0 + evalPoly Y fA2_1 + evalPoly Y fA2_2)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA2e]
  exact (sq_blocks_3 (evalPoly Y wA2_0) (evalPoly Y fA2_0) (evalPoly Y fA2_1) (evalPoly Y fA2_2)).symm

private def wA3_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wA3_0d : deg1 wA3_0 := rfl
private theorem wA3e : wA3_0 = expandW [0,5] := rfl
private def fA3_0 : LP := [(1,65),(1,262145),(-1,16777217),(-1,134217729),(1,16),(-1,32832)]
private theorem fA3_0d : deg2 fA3_0 := rfl
private def fA3_1 : LP := [(-1,8192),(-1,294912),(1,16809984),(1,134250496)]
private theorem fA3_1d : deg2 fA3_1 := rfl
private def bA3_0_0_0 : LS := [(12,1),(14,2),(15,2),(17,-6),(18,2),(21,-4),(23,3),(26,-2),(28,2),(29,2),(30,-2),(34,8),(35,8),(37,8),(39,-8),(40,-24),(41,16),(43,-8),(45,-16),(46,8),(50,12),(52,4),(67,-8),(89,16),(95,32),(99,32),(107,-64),(110,-32),(115,48),(122,32),(124,64),(131,-32),(134,-32),(142,-64),(146,32),(148,-32),(163,-32),(167,32)]
private theorem bA3_0_0_0k : okD wA3_0 fA3_0 bA3_0_0_0 := rfl
private def bA3_0_0_1 : LS := [(15,4),(17,-2),(18,-2),(21,-2),(23,-2),(26,-6),(28,6),(29,6),(30,-2),(37,16),(40,-24),(41,8),(43,8),(45,-8),(49,-16),(52,-24),(56,8),(58,-40),(62,40),(64,24),(67,-8),(71,16),(95,64),(107,-32),(110,-96),(122,96),(124,32),(130,-32),(131,-64),(134,-96),(142,-32),(146,96),(163,-32),(167,96)]
private theorem bA3_0_0_1k : okC wA3_0 fA3_0 fA3_1 bA3_0_0_1 := rfl
private def bA3_0_1_1 : LS := [(12,1),(14,2),(15,2),(17,-4),(21,-2),(23,1),(34,8),(35,8),(37,8),(39,-8),(40,-16),(41,8),(45,-8),(46,8),(50,4),(52,4),(56,-8),(58,8),(62,-8),(64,-8),(89,16),(95,32),(99,32),(107,-32),(115,16),(124,32),(131,-32),(142,-32),(148,-32)]
private theorem bA3_0_1_1k : okD wA3_0 fA3_1 bA3_0_1_1 := rfl
private def tA3 : LS := [(12,2),(14,4),(15,8),(17,-12),(21,-8),(23,2),(26,-8),(28,8),(29,8),(30,-4),(34,16),(35,16),(37,32),(39,-16),(40,-64),(41,32),(45,-32),(46,16),(49,-16),(50,16),(52,-16),(58,-32),(62,32),(64,16),(67,-16),(71,16),(89,32),(95,128),(99,64),(107,-128),(110,-128),(115,64),(122,128),(124,128),(130,-32),(131,-128),(134,-128),(142,-128),(146,128),(148,-64),(163,-64),(167,128)]
private theorem tA3k : ((fromSparse bA3_0_0_0).addTree ((fromSparse bA3_0_0_1).addTree (fromSparse bA3_0_1_1))).eqTree (fromSparse tA3) = true := rfl
private lemma tA3_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA3).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA3k]
  simp only [evalSum_addTree8]
  rw [dE X wA3_0d fA3_0d bA3_0_0_0k rfl,
      cE X wA3_0d fA3_0d fA3_1d bA3_0_0_1k rfl,
      dE X wA3_0d fA3_1d bA3_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y fA3_0 + evalPoly Y fA3_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA3e]
  exact (sq_blocks_2 (evalPoly Y wA3_0) (evalPoly Y fA3_0) (evalPoly Y fA3_1)).symm

private def wA4_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA4_0d : deg1 wA4_0 := rfl
private def wA4_1 : LP := [(4,64),(16,65),(16,72),(64,73)]
private theorem wA4_1d : deg1 wA4_1 := rfl
private def wA4_2 : LP := [(4,512),(16,513),(16,520),(64,521)]
private theorem wA4_2d : deg1 wA4_2 := rfl
private def wA4_3 : LP := [(16,576),(64,577),(64,584),(256,585)]
private theorem wA4_3d : deg1 wA4_3 := rfl
private theorem wA4e : wA4_0 ++ wA4_1 ++ wA4_2 ++ wA4_3 = expandW [0,1,2,3] := rfl
private def fA4_0 : LP := [(2,4096),(1,16777216)]
private theorem fA4_0d : deg2 fA4_0 := rfl
private def bA4_0_0_0 : LS := [(2,5),(3,4),(6,20),(7,16),(9,20),(10,16),(18,80),(20,64)]
private theorem bA4_0_0_0k : okD wA4_0 fA4_0 bA4_0_0_0 := rfl
private def bA4_1_0_0 : LS := [(9,20),(10,16),(18,80),(20,64),(24,80),(28,64),(51,320),(61,256)]
private theorem bA4_1_0_0k : okD wA4_1 fA4_0 bA4_1_0_0 := rfl
private def bA4_2_0_0 : LS := [(9,20),(10,16),(18,80),(20,64),(24,80),(28,64),(51,320),(61,256)]
private theorem bA4_2_0_0k : okD wA4_2 fA4_0 bA4_2_0_0 := rfl
private def bA4_3_0_0 : LS := [(24,80),(28,64),(51,320),(53,320),(61,256),(63,256),(111,1280),(144,1024)]
private theorem bA4_3_0_0k : okD wA4_3 fA4_0 bA4_3_0_0 := rfl
private def tA4 : LS := [(2,5),(3,4),(6,20),(7,16),(9,60),(10,48),(18,240),(20,192),(24,240),(28,192),(51,960),(53,320),(61,768),(63,256),(111,1280),(144,1024)]
private theorem tA4k : (((fromSparse bA4_0_0_0).addTree (fromSparse bA4_1_0_0)).addTree ((fromSparse bA4_2_0_0).addTree (fromSparse bA4_3_0_0))).eqTree (fromSparse tA4) = true := rfl
private lemma tA4_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA4).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA4k]
  simp only [evalSum_addTree8]
  rw [dE X wA4_0d fA4_0d bA4_0_0_0k rfl,
      dE X wA4_1d fA4_0d bA4_1_0_0k rfl,
      dE X wA4_2d fA4_0d bA4_2_0_0k rfl,
      dE X wA4_3d fA4_0d bA4_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,2,3] (by decide) (by decide)
    (fun Y => evalPoly Y fA4_0)) ?_
  congr 1; funext Y
  rw [← wA4e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def wA5_0 : LP := [(1,0),(4,1)]
private theorem wA5_0d : deg1 wA5_0 := rfl
private theorem wA5e : wA5_0 = expandW [0] := rfl
private def fA5_0 : LP := [(1,8),(-1,64),(-8,4096),(-4,32768),(-6,262144),(8,16777216),(6,134217728),(4,1073741824)]
private theorem fA5_0d : deg2 fA5_0 := rfl
private def fA5_1 : LP := [(-6,9),(6,65),(32,4097),(17,32769),(25,262145),(-32,16777217),(-25,134217729),(-17,1073741825)]
private theorem fA5_1d : deg2 fA5_1 := rfl
private def fA5_2 : LP := [(3,16),(-3,128),(-19,8192),(5,65536),(7,524288),(19,33554432),(-7,268435456),(-5,2147483648)]
private theorem fA5_2d : deg2 fA5_2 := rfl
private def bA5_0_0_0 : LS := [(2,234),(3,198),(4,-432),(6,520),(7,-520),(8,1312),(9,416),(10,-1312),(11,-416)]
private theorem bA5_0_0_0k : okD wA5_0 fA5_0 bA5_0_0_0 := rfl
private def bA5_0_0_1 : LS := [(6,-1048),(7,1048),(8,-2704),(9,-872),(10,2704),(11,872),(14,-4192),(15,4192),(18,-10816),(21,10816),(23,-3488),(30,3488)]
private theorem bA5_0_0_1k : okC wA5_0 fA5_0 fA5_1 bA5_0_0_1 := rfl
private def bA5_0_0_2 : LS := [(5,372),(6,-228),(9,-144),(13,2480),(15,-2480),(17,3136),(18,-1568),(19,-992),(21,-3136),(24,1568),(30,992)]
private theorem bA5_0_0_2k : okC wA5_0 fA5_0 fA5_2 bA5_0_0_2 := rfl
private def bA5_0_1_1 : LS := [(14,2120),(15,-2120),(18,5568),(21,-5568),(23,1828),(30,-1828),(35,8480),(36,-8480),(41,22272),(45,-22272),(50,7312),(67,-7312)]
private theorem bA5_0_1_1k : okD wA5_0 fA5_1 bA5_0_1_1 := rfl
private def bA5_0_1_2 : LS := [(13,-2504),(15,2504),(17,-3288),(18,1584),(19,1040),(21,3288),(24,-1584),(30,-1040),(35,-10016),(37,10016),(40,-13152),(46,13152),(49,6336),(50,4160),(52,-6336),(73,-4160)]
private theorem bA5_0_1_2k : okC wA5_0 fA5_1 fA5_2 bA5_0_1_2 := rfl
private def bA5_0_2_2 : LS := [(12,888),(14,-1676),(23,788),(34,2960),(37,-2960),(40,-3744),(42,592),(52,3744),(73,-592)]
private theorem bA5_0_2_2k : okD wA5_0 fA5_2 bA5_0_2_2 := rfl
private def tA5 : LS := [(2,234),(3,198),(4,-432),(5,372),(6,-756),(7,528),(8,-1392),(9,-600),(10,1392),(11,456),(12,888),(13,-24),(14,-3748),(15,2096),(17,-152),(18,-5232),(19,48),(21,5400),(23,-872),(24,-16),(30,1612),(34,2960),(35,-1536),(36,-8480),(37,7056),(40,-16896),(41,22272),(42,592),(45,-22272),(46,13152),(49,6336),(50,11472),(52,-2592),(67,-7312),(73,-4752)]
private theorem tA5k : (((fromSparse bA5_0_0_0).addTree ((fromSparse bA5_0_0_1).addTree (fromSparse bA5_0_0_2))).addTree ((fromSparse bA5_0_1_1).addTree ((fromSparse bA5_0_1_2).addTree (fromSparse bA5_0_2_2)))).eqTree (fromSparse tA5) = true := rfl
private lemma tA5_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA5).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA5k]
  simp only [evalSum_addTree8]
  rw [dE X wA5_0d fA5_0d bA5_0_0_0k rfl,
      cE X wA5_0d fA5_0d fA5_1d bA5_0_0_1k rfl,
      cE X wA5_0d fA5_0d fA5_2d bA5_0_0_2k rfl,
      dE X wA5_0d fA5_1d bA5_0_1_1k rfl,
      cE X wA5_0d fA5_1d fA5_2d bA5_0_1_2k rfl,
      dE X wA5_0d fA5_2d bA5_0_2_2k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0] (by decide) (by decide)
    (fun Y => evalPoly Y fA5_0 + evalPoly Y fA5_1 + evalPoly Y fA5_2)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA5e]
  exact (sq_blocks_3 (evalPoly Y wA5_0) (evalPoly Y fA5_0) (evalPoly Y fA5_1) (evalPoly Y fA5_2)).symm

private def wA6_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wA6_0d : deg1 wA6_0 := rfl
private theorem wA6e : wA6_0 = expandW [0,5] := rfl
private def fA6_0 : LP := [(1,1073741825),(-1,1073774592)]
private theorem fA6_0d : deg2 fA6_0 := rfl
private def tA6 : LS := [(23,2),(30,-2),(50,8),(73,-8),(171,32),(185,-32)]
private theorem tA6k : okD wA6_0 fA6_0 tA6 := rfl
private lemma tA6_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA6).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wA6_0d fA6_0d tA6k rfl, wA6e]
  exact avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide) (fun Y => evalPoly Y fA6_0)

private def wA7_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wA7_0d : deg1 wA7_0 := rfl
private theorem wA7e : wA7_0 = expandW [0,5] := rfl
private def fA7_0 : LP := [(6,1),(6,32768),(9,9),(9,4097),(-16,32769),(-7,16)]
private theorem fA7_0d : deg2 fA7_0 := rfl
private def fA7_1 : LP := [(13,4104),(9,32776),(-7,8192),(9,36864)]
private theorem fA7_1d : deg2 fA7_1 := rfl
private def bA7_0_0_0 : LS := [(2,72),(4,72),(5,288),(6,48),(8,216),(9,480),(12,49),(13,738),(14,-510),(17,-286),(18,1890),(19,-384),(23,-128),(34,392),(35,144),(39,144),(40,-752),(41,1152),(49,1152),(50,-4096),(55,144),(89,784),(90,-2016),(91,2592),(104,3584),(105,-9216),(113,4096),(118,2592),(119,-2016)]
private theorem bA7_0_0_0k : okD wA7_0 fA7_0 bA7_0_0_0 := rfl
private def bA7_0_0_1 : LS := [(6,48),(8,528),(13,612),(14,-672),(17,1124),(18,2232),(19,-182),(23,98),(25,1156),(35,-1008),(39,-1008),(40,2560),(41,-304),(49,1936),(55,5120),(90,-4032),(104,8768),(105,-9216),(118,-2912),(119,3456),(130,96)]
private theorem bA7_0_0_1k : okC wA7_0 fA7_0 fA7_1 bA7_0_0_1 := rfl
private def bA7_0_1_1 : LS := [(12,49),(13,-126),(14,162),(17,162),(18,342),(19,-182),(23,169),(34,392),(35,144),(39,144),(40,2016),(41,-1456),(49,1352),(55,2016),(89,784),(90,-2016),(91,2592),(118,-320),(119,5472),(130,2704)]
private theorem bA7_0_1_1k : okD wA7_0 fA7_1 bA7_0_1_1 := rfl
private def tA7 : LS := [(2,72),(4,72),(5,288),(6,96),(8,744),(9,480),(12,98),(13,1224),(14,-1020),(17,1000),(18,4464),(19,-748),(23,139),(25,1156),(34,784),(35,-720),(39,-720),(40,3824),(41,-608),(49,4440),(50,-4096),(55,7280),(89,1568),(90,-8064),(91,5184),(104,12352),(105,-18432),(113,4096),(118,-640),(119,6912),(130,2800)]
private theorem tA7k : ((fromSparse bA7_0_0_0).addTree ((fromSparse bA7_0_0_1).addTree (fromSparse bA7_0_1_1))).eqTree (fromSparse tA7) = true := rfl
private lemma tA7_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA7).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA7k]
  simp only [evalSum_addTree8]
  rw [dE X wA7_0d fA7_0d bA7_0_0_0k rfl,
      cE X wA7_0d fA7_0d fA7_1d bA7_0_0_1k rfl,
      dE X wA7_0d fA7_1d bA7_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y fA7_0 + evalPoly Y fA7_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA7e]
  exact (sq_blocks_2 (evalPoly Y wA7_0) (evalPoly Y fA7_0) (evalPoly Y fA7_1)).symm

private def wA8_0 : LP := [(1,0),(4,1)]
private theorem wA8_0d : deg1 wA8_0 := rfl
private theorem wA8e : wA8_0 = expandW [0] := rfl
private def fA8_0 : LP := [(1,1),(1,2),(-1,32769),(-1,262145),(-1,134217729),(-1,1073741825),(-2,16),(-2,128)]
private theorem fA8_0d : deg2 fA8_0 := rfl
private def fA8_1 : LP := [(-2,8192),(1,65536),(1,524288),(-2,33554432),(1,268435456),(1,2147483648)]
private theorem fA8_1d : deg2 fA8_1 := rfl
private def bA8_0_0_0 : LS := [(2,1),(5,6),(6,-8),(9,-8),(12,17),(14,-32),(17,16),(19,-40),(21,16),(23,4),(24,8),(30,4),(33,4),(34,32),(35,-32),(37,32),(40,64),(42,-32),(46,64),(50,16),(54,32),(67,16)]
private theorem bA8_0_0_0k : okD wA8_0 fA8_0 bA8_0_0_0 := rfl
private def bA8_0_0_1 : LS := [(6,-8),(9,8),(14,-56),(17,16),(19,-8),(23,56),(30,-8),(35,-32),(46,64),(49,128),(52,-128),(73,-32)]
private theorem bA8_0_0_1k : okC wA8_0 fA8_0 fA8_1 bA8_0_0_1 := rfl
private def bA8_0_1_1 : LS := [(12,12),(23,-12),(34,32),(37,32),(40,-64),(42,16),(46,32),(52,-64),(73,16)]
private theorem bA8_0_1_1k : okD wA8_0 fA8_1 bA8_0_1_1 := rfl
private def tA8 : LS := [(2,1),(5,6),(6,-16),(12,29),(14,-88),(17,32),(19,-48),(21,16),(23,48),(24,8),(30,-4),(33,4),(34,64),(35,-64),(37,64),(42,-16),(46,160),(49,128),(50,16),(52,-192),(54,32),(67,16),(73,-16)]
private theorem tA8k : ((fromSparse bA8_0_0_0).addTree ((fromSparse bA8_0_0_1).addTree (fromSparse bA8_0_1_1))).eqTree (fromSparse tA8) = true := rfl
private lemma tA8_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA8).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA8k]
  simp only [evalSum_addTree8]
  rw [dE X wA8_0d fA8_0d bA8_0_0_0k rfl,
      cE X wA8_0d fA8_0d fA8_1d bA8_0_0_1k rfl,
      dE X wA8_0d fA8_1d bA8_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0] (by decide) (by decide)
    (fun Y => evalPoly Y fA8_0 + evalPoly Y fA8_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA8e]
  exact (sq_blocks_2 (evalPoly Y wA8_0) (evalPoly Y fA8_0) (evalPoly Y fA8_1)).symm

private def wA9_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA9_0d : deg1 wA9_0 := rfl
private def wA9_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem wA9_1d : deg1 wA9_1 := rfl
private theorem wA9e : wA9_0 ++ wA9_1 = expandW [0,1,4] := rfl
private def fA9_0 : LP := [(4,1),(-5,8),(-5,4096),(-6,32768)]
private theorem fA9_0d : deg2 fA9_0 := rfl
private def bA9_0_0_0 : LS := [(2,102),(3,40),(4,2),(5,164),(6,168),(8,568),(9,252),(13,656),(14,-640),(17,320),(18,1008),(25,960)]
private theorem bA9_0_0_0k : okD wA9_0 fA9_0 bA9_0_0_0 := rfl
private def bA9_1_0_0 : LS := [(5,100),(6,288),(8,-112),(9,300),(13,656),(14,-640),(17,1152),(18,1648),(19,800),(23,800),(25,192),(39,1024),(40,-5120),(41,3200),(49,3200),(55,6912)]
private theorem bA9_1_0_0k : okD wA9_1 fA9_0 bA9_1_0_0 := rfl
private def tA9 : LS := [(2,102),(3,40),(4,2),(5,264),(6,456),(8,456),(9,552),(13,1312),(14,-1280),(17,1472),(18,2656),(19,800),(23,800),(25,1152),(39,1024),(40,-5120),(41,3200),(49,3200),(55,6912)]
private theorem tA9k : ((fromSparse bA9_0_0_0).addTree (fromSparse bA9_1_0_0)).eqTree (fromSparse tA9) = true := rfl
private lemma tA9_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA9).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA9k]
  simp only [evalSum_addTree8]
  rw [dE X wA9_0d fA9_0d bA9_0_0_0k rfl,
      dE X wA9_1d fA9_0d bA9_1_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4] (by decide) (by decide)
    (fun Y => evalPoly Y fA9_0)) ?_
  congr 1; funext Y
  rw [← wA9e, evalPoly_append]
  ring

private def wA10_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wA10_0d : deg1 wA10_0 := rfl
private theorem wA10e : wA10_0 = expandW [0,5] := rfl
private def fA10_0 : LP := [(2,2),(-2,128),(1,1073745920),(2,65536),(-2,524288),(-2,33554432)]
private theorem fA10_0d : deg2 fA10_0 := rfl
private def fA10_1 : LP := [(-2,268435456),(4,2147483648)]
private theorem fA10_1d : deg2 fA10_1 := rfl
private def bA10_0_0_0 : LS := [(12,20),(14,-16),(17,-8),(21,4),(23,1),(33,32),(34,48),(35,-96),(40,64),(42,80),(43,-32),(45,32),(46,-96),(49,32),(50,-32),(52,-24),(56,-48),(62,-16),(66,32),(73,32),(93,128),(97,192),(99,-384),(113,128),(115,-384),(131,128),(146,128),(149,-128),(152,128),(160,-64),(167,16),(170,128)]
private theorem bA10_0_0_0k : okD wA10_0 fA10_0 bA10_0_0_0 := rfl
private def bA10_0_0_1 : LS := [(14,-48),(19,8),(21,-4),(23,40),(35,-32),(40,-128),(46,-224),(49,32),(50,96),(52,32),(54,64),(56,-16),(62,-16),(73,160),(99,-128),(115,-128),(131,128),(146,128),(150,-768),(160,-64),(163,128),(170,128),(171,512)]
private theorem bA10_0_0_1k : okC wA10_0 fA10_0 fA10_1 bA10_0_0_1 := rfl
private def bA10_0_1_1 : LS := [(12,20),(14,-16),(34,16),(40,-64),(42,144),(46,-64),(97,64),(150,-256),(153,256)]
private theorem bA10_0_1_1k : okD wA10_0 fA10_1 bA10_0_1_1 := rfl
private def tA10 : LS := [(12,40),(14,-80),(17,-8),(19,8),(23,41),(33,32),(34,64),(35,-128),(40,-128),(42,224),(43,-32),(45,32),(46,-384),(49,64),(50,64),(52,8),(54,64),(56,-64),(62,-32),(66,32),(73,192),(93,128),(97,256),(99,-512),(113,128),(115,-512),(131,256),(146,256),(149,-128),(150,-1024),(152,128),(153,256),(160,-128),(163,128),(167,16),(170,256),(171,512)]
private theorem tA10k : ((fromSparse bA10_0_0_0).addTree ((fromSparse bA10_0_0_1).addTree (fromSparse bA10_0_1_1))).eqTree (fromSparse tA10) = true := rfl
private lemma tA10_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA10).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA10k]
  simp only [evalSum_addTree8]
  rw [dE X wA10_0d fA10_0d bA10_0_0_0k rfl,
      cE X wA10_0d fA10_0d fA10_1d bA10_0_0_1k rfl,
      dE X wA10_0d fA10_1d bA10_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide)
    (fun Y => evalPoly Y fA10_0 + evalPoly Y fA10_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA10e]
  exact (sq_blocks_2 (evalPoly Y wA10_0) (evalPoly Y fA10_0) (evalPoly Y fA10_1)).symm

private def wA11_0 : LP := [(1,0),(4,1)]
private theorem wA11_0d : deg1 wA11_0 := rfl
private theorem wA11e : wA11_0 = expandW [0] := rfl
private def fA11_0 : LP := [(1,32769),(-1,262145),(-1,134217729),(1,1073741825),(1,32776),(-1,134217736),(-1,262208),(1,1073741888)]
private theorem fA11_0d : deg2 fA11_0 := rfl
private def fA11_1 : LP := [(1,36864),(-1,266240),(16,65536),(-16,524288),(-1,150994944),(1,1090519040),(-16,268435456),(16,2147483648)]
private theorem fA11_1d : deg2 fA11_1 := rfl
private def bA11_0_0_0 : LS := [(14,4),(15,-4),(18,8),(20,-8),(23,4),(24,-8),(25,-4),(26,-4),(29,8),(30,4),(40,16),(43,-16),(49,32),(50,16),(51,-32),(54,-32),(57,-16),(58,-32),(65,16),(66,32),(67,16)]
private theorem bA11_0_0_0k : okD wA11_0 fA11_0 bA11_0_0_0 := rfl
private def bA11_0_0_1 : LS := [(13,128),(15,-128),(17,8),(18,-120),(19,128),(20,-24),(21,-256),(24,128),(26,-8),(28,8),(29,8),(30,128),(41,512),(44,-512),(49,32),(50,512),(51,-32),(52,-1024),(55,32),(57,-64),(58,-544),(66,32),(70,32),(71,512),(73,512)]
private theorem bA11_0_0_1k : okC wA11_0 fA11_0 fA11_1 bA11_0_0_1 := rfl
private def bA11_0_1_1 : LS := [(12,1024),(13,128),(14,-2044),(15,-132),(18,-128),(23,1024),(24,128),(25,-4),(26,4),(40,16),(41,512),(42,4096),(43,-16),(44,-512),(46,-8192),(57,-16),(58,-512),(65,16),(71,512),(73,4096)]
private theorem bA11_0_1_1k : okD wA11_0 fA11_1 bA11_0_1_1 := rfl
private def tA11 : LS := [(12,1024),(13,256),(14,-2040),(15,-264),(17,8),(18,-240),(19,128),(20,-32),(21,-256),(23,1028),(24,248),(25,-8),(26,-8),(28,8),(29,16),(30,132),(40,32),(41,1024),(42,4096),(43,-32),(44,-1024),(46,-8192),(49,64),(50,528),(51,-64),(52,-1024),(54,-32),(55,32),(57,-96),(58,-1088),(65,32),(66,64),(67,16),(70,32),(71,1024),(73,4608)]
private theorem tA11k : ((fromSparse bA11_0_0_0).addTree ((fromSparse bA11_0_0_1).addTree (fromSparse bA11_0_1_1))).eqTree (fromSparse tA11) = true := rfl
private lemma tA11_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA11).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA11k]
  simp only [evalSum_addTree8]
  rw [dE X wA11_0d fA11_0d bA11_0_0_0k rfl,
      cE X wA11_0d fA11_0d fA11_1d bA11_0_0_1k rfl,
      dE X wA11_0d fA11_1d bA11_0_1_1k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0] (by decide) (by decide)
    (fun Y => evalPoly Y fA11_0 + evalPoly Y fA11_1)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA11e]
  exact (sq_blocks_2 (evalPoly Y wA11_0) (evalPoly Y fA11_0) (evalPoly Y fA11_1)).symm

private def wA12_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA12_0d : deg1 wA12_0 := rfl
private def wA12_1 : LP := [(4,1073741824),(16,1073741825),(16,1073741832),(64,1073741833)]
private theorem wA12_1d : deg1 wA12_1 := rfl
private def wA12_2 : LP := [(4,8589934592),(16,8589934593),(16,8589934600),(64,8589934601)]
private theorem wA12_2d : deg1 wA12_2 := rfl
private def wA12_3 : LP := [(16,9663676416),(64,9663676417),(64,9663676424),(256,9663676425)]
private theorem wA12_3d : deg1 wA12_3 := rfl
private theorem wA12e : wA12_0 ++ wA12_1 ++ wA12_2 ++ wA12_3 = expandW [0,1,10,11] := rfl
private def fA12_0 : LP := [(2,8),(1,64),(2,4096),(2,32768),(-1,134217728),(-2,1073741824)]
private theorem fA12_0d : deg2 fA12_0 := rfl
private def bA12_0_0_0 : LS := [(2,18),(3,12),(4,-14),(5,16),(6,92),(8,120),(9,68),(10,-104),(11,-64),(13,64),(15,80),(17,64),(18,272),(20,-32),(21,-128),(24,64),(25,128),(29,-256)]
private theorem bA12_0_0_0k : okD wA12_0 fA12_0 bA12_0_0_0 := rfl
private def bA12_1_0_0 : LS := [(5,16),(6,8),(8,-24),(9,-48),(10,80),(11,32),(17,48),(18,-64),(19,192),(21,400),(23,-128),(24,-384),(25,-32),(26,32),(28,-64),(29,512),(43,64),(44,256),(45,256),(51,-256),(52,-512),(54,256),(56,-192),(57,-128),(58,256),(64,512),(65,256),(66,1024),(70,-256),(71,-1024),(75,512)]
private theorem bA12_1_0_0k : okD wA12_1 fA12_0 bA12_1_0_0 := rfl
private def bA12_2_0_0 : LS := [(6,20),(7,16),(8,-48),(9,52),(10,-40),(11,64),(17,16),(18,-64),(19,64),(21,560),(22,128),(24,-128),(26,-224),(27,-160),(28,-320),(29,512),(30,256),(31,-128),(45,256),(48,320),(56,-192),(59,-128),(60,-256),(64,512),(65,-256),(66,1024),(68,512),(70,-256),(72,-1024),(75,512)]
private theorem bA12_2_0_0k : okD wA12_2 fA12_0 bA12_2_0_0 := rfl
private def bA12_3_0_0 : LS := [(13,64),(15,80),(17,-64),(18,16),(20,-160),(21,-384),(22,-64),(24,192),(26,64),(27,128),(28,128),(29,128),(31,128),(43,64),(44,256),(45,512),(48,320),(51,-256),(52,-512),(54,256),(56,-384),(57,-128),(58,256),(59,-128),(60,-256),(61,-256),(63,-256),(68,-512),(69,-1024),(70,512),(72,2048),(74,1024),(76,512),(125,512),(127,2048),(128,2048),(135,-2048),(137,-2048),(139,-512),(164,-1024),(165,-1024),(166,-4096),(168,2048),(176,2048),(180,2048),(184,2048),(189,2048)]
private theorem bA12_3_0_0k : okD wA12_3 fA12_0 bA12_3_0_0 := rfl
private def tA12 : LS := [(2,18),(3,12),(4,-14),(5,32),(6,120),(7,16),(8,48),(9,72),(10,-64),(11,32),(13,128),(15,160),(17,64),(18,160),(19,256),(20,-192),(21,448),(22,64),(23,-128),(24,-256),(25,96),(26,-128),(27,-32),(28,-256),(29,896),(30,256),(43,128),(44,512),(45,1024),(48,640),(51,-512),(52,-1024),(54,512),(56,-768),(57,-256),(58,512),(59,-256),(60,-512),(61,-256),(63,-256),(64,1024),(66,2048),(69,-1024),(71,-1024),(72,1024),(74,1024),(75,1024),(76,512),(125,512),(127,2048),(128,2048),(135,-2048),(137,-2048),(139,-512),(164,-1024),(165,-1024),(166,-4096),(168,2048),(176,2048),(180,2048),(184,2048),(189,2048)]
private theorem tA12k : (((fromSparse bA12_0_0_0).addTree (fromSparse bA12_1_0_0)).addTree ((fromSparse bA12_2_0_0).addTree (fromSparse bA12_3_0_0))).eqTree (fromSparse tA12) = true := rfl
private lemma tA12_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA12).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA12k]
  simp only [evalSum_addTree8]
  rw [dE X wA12_0d fA12_0d bA12_0_0_0k rfl,
      dE X wA12_1d fA12_0d bA12_1_0_0k rfl,
      dE X wA12_2d fA12_0d bA12_2_0_0k rfl,
      dE X wA12_3d fA12_0d bA12_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,10,11] (by decide) (by decide)
    (fun Y => evalPoly Y fA12_0)) ?_
  congr 1; funext Y
  rw [← wA12e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def wA13_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wA13_0d : deg1 wA13_0 := rfl
private theorem wA13e : wA13_0 = expandW [0,5] := rfl
private def fA13_0 : LP := [(1,1073741825),(1,128),(-1,1073774592),(-1,524288),(1,33554432),(-1,268435456)]
private theorem fA13_0d : deg2 fA13_0 := rfl
private def tA13 : LS := [(12,4),(14,-4),(17,8),(21,-8),(23,2),(30,-2),(34,16),(42,16),(49,16),(50,8),(52,-64),(73,8),(97,64),(131,-64),(146,-64),(150,128),(167,-128),(170,64),(171,32),(185,-32)]
private theorem tA13k : okD wA13_0 fA13_0 tA13 := rfl
private lemma tA13_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA13).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wA13_0d fA13_0d tA13k rfl, wA13e]
  exact avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide) (fun Y => evalPoly Y fA13_0)

private def wA14_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA14_0d : deg1 wA14_0 := rfl
private theorem wA14e : wA14_0 = expandW [0,1] := rfl
private def fA14_0 : LP := [(1,65536),(-1,33554432)]
private theorem fA14_0d : deg2 fA14_0 := rfl
private def tA14 : LS := [(12,2),(23,-2),(34,8),(42,8),(52,-16),(92,32),(134,-32)]
private theorem tA14k : okD wA14_0 fA14_0 tA14 := rfl
private lemma tA14_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA14).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wA14_0d fA14_0d tA14k rfl, wA14e]
  exact avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide) (fun Y => evalPoly Y fA14_0)

private def wA15_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA15_0d : deg1 wA15_0 := rfl
private theorem wA15e : wA15_0 = expandW [0,1] := rfl
private def fA15_0 : LP := [(1,64),(-1,65),(-1,72),(4,128),(-1,524288),(-1,2147483648)]
private theorem fA15_0d : deg2 fA15_0 := rfl
private def tA15 : LS := [(2,1),(5,8),(12,18),(13,48),(14,-28),(15,2),(18,-24),(34,128),(35,-56),(36,64),(37,-40),(40,-128),(42,16),(46,16),(49,32),(51,-32),(84,256),(85,-224),(86,32),(107,-256),(108,128),(117,32),(143,32)]
private theorem tA15k : okD wA15_0 fA15_0 tA15 := rfl
private lemma tA15_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA15).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wA15_0d fA15_0d tA15k rfl, wA15e]
  exact avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide) (fun Y => evalPoly Y fA15_0)

private def wA16_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA16_0d : deg1 wA16_0 := rfl
private def wA16_1 : LP := [(4,64),(16,65),(16,72),(64,73)]
private theorem wA16_1d : deg1 wA16_1 := rfl
private def wA16_2 : LP := [(4,512),(16,513),(16,520),(64,521)]
private theorem wA16_2d : deg1 wA16_2 := rfl
private def wA16_3 : LP := [(16,576),(64,577),(64,584),(256,585)]
private theorem wA16_3d : deg1 wA16_3 := rfl
private theorem wA16e : wA16_0 ++ wA16_1 ++ wA16_2 ++ wA16_3 = expandW [0,1,2,3] := rfl
private def fA16_0 : LP := [(1,1),(1,4096)]
private theorem fA16_0d : deg2 fA16_0 := rfl
private def bA16_0_0_0 : LS := [(2,2),(3,2),(5,4),(6,16),(8,8),(9,4),(13,16),(17,32),(18,16)]
private theorem bA16_0_0_0k : okD wA16_0 fA16_0 bA16_0_0_0 := rfl
private def bA16_1_0_0 : LS := [(6,4),(8,8),(9,4),(13,16),(15,16),(17,32),(18,16),(20,32),(24,16),(36,64),(43,128),(51,64)]
private theorem bA16_1_0_0k : okD wA16_1 fA16_0 bA16_1_0_0 := rfl
private def bA16_2_0_0 : LS := [(6,4),(8,8),(9,4),(13,16),(15,16),(17,32),(18,16),(20,32),(24,16),(36,64),(43,128),(51,64)]
private theorem bA16_2_0_0k : okD wA16_2 fA16_0 bA16_2_0_0 := rfl
private def bA16_3_0_0 : LS := [(15,16),(20,32),(24,16),(36,64),(38,64),(43,128),(47,128),(51,64),(53,64),(87,256),(100,512),(111,256)]
private theorem bA16_3_0_0k : okD wA16_3 fA16_0 bA16_3_0_0 := rfl
private def tA16 : LS := [(2,2),(3,2),(5,4),(6,24),(8,24),(9,12),(13,48),(15,48),(17,96),(18,48),(20,96),(24,48),(36,192),(38,64),(43,384),(47,128),(51,192),(53,64),(87,256),(100,512),(111,256)]
private theorem tA16k : (((fromSparse bA16_0_0_0).addTree (fromSparse bA16_1_0_0)).addTree ((fromSparse bA16_2_0_0).addTree (fromSparse bA16_3_0_0))).eqTree (fromSparse tA16) = true := rfl
private lemma tA16_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA16).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA16k]
  simp only [evalSum_addTree8]
  rw [dE X wA16_0d fA16_0d bA16_0_0_0k rfl,
      dE X wA16_1d fA16_0d bA16_1_0_0k rfl,
      dE X wA16_2d fA16_0d bA16_2_0_0k rfl,
      dE X wA16_3d fA16_0d bA16_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,2,3] (by decide) (by decide)
    (fun Y => evalPoly Y fA16_0)) ?_
  congr 1; funext Y
  rw [← wA16e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def wA17_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA17_0d : deg1 wA17_0 := rfl
private def wA17_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem wA17_1d : deg1 wA17_1 := rfl
private theorem wA17e : wA17_0 ++ wA17_1 = expandW [0,1,4] := rfl
private def fA17_0 : LP := [(3,8),(1,4096),(6,32768),(-2,16777216)]
private theorem fA17_0d : deg2 fA17_0 := rfl
private def bA17_0_0_0 : LS := [(2,50),(3,44),(4,-30),(5,36),(6,344),(7,-16),(8,216),(9,140),(10,-208),(13,144),(17,576),(18,560),(20,-64),(25,192),(26,-384)]
private theorem bA17_0_0_0k : okD wA17_0 fA17_0 bA17_0_0_0 := rfl
private def bA17_1_0_0 : LS := [(5,4),(6,192),(8,48),(9,60),(10,-48),(13,16),(17,768),(18,1584),(19,160),(20,-576),(23,96),(24,-192),(25,576),(26,-384),(41,640),(49,384),(51,-768),(55,5376),(57,-1536)]
private theorem bA17_1_0_0k : okD wA17_1 fA17_0 bA17_1_0_0 := rfl
private def tA17 : LS := [(2,50),(3,44),(4,-30),(5,40),(6,536),(7,-16),(8,264),(9,200),(10,-256),(13,160),(17,1344),(18,2144),(19,160),(20,-640),(23,96),(24,-192),(25,768),(26,-768),(41,640),(49,384),(51,-768),(55,5376),(57,-1536)]
private theorem tA17k : ((fromSparse bA17_0_0_0).addTree (fromSparse bA17_1_0_0)).eqTree (fromSparse tA17) = true := rfl
private lemma tA17_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA17).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA17k]
  simp only [evalSum_addTree8]
  rw [dE X wA17_0d fA17_0d bA17_0_0_0k rfl,
      dE X wA17_1d fA17_0d bA17_1_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4] (by decide) (by decide)
    (fun Y => evalPoly Y fA17_0)) ?_
  congr 1; funext Y
  rw [← wA17e, evalPoly_append]
  ring

private def wA18_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA18_0d : deg1 wA18_0 := rfl
private theorem wA18e : wA18_0 = expandW [0,1] := rfl
private def fA18_0 : LP := [(1,4096),(1,32768),(-1,16777216),(-1,134217728),(9,32769),(-8,262145)]
private theorem fA18_0d : deg2 fA18_0 := rfl
private def fA18_1 : LP := [(-9,134217729),(8,1073741825),(9,4104),(-8,262152),(-9,16777224),(8,1073741832)]
private theorem fA18_1d : deg2 fA18_1 := rfl
private def fA18_2 : LP := [(-8,4160),(-8,32832),(-16,262208),(8,16777280),(8,134217792),(16,1073741888)]
private theorem fA18_2d : deg2 fA18_2 := rfl
private def fA18_3 : LP := [(3,8192),(14,36864),(-8,266240),(3,65536),(-8,294912),(-8,524288)]
private theorem fA18_3d : deg2 fA18_3 := rfl
private def fA18_4 : LP := [(-3,33554432),(-14,150994944),(8,1090519040),(-3,268435456),(8,1207959552),(8,2147483648)]
private theorem fA18_4d : deg2 fA18_4 := rfl
private def bA18_0_0_0 : LS := [(2,4),(4,-4),(6,16),(7,-16),(8,34),(9,34),(10,-84),(11,16),(18,144),(20,-136),(21,-8),(23,217),(24,-280),(25,136),(26,-264),(29,128),(30,64),(49,612),(50,580),(51,-288),(52,256),(54,-576),(55,288),(56,-544),(58,-832),(64,256),(66,256),(105,1296),(109,1024),(124,-2304)]
private theorem bA18_0_0_0k : okD wA18_0 fA18_0 bA18_0_0_0 := rfl
private def bA18_0_0_1 : LS := [(8,6),(9,54),(10,-108),(11,48),(18,240),(20,-216),(21,-24),(23,216),(24,-570),(25,378),(26,-1050),(28,-128),(29,672),(30,480),(49,864),(51,-1512),(52,1024),(54,-1160),(55,2160),(56,-4080),(58,-1920),(62,-1536),(64,1920),(66,3072),(67,1152),(110,2048),(114,-2592),(119,2592),(122,-4608),(131,-2592),(142,-2048),(143,-2048),(150,4608),(152,4608)]
private theorem bA18_0_0_1k : okC wA18_0 fA18_0 fA18_1 bA18_0_0_1 := rfl
private def bA18_0_0_2 : LS := [(8,-128),(9,-64),(10,128),(11,64),(24,-400),(25,-384),(26,-944),(28,400),(29,1328),(49,1024),(51,-1600),(52,-576),(55,512),(56,-1088),(57,-3776),(58,-640),(61,576),(62,576),(64,576),(65,3776),(66,640),(108,1792),(121,-256),(123,-2560),(141,-1792),(149,256),(151,2560)]
private theorem bA18_0_0_2k : okC wA18_0 fA18_0 fA18_2 bA18_0_0_2 := rfl
private def bA18_0_0_3 : LS := [(5,12),(6,-8),(7,-32),(8,-24),(9,20),(10,32),(13,48),(15,-48),(17,150),(18,524),(19,230),(20,-720),(21,-560),(24,80),(26,-224),(28,128),(29,256),(30,128),(40,24),(41,408),(44,-192),(49,1520),(50,728),(51,-1472),(52,-832),(54,512),(55,2312),(56,-1472),(57,-2880),(58,-256),(65,512),(70,512),(71,512),(105,864),(115,2048),(119,864),(130,4032),(131,-768),(132,-5888),(133,-1024),(134,-256)]
private theorem bA18_0_0_3k : okC wA18_0 fA18_0 fA18_3 bA18_0_0_3 := rfl
private def bA18_0_0_4 : LS := [(5,12),(6,-8),(7,-32),(8,-24),(9,20),(10,32),(13,48),(15,-48),(17,144),(18,144),(19,48),(20,-352),(21,-540),(24,80),(26,-604),(28,128),(29,640),(30,320),(41,192),(44,-408),(46,-24),(52,-728),(55,1088),(56,-512),(57,-2416),(58,-2440),(62,-512),(65,1088),(66,1856),(70,64),(71,1152),(73,768),(75,896),(108,-864),(122,-864),(132,-4032),(146,-2048),(150,768),(160,-2048),(161,2304),(162,-2048),(169,2304),(170,768),(175,2304),(179,3584)]
private theorem bA18_0_0_4k : okC wA18_0 fA18_0 fA18_4 bA18_0_0_4 := rfl
private def bA18_0_1_1 : LS := [(23,435),(24,-594),(25,162),(26,-450),(28,-128),(29,288),(30,288),(49,972),(50,1740),(51,-648),(52,1792),(54,-2888),(55,1296),(56,-2448),(58,-2880),(62,-1536),(64,1152),(66,2304),(67,1152),(105,3888),(109,3072),(110,2048),(114,-2592),(119,2592),(122,-4608),(124,-6912),(131,-2592),(142,-2048),(143,-2048),(150,4608),(152,4608)]
private theorem bA18_0_1_1k : okD wA18_0 fA18_1 bA18_0_1_1 := rfl
private def bA18_0_1_2 : LS := [(18,768),(20,-768),(24,-432),(25,384),(26,-1296),(28,432),(29,912),(49,3072),(51,-1728),(52,-1728),(55,1536),(56,-3264),(57,-2112),(58,-1920),(61,-1344),(62,1728),(64,1728),(65,2112),(66,1920),(108,5376),(121,-768),(123,-7680),(141,-5376),(149,768),(151,7680)]
private theorem bA18_0_1_2k : okC wA18_0 fA18_1 fA18_2 bA18_0_1_2 := rfl
private def bA18_0_1_3 : LS := [(17,6),(18,380),(19,182),(20,-368),(21,-584),(26,-760),(29,768),(30,384),(40,24),(41,216),(44,-432),(46,-48),(49,1520),(50,728),(51,-1472),(52,-2288),(54,512),(55,1224),(56,-960),(57,-3488),(58,-3024),(62,-1024),(65,1152),(66,3712),(70,-896),(71,1280),(73,1536),(75,1792),(105,864),(108,-1728),(115,2048),(119,864),(122,-1728),(130,4032),(131,-768),(132,-13952),(133,-1024),(134,-256),(146,-4096),(150,1536),(160,-4096),(161,4608),(162,-4096),(169,4608),(170,1536),(175,4608),(179,7168)]
private theorem bA18_0_1_3k : okC wA18_0 fA18_1 fA18_3 bA18_0_1_3 := rfl
private def bA18_0_1_4 : LS := [(17,12),(18,760),(19,364),(20,-736),(21,-604),(26,-380),(29,384),(30,192),(40,48),(41,432),(44,-216),(46,-24),(49,3040),(50,1456),(51,-2944),(52,-2392),(54,1024),(55,2448),(56,-1920),(57,-3952),(58,-840),(62,-512),(65,576),(66,1856),(70,-448),(71,640),(73,768),(75,896),(105,1728),(108,-864),(115,4096),(119,1728),(122,-864),(130,8064),(131,-1536),(132,-15808),(133,-2048),(134,-512),(146,-2048),(150,768),(160,-2048),(161,2304),(162,-2048),(169,2304),(170,768),(175,2304),(179,3584)]
private theorem bA18_0_1_4k : okC wA18_0 fA18_1 fA18_4 bA18_0_1_4 := rfl
private def bA18_0_2_2 : LS := [(14,512),(15,-512),(18,1024),(21,-1024),(23,256),(30,-256),(40,4096),(43,-4096),(49,1024),(51,-1024),(52,1024),(55,4096),(58,2048),(62,-1024),(64,-4096),(66,-2048),(107,8192),(108,4096),(121,16384),(123,4096),(140,-8192),(141,-4096),(149,-16384),(151,-4096)]
private theorem bA18_0_2_2k : okD wA18_0 fA18_2 bA18_0_2_2 := rfl
private def bA18_0_2_3 : LS := [(13,256),(15,-256),(17,768),(18,64),(19,-96),(20,-704),(21,-704),(24,192),(26,-256),(28,448),(29,192),(30,96),(41,1664),(44,-1664),(54,-384),(55,3328),(56,896),(57,-4608),(58,-2176),(62,384),(65,-256),(66,-640),(70,3328),(71,1152),(75,-1024),(114,2560),(132,4608),(138,-3072),(141,-2560),(159,-5120),(161,512),(178,3072)]
private theorem bA18_0_2_3k : okC wA18_0 fA18_2 fA18_3 bA18_0_2_3 := rfl
private def bA18_0_2_4 : LS := [(13,256),(15,-256),(17,768),(18,64),(19,-96),(20,-704),(21,-704),(24,192),(26,-256),(28,448),(29,192),(30,96),(41,1664),(44,-1664),(54,-384),(55,3328),(56,896),(57,-4608),(58,-2176),(62,384),(65,-256),(66,-640),(70,3328),(71,1152),(75,-1024),(114,2560),(132,4608),(138,-3072),(141,-2560),(159,-5120),(161,512),(178,3072)]
private theorem bA18_0_2_4k : okC wA18_0 fA18_2 fA18_4 bA18_0_2_4 := rfl
private def bA18_0_3_3 : LS := [(12,82),(13,328),(14,246),(15,-640),(34,72),(39,288),(40,1840),(41,1696),(42,584),(43,-2176),(44,-2944),(45,640),(46,128),(92,288),(117,1024),(118,2688),(119,3424),(120,-1536),(121,-8704),(122,512),(123,-1536),(124,4096)]
private theorem bA18_0_3_3k : okD wA18_0 fA18_3 bA18_0_3_3 := rfl
private def bA18_0_3_4 : LS := [(14,-164),(18,-656),(23,156),(24,640),(25,-648),(26,640),(37,-144),(44,-576),(46,-1168),(52,480),(57,-4160),(58,-3392),(62,768),(65,3584),(66,-1280),(70,1536),(71,4352),(73,768),(75,-1024),(98,-576),(123,-5376),(134,-576),(138,-6272),(143,-2048),(151,3072),(162,-5120),(169,3072),(178,10240),(187,7168),(190,-4096)]
private theorem bA18_0_3_4k : okC wA18_0 fA18_3 fA18_4 bA18_0_3_4 := rfl
private def bA18_0_4_4 : LS := [(12,82),(13,328),(14,246),(15,-640),(34,72),(39,288),(40,1840),(41,1696),(42,584),(43,-2176),(44,-2944),(45,640),(46,128),(92,288),(117,1024),(118,2688),(119,3424),(120,-1536),(121,-8704),(122,512),(123,-1536),(124,4096)]
private theorem bA18_0_4_4k : okD wA18_0 fA18_4 bA18_0_4_4 := rfl
private def tA18 : LS := [(2,4),(4,-4),(5,24),(7,-80),(8,-136),(9,64),(11,128),(12,164),(13,1264),(14,840),(15,-2400),(17,1848),(18,3456),(19,632),(20,-4704),(21,-4752),(23,1280),(24,-1092),(25,28),(26,-5844),(28,1728),(29,5760),(30,1792),(34,144),(37,-144),(39,576),(40,7872),(41,7968),(42,1168),(43,-8448),(44,-11040),(45,1280),(46,-1008),(49,13648),(50,5232),(51,-12688),(52,-3968),(54,-3344),(55,23616),(56,-14496),(57,-32000),(58,-20448),(61,-768),(62,-2304),(64,1536),(65,12288),(66,11008),(67,2304),(70,7424),(71,10240),(73,3840),(75,512),(92,576),(98,-576),(105,8640),(107,8192),(108,7808),(109,4096),(110,4096),(114,-64),(115,8192),(117,2048),(118,5376),(119,15488),(120,-3072),(121,-2048),(122,-11648),(123,-14592),(124,-1024),(130,16128),(131,-8256),(132,-30464),(133,-4096),(134,-1600),(138,-12416),(140,-8192),(141,-16384),(142,-4096),(143,-6144),(146,-8192),(149,-15360),(150,12288),(151,9216),(152,9216),(159,-10240),(160,-8192),(161,10240),(162,-13312),(169,12288),(170,3072),(175,9216),(178,16384),(179,14336),(187,7168),(190,-4096)]
private theorem tA18k : ((((fromSparse bA18_0_0_0).addTree ((fromSparse bA18_0_0_1).addTree (fromSparse bA18_0_0_2))).addTree (((fromSparse bA18_0_0_3).addTree (fromSparse bA18_0_0_4)).addTree ((fromSparse bA18_0_1_1).addTree (fromSparse bA18_0_1_2)))).addTree ((((fromSparse bA18_0_1_3).addTree (fromSparse bA18_0_1_4)).addTree ((fromSparse bA18_0_2_2).addTree (fromSparse bA18_0_2_3))).addTree (((fromSparse bA18_0_2_4).addTree (fromSparse bA18_0_3_3)).addTree ((fromSparse bA18_0_3_4).addTree (fromSparse bA18_0_4_4))))).eqTree (fromSparse tA18) = true := rfl
private lemma tA18_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA18).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA18k]
  simp only [evalSum_addTree8]
  rw [dE X wA18_0d fA18_0d bA18_0_0_0k rfl,
      cE X wA18_0d fA18_0d fA18_1d bA18_0_0_1k rfl,
      cE X wA18_0d fA18_0d fA18_2d bA18_0_0_2k rfl,
      cE X wA18_0d fA18_0d fA18_3d bA18_0_0_3k rfl,
      cE X wA18_0d fA18_0d fA18_4d bA18_0_0_4k rfl,
      dE X wA18_0d fA18_1d bA18_0_1_1k rfl,
      cE X wA18_0d fA18_1d fA18_2d bA18_0_1_2k rfl,
      cE X wA18_0d fA18_1d fA18_3d bA18_0_1_3k rfl,
      cE X wA18_0d fA18_1d fA18_4d bA18_0_1_4k rfl,
      dE X wA18_0d fA18_2d bA18_0_2_2k rfl,
      cE X wA18_0d fA18_2d fA18_3d bA18_0_2_3k rfl,
      cE X wA18_0d fA18_2d fA18_4d bA18_0_2_4k rfl,
      dE X wA18_0d fA18_3d bA18_0_3_3k rfl,
      cE X wA18_0d fA18_3d fA18_4d bA18_0_3_4k rfl,
      dE X wA18_0d fA18_4d bA18_0_4_4k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide)
    (fun Y => evalPoly Y fA18_0 + evalPoly Y fA18_1 + evalPoly Y fA18_2 + evalPoly Y fA18_3 + evalPoly Y fA18_4)) ?_
  congr 1; funext Y
  simp only [← add_assoc]
  rw [← wA18e]
  exact (sq_blocks_5 (evalPoly Y wA18_0) (evalPoly Y fA18_0) (evalPoly Y fA18_1) (evalPoly Y fA18_2) (evalPoly Y fA18_3) (evalPoly Y fA18_4)).symm

private def wA19_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wA19_0d : deg1 wA19_0 := rfl
private def wA19_1 : LP := [(4,1073741824),(16,1073741825),(16,1073741832),(64,1073741833)]
private theorem wA19_1d : deg1 wA19_1 := rfl
private def wA19_2 : LP := [(4,8589934592),(16,8589934593),(16,8589934600),(64,8589934601)]
private theorem wA19_2d : deg1 wA19_2 := rfl
private def wA19_3 : LP := [(16,9663676416),(64,9663676417),(64,9663676424),(256,9663676425)]
private theorem wA19_3d : deg1 wA19_3 := rfl
private theorem wA19e : wA19_0 ++ wA19_1 ++ wA19_2 ++ wA19_3 = expandW [0,1,10,11] := rfl
private def fA19_0 : LP := [(6,1),(2,8),(2,64),(6,4096),(6,32768),(3,16777216),(3,134217728)]
private theorem fA19_0d : deg2 fA19_0 := rfl
private def bA19_0_0_0 : LS := [(2,134),(3,362),(4,288),(5,160),(6,1448),(7,416),(8,2160),(9,936),(10,1152),(13,640),(14,384),(15,576),(17,2304),(18,3744),(20,2304),(25,1440),(26,1152)]
private theorem bA19_0_0_0k : okD wA19_0 fA19_0 bA19_0_0_0 := rfl
private def bA19_1_0_0 : LS := [(6,88),(7,72),(8,704),(9,448),(10,1440),(11,384),(17,416),(18,1280),(19,640),(20,2240),(21,4384),(24,768),(25,384),(26,2688),(28,1152),(29,8448),(30,2688),(43,256),(44,2048),(45,2560),(46,1536),(56,4224),(57,2688),(58,3072),(64,6144),(65,7680),(66,10752),(70,4608),(75,4608)]
private theorem bA19_1_0_0k : okD wA19_1 fA19_0 bA19_1_0_0 := rfl
private def bA19_2_0_0 : LS := [(6,72),(7,72),(8,480),(9,464),(10,1472),(11,576),(17,288),(18,768),(19,640),(20,1728),(21,5024),(22,512),(24,768),(26,1920),(27,384),(28,1152),(29,8448),(30,2688),(31,768),(45,2560),(46,1536),(48,2304),(56,4224),(57,1152),(58,3072),(59,1536),(64,6144),(65,4608),(66,10752),(68,3072),(70,4608),(75,4608)]
private theorem bA19_2_0_0k : okD wA19_2 fA19_0 bA19_2_0_0 := rfl
private def bA19_3_0_0 : LS := [(15,288),(16,288),(18,64),(20,2304),(22,1920),(24,1792),(26,512),(27,1536),(28,1536),(29,768),(31,1536),(43,1152),(47,2304),(48,1152),(51,3072),(53,3072),(54,2560),(56,512),(57,1536),(58,2048),(59,9728),(60,5632),(61,4608),(62,10752),(63,4608),(68,9216),(70,3072),(72,21504),(74,10752),(76,3072),(125,5632),(126,4608),(127,8192),(128,10240),(129,6144),(135,12288),(136,12288),(139,6144),(164,18432),(165,18432),(168,24576),(176,24576),(180,12288),(184,18432),(189,18432)]
private theorem bA19_3_0_0k : okD wA19_3 fA19_0 bA19_3_0_0 := rfl
private def tA19 : LS := [(2,134),(3,362),(4,288),(5,160),(6,1608),(7,560),(8,3344),(9,1848),(10,4064),(11,960),(13,640),(14,384),(15,864),(16,288),(17,3008),(18,5856),(19,1280),(20,8576),(21,9408),(22,2432),(24,3328),(25,1824),(26,6272),(27,1920),(28,3840),(29,17664),(30,5376),(31,2304),(43,1408),(44,2048),(45,5120),(46,3072),(47,2304),(48,3456),(51,3072),(53,3072),(54,2560),(56,8960),(57,5376),(58,8192),(59,11264),(60,5632),(61,4608),(62,10752),(63,4608),(64,12288),(65,12288),(66,21504),(68,12288),(70,12288),(72,21504),(74,10752),(75,9216),(76,3072),(125,5632),(126,4608),(127,8192),(128,10240),(129,6144),(135,12288),(136,12288),(139,6144),(164,18432),(165,18432),(168,24576),(176,24576),(180,12288),(184,18432),(189,18432)]
private theorem tA19k : (((fromSparse bA19_0_0_0).addTree (fromSparse bA19_1_0_0)).addTree ((fromSparse bA19_2_0_0).addTree (fromSparse bA19_3_0_0))).eqTree (fromSparse tA19) = true := rfl
private lemma tA19_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tA19).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tA19k]
  simp only [evalSum_addTree8]
  rw [dE X wA19_0d fA19_0d bA19_0_0_0k rfl,
      dE X wA19_1d fA19_0d bA19_1_0_0k rfl,
      dE X wA19_2d fA19_0d bA19_2_0_0k rfl,
      dE X wA19_3d fA19_0d bA19_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,10,11] (by decide) (by decide)
    (fun Y => evalPoly Y fA19_0)) ?_
  congr 1; funext Y
  rw [← wA19e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def rA0 : List (Int × Bool × Nat × Nat) := [(-219931797335796965409625015590165660,F,0,35184372088832),(100577319809850444088554417034524000,F,3,35184372088832),(212800303157072409767565992623208280,F,0,70368744177664),(242273305261426223910240760842128880,F,3,70368744177664),(359270262044258979457022016075236100,F,0,39582418599936),(-211710489636896039027230566436421220,F,3,39582418599936),(503887520458727605527122157809206920,T,0,39582418599936),(-837129016338019757619488676044901360,F,0,4406636445696),(261214914934178607115588155766848480,F,0,105553116266496),(579389655254075347898643758372521440,F,3,105553116266496),(1738221519069508541446495467159753600,F,0,74766790688768),(-309019020793852418423708577254630400,F,3,74766790688768),(-1115717314851511532462950312434195840,T,0,74766790688768),(-463218890474095725781166979597531360,T,2,74766790688768),(-190561997814046353519992053356773760,F,0,40132174413824),(694168484584949455198727764582677760,F,3,40132174413824),(-656631857626488536128408727115986560,T,0,40132174413824),(943142376079498388866290031600212480,F,0,39591008534528),(1489201864010218043202176229005233920,F,2,39591008534528),(510680756755820401294959579520946880,F,0,8804682956800),(919564888281807641924144488878979200,F,2,8804682956800),(817080887201267704379632386579619200,F,0,4956392259584),(-2248491200661075154661259660972413280,F,2,4956392259584),(2491634764148122243660450716789537600,T,0,4956392259584),(-1833352466609941613045993840141721600,F,0,550831652864),(609245913978926901800557995989552640,F,0,140737488355328),(64478396387488634923492748436526080,F,3,140737488355328),(689429764210406973446017248154640640,F,0,109951162777600),(379822268500139461462053685113135360,F,3,109951162777600),(-76323308201679581224682549442714240,T,0,109951162777600),(1292221128326890578270429318272316480,T,2,109951162777600),(2201224502103537850953405850486046880,F,0,79164837199872),(-416625998354897430378563882703904800,F,3,79164837199872),(-1756486295928355147460855082878068800,T,0,79164837199872),(-1101280400070845997749355780944160960,F,0,75316546502656),(572224536992834099331434773981378560,F,3,75316546502656),(664142052455103583148244901328741760,T,0,75316546502656),(3622909181156851801555250496536778240,T,1,75316546502656),(212317045077102765140691130943390400,F,0,40200893890560),(-298501346511090338136337975189538880,F,3,40200893890560),(849927547978695424454606863428686400,F,0,74775380623360),(-7553154617415105998855347830458836800,F,2,74775380623360)]
private theorem rA0k : rA0.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reA0 : LS := [(2,-100577319809850444088554417034524000),(3,-81800162093754366856038235513406340),(4,659795392007390896228875046770496980),(5,-242273305261426223910240760842128880),(6,-516199239667559003443827142276752480),(7,-80466541184935527472661024936364480),(8,-718540524088517958914044032150472200),(9,-638400909471217229302697977869624840),(10,-555945052788661260256433153488290240),(11,1674258032676039515238977352089802720),(12,-579389655254075347898643758372521440),(13,-1690364859902552232387810853629782400),(14,772237911267948144204875556852161760),(15,-348750097315631996285815826804576640),(16,-37536626958460919070319037466691200),(17,-1738221519069508541446495467159753600),(18,-2757331599939247049229315246251372640),(19,-783644744802535821346764467300545440),(20,-371456382637359328306313871529891200),(21,-639971850340302886799099576537866560),(22,-331177193454610281755232482084804160),(23,-919564888281807641924144488878979200),(24,-101319332658360530481988896306492000),(25,-1489201864010218043202176229005233920),(26,575436297222215834051876832334146240),(27,-243143563487047088999191055817124320),(28,-817080887201267704379632386579619200),(29,-3520446526561532186491844836359663360),(30,-1021361513511640802589919159041893760),(31,-300293015667687352562552299733529600),(32,1833352466609941613045993840141721600),(33,-64478396387488634923492748436526080),(34,-1182503371641532268033089926412266240),(35,-838791400117235178975355237977642240),(36,-1255545765791433441030859594764935040),(37,-2177619962504369992000137196213656960),(38,-42361203403576329934327774551964800),(39,-689429764210406973446017248154640640),(40,3150705613208030296948536129486743040),(41,-4566093149191078708257305202971590080),(42,-1827737741936780705401673987968657920),(43,251352852092150573294748917515474560),(44,-8666166743328863409167039927722012800),(45,-1149889603815775203217986847981138560),(46,867009883577989740475753547662112640),(47,-849268180308411060562764523773561600),(48,-891145757294464751695378923042064320),(55,7553154617415105998855347830458836800),(56,14256381686851516573256088797488987200),(64,-1699855095957390848909213726857372800)]
private theorem reA0k : (accRelsChunk bst rA0).eqTree (fromSparse reA0) = true := rfl
private def rA1 : List (Int × Bool × Nat × Nat) := [(10998327924967119264990889876402159680,F,0,43989055045632),(2395737607390673992930645094326605120,F,2,43989055045632),(-8749887631111434656515652755009130880,T,0,43989055045632),(87318845315734847004997232813746560,F,0,13202729467904),(22867063362693821989598800730132160,F,2,13202729467904),(667547683553222828665349398803705600,F,0,40140764348416),(-8960136187189099128301248222727215360,F,2,40140764348416),(-464252757833571048131556674936102400,T,0,40140764348416),(333906537869930387818187739234950400,T,1,40140764348416),(370168098592016699891718981704714880,F,0,9354438770688),(455997720473687456472496780771027200,F,2,9354438770688),(-298693909072419626792833260892096320,T,0,9354438770688),(620840194113861715977125405437996800,F,0,5025111736320),(3881441119231327923518049300314649600,F,2,5025111736320),(693710547952312478500707481855770240,F,0,8813272891392),(1314999485942163141658892018632349760,F,2,8813272891392),(702315280648694688399988275531588480,F,0,4964982194176),(-3805501285114137067198868844031650240,F,3,4964982194176),(463135922676667755292934998318847040,T,0,4964982194176),(749999456409794043926342165712099840,F,0,39592082276352),(5569654409556519203842021166766614400,F,2,39592082276352),(1322640702184153255836062148176578560,F,0,35743791579136),(-404320077425412754452842655912733440,T,0,35743791579136),(757488633112809461069442251064771840,F,0,628138967040),(79320807317553580676546081355202560,F,0,175921860444160),(85401133497569227014062784077437440,F,0,145135534866432),(-79320807317553580676546081355202560,F,3,145135534866432),(53101128914754904235419123227448320,T,0,145135534866432),(639075471815890919181246434531366400,T,2,145135534866432),(3641309668930418320777830530582031360,F,0,114349209288704),(-559754664498337338504700353176163840,F,3,114349209288704),(-2709597231249332212494351177801753600,T,0,114349209288704),(559754664498337338504700353176163840,T,2,114349209288704),(1743615878745059484193188733530666240,F,0,110500918591488),(790224164367334504676956781804252160,F,3,110500918591488),(-722931001853300464826026347401802240,T,0,110500918591488),(-299194244877140925489178122734000640,T,1,110500918591488),(2292671256848522098542375428010366720,F,0,79714593013760),(974377128786184669512321584374222080,F,3,79714593013760),(-893173770169727483840361916192968960,T,0,79714593013760),(-888791668955311888567411116584060160,T,1,79714593013760),(659246300062307939949798807664197120,F,0,75385265979392)]
private theorem rA1k : rA1.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reA1 : LS := [(41,-22867063362693821989598800730132160),(44,8415981093241504268697465015774180480),(45,-87318845315734847004997232813746560),(47,464252757833571048131556674936102400),(48,298693909072419626792833260892096320),(49,-3710737093332837134589537112958954880),(50,-1337866549304856963648490819362481920),(51,1767309547336116930509227190356705920),(52,3137584781965635437606041906316033280),(53,-539075756793858611612115454601846400),(54,-133052972041122490984194834274010880),(55,-13535046426503712400614687427859833920),(56,-11454325645440806721463386657173186880),(57,4947058104575641373247582041262051840),(58,3502414695856399214181865785584893440),(59,-1411294257820488085215657691455164160),(60,-620439734077935584972598518197777920),(61,-667547683553222828665349398803705600),(62,-1072483379240711388291707257236303360),(63,-620840194113861715977125405437996800),(64,-370168098592016699891718981704714880),(65,-3325549145030459688803136424253890560),(66,-4867048686303385916842193224490772480),(67,-174637690631469694009994465627493120),(68,-1601562750227665880333612265245491200),(69,227219719552822553693947540079477760),(70,-2645281404368306511672124296353157120),(71,-1404630561297389376799976551063176960),(72,-3029954532451237844277769004259087360),(73,-1387421095904624957001414963711540480),(74,-1628587126002030198985858272169282560),(75,-1499998912819588087852684331424199680),(76,-514000547333327746930376836351111680),(84,-684683678646982247559283742321295360),(85,599098218816109466614373274531133440),(86,-85585459830872780944910467790161920),(87,-67293162514034039850930434402449920),(88,-81203358616457185671959668181253120),(89,-85401133497569227014062784077437440),(90,-3641309668930418320777830530582031360),(91,-5320573662425430336291931590110522880),(92,-2002627548945241984557802087671536640),(93,-237962421952660742029638244065607680),(94,-1743615878745059484193188733530666240),(95,-4585342513697044197084750856020733440),(96,-2589649022858696191918843098859330560),(97,-330105653739403166734382937837219840),(98,373703750017413567159857921741813760),(99,846172355887159995927392472241198080),(100,-659246300062307939949798807664197120),(101,-1977738900186923819849396422992591360),(102,425177126814841910284890308674740480),(103,386850053660660352978710320568540160)]
private theorem reA1k : (accRelsChunk bst rA1).eqTree (fromSparse reA1) = true := rfl
private def rA2 : List (Int × Bool × Nat × Nat) := [(102151651100271279886380663805409280,F,3,75385265979392),(-387658311917271025331101659597480960,T,0,75385265979392),(372338460853100424189310056664124160,F,0,109959752712192),(-1663599302126720830689026891641482240,F,2,109959752712192),(1017349683133336761052034755096872960,F,0,79173427134464),(-575844327287969878200505167388661760,F,2,79173427134464),(-244070464683723111606091287523368960,T,0,79173427134464),(-2057771027660321776243665093297753600,T,2,79173427134464),(1397822903966083691464989722293167360,F,0,48387101556736),(-425026831196230405359395333375301120,F,2,48387101556736),(-209200390810766294988531959890191360,T,0,48387101556736),(237962421952660742029638244065607680,F,0,17600775979008),(67025780131138267274691296683484160,F,2,17600775979008),(-1145714089536257982536441478569656320,F,0,75325136437248),(-2913411929408438538229767252102850560,F,2,75325136437248),(-320356672833697300475176611248478720,T,0,75325136437248),(2217945633628124584051157810129472000,T,1,75325136437248),(-2868036053537395470567498805622615040,F,0,44538810859520),(-3339108646956626047312520820089249280,F,2,44538810859520),(-352409408434954848203045298255306240,T,0,44538810859520),(2078482202132842850460497734506739200,T,1,44538810859520),(-850354253629683820569780617349480960,F,0,13752485281792),(1127394455858160802272588449862051840,F,2,13752485281792),(425177126814841910284890308674740480,T,0,13752485281792),(-773700107321320705957420641137080320,F,0,9904194584576),(-748857150278312108790014182816934400,F,2,9904194584576),(386850053660660352978710320568540160,T,0,9904194584576),(308236370666770597102030763963228160,F,0,40209483825152),(234968311451816660411837594452961280,F,2,40209483825152),(-462354556000155895653046145944842240,T,0,40209483825152),(1786427435203652583486794701066613760,F,0,9423158247424),(3250126368633152881497789984688220160,F,2,9423158247424),(498855429634080326107593368183224320,F,0,43997644980224),(288656149839097302328093503759152640,F,2,43997644980224),(787598984028694058602752502246348800,F,3,43997644980224),(867888647335034908442980691790297600,F,0,13211319402496),(308181582737149589416911971686809600,F,2,13211319402496),(-67025780131138267274691296683484160,F,3,13211319402496),(576607874464879505494615848483302400,F,0,40149354283008),(-1179282928655968455013522566048138240,F,2,40149354283008),(2145737993317411567772569225211873280,F,3,40149354283008),(-288303937232439752747307924241651200,T,0,40149354283008)]
private theorem rA2k : rA2.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reA2 : LS := [(87,-102151651100271279886380663805409280),(88,81203358616457185671959668181253120),(90,1663599302126720830689026891641482240),(91,2057771027660321776243665093297753600),(92,-67025780131138267274691296683484160),(94,-372338460853100424189310056664124160),(95,-1973875168944401472445066522606103040),(96,209200390810766294988531959890191360),(97,-237962421952660742029638244065607680),(98,-2078482202132842850460497734506739200),(100,320356672833697300475176611248478720),(101,1977738900186923819849396422992591360),(102,-425177126814841910284890308674740480),(103,-386850053660660352978710320568540160),(104,-211754656740724180402247334857687040),(105,-892384105277572277713671347633525760),(107,-249675747042309790594836728205895680),(108,-3026420737369665531545716003010419200),(109,-1861231542930919176166186548285381120),(110,748857150278312108790014182816934400),(111,-2092402367536788475437098895423183360),(112,-3250126368633152881497789984688220160),(113,-308181582737149589416911971686809600),(114,-218539975310115236451467156245029120),(115,-1484251812809334087276804635163916800),(117,-372013982214937276579020837432576000),(118,2088626133322951236048422225016783360),(119,2633615354948291654444170260686415360),(120,429642783576096743451165554463621120),(121,6947986872145378539720897514165478400),(122,2893473419816287085587129987934561280),(123,1260626444823783196852023085582510080),(124,-68140402654933696565265823221258240),(125,-16357766391017042792846121336890880),(126,-242550378355294085582466637414041600),(127,-2808734681874724867480013851031884800),(128,-1552571582673002712557478758536792320),(129,362007096617651755811303862248394240),(130,-288656149839097302328093503759152640),(131,3098192372187306791435295431498634240),(132,2358565857311936910027045132096276480),(133,-1076167729312274930763780375701529600),(135,1467586865888408207760830490289789440),(140,1145714089536257982536441478569656320),(141,2291428179072515965072882957139312640),(142,850354253629683820569780617349480960),(143,773700107321320705957420641137080320),(144,-308236370666770597102030763963228160),(145,-1786427435203652583486794701066613760),(148,105677331923482972191160504021232640),(149,723572965353662267538066142502983680),(150,841777743414113022954347127152640),(151,-1288928350728290230353496663390863360),(152,-1526890772680950972383134907456471040),(153,-475924843905321484059276488131215360),(161,-1153215748929759010989231696966604800),(170,-997710859268160652215186736366448640),(171,-1735777294670069816885961383580595200)]
private theorem reA2k : (accRelsChunk bst rA2).eqTree (fromSparse reA2) = true := rfl
private def rA3 : List (Int × Bool × Nat × Nat) := [(-550577813570712978799588676167587840,F,0,9363028705280),(-729728345891001596787689418242749440,F,2,9363028705280),(-1592070156456928518161028347588067840,F,3,9363028705280),(275288906785356489399794338083793920,T,0,9363028705280),(2702429687656403673836942261647365120,T,1,9363028705280),(303695658294138333263062538587514880,T,2,9363028705280),(-1786427435203652583486794701066613760,F,0,5033701670912),(260562139141911694399652540307448320,F,2,5033701670912),(-1537662090589019909322249342261288960,F,3,5033701670912),(2679641152805478875230192051599920640,T,0,5033701670912),(66142545014588884919238870022187520,F,0,4973572128768),(-227490866634617251940033105296354560,F,3,4973572128768),(-33071272507294442459619435011093760,T,0,4973572128768),(1002499828344225734719386293748449280,F,0,74776454365184),(-1217482027029064678888200438598717440,F,2,74776454365184),(2829529260708544154683700425387307520,F,3,74776454365184),(-1662603374479482191747399873880729600,F,0,70928163667968),(831301687239741095873699936940364800,T,0,70928163667968),(1475765862603886211050448268635796480,T,1,70928163667968),(-716071305960161239085275924106035200,F,0,40141838090240),(-1551408297802697144473358602579729920,F,2,40141838090240),(358035652980080619542637962053017600,T,0,40141838090240),(-780176777162676334541013298119690240,T,1,40141838090240),(278926862990563467181320151245465600,F,0,36293547393024),(-4396923595880780521081122420623308800,F,2,36293547393024),(-139463431495281733590660075622732800,T,0,36293547393024),(2175124405788676266806470857788759040,F,0,35812511055872),(1513833735641029480598135094098127360,F,2,35812511055872),(-1147123311122020772945717185086535680,T,0,35812511055872),(1331987996098007476098899620907658240,F,0,1177894780928),(1162788471731484695978109994871139840,T,0,1177894780928),(269574754129658404234712644337832960,T,1,1177894780928),(1786427435203652583486794701066613760,F,0,9354440867840),(-1786427435203652583486794701066613760,T,0,9354440867840),(-572857044768128991268220739284828160,F,1,4957468098560),(-1567855213718853697534816814636328960,F,1,1109177401344),(286428522384064495634110369642414080,F,1,628141064192),(-783927606859426848767408407318164480,F,1,1101661208576),(783927606859426848767408407318164480,F,1,620624871424),(2570355042063079432254203108384778240,F,1,4949012381696)]
private theorem rA3k : rA3.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reA3 : LS := [(108,1592070156456928518161028347588067840),(109,1288374498162790184897965809000552960),(110,-1110359531199475155675913914059297280),(111,1537662090589019909322249342261288960),(112,3250126368633152881497789984688220160),(114,227490866634617251940033105296354560),(115,1184710079160236100667755628835458560),(118,-2829529260708544154683700425387307520),(119,-1612047233679479475795499986788590080),(121,-6661558349761314044086787144523064320),(122,-1475765862603886211050448268635796480),(123,780176777162676334541013298119690240),(125,-831301687239741095873699936940364800),(126,-358035652980080619542637962053017600),(127,1286586742617302506536377260709268480),(128,-236503481622363961775093209326739200),(129,-1162788471731484695978109994871139840),(130,1217482027029064678888200438598717440),(132,7456438554596192222034405940595957760),(133,4822956283477643784605749300278543360),(134,2424222254115378444031869577218693120),(135,-2614710177010428980706547675376325120),(136,-1601562750227665880333612265245491200),(137,454439439105645107387895080158955520),(138,2331585074965373479014371900699420160),(139,-687171515337421663319832362583006720),(142,-66142545014588884919238870022187520),(145,1786427435203652583486794701066613760),(146,550577813570712978799588676167587840),(149,1662603374479482191747399873880729600),(159,1432142611920322478170551848212070400),(160,1383676511488918724566079722635264000),(161,-278926862990563467181320151245465600),(162,1861785395496419221621717402675691520),(163,-132285090029177769838477740044375040),(164,-2175124405788676266806470857788759040),(165,-2175124405788676266806470857788759040),(166,908878878211290214775790160317911040),(167,-56813503017563687726536401007441920),(168,-3657564939560976868055119610649937920),(169,-1718571134304386973804662217854484480),(175,-1288928350728290230353496663390863360),(176,-3657564939560976868055119610649937920),(178,-2291428179072515965072882957139312640),(179,-2004999656688451469438772587496898560),(180,-2056002189333310987721507345404446720),(184,-2856783564447143927888313478027192320),(185,783927606859426848767408407318164480),(187,-1002499828344225734719386293748449280),(189,-2856783564447143927888313478027192320),(190,572857044768128991268220739284828160)]
private theorem reA3k : (accRelsChunk bst rA3).eqTree (fromSparse reA3) = true := rfl
private theorem glob_A : (targ_A.addTree ((((((fromSparse tA0).scale 177552970250487625876306506619680).addTree (((fromSparse tA1).scale 2066361659763828035529783974799600).addTree ((fromSparse tA2).scale 1978853025557225662028116593008256))).addTree (((fromSparse tA3).scale 1651208311304421440486882875331760).addTree (((fromSparse tA4).scale 301012080729268161232451917932840).addTree ((fromSparse tA5).scale 19670932428368344574309805042720)))).addTree ((((fromSparse tA6).scale 23057999717689238637969876888511200).addTree (((fromSparse tA7).scale 17143349800900597506658624907520).addTree ((fromSparse tA8).scale 1246947724830862354020796855031040))).addTree (((fromSparse tA9).scale 632455358522859382130378947882260).addTree (((fromSparse tA10).scale 1859081421505162047106548781762560).addTree ((fromSparse tA11).scale 169226890575213583276935661059840))))).addTree (((((fromSparse tA12).scale 221894257375803275091745644608865).addTree (((fromSparse tA13).scale 1439737996667850386011635840181440).addTree ((fromSparse tA14).scale 24964718472871786374070133544016320))).addTree (((fromSparse tA15).scale 2674545619714774404528452118442560).addTree (((fromSparse tA16).scale 661893803180880155223871477374450).addTree ((fromSparse tA17).scale 5342758991217517208830881815385)))).addTree ((((fromSparse tA18).scale 139857676945343992008842953926960).addTree (((fromSparse tA19).scale 130335510272433746771941102314900).addTree (fromSparse reA0))).addTree ((fromSparse reA1).addTree ((fromSparse reA2).addTree (fromSparse reA3))))))).allZero = true := rfl

private lemma cert_L1 (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsDS A) :
    3 / 32 + (1 / 1024 : ℝ) * frobSq (A - J4) +
      (15 / 256 : ℝ) * frobSq ((A - J4) * (A - J4).transpose) ≤ A.permanent := by
  set X : Matrix (Fin 4) (Fin 4) ℝ := A - J4
  have hMJ : A = J4 + X := by ext i j; simp [X]
  have hrow : ∀ i, ∑ j, X i j = 0 := by
    intro i; simp [X, J4_apply, Finset.sum_sub_distrib, hA.2.1 i]
  have hcol : ∀ j, ∑ i, X i j = 0 := by
    intro j; simp [X, J4_apply, Finset.sum_sub_distrib, hA.2.2 j]
  have hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j := by
    intro i j; have h0 := hA.1 i j; have hXij : X i j = A i j - 1 / 4 := by simp [X, J4_apply]
    linarith
  have : IsFull8 targ_A := ⟨isFull_addHits bst tList_A (BTree.isFull_zero 8)⟩
  have hglob := BTree.evalSum_allZero (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 glob_A
  simp only [evalSum_addTree8, BTree.evalSum_scale] at hglob
  rw [targ_A] at hglob
  rw [addHits_zero_evalSum X bst canonTree bst_valid tList_A targ_A_miss,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rA0 reA0 rA0k reA0k rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rA1 reA1 rA1k reA1k rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rA2 reA2 rA2k reA2k rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rA3 reA3 rA3k reA3k rfl] at hglob
  have htarg : avg X (fun Y => evalPoly Y tList_A) = -(D_A : ℝ) * (A.permanent - (3 / 32 + (1 / 1024 : ℝ) * frobSq X + (15 / 256 : ℝ) * frobSq (X * X.transpose))) := by
    have hc0 : ((-687507174978728104892247690053145600 : Int) : ℝ) * (384 : ℝ) = -(D_A : ℝ) * (3 : ℝ) := by
      exact_mod_cast (by decide : (-687507174978728104892247690053145600 : Int) * 384 = -D_A * 3)
    have hc1 : ((-1833352466609941613045993840141721600 : Int) : ℝ) * (48 : ℝ) = -(D_A : ℝ) * (1 : ℝ) := by
      exact_mod_cast (by decide : (-1833352466609941613045993840141721600 : Int) * 48 = -D_A * 1)
    have hc2 : ((-1833352466609941613045993840141721600 : Int) : ℝ) * (48 : ℝ) = -(D_A : ℝ) * (1 : ℝ) := by
      exact_mod_cast (by decide : (-1833352466609941613045993840141721600 : Int) * 48 = -D_A * 1)
    have hc3 : ((1193588845449180737660152239675600 : Int) : ℝ) * (73728 : ℝ) = -(D_A : ℝ) * (-1 : ℝ) := by
      exact_mod_cast (by decide : (1193588845449180737660152239675600 : Int) * 73728 = -D_A * -1)
    have hc4 : ((71615330726950844259609134380536000 : Int) : ℝ) * (18432 : ℝ) = -(D_A : ℝ) * (-15 : ℝ) := by
      exact_mod_cast (by decide : (71615330726950844259609134380536000 : Int) * 18432 = -D_A * -15)
    have hc5 : ((429691984361705065557654806283216000 : Int) : ℝ) * (3072 : ℝ) = -(D_A : ℝ) * (-15 : ℝ) := by
      exact_mod_cast (by decide : (429691984361705065557654806283216000 : Int) * 3072 = -D_A * -15)
    have hc6 : ((644537976542557598336482209424824000 : Int) : ℝ) * (2048 : ℝ) = -(D_A : ℝ) * (-15 : ℝ) := by
      exact_mod_cast (by decide : (644537976542557598336482209424824000 : Int) * 2048 = -D_A * -15)
    dsimp only [tList_A, evalPoly]
    simp only [evalPack_2, evalPack_4, evalPack_18, evalPack_36873, evalPack_target2, evalPack_target3, evalPack_target4, add_zero]
    simp only [avg_add, avg_smul]
    have hper := permanent_J4_add_expansion hrow hcol
    rw [← hMJ] at hper
    have hs1 := avg_sq_eq X
    have hy := frobSq_XXT_eq_avg X
    linear_combination
      (1 / (8 * 48) : ℝ) * hc0 * avg X (fun Y => Y 0 0 * Y 1 1) +
      (1 / 48 : ℝ) * hc1 * avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) +
      (1 / 48 : ℝ) * hc2 * avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) +
      (1 / (1024 * 72) : ℝ) * hc3 * avg X (fun Y => Y 0 0 ^ 2) +
      (1 / (256 * 72) : ℝ) * hc4 * avg X (fun Y => Y 0 0 ^ 4) +
      (1 / (256 * 12) : ℝ) * hc5 * avg X (fun Y => Y 0 0 ^ 2 * Y 0 1 ^ 2) +
      (1 / (256 * 8) : ℝ) * hc6 * avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 0 * Y 1 1) +
      ((1 / 73728 : ℝ) * (D_A : ℝ)) * hs1 -
      ((15 / 256 : ℝ) * (D_A : ℝ)) * hy +
      ((1 / 48 : ℝ) * (D_A : ℝ)) * hper
  rw [htarg, neg_mul] at hglob
  have hDQeq := neg_add_eq_zero.mp hglob
  have ht0 : 0 ≤ ((177552970250487625876306506619680 : Int) : ℝ) * (fromSparse tA0).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 177552970250487625876306506619680)) (tA0_nn X hXnn)
  have ht1 : 0 ≤ ((2066361659763828035529783974799600 : Int) : ℝ) * (fromSparse tA1).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 2066361659763828035529783974799600)) (tA1_nn X hXnn)
  have ht2 : 0 ≤ ((1978853025557225662028116593008256 : Int) : ℝ) * (fromSparse tA2).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1978853025557225662028116593008256)) (tA2_nn X hXnn)
  have ht3 : 0 ≤ ((1651208311304421440486882875331760 : Int) : ℝ) * (fromSparse tA3).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1651208311304421440486882875331760)) (tA3_nn X hXnn)
  have ht4 : 0 ≤ ((301012080729268161232451917932840 : Int) : ℝ) * (fromSparse tA4).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 301012080729268161232451917932840)) (tA4_nn X hXnn)
  have ht5 : 0 ≤ ((19670932428368344574309805042720 : Int) : ℝ) * (fromSparse tA5).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 19670932428368344574309805042720)) (tA5_nn X hXnn)
  have ht6 : 0 ≤ ((23057999717689238637969876888511200 : Int) : ℝ) * (fromSparse tA6).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 23057999717689238637969876888511200)) (tA6_nn X hXnn)
  have ht7 : 0 ≤ ((17143349800900597506658624907520 : Int) : ℝ) * (fromSparse tA7).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 17143349800900597506658624907520)) (tA7_nn X hXnn)
  have ht8 : 0 ≤ ((1246947724830862354020796855031040 : Int) : ℝ) * (fromSparse tA8).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1246947724830862354020796855031040)) (tA8_nn X hXnn)
  have ht9 : 0 ≤ ((632455358522859382130378947882260 : Int) : ℝ) * (fromSparse tA9).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 632455358522859382130378947882260)) (tA9_nn X hXnn)
  have ht10 : 0 ≤ ((1859081421505162047106548781762560 : Int) : ℝ) * (fromSparse tA10).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1859081421505162047106548781762560)) (tA10_nn X hXnn)
  have ht11 : 0 ≤ ((169226890575213583276935661059840 : Int) : ℝ) * (fromSparse tA11).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 169226890575213583276935661059840)) (tA11_nn X hXnn)
  have ht12 : 0 ≤ ((221894257375803275091745644608865 : Int) : ℝ) * (fromSparse tA12).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 221894257375803275091745644608865)) (tA12_nn X hXnn)
  have ht13 : 0 ≤ ((1439737996667850386011635840181440 : Int) : ℝ) * (fromSparse tA13).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1439737996667850386011635840181440)) (tA13_nn X hXnn)
  have ht14 : 0 ≤ ((24964718472871786374070133544016320 : Int) : ℝ) * (fromSparse tA14).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 24964718472871786374070133544016320)) (tA14_nn X hXnn)
  have ht15 : 0 ≤ ((2674545619714774404528452118442560 : Int) : ℝ) * (fromSparse tA15).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 2674545619714774404528452118442560)) (tA15_nn X hXnn)
  have ht16 : 0 ≤ ((661893803180880155223871477374450 : Int) : ℝ) * (fromSparse tA16).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 661893803180880155223871477374450)) (tA16_nn X hXnn)
  have ht17 : 0 ≤ ((5342758991217517208830881815385 : Int) : ℝ) * (fromSparse tA17).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 5342758991217517208830881815385)) (tA17_nn X hXnn)
  have ht18 : 0 ≤ ((139857676945343992008842953926960 : Int) : ℝ) * (fromSparse tA18).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 139857676945343992008842953926960)) (tA18_nn X hXnn)
  have ht19 : 0 ≤ ((130335510272433746771941102314900 : Int) : ℝ) * (fromSparse tA19).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 130335510272433746771941102314900)) (tA19_nn X hXnn)
  have hDQ : 0 ≤ (D_A : ℝ) * (A.permanent - (3 / 32 + (1 / 1024 : ℝ) * frobSq X + (15 / 256 : ℝ) * frobSq (X * X.transpose))) := by
    rw [hDQeq]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) (add_nonneg (ht1) (ht2))) (add_nonneg (ht3) (add_nonneg (ht4) (ht5)))) (add_nonneg (add_nonneg (ht6) (add_nonneg (ht7) (ht8))) (add_nonneg (ht9) (add_nonneg (ht10) (ht11))))) (add_nonneg (add_nonneg (add_nonneg (ht12) (add_nonneg (ht13) (ht14))) (add_nonneg (ht15) (add_nonneg (ht16) (ht17)))) (add_nonneg (add_nonneg (ht18) (add_nonneg (ht19) (le_refl (0 : ℝ)))) (add_nonneg (le_refl (0 : ℝ)) (add_nonneg (le_refl (0 : ℝ)) (le_refl (0 : ℝ))))))
  have hDpos : (0 : ℝ) < (D_A : ℝ) := by exact_mod_cast (by decide : (0 : Int) < D_A)
  have hres := nonneg_of_mul_nonneg_right hDQ hDpos
  linarith

/-! ## Certificate B (L2) -/

private def D_B : Int := 69563397864829781793964032
private def tList_B : LP := [(-2122906428980401055724,0),(-543464045818982670265344,32769),(-1449237455517287120707584,1073774593),(-1449237455517287120707584,35185445863425),(120769787959773926725632,4),(724618727758643560353792,18),(1086928091637965340530688,36873)]
private def targ_B : BTree Int := addHits bst tList_B (BTree.zero 8)
private theorem targ_B_miss : BTree.getInt 8 255 targ_B = 0 := rfl

private def wB0_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wB0_0d : deg1 wB0_0 := rfl
private theorem wB0e : wB0_0 = expandW [0,5] := rfl
private def fB0_0 : LP := [(2,32769),(1,1073741825),(-1,8192),(1,1073774592)]
private theorem fB0_0d : deg2 fB0_0 := rfl
private def tB0 : LS := [(12,1),(17,-4),(21,-4),(23,6),(30,10),(34,8),(40,-32),(46,-16),(50,40),(64,-16),(67,32),(73,56),(89,16),(104,-64),(113,64),(150,-64),(171,160),(185,32)]
private theorem tB0k : okD wB0_0 fB0_0 tB0 := rfl
private lemma tB0_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB0).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB0_0d fB0_0d tB0k rfl, wB0e]
  exact avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide) (fun Y => evalPoly Y fB0_0)

private def wB1_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB1_0d : deg1 wB1_0 := rfl
private theorem wB1e : wB1_0 = expandW [0,1] := rfl
private def fB1_0 : LP := [(1,1),(-1,8)]
private theorem fB1_0d : deg2 fB1_0 := rfl
private def tB1 : LS := [(2,2),(3,-2),(5,8),(6,-8),(13,32),(14,-32)]
private theorem tB1k : okD wB1_0 fB1_0 tB1 := rfl
private lemma tB1_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB1).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB1_0d fB1_0d tB1k rfl, wB1e]
  exact avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide) (fun Y => evalPoly Y fB1_0)

private def wB2_0 : LP := [(1,0),(4,1)]
private theorem wB2_0d : deg1 wB2_0 := rfl
private theorem wB2e : wB2_0 = expandW [0] := rfl
private def fB2_0 : LP := [(1,65536),(-1,524288),(-1,268435456),(1,2147483648)]
private theorem fB2_0d : deg2 fB2_0 := rfl
private def tB2 : LS := [(12,4),(14,-8),(23,4),(42,16),(46,-32),(73,16)]
private theorem tB2k : okD wB2_0 fB2_0 tB2 := rfl
private lemma tB2_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB2).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB2_0d fB2_0d tB2k rfl, wB2e]
  exact avg_expandW_sq_nonneg X hXnn [0] (by decide) (by decide) (fun Y => evalPoly Y fB2_0)

private def wB3_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB3_0d : deg1 wB3_0 := rfl
private def wB3_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem wB3_1d : deg1 wB3_1 := rfl
private theorem wB3e : wB3_0 ++ wB3_1 = expandW [0,1,4] := rfl
private def fB3_0 : LP := [(3,0),(-13,1),(-16,8),(-12,64),(-16,4096),(-10,32768),(-12,16777216),(-1,1073741824)]
private theorem fB3_0d : deg2 fB3_0 := rfl
private def bB3_0_0_0 : LS := [(0,9),(1,-408),(2,374),(3,872),(4,1458),(5,1700),(6,12372),(7,3168),(8,11664),(9,6864),(10,7544),(11,208),(13,6800),(14,6656),(15,13440),(17,16768),(18,26496),(20,21120),(21,928),(24,16),(25,5120),(26,4224),(29,832)]
private theorem bB3_0_0_0k : okD wB3_0 fB3_0 bB3_0_0_0 := rfl
private def bB3_1_0_0 : LS := [(1,36),(2,-384),(3,-696),(4,-552),(5,1024),(6,3348),(7,96),(8,1008),(9,2244),(10,3064),(11,32),(13,6800),(14,6656),(15,13440),(17,16080),(18,37760),(19,8192),(20,21888),(21,17824),(23,8192),(24,12304),(25,5440),(26,11904),(28,4608),(29,1952),(30,1040),(39,10816),(40,53248),(41,32768),(43,39936),(44,67584),(49,32768),(51,49152),(55,64000),(57,30720),(61,18432),(64,1664),(65,3072),(66,4096),(71,64),(75,1280)]
private theorem bB3_1_0_0k : okD wB3_1 fB3_0 bB3_1_0_0 := rfl
private def tB3 : LS := [(0,9),(1,-372),(2,-10),(3,176),(4,906),(5,2724),(6,15720),(7,3264),(8,12672),(9,9108),(10,10608),(11,240),(13,13600),(14,13312),(15,26880),(17,32848),(18,64256),(19,8192),(20,43008),(21,18752),(23,8192),(24,12320),(25,10560),(26,16128),(28,4608),(29,2784),(30,1040),(39,10816),(40,53248),(41,32768),(43,39936),(44,67584),(49,32768),(51,49152),(55,64000),(57,30720),(61,18432),(64,1664),(65,3072),(66,4096),(71,64),(75,1280)]
private theorem tB3k : ((fromSparse bB3_0_0_0).addTree (fromSparse bB3_1_0_0)).eqTree (fromSparse tB3) = true := rfl
private lemma tB3_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB3).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tB3k]
  simp only [evalSum_addTree8]
  rw [dE X wB3_0d fB3_0d bB3_0_0_0k rfl,
      dE X wB3_1d fB3_0d bB3_1_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4] (by decide) (by decide)
    (fun Y => evalPoly Y fB3_0)) ?_
  congr 1; funext Y
  rw [← wB3e, evalPoly_append]
  ring

private def wB4_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wB4_0d : deg1 wB4_0 := rfl
private theorem wB4e : wB4_0 = expandW [0,5] := rfl
private def fB4_0 : LP := [(1,128),(-1,524288),(1,33554432),(-1,268435456)]
private theorem fB4_0d : deg2 fB4_0 := rfl
private def tB4 : LS := [(12,4),(14,-4),(34,16),(40,-32),(42,16),(49,16),(52,-32),(73,16),(97,64),(131,-64),(146,-64),(170,64)]
private theorem tB4k : okD wB4_0 fB4_0 tB4 := rfl
private lemma tB4_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB4).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB4_0d fB4_0d tB4k rfl, wB4e]
  exact avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide) (fun Y => evalPoly Y fB4_0)

private def wB5_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB5_0d : deg1 wB5_0 := rfl
private theorem wB5e : wB5_0 = expandW [0,1] := rfl
private def fB5_0 : LP := [(1,33554432),(-1,268435456)]
private theorem fB5_0d : deg2 fB5_0 := rfl
private def tB5 : LS := [(12,2),(14,-2),(34,8),(40,-16),(42,8),(92,32),(119,-32)]
private theorem tB5k : okD wB5_0 fB5_0 tB5 := rfl
private lemma tB5_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB5).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB5_0d fB5_0d tB5k rfl, wB5e]
  exact avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide) (fun Y => evalPoly Y fB5_0)

private def wB6_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB6_0d : deg1 wB6_0 := rfl
private theorem wB6e : wB6_0 = expandW [0,1] := rfl
private def fB6_0 : LP := [(1,8192),(-1,65536),(1,33554432),(-1,268435456)]
private theorem fB6_0d : deg2 fB6_0 := rfl
private def tB6 : LS := [(12,4),(23,-4),(34,16),(37,16),(40,-32),(42,16),(46,16),(52,-32),(92,64),(98,64),(119,-64),(134,-64)]
private theorem tB6k : okD wB6_0 fB6_0 tB6 := rfl
private lemma tB6_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB6).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB6_0d fB6_0d tB6k rfl, wB6e]
  exact avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide) (fun Y => evalPoly Y fB6_0)

private def wB7_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB7_0d : deg1 wB7_0 := rfl
private def wB7_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem wB7_1d : deg1 wB7_1 := rfl
private theorem wB7e : wB7_0 ++ wB7_1 = expandW [0,1,4] := rfl
private def fB7_0 : LP := [(2,0),(16,1),(-9,8),(8,64),(-9,4096),(-10,32768),(8,16777216)]
private theorem fB7_0d : deg2 fB7_0 := rfl
private def bB7_0_0_0 : LS := [(0,4),(1,48),(2,758),(3,264),(4,-814),(5,1348),(6,2024),(7,384),(8,-584),(9,-228),(10,-2560),(13,5392),(14,-4608),(15,2816),(17,2368),(18,-912),(20,-5120),(25,2880),(26,-2560)]
private theorem bB7_0_0_0k : okD wB7_0 fB7_0 bB7_0_0_0 := rfl
private def bB7_1_0_0 : LS := [(1,16),(2,-144),(3,288),(4,48),(5,324),(6,1120),(7,1536),(8,-1392),(9,-500),(10,-256),(13,5392),(14,-4608),(15,2816),(17,12160),(18,-8976),(19,2592),(20,7168),(21,-2560),(23,2592),(24,-4608),(25,-4800),(26,-7680),(28,2048),(39,16384),(40,-36864),(41,10368),(43,32768),(44,-10240),(49,10368),(51,-18432),(55,8960),(57,-20480),(61,8192)]
private theorem bB7_1_0_0k : okD wB7_1 fB7_0 bB7_1_0_0 := rfl
private def tB7 : LS := [(0,4),(1,64),(2,614),(3,552),(4,-766),(5,1672),(6,3144),(7,1920),(8,-1976),(9,-728),(10,-2816),(13,10784),(14,-9216),(15,5632),(17,14528),(18,-9888),(19,2592),(20,2048),(21,-2560),(23,2592),(24,-4608),(25,-1920),(26,-10240),(28,2048),(39,16384),(40,-36864),(41,10368),(43,32768),(44,-10240),(49,10368),(51,-18432),(55,8960),(57,-20480),(61,8192)]
private theorem tB7k : ((fromSparse bB7_0_0_0).addTree (fromSparse bB7_1_0_0)).eqTree (fromSparse tB7) = true := rfl
private lemma tB7_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB7).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tB7k]
  simp only [evalSum_addTree8]
  rw [dE X wB7_0d fB7_0d bB7_0_0_0k rfl,
      dE X wB7_1d fB7_0d bB7_1_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4] (by decide) (by decide)
    (fun Y => evalPoly Y fB7_0)) ?_
  congr 1; funext Y
  rw [← wB7e, evalPoly_append]
  ring

private def wB8_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB8_0d : deg1 wB8_0 := rfl
private def wB8_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem wB8_1d : deg1 wB8_1 := rfl
private theorem wB8e : wB8_0 ++ wB8_1 = expandW [0,1,4] := rfl
private def fB8_0 : LP := [(1,0),(2,1),(-5,8),(-6,4096),(-5,32768),(1,16777216)]
private theorem fB8_0d : deg2 fB8_0 := rfl
private def bB8_0_0_0 : LS := [(0,1),(1,-18),(2,67),(3,-30),(4,-60),(5,116),(6,228),(7,-48),(8,400),(9,368),(10,-128),(13,464),(14,-320),(17,480),(18,1472),(20,-192),(25,960),(26,-160)]
private theorem bB8_0_0_0k : okD wB8_0 fB8_0 bB8_0_0_0 := rfl
private def bB8_1_0_0 : LS := [(1,4),(2,-48),(4,-24),(5,144),(6,88),(7,48),(8,-352),(9,-12),(10,-8),(13,640),(14,-384),(15,-112),(17,1360),(18,1088),(19,976),(20,-128),(21,-176),(23,960),(24,-160),(25,-160),(26,-160),(39,256),(40,-2816),(41,3904),(43,256),(44,-704),(49,3840),(51,-640),(55,7360),(57,-640)]
private theorem bB8_1_0_0k : okD wB8_1 fB8_0 bB8_1_0_0 := rfl
private def tB8 : LS := [(0,1),(1,-14),(2,19),(3,-30),(4,-84),(5,260),(6,316),(8,48),(9,356),(10,-136),(13,1104),(14,-704),(15,-112),(17,1840),(18,2560),(19,976),(20,-320),(21,-176),(23,960),(24,-160),(25,800),(26,-320),(39,256),(40,-2816),(41,3904),(43,256),(44,-704),(49,3840),(51,-640),(55,7360),(57,-640)]
private theorem tB8k : ((fromSparse bB8_0_0_0).addTree (fromSparse bB8_1_0_0)).eqTree (fromSparse tB8) = true := rfl
private lemma tB8_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB8).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tB8k]
  simp only [evalSum_addTree8]
  rw [dE X wB8_0d fB8_0d bB8_0_0_0k rfl,
      dE X wB8_1d fB8_0d bB8_1_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4] (by decide) (by decide)
    (fun Y => evalPoly Y fB8_0)) ?_
  congr 1; funext Y
  rw [← wB8e, evalPoly_append]
  ring

private def wB9_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB9_0d : deg1 wB9_0 := rfl
private def wB9_1 : LP := [(4,4096),(16,4097),(16,4104),(64,4105)]
private theorem wB9_1d : deg1 wB9_1 := rfl
private theorem wB9e : wB9_0 ++ wB9_1 = expandW [0,1,4] := rfl
private def fB9_0 : LP := [(5,0),(-26,1),(-32,8),(-24,64),(-32,4096),(-21,32768),(-24,16777216),(-3,1073741824)]
private theorem fB9_0d : deg2 fB9_0 := rfl
private def bB9_0_0_0 : LS := [(0,25),(1,-1420),(2,2006),(3,4952),(4,6726),(5,6800),(6,51764),(7,13440),(8,50672),(9,28332),(10,31752),(11,1272),(13,27200),(14,26624),(15,53760),(17,68096),(18,107472),(20,86016),(21,5568),(24,144),(25,21504),(26,18432),(29,5088)]
private theorem bB9_0_0_0k : okD wB9_0 fB9_0 bB9_0_0_0 := rfl
private def bB9_1_0_0 : LS := [(1,100),(2,-1280),(3,-2440),(4,-1960),(5,4096),(6,15668),(7,1152),(8,7760),(9,11300),(10,14472),(11,288),(13,27200),(14,26624),(15,53760),(17,69328),(18,162768),(19,32768),(20,95232),(21,73152),(23,32768),(24,49296),(25,25536),(26,50688),(28,18432),(29,12288),(30,6288),(39,43264),(40,212992),(41,131072),(43,159744),(44,270336),(49,131072),(51,196608),(55,270144),(57,129024),(61,73728),(64,9984),(65,18432),(66,24576),(71,576),(75,8064)]
private theorem bB9_1_0_0k : okD wB9_1 fB9_0 bB9_1_0_0 := rfl
private def tB9 : LS := [(0,25),(1,-1320),(2,726),(3,2512),(4,4766),(5,10896),(6,67432),(7,14592),(8,58432),(9,39632),(10,46224),(11,1560),(13,54400),(14,53248),(15,107520),(17,137424),(18,270240),(19,32768),(20,181248),(21,78720),(23,32768),(24,49440),(25,47040),(26,69120),(28,18432),(29,17376),(30,6288),(39,43264),(40,212992),(41,131072),(43,159744),(44,270336),(49,131072),(51,196608),(55,270144),(57,129024),(61,73728),(64,9984),(65,18432),(66,24576),(71,576),(75,8064)]
private theorem tB9k : ((fromSparse bB9_0_0_0).addTree (fromSparse bB9_1_0_0)).eqTree (fromSparse tB9) = true := rfl
private lemma tB9_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB9).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tB9k]
  simp only [evalSum_addTree8]
  rw [dE X wB9_0d fB9_0d bB9_0_0_0k rfl,
      dE X wB9_1d fB9_0d bB9_1_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,4] (by decide) (by decide)
    (fun Y => evalPoly Y fB9_0)) ?_
  congr 1; funext Y
  rw [← wB9e, evalPoly_append]
  ring

private def wB10_0 : LP := [(1,0),(4,1)]
private theorem wB10_0d : deg1 wB10_0 := rfl
private theorem wB10e : wB10_0 = expandW [0] := rfl
private def fB10_0 : LP := [(8,32769),(-8,262145),(-8,134217729),(8,1073741825),(5,65536),(-5,524288),(-5,268435456),(5,2147483648)]
private theorem fB10_0d : deg2 fB10_0 := rfl
private def tB10 : LS := [(12,100),(14,-200),(19,320),(21,-640),(23,356),(24,-512),(30,576),(42,400),(46,-800),(50,2304),(52,-2560),(54,-2048),(67,1024),(73,1680)]
private theorem tB10k : okD wB10_0 fB10_0 tB10 := rfl
private lemma tB10_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB10).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB10_0d fB10_0d tB10k rfl, wB10e]
  exact avg_expandW_sq_nonneg X hXnn [0] (by decide) (by decide) (fun Y => evalPoly Y fB10_0)

private def wB11_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB11_0d : deg1 wB11_0 := rfl
private theorem wB11e : wB11_0 = expandW [0,1] := rfl
private def fB11_0 : LP := [(1,65536),(-1,268435456)]
private theorem fB11_0d : deg2 fB11_0 := rfl
private def tB11 : LS := [(12,2),(14,-2),(34,8),(37,-8),(42,8),(46,-8),(92,32),(98,-32)]
private theorem tB11k : okD wB11_0 fB11_0 tB11 := rfl
private lemma tB11_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB11).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB11_0d fB11_0d tB11k rfl, wB11e]
  exact avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide) (fun Y => evalPoly Y fB11_0)

private def wB12_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wB12_0d : deg1 wB12_0 := rfl
private theorem wB12e : wB12_0 = expandW [0,5] := rfl
private def fB12_0 : LP := [(1,32769)]
private theorem fB12_0d : deg2 fB12_0 := rfl
private def tB12 : LS := [(23,1),(50,8),(113,16)]
private theorem tB12k : okD wB12_0 fB12_0 tB12 := rfl
private lemma tB12_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB12).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB12_0d fB12_0d tB12k rfl, wB12e]
  exact avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide) (fun Y => evalPoly Y fB12_0)

private def wB13_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wB13_0d : deg1 wB13_0 := rfl
private theorem wB13e : wB13_0 = expandW [0,5] := rfl
private def fB13_0 : LP := [(1,1073741825),(-1,1073774592)]
private theorem fB13_0d : deg2 fB13_0 := rfl
private def tB13 : LS := [(23,2),(30,-2),(50,8),(73,-8),(171,32),(185,-32)]
private theorem tB13k : okD wB13_0 fB13_0 tB13 := rfl
private lemma tB13_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB13).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB13_0d fB13_0d tB13k rfl, wB13e]
  exact avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide) (fun Y => evalPoly Y fB13_0)

private def wB14_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB14_0d : deg1 wB14_0 := rfl
private def wB14_1 : LP := [(4,64),(16,65),(16,72),(64,73)]
private theorem wB14_1d : deg1 wB14_1 := rfl
private def wB14_2 : LP := [(4,512),(16,513),(16,520),(64,521)]
private theorem wB14_2d : deg1 wB14_2 := rfl
private def wB14_3 : LP := [(16,576),(64,577),(64,584),(256,585)]
private theorem wB14_3d : deg1 wB14_3 := rfl
private theorem wB14e : wB14_0 ++ wB14_1 ++ wB14_2 ++ wB14_3 = expandW [0,1,2,3] := rfl
private def fB14_0 : LP := [(1,4096)]
private theorem fB14_0d : deg2 fB14_0 := rfl
private def bB14_0_0_0 : LS := [(2,1),(6,4),(9,4),(18,16)]
private theorem bB14_0_0_0k : okD wB14_0 fB14_0 bB14_0_0_0 := rfl
private def bB14_1_0_0 : LS := [(9,4),(18,16),(24,16),(51,64)]
private theorem bB14_1_0_0k : okD wB14_1 fB14_0 bB14_1_0_0 := rfl
private def bB14_2_0_0 : LS := [(9,4),(18,16),(24,16),(51,64)]
private theorem bB14_2_0_0k : okD wB14_2 fB14_0 bB14_2_0_0 := rfl
private def bB14_3_0_0 : LS := [(24,16),(51,64),(53,64),(111,256)]
private theorem bB14_3_0_0k : okD wB14_3 fB14_0 bB14_3_0_0 := rfl
private def tB14 : LS := [(2,1),(6,4),(9,12),(18,48),(24,48),(51,192),(53,64),(111,256)]
private theorem tB14k : (((fromSparse bB14_0_0_0).addTree (fromSparse bB14_1_0_0)).addTree ((fromSparse bB14_2_0_0).addTree (fromSparse bB14_3_0_0))).eqTree (fromSparse tB14) = true := rfl
private lemma tB14_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB14).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tB14k]
  simp only [evalSum_addTree8]
  rw [dE X wB14_0d fB14_0d bB14_0_0_0k rfl,
      dE X wB14_1d fB14_0d bB14_1_0_0k rfl,
      dE X wB14_2d fB14_0d bB14_2_0_0k rfl,
      dE X wB14_3d fB14_0d bB14_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,2,3] (by decide) (by decide)
    (fun Y => evalPoly Y fB14_0)) ?_
  congr 1; funext Y
  rw [← wB14e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def wB15_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB15_0d : deg1 wB15_0 := rfl
private def wB15_1 : LP := [(4,32768),(16,32769),(16,32776),(64,32777)]
private theorem wB15_1d : deg1 wB15_1 := rfl
private def wB15_2 : LP := [(4,262144),(16,262145),(16,262152),(64,262153)]
private theorem wB15_2d : deg1 wB15_2 := rfl
private def wB15_3 : LP := [(16,294912),(64,294913),(64,294920),(256,294921)]
private theorem wB15_3d : deg1 wB15_3 := rfl
private theorem wB15e : wB15_0 ++ wB15_1 ++ wB15_2 ++ wB15_3 = expandW [0,1,5,6] := rfl
private def fB15_0 : LP := [(5,1),(4,8),(6,64),(-4,262144)]
private theorem fB15_0d : deg2 fB15_0 := rfl
private def bB15_0_0_0 : LS := [(2,93),(3,100),(4,-72),(5,164),(6,1204),(7,432),(8,-384),(9,-160),(10,-288),(13,656),(14,640),(15,2304),(20,-768),(21,-1152),(24,256)]
private theorem bB15_0_0_0k : okD wB15_0 fB15_0 bB15_0_0_0 := rfl
private def bB15_1_0_0 : LS := [(6,128),(8,32),(9,244),(10,80),(13,256),(17,1664),(18,1360),(19,400),(20,1728),(21,1792),(24,-640),(25,-768),(26,-1920),(39,1024),(40,2560),(41,1600),(43,3072),(44,6144),(56,-2048),(57,-3072),(58,-1536)]
private theorem bB15_1_0_0k : okD wB15_1 fB15_0 bB15_1_0_0 := rfl
private def bB15_2_0_0 : LS := [(5,64),(6,-48),(8,432),(9,-124),(10,160),(17,1152),(18,192),(19,1168),(20,1728),(21,1936),(23,-1152),(24,-1152),(43,2304),(44,6912),(45,2624),(46,2560),(51,-3072),(52,-4608),(54,1024)]
private theorem bB15_2_0_0k : okD wB15_2 fB15_0 bB15_2_0_0 := rfl
private def bB15_3_0_0 : LS := [(13,256),(17,-768),(18,320),(21,-640),(24,400),(25,768),(26,1600),(41,2048),(45,1024),(49,-2048),(52,-2560),(54,1600),(55,2304),(56,2816),(57,6912),(58,3392),(120,4096),(121,21504),(122,10240),(123,15360),(124,10496),(132,-12288),(133,-8192),(134,-10240)]
private theorem bB15_3_0_0k : okD wB15_3 fB15_0 bB15_3_0_0 := rfl
private def tB15 : LS := [(2,93),(3,100),(4,-72),(5,228),(6,1284),(7,432),(8,80),(9,-40),(10,-48),(13,1168),(14,640),(15,2304),(17,2048),(18,1872),(19,1568),(20,2688),(21,1936),(23,-1152),(24,-1136),(26,-320),(39,1024),(40,2560),(41,3648),(43,5376),(44,13056),(45,3648),(46,2560),(49,-2048),(51,-3072),(52,-7168),(54,2624),(55,2304),(56,768),(57,3840),(58,1856),(120,4096),(121,21504),(122,10240),(123,15360),(124,10496),(132,-12288),(133,-8192),(134,-10240)]
private theorem tB15k : (((fromSparse bB15_0_0_0).addTree (fromSparse bB15_1_0_0)).addTree ((fromSparse bB15_2_0_0).addTree (fromSparse bB15_3_0_0))).eqTree (fromSparse tB15) = true := rfl
private lemma tB15_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB15).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tB15k]
  simp only [evalSum_addTree8]
  rw [dE X wB15_0d fB15_0d bB15_0_0_0k rfl,
      dE X wB15_1d fB15_0d bB15_1_0_0k rfl,
      dE X wB15_2d fB15_0d bB15_2_0_0k rfl,
      dE X wB15_3d fB15_0d bB15_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,5,6] (by decide) (by decide)
    (fun Y => evalPoly Y fB15_0)) ?_
  congr 1; funext Y
  rw [← wB15e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def wB16_0 : LP := [(1,0),(4,1),(4,32768),(16,32769)]
private theorem wB16_0d : deg1 wB16_0 := rfl
private theorem wB16e : wB16_0 = expandW [0,5] := rfl
private def fB16_0 : LP := [(13,1),(-13,32768),(-16,2),(16,65536)]
private theorem fB16_0d : deg2 fB16_0 := rfl
private def tB16 : LS := [(2,338),(4,-338),(5,520),(9,-520),(12,-2816),(19,5408),(23,-2592),(33,2048),(42,-11264),(50,9216),(93,8192),(113,-8192)]
private theorem tB16k : okD wB16_0 fB16_0 tB16 := rfl
private lemma tB16_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB16).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB16_0d fB16_0d tB16k rfl, wB16e]
  exact avg_expandW_sq_nonneg X hXnn [0,5] (by decide) (by decide) (fun Y => evalPoly Y fB16_0)

private def wB17_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB17_0d : deg1 wB17_0 := rfl
private theorem wB17e : wB17_0 = expandW [0,1] := rfl
private def fB17_0 : LP := [(1,262145),(-1,1073741825),(-1,262152),(1,1073741832)]
private theorem fB17_0d : deg2 fB17_0 := rfl
private def tB17 : LS := [(23,4),(24,-8),(28,4),(50,16),(52,-16),(54,-16),(62,16),(109,64),(110,-64),(142,-64),(143,64)]
private theorem tB17k : okD wB17_0 fB17_0 tB17 := rfl
private lemma tB17_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB17).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB17_0d fB17_0d tB17k rfl, wB17e]
  exact avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide) (fun Y => evalPoly Y fB17_0)

private def wB18_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB18_0d : deg1 wB18_0 := rfl
private theorem wB18e : wB18_0 = expandW [0,1] := rfl
private def fB18_0 : LP := [(4,1),(-4,8),(1,2),(-1,16)]
private theorem fB18_0d : deg2 fB18_0 := rfl
private def tB18 : LS := [(2,32),(3,-32),(5,144),(6,-144),(12,66),(13,512),(14,-578),(33,8),(34,264),(35,-272),(81,32),(83,-32)]
private theorem tB18k : okD wB18_0 fB18_0 tB18 := rfl
private lemma tB18_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB18).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [dE X wB18_0d fB18_0d tB18k rfl, wB18e]
  exact avg_expandW_sq_nonneg X hXnn [0,1] (by decide) (by decide) (fun Y => evalPoly Y fB18_0)

private def wB19_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB19_0d : deg1 wB19_0 := rfl
private def wB19_1 : LP := [(4,32768),(16,32769),(16,32776),(64,32777)]
private theorem wB19_1d : deg1 wB19_1 := rfl
private def wB19_2 : LP := [(4,262144),(16,262145),(16,262152),(64,262153)]
private theorem wB19_2d : deg1 wB19_2 := rfl
private def wB19_3 : LP := [(16,294912),(64,294913),(64,294920),(256,294921)]
private theorem wB19_3d : deg1 wB19_3 := rfl
private theorem wB19e : wB19_0 ++ wB19_1 ++ wB19_2 ++ wB19_3 = expandW [0,1,5,6] := rfl
private def fB19_0 : LP := [(2,8),(-3,4096),(-3,262144),(2,134217728)]
private theorem fB19_0d : deg2 fB19_0 := rfl
private def bB19_0_0_0 : LS := [(2,26),(3,26),(4,-48),(5,16),(6,100),(8,56),(9,28),(10,-120),(11,-48),(13,64),(17,128),(18,16),(21,-192),(24,144),(26,96),(29,-192)]
private theorem bB19_0_0_0k : okD wB19_0 fB19_0 bB19_0_0_0 := rfl
private def bB19_1_0_0 : LS := [(6,104),(7,104),(8,-192),(13,64),(15,192),(17,208),(18,-96),(20,320),(21,208),(25,-192),(26,-384),(29,-192),(39,256),(43,512),(44,256),(55,-192),(56,-768),(57,384),(58,576),(65,-768)]
private theorem bB19_1_0_0k : okD wB19_1 fB19_0 bB19_1_0_0 := rfl
private def bB19_2_0_0 : LS := [(5,36),(6,108),(9,-64),(10,-64),(17,144),(18,288),(19,352),(21,688),(23,-192),(24,-576),(26,-192),(28,-192),(29,-64),(30,-128),(45,256),(52,-768),(54,576),(56,576),(58,384),(64,512),(66,256),(70,-768),(71,-768)]
private theorem bB19_2_0_0k : okD wB19_2 fB19_0 bB19_2_0_0 := rfl
private def bB19_3_0_0 : LS := [(13,144),(15,432),(18,-256),(20,-256),(41,832),(43,576),(44,3648),(45,576),(49,-768),(51,-1536),(56,256),(57,-768),(58,-768),(61,-768),(65,-256),(66,-512),(120,1024),(121,2304),(123,4608),(124,2304),(132,-3072),(133,-3072),(149,2048),(151,1024),(159,-3072),(161,-3072)]
private theorem bB19_3_0_0k : okD wB19_3 fB19_0 bB19_3_0_0 := rfl
private def tB19 : LS := [(2,26),(3,26),(4,-48),(5,52),(6,312),(7,104),(8,-136),(9,-36),(10,-184),(11,-48),(13,272),(15,624),(17,480),(18,-48),(19,352),(20,64),(21,704),(23,-192),(24,-432),(25,-192),(26,-480),(28,-192),(29,-448),(30,-128),(39,256),(41,832),(43,1088),(44,3904),(45,832),(49,-768),(51,-1536),(52,-768),(54,576),(55,-192),(56,64),(57,-384),(58,192),(61,-768),(64,512),(65,-1024),(66,-256),(70,-768),(71,-768),(120,1024),(121,2304),(123,4608),(124,2304),(132,-3072),(133,-3072),(149,2048),(151,1024),(159,-3072),(161,-3072)]
private theorem tB19k : (((fromSparse bB19_0_0_0).addTree (fromSparse bB19_1_0_0)).addTree ((fromSparse bB19_2_0_0).addTree (fromSparse bB19_3_0_0))).eqTree (fromSparse tB19) = true := rfl
private lemma tB19_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB19).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tB19k]
  simp only [evalSum_addTree8]
  rw [dE X wB19_0d fB19_0d bB19_0_0_0k rfl,
      dE X wB19_1d fB19_0d bB19_1_0_0k rfl,
      dE X wB19_2d fB19_0d bB19_2_0_0k rfl,
      dE X wB19_3d fB19_0d bB19_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,5,6] (by decide) (by decide)
    (fun Y => evalPoly Y fB19_0)) ?_
  congr 1; funext Y
  rw [← wB19e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def wB20_0 : LP := [(1,0),(4,1),(4,8),(16,9)]
private theorem wB20_0d : deg1 wB20_0 := rfl
private def wB20_1 : LP := [(4,1073741824),(16,1073741825),(16,1073741832),(64,1073741833)]
private theorem wB20_1d : deg1 wB20_1 := rfl
private def wB20_2 : LP := [(4,8589934592),(16,8589934593),(16,8589934600),(64,8589934601)]
private theorem wB20_2d : deg1 wB20_2 := rfl
private def wB20_3 : LP := [(16,9663676416),(64,9663676417),(64,9663676424),(256,9663676425)]
private theorem wB20_3d : deg1 wB20_3 := rfl
private theorem wB20e : wB20_0 ++ wB20_1 ++ wB20_2 ++ wB20_3 = expandW [0,1,10,11] := rfl
private def fB20_0 : LP := [(1,64),(-1,16777216)]
private theorem fB20_0d : deg2 fB20_0 := rfl
private def bB20_0_0_0 : LS := [(2,2),(4,-2),(6,12),(8,-8),(9,4),(10,-8),(15,16),(18,16),(20,-32)]
private theorem bB20_0_0_0k : okD wB20_0 fB20_0 bB20_0_0_0 := rfl
private def bB20_1_0_0 : LS := [(6,8),(8,-8),(17,48),(21,16),(25,-32),(26,-32),(43,64),(56,64),(57,-128)]
private theorem bB20_1_0_0k : okD wB20_1 fB20_0 bB20_1_0_0 := rfl
private def bB20_2_0_0 : LS := [(6,4),(9,4),(10,-8),(17,16),(21,48),(26,-32),(27,-32),(48,64),(56,64),(59,-128)]
private theorem bB20_2_0_0k : okD wB20_2 fB20_0 bB20_2_0_0 := rfl
private def bB20_3_0_0 : LS := [(15,16),(18,16),(20,-32),(43,64),(48,64),(56,128),(57,-128),(59,-128),(125,512),(139,-512)]
private theorem bB20_3_0_0k : okD wB20_3 fB20_0 bB20_3_0_0 := rfl
private def tB20 : LS := [(2,2),(4,-2),(6,24),(8,-16),(9,8),(10,-16),(15,32),(17,64),(18,32),(20,-64),(21,64),(25,-32),(26,-64),(27,-32),(43,128),(48,128),(56,256),(57,-256),(59,-256),(125,512),(139,-512)]
private theorem tB20k : (((fromSparse bB20_0_0_0).addTree (fromSparse bB20_1_0_0)).addTree ((fromSparse bB20_2_0_0).addTree (fromSparse bB20_3_0_0))).eqTree (fromSparse tB20) = true := rfl
private lemma tB20_nn (X : Matrix (Fin 4) (Fin 4) ℝ)
    (hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j) :
    0 ≤ (fromSparse tB20).evalSum (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 := by
  rw [← BTree.eqTree_sound tB20k]
  simp only [evalSum_addTree8]
  rw [dE X wB20_0d fB20_0d bB20_0_0_0k rfl,
      dE X wB20_1d fB20_0d bB20_1_0_0k rfl,
      dE X wB20_2d fB20_0d bB20_2_0_0k rfl,
      dE X wB20_3d fB20_0d bB20_3_0_0k rfl]
  simp only [← avg_add]
  refine le_of_le_of_eq (avg_expandW_sq_nonneg X hXnn [0,1,10,11] (by decide) (by decide)
    (fun Y => evalPoly Y fB20_0)) ?_
  congr 1; funext Y
  rw [← wB20e, evalPoly_append, evalPoly_append, evalPoly_append]
  ring

private def rB0 : List (Int × Bool × Nat × Nat) := [(-20079960278673966140142,F,0,0),(-131481590513621134415436,F,0,35184372088832),(57167785155231593562534,F,3,35184372088832),(686278240749797079293712,F,0,70368744177664),(773326582421689282557672,F,3,70368744177664),(1381577642002201414794660,F,0,39582418599936),(223771743096149680754196,F,3,39582418599936),(277437874979942110899912,T,0,39582418599936),(-695769771857624988825672,F,0,4406636445696),(807244385202365775660288,F,0,105553116266496),(151962486468980160569412,F,3,105553116266496),(7741035037927867102434720,F,0,74766790688768),(2325216796317342304187796,F,3,74766790688768),(-3899984584140847439259456,T,0,74766790688768),(392807992188633726499092,T,2,74766790688768),(3243425393420201778203856,F,0,40132174413824),(1641511579184022034951720,F,3,40132174413824),(-1641511579184022034951720,T,0,40132174413824),(-654925073306250267251568,F,0,39591008534528),(3633839565391950593455296,F,2,39591008534528),(140099207199852526483104,F,0,8804682956800),(2029775508256101990791652,F,2,8804682956800),(985493678288132708820144,F,0,4956392259584),(-1682567701734373527045096,F,2,4956392259584),(1681109344131864326651304,T,0,4956392259584),(-1449237455517287120707584,F,0,550831652864),(27194174031147395690040,F,0,140737488355328),(118752472965112455049992,F,3,140737488355328),(2484916222818678060412800,F,0,109951162777600),(124097985228765754654464,F,3,109951162777600),(-1658973632885752669052160,T,0,109951162777600),(1980138775251306022477728,T,2,109951162777600),(8482227815405005408414296,F,0,79164837199872),(-1065697117043680837827288,F,3,79164837199872),(-5868860405127629856971904,T,0,79164837199872),(8624532044774022082788384,F,0,75316546502656),(1410777662428221159743232,F,3,75316546502656),(-2867897224583172922277184,T,0,75316546502656),(5134042876292022885490464,T,1,75316546502656),(488539452254107186828224,F,0,40200893890560),(364279890538737940633488,F,3,40200893890560),(151512935617987030414944,F,0,74775380623360)]
private theorem rB0k : rB0.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reB0 : LS := [(1,80319841114695864560568),(2,-57167785155231593562534),(3,-40021764952073646272166),(4,394444771540863403246308),(5,-773326582421689282557672),(6,-3453801474207164288475120),(7,-724981361172241472408304),(8,-2763155284004402829589320),(9,-2058834722249391237881136),(10,-2203929365228979184637712),(11,1391539543715249977651344),(12,-151962486468980160569412),(13,-3588348640926648561556320),(14,-2718024788505976030686888),(15,-5674983746045903273971296),(17,-7741035037927867102434720),(18,-14583074088141820866178944),(19,-2421733155607097326980864),(20,-9075351106954355067360000),(21,-3922215530633044413574176),(23,-2029775508256101990791652),(24,-2517082521977682981021312),(25,-3633839565391950593455296),(26,-3247618654008903865568832),(27,1458357602509200393792),(28,-985493678288132708820144),(29,-661137209963764883137152),(30,-280198414399705052966208),(32,1449237455517287120707584),(33,-118752472965112455049992),(34,-507549578155250515494480),(35,27157473607289898522384),(37,44656438066526327649552),(39,-2484916222818678060412800),(40,-16964455630810010816828592),(41,-8425332548572596127845984),(42,-81582522093442187070120),(43,-8776044980392009113203328),(44,-32651192718424112822048160),(45,7088453019901886330880),(46,642125584572878754087120),(47,-1954157809016428747312896),(48,-20840371024503315956832),(56,-151512935617987030414944),(64,-303025871235974060829888)]
private theorem reB0k : (accRelsChunk bst rB0).eqTree (fromSparse reB0) = true := rfl
private def rB1 : List (Int × Bool × Nat × Nat) := [(-7814511740970472757093568,F,2,74775380623360),(15483847812034411077254208,F,0,43989055045632),(7513925505899273165966688,F,2,43989055045632),(-15016382970064638517881504,T,0,43989055045632),(68870043752798723156352,F,0,13202729467904),(-32300773290774452566368,F,2,13202729467904),(3908315618032857494625792,F,0,40140764348416),(-3592114950863668235385456,F,2,40140764348416),(-1954157809016428747312896,T,0,40140764348416),(-3549498006314518016029056,T,1,40140764348416),(30013881228933028763328,F,0,9354438770688),(16829547559836670327392,F,2,9354438770688),(-15006940614466514381664,T,0,9354438770688),(1843133647180099320771792,F,2,5025111736320),(366165419312566295733168,F,0,8813272891392),(999436858290309762885600,F,2,8813272891392),(3645213890740311891456,F,0,4964982194176),(-1762296495080605213430736,F,3,4964982194176),(-1822606945370155945728,T,0,4964982194176),(153883496440222955607168,F,0,39592082276352),(8311019916664840973676336,F,2,39592082276352),(-5204957519725417232640,F,0,35743791579136),(2602478759862708616320,T,0,35743791579136),(157271631655158179340288,F,0,175921860444160),(67318190239346681309568,F,0,145135534866432),(-154076634760182897161184,F,3,145135534866432),(280055059979800696372224,T,0,145135534866432),(249335761316894084800992,T,2,145135534866432),(35681703151200660395424,F,0,114349209288704),(-95259126556711187639808,F,3,114349209288704),(-23787802100800440263616,T,0,114349209288704),(92064129661735905460704,T,2,114349209288704),(-67318190239346681309568,F,0,110500918591488),(28098209540565097950144,F,3,110500918591488),(69755978031470015046720,T,1,110500918591488),(-42625293433854458882112,F,0,79714593013760),(44176829050811302298112,F,3,79714593013760),(36647827891067046730560,T,0,79714593013760),(-44176829050811302298112,T,1,79714593013760),(-28098209540565097950144,F,3,75385265979392),(3469971679816944821760,T,0,75385265979392),(67318190239346681309568,F,0,109959752712192)]
private theorem rB1k : rB1.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reB1 : LS := [(40,7814511740970472757093568),(41,32300773290774452566368),(44,18565880976379156533910560),(45,-68870043752798723156352),(47,1954157809016428747312896),(48,15006940614466514381664),(49,-8513362364189582928852288),(50,-967136084999535310319232),(51,-10129436366090137628438016),(52,776558887395621639296544),(53,-79014545154123951395328),(54,-4268497171249818023616),(55,-16321453598258482356225792),(56,128346122346697766605536),(57,-6196078918168273371767040),(58,-28297589293744484379264),(59,11666860820073603150336),(61,-3908315618032857494625792),(62,-33659095119673340654784),(64,-30013881228933028763328),(65,-712430265916953539960832),(66,-964943565168478147508736),(67,-137740087505597446312704),(70,10409915039450834465280),(71,-7290427781480623782912),(73,-732330838625132591466336),(75,-307766992880445911214336),(81,-3194996894975282179104),(83,3194996894975282179104),(89,-67318190239346681309568),(90,-35681703151200660395424),(91,-311874092136408376777536),(92,-815325474190028935712544),(93,-471814894965474538020864),(95,85250586867708917764224),(96,-74631553615716682521024),(97,-974801560418095451735808),(98,175155780586288365776448),(101,-10409915039450834465280),(102,67318190239346681309568),(103,-67318190239346681309568),(120,-67318190239346681309568),(148,-134636380478693362619136)]
private theorem reB1k : (accRelsChunk bst rB1).eqTree (fromSparse reB1) = true := rfl
private def rB2 : List (Int × Bool × Nat × Nat) := [(-35681703151200660395424,F,2,109959752712192),(-351053376145278698180736,F,0,79173427134464),(-37325434291549838089920,F,2,79173427134464),(81780615187891972942464,T,0,79173427134464),(-311874092136408376777536,T,2,79173427134464),(141949743855063363830592,F,0,48387101556736),(159244884616994334046368,F,2,48387101556736),(-74631553615716682521024,T,0,48387101556736),(152213132871571592178432,F,2,75325136437248),(3469971679816944821760,T,1,75325136437248),(20819830078901668930560,F,0,44538810859520),(268168737502299606220800,F,2,44538810859520),(-10409915039450834465280,T,0,44538810859520),(-3469971679816944821760,T,1,44538810859520),(-134636380478693362619136,F,0,13752485281792),(-67318190239346681309568,F,2,13752485281792),(67318190239346681309568,T,0,13752485281792),(134636380478693362619136,F,0,9904194584576),(67318190239346681309568,F,2,9904194584576),(-67318190239346681309568,T,0,9904194584576),(-3469971679816944821760,F,2,40209483825152),(-128879411231424385877760,F,2,9423158247424),(487400780209047725867904,F,0,43997644980224),(-112250066973327398418912,F,2,43997644980224),(-231947326665836887148352,F,3,43997644980224),(403909141436080087857408,F,0,13211319402496),(184952509022169951520896,F,2,13211319402496),(-20819830078901668930560,F,0,40149354283008),(1256945780622768685056,F,2,40149354283008),(198840243273707106002304,F,3,40149354283008),(10409915039450834465280,T,0,40149354283008),(-974801560418095451735808,F,0,9363028705280),(-487400780209047725867904,F,2,9363028705280),(-689355350927087769796608,F,3,9363028705280),(487400780209047725867904,T,0,9363028705280),(487400780209047725867904,T,1,9363028705280),(487400780209047725867904,T,2,9363028705280),(143206689635686132515648,F,2,5033701670912),(110277993983154809935488,F,3,5033701670912),(-143206689635686132515648,F,3,4973572128768),(112250066973327398418912,F,2,74776454365184),(-123563181465793673650944,F,3,74776454365184)]
private theorem rB2k : rB2.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reB2 : LS := [(90,35681703151200660395424),(91,311874092136408376777536),(95,-85250586867708917764224),(96,74631553615716682521024),(98,3469971679816944821760),(101,10409915039450834465280),(102,-67318190239346681309568),(103,67318190239346681309568),(104,269272760957386725238272),(109,-134636380478693362619136),(110,134636380478693362619136),(111,-316058180616495805581312),(113,-184952509022169951520896),(119,360512640920424490099488),(120,-3268147313315361730176),(121,-328938611993672388097536),(122,-141766127083485659381760),(123,-264698765822482661399040),(124,-176540025378925304262144),(125,-23333721640147206300672),(126,10409915039450834465280),(131,974801560418095451735808),(132,-227014025507900334207936),(133,-262900646262392929030080),(135,-11666860820073603150336),(136,-429620068907058397546944),(142,134636380478693362619136),(143,-134636380478693362619136),(146,974801560418095451735808),(148,134636380478693362619136),(149,-27759773438535558574080),(150,269272760957386725238272),(151,-13879886719267779287040),(161,41639660157803337861120),(170,-974801560418095451735808),(171,-807818282872160175714816)]
private theorem reB2k : (accRelsChunk bst rB2).eqTree (fromSparse reB2) = true := rfl
private def rB3 : List (Int × Bool × Nat × Nat) := [(-20819830078901668930560,F,0,40141838090240),(-10409915039450834465280,F,2,40141838090240),(10409915039450834465280,T,0,40141838090240),(10409915039450834465280,T,1,40141838090240),(-417953208086984794396608,F,2,36293547393024),(-11666860820073603150336,F,2,35812511055872)]
private theorem rB3k : rB3.all (fun x => (x.2.2.1 < 4) && digitsLe 5 x.2.2.2) = true := rfl
private def reB3 : LS := [(123,-10409915039450834465280),(126,-10409915039450834465280),(132,438773038165886463327168),(133,417953208086984794396608),(134,417953208086984794396608),(135,11666860820073603150336),(136,429620068907058397546944),(139,23333721640147206300672),(159,41639660157803337861120)]
private theorem reB3k : (accRelsChunk bst rB3).eqTree (fromSparse reB3) = true := rfl
private theorem glob_B : (targ_B.addTree ((((((fromSparse tB0).scale 4207386889959167581848).addTree (((fromSparse tB1).scale 6278883796071592979823).addTree ((fromSparse tB2).scale 17598991153847135768370))).addTree (((fromSparse tB3).scale 156151545279701811822).addTree (((fromSparse tB4).scale 15231274381532741433372).addTree ((fromSparse tB5).scale 2635173747403917346395)))).addTree ((((fromSparse tB6).scale 4315423140679673984607).addTree (((fromSparse tB7).scale 6602762247184462923).addTree ((fromSparse tB8).scale 356641718870590721784))).addTree (((fromSparse tB9).scale 13379590144150247034).addTree (((fromSparse tB10).scale 3030963893461019232).addTree ((fromSparse tB11).scale 14212901039675138925408))))).addTree (((((fromSparse tB12).scale 24218415189391110268968).addTree (((fromSparse tB13).scale 4207386889959167581848).addTree ((fromSparse tB14).scale 1234602268033186740552))).addTree (((fromSparse tB15).scale 13844348347996646424).addTree (((fromSparse tB16).scale 57594591670590153567).addTree ((fromSparse tB17).scale 2103693444979583790924)))).addTree ((((fromSparse tB18).scale 99843652967977568097).addTree (((fromSparse tB19).scale 13554576874284940710).addTree ((fromSparse tB20).scale 45573675078412512306))).addTree (((fromSparse reB0).addTree (fromSparse reB1)).addTree ((fromSparse reB2).addTree (fromSparse reB3))))))).allZero = true := rfl

private lemma cert_L2 (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsDS A) :
    15 / 256 + (1 / 8 : ℝ) * frobSq ((A - J4) * (A - J4).transpose) ≤ A.permanent := by
  set X : Matrix (Fin 4) (Fin 4) ℝ := A - J4
  have hMJ : A = J4 + X := by ext i j; simp [X]
  have hrow : ∀ i, ∑ j, X i j = 0 := by
    intro i; simp [X, J4_apply, Finset.sum_sub_distrib, hA.2.1 i]
  have hcol : ∀ j, ∑ i, X i j = 0 := by
    intro j; simp [X, J4_apply, Finset.sum_sub_distrib, hA.2.2 j]
  have hXnn : ∀ i j : Fin 4, 0 ≤ 1 + 4 * X i j := by
    intro i j; have h0 := hA.1 i j; have hXij : X i j = A i j - 1 / 4 := by simp [X, J4_apply]
    linarith
  have : IsFull8 targ_B := ⟨isFull_addHits bst tList_B (BTree.isFull_zero 8)⟩
  have hglob := BTree.evalSum_allZero (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 glob_B
  simp only [evalSum_addTree8, BTree.evalSum_scale] at hglob
  rw [targ_B] at hglob
  rw [addHits_zero_evalSum X bst canonTree bst_valid tList_B targ_B_miss,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rB0 reB0 rB0k reB0k rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rB1 reB1 rB1k reB1k rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rB2 reB2 rB2k reB2k rfl,
      fromSparse_evalSum_rels hrow hcol bst canonTree bst_valid rB3 reB3 rB3k reB3k rfl] at hglob
  have htarg : avg X (fun Y => evalPoly Y tList_B) = -(D_B : ℝ) * (A.permanent - (15 / 256 + (1 / 8 : ℝ) * frobSq (X * X.transpose))) := by
    have hc0 : ((-2122906428980401055724 : Int) : ℝ) * (294912 : ℝ) = -(D_B : ℝ) * (9 : ℝ) := by
      exact_mod_cast (by decide : (-2122906428980401055724 : Int) * 294912 = -D_B * 9)
    have hc1 : ((-543464045818982670265344 : Int) : ℝ) * (384 : ℝ) = -(D_B : ℝ) * (3 : ℝ) := by
      exact_mod_cast (by decide : (-543464045818982670265344 : Int) * 384 = -D_B * 3)
    have hc2 : ((-1449237455517287120707584 : Int) : ℝ) * (48 : ℝ) = -(D_B : ℝ) * (1 : ℝ) := by
      exact_mod_cast (by decide : (-1449237455517287120707584 : Int) * 48 = -D_B * 1)
    have hc3 : ((-1449237455517287120707584 : Int) : ℝ) * (48 : ℝ) = -(D_B : ℝ) * (1 : ℝ) := by
      exact_mod_cast (by decide : (-1449237455517287120707584 : Int) * 48 = -D_B * 1)
    have hc4 : ((120769787959773926725632 : Int) : ℝ) * (576 : ℝ) = -(D_B : ℝ) * (-1 : ℝ) := by
      exact_mod_cast (by decide : (120769787959773926725632 : Int) * 576 = -D_B * -1)
    have hc5 : ((724618727758643560353792 : Int) : ℝ) * (96 : ℝ) = -(D_B : ℝ) * (-1 : ℝ) := by
      exact_mod_cast (by decide : (724618727758643560353792 : Int) * 96 = -D_B * -1)
    have hc6 : ((1086928091637965340530688 : Int) : ℝ) * (64 : ℝ) = -(D_B : ℝ) * (-1 : ℝ) := by
      exact_mod_cast (by decide : (1086928091637965340530688 : Int) * 64 = -D_B * -1)
    dsimp only [tList_B, evalPoly]
    simp only [evalPack_zero, evalPack_4, evalPack_18, evalPack_36873, evalPack_target2, evalPack_target3, evalPack_target4, add_zero]
    simp only [avg_add, avg_smul, avg_one]
    have hper := permanent_J4_add_expansion hrow hcol
    rw [← hMJ] at hper
    have hy := frobSq_XXT_eq_avg X
    linear_combination
      (1 / (256 * 1152) : ℝ) * hc0 * (1152 : ℝ) +
      (1 / (8 * 48) : ℝ) * hc1 * avg X (fun Y => Y 0 0 * Y 1 1) +
      (1 / 48 : ℝ) * hc2 * avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2) +
      (1 / 48 : ℝ) * hc3 * avg X (fun Y => Y 0 0 * Y 1 1 * Y 2 2 * Y 3 3) +
      (1 / (8 * 72) : ℝ) * hc4 * avg X (fun Y => Y 0 0 ^ 4) +
      (1 / (8 * 12) : ℝ) * hc5 * avg X (fun Y => Y 0 0 ^ 2 * Y 0 1 ^ 2) +
      (1 / (8 * 8) : ℝ) * hc6 * avg X (fun Y => Y 0 0 * Y 0 1 * Y 1 0 * Y 1 1) -
      ((1 / 8 : ℝ) * (D_B : ℝ)) * hy +
      ((1 / 48 : ℝ) * (D_B : ℝ)) * hper
  rw [htarg, neg_mul] at hglob
  have hDQeq := neg_add_eq_zero.mp hglob
  have ht0 : 0 ≤ ((4207386889959167581848 : Int) : ℝ) * (fromSparse tB0).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 4207386889959167581848)) (tB0_nn X hXnn)
  have ht1 : 0 ≤ ((6278883796071592979823 : Int) : ℝ) * (fromSparse tB1).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 6278883796071592979823)) (tB1_nn X hXnn)
  have ht2 : 0 ≤ ((17598991153847135768370 : Int) : ℝ) * (fromSparse tB2).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 17598991153847135768370)) (tB2_nn X hXnn)
  have ht3 : 0 ≤ ((156151545279701811822 : Int) : ℝ) * (fromSparse tB3).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 156151545279701811822)) (tB3_nn X hXnn)
  have ht4 : 0 ≤ ((15231274381532741433372 : Int) : ℝ) * (fromSparse tB4).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 15231274381532741433372)) (tB4_nn X hXnn)
  have ht5 : 0 ≤ ((2635173747403917346395 : Int) : ℝ) * (fromSparse tB5).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 2635173747403917346395)) (tB5_nn X hXnn)
  have ht6 : 0 ≤ ((4315423140679673984607 : Int) : ℝ) * (fromSparse tB6).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 4315423140679673984607)) (tB6_nn X hXnn)
  have ht7 : 0 ≤ ((6602762247184462923 : Int) : ℝ) * (fromSparse tB7).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 6602762247184462923)) (tB7_nn X hXnn)
  have ht8 : 0 ≤ ((356641718870590721784 : Int) : ℝ) * (fromSparse tB8).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 356641718870590721784)) (tB8_nn X hXnn)
  have ht9 : 0 ≤ ((13379590144150247034 : Int) : ℝ) * (fromSparse tB9).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 13379590144150247034)) (tB9_nn X hXnn)
  have ht10 : 0 ≤ ((3030963893461019232 : Int) : ℝ) * (fromSparse tB10).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 3030963893461019232)) (tB10_nn X hXnn)
  have ht11 : 0 ≤ ((14212901039675138925408 : Int) : ℝ) * (fromSparse tB11).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 14212901039675138925408)) (tB11_nn X hXnn)
  have ht12 : 0 ≤ ((24218415189391110268968 : Int) : ℝ) * (fromSparse tB12).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 24218415189391110268968)) (tB12_nn X hXnn)
  have ht13 : 0 ≤ ((4207386889959167581848 : Int) : ℝ) * (fromSparse tB13).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 4207386889959167581848)) (tB13_nn X hXnn)
  have ht14 : 0 ≤ ((1234602268033186740552 : Int) : ℝ) * (fromSparse tB14).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 1234602268033186740552)) (tB14_nn X hXnn)
  have ht15 : 0 ≤ ((13844348347996646424 : Int) : ℝ) * (fromSparse tB15).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 13844348347996646424)) (tB15_nn X hXnn)
  have ht16 : 0 ≤ ((57594591670590153567 : Int) : ℝ) * (fromSparse tB16).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 57594591670590153567)) (tB16_nn X hXnn)
  have ht17 : 0 ≤ ((2103693444979583790924 : Int) : ℝ) * (fromSparse tB17).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 2103693444979583790924)) (tB17_nn X hXnn)
  have ht18 : 0 ≤ ((99843652967977568097 : Int) : ℝ) * (fromSparse tB18).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 99843652967977568097)) (tB18_nn X hXnn)
  have ht19 : 0 ≤ ((13554576874284940710 : Int) : ℝ) * (fromSparse tB19).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 13554576874284940710)) (tB19_nn X hXnn)
  have ht20 : 0 ≤ ((45573675078412512306 : Int) : ℝ) * (fromSparse tB20).evalSum
      (fun g => avg X (fun Y => evalPack Y (BTree.getNat 8 g canonTree))) 0 1 :=
    mul_nonneg (by exact_mod_cast (by decide : (0 : Int) ≤ 45573675078412512306)) (tB20_nn X hXnn)
  have hDQ : 0 ≤ (D_B : ℝ) * (A.permanent - (15 / 256 + (1 / 8 : ℝ) * frobSq (X * X.transpose))) := by
    rw [hDQeq]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (ht0) (add_nonneg (ht1) (ht2))) (add_nonneg (ht3) (add_nonneg (ht4) (ht5)))) (add_nonneg (add_nonneg (ht6) (add_nonneg (ht7) (ht8))) (add_nonneg (ht9) (add_nonneg (ht10) (ht11))))) (add_nonneg (add_nonneg (add_nonneg (ht12) (add_nonneg (ht13) (ht14))) (add_nonneg (ht15) (add_nonneg (ht16) (ht17)))) (add_nonneg (add_nonneg (ht18) (add_nonneg (ht19) (ht20))) (add_nonneg (add_nonneg (le_refl (0 : ℝ)) (le_refl (0 : ℝ))) (add_nonneg (le_refl (0 : ℝ)) (le_refl (0 : ℝ))))))
  have hDpos : (0 : ℝ) < (D_B : ℝ) := by exact_mod_cast (by decide : (0 : Int) < D_B)
  have hres := nonneg_of_mul_nonneg_right hDQ hDpos
  linarith

end GyiresN4Proof

theorem OMA.solution : OMA.R_minc_gyires_permanent_ratio_inequality_R1.H1 :=
  GyiresN4Proof.gyires_n4_of_certs GyiresN4Proof.cert_IneqI GyiresN4Proof.cert_L1 GyiresN4Proof.cert_L2
