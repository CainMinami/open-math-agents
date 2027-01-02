import OMAStatements.S_mo_228115_c2

/-!
沿用并修改 @connoranderson 在 mo-228115 中的正交矩阵、平方误差展开和
谱分解计算。下面逐列证明取等的充要条件，再验证所有输出和原 argmin 相等。
-/
open OMA.S_mo_228115_c2 Matrix Finset
open scoped Kronecker

namespace NearestKronecker

noncomputable def score {n : ℕ} (S : Sq n) (Q : Orth n) : ℝ :=
  ((Q : Sq n)ᵀ * S).trace

noncomputable def loss {m n : ℕ} (A : Blocks m n) (p : Perm m) (Q : Orth n) : ℝ :=
  ∑ a, ∑ b, ∑ i, ∑ j, (A (a,i) (b,j) - (if p a = b then (Q : Sq n) i j else 0))^2

noncomputable def sizeSq {m n : ℕ} (A : Blocks m n) : ℝ :=
  ∑ a, ∑ b, ∑ i, ∑ j, A (a,i) (b,j)^2

lemma orth_transpose_mul_self {n : ℕ} (Q : Orth n) : (Q : Sq n)ᵀ * (Q : Sq n) = 1 := by
  have h := (Unitary.mem_iff.mp Q.2).1
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma orth_mul_transpose_self {n : ℕ} (Q : Orth n) : (Q : Sq n) * (Q : Sq n)ᵀ = 1 := by
  have h := (Unitary.mem_iff.mp Q.2).2
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma orth_col_sq_sum {n : ℕ} (Q : Orth n) (j : Fin n) :
    ∑ i : Fin n, ((Q : Sq n) i j) ^ 2 = 1 := by
  have h := congr_fun (congr_fun (orth_transpose_mul_self Q) j) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h

lemma orth_sq_sum {n : ℕ} (Q : Orth n) :
    ∑ i : Fin n, ∑ j : Fin n, ((Q : Sq n) i j) ^ 2 = (n : ℝ) := by
  rw [Finset.sum_comm]
  simp_rw [orth_col_sq_sum Q]
  simp

lemma orth_of_transpose_mul_self {n : ℕ} {U : Sq n} (h : Uᵀ * U = 1) : U ∈ unitary (Sq n) := by
  have hdet : IsUnit U.det := by
    have hd : Uᵀ.det * U.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hd; norm_num at hd
  have h2 : U * Uᵀ = 1 := by
    have hinv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdet
    have heq : Uᵀ = U⁻¹ := by
      calc Uᵀ = Uᵀ * (U * U⁻¹) := by rw [hinv, mul_one]
      _ = (Uᵀ * U) * U⁻¹ := by rw [Matrix.mul_assoc]
      _ = U⁻¹ := by rw [h, one_mul]
    rw [heq, hinv]
  rw [Unitary.mem_iff]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ⟨h, h2⟩

lemma orth_of_orthonormalBasis {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ Q : Orth n, ∀ i j : Fin n, (Q : Sq n) i j = (b j) i := by
  let U : Sq n := Matrix.of fun i j ↦ (b j) i
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, mul_comm] using hinner
  exact ⟨⟨U, orth_of_transpose_mul_self hUtU⟩, fun i j ↦ rfl⟩

lemma cauchy_schwarz_sum {n : ℕ} (x y : Fin n → ℝ) :
    ∑ i : Fin n, x i * y i ≤ Real.sqrt (∑ i : Fin n, x i ^ 2) * Real.sqrt (∑ i : Fin n, y i ^ 2) := by
  have h1 : (∑ i : Fin n, x i * y i) ^ 2 ≤ (∑ i : Fin n, x i ^ 2) * (∑ i : Fin n, y i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have h2 : Real.sqrt ((∑ i : Fin n, x i * y i) ^ 2) ≤
      Real.sqrt ((∑ i : Fin n, x i ^ 2) * (∑ i : Fin n, y i ^ 2)) :=
    Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
  exact (le_abs_self _).trans h2

lemma loss_eq_expansion {m n : ℕ}
    (A : Blocks m n) (p : Perm m) (Q : Orth n) :
    loss A p Q = sizeSq A + (m : ℝ) * n - 2 * score (blockSum A p) Q := by
  unfold loss sizeSq score blockSum
  have hexp : ∀ a b : Fin m, ∀ i j : Fin n,
      (A (a, i) (b, j) - (if p a = b then (Q : Sq n) i j else 0)) ^ 2 =
        A (a, i) (b, j) ^ 2 + (if p a = b then ((Q : Sq n) i j) ^ 2 else 0) -
          2 * (if p a = b then A (a, i) (b, j) * (Q : Sq n) i j else 0) := by
    intro a b i j
    by_cases h : p a = b
    · simp [h]; ring
    · simp [h]
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hQterm : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin n, ∑ j : Fin n,
      (if p a = b then ((Q : Sq n) i j) ^ 2 else 0) = (m : ℝ) * n := by
    have h1 : ∀ a : Fin m, ∑ b : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        (if p a = b then ((Q : Sq n) i j) ^ 2 else 0) = (n : ℝ) := fun a ↦ by
      rw [Finset.sum_eq_single (p a)]
      · simp only [if_true]
        exact orth_sq_sum Q
      · intro b _ hba
        simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ (p a)) h
    simp_rw [h1]
    simp
  have hcross : ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin n, ∑ j : Fin n,
      2 * (if p a = b then A (a, i) (b, j) * (Q : Sq n) i j else 0) =
      2 * ((Q : Sq n)ᵀ * Matrix.of fun i j ↦ ∑ a : Fin m, A (a, i) (p a, j)).trace := by
    have h1 : ∀ a : Fin m, ∑ b : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        2 * (if p a = b then A (a, i) (b, j) * (Q : Sq n) i j else 0) =
        2 * ∑ i : Fin n, ∑ j : Fin n, A (a, i) (p a, j) * (Q : Sq n) i j := fun a ↦ by
      rw [Finset.sum_eq_single (p a)]
      · simp only [if_true, ← Finset.mul_sum]
      · intro b _ hba
        simp [Ne.symm hba]
      · intro h; exact absurd (Finset.mem_univ (p a)) h
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    calc
      ∑ a : Fin m, ∑ i : Fin n, ∑ j : Fin n, A (a, i) (p a, j) * (Q : Sq n) i j
          = ∑ i : Fin n, ∑ a : Fin m, ∑ j : Fin n, A (a, i) (p a, j) * (Q : Sq n) i j :=
        Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin m, A (a, i) (p a, j) * (Q : Sq n) i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, ∑ a : Fin m, A (a, i) (p a, j) * (Q : Sq n) i j :=
        Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, (Q : Sq n) i j * ∑ a : Fin m, A (a, i) (p a, j) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hQterm, hcross]

lemma objective_eq {m n : ℕ} (A : Blocks m n) (p : Perm m) (Q : Orth n) :
    frobenius (A - permMatrix p ⊗ₖ (Q : Sq n)) = Real.sqrt (loss A p Q) := by
  simp only [OMA.S_mo_228115_c2.frobenius, permMatrix, Matrix.sub_apply,
    Matrix.kronecker_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, loss]

lemma loss_nonneg {m n : ℕ} (A : Blocks m n) (p : Perm m) (Q : Orth n) :
    0 ≤ loss A p Q := by
  unfold loss
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

noncomputable def cols {n : ℕ} (S : Sq n) : Sq n := S * (rightBasis S : Sq n)

lemma gram {n : ℕ} (S : Sq n) :
    ∀ i j, ∑ k, cols S k i * cols S k j = if i = j then sigma S i ^ 2 else 0 := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self S
  let V : Orth n := hH.eigenvectorUnitary
  let W : Sq n := S * (V : Sq n)
  have hVtV : (V : Sq n)ᵀ * (V : Sq n) = 1 := orth_transpose_mul_self V
  have hspec : Sᵀ * S = (V : Sq n) * Matrix.diagonal hH.eigenvalues * (V : Sq n)ᵀ := by
    calc
      Sᵀ * S = Sᴴ * S := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = ((Unitary.conjStarAlgAut ℝ (Sq n)) V) (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) :=
        hH.spectral_theorem
      _ = (V : Sq n) * Matrix.diagonal hH.eigenvalues * (V : Sq n)ᵀ := by
        simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]
  have hWtW : Wᵀ * W = Matrix.diagonal hH.eigenvalues := by
    dsimp only [W]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ S (V : Sq n), hspec]
    calc
      (V : Sq n)ᵀ * ((V : Sq n) * Matrix.diagonal hH.eigenvalues * (V : Sq n)ᵀ * (V : Sq n))
          = ((V : Sq n)ᵀ * (V : Sq n)) * Matrix.diagonal hH.eigenvalues *
              ((V : Sq n)ᵀ * (V : Sq n)) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues := by
        rw [hVtV, one_mul, mul_one]
  have hW_inner : ∀ i j : Fin n,
      ∑ k : Fin n, W k i * W k j = if i = j then hH.eigenvalues i else 0 := fun i j ↦ by
    have h := congr_fun (congr_fun hWtW i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using h
  have heig_nn : ∀ j : Fin n, 0 ≤ hH.eigenvalues j := fun j ↦ by
    have h := hW_inner j j
    simp only [if_true] at h
    rw [← h]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (W k j)
  intro i j
  change ∑ k, W k i * W k j = if i = j then Real.sqrt (hH.eigenvalues i) ^ 2 else 0
  rw [Real.sq_sqrt (heig_nn i)]
  exact hW_inner i j

lemma cols_sq {n : ℕ} (S : Sq n) (j : Fin n) :
    ∑ k, cols S k j ^ 2 = sigma S j ^ 2 := by
  simpa only [sq, if_true] using gram S j j

lemma exists_completion {n : ℕ} (S : Sq n) : ∃ U : Orth n, Completes S U := by
  let σ := sigma S
  let W := cols S
  have hW_inner := gram S
  let s : Set (Fin n) := {j | 0 < σ j}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    (1 / σ j) • WithLp.toLp 2 (fun k ↦ W k j)
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : 0 < σ i := hi
    simp only [Set.domRestrict_apply, v, inner_smul_left, inner_smul_right,
      conj_trivial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    have hdot : ∑ k : Fin n, W k j * W k i = if i = j then σ i ^ 2 else 0 := by
      simpa [mul_comm] using hW_inner i j
    rw [hdot]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      field_simp [hi0.ne']
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h ↦ hij (congr_arg Subtype.val h)
      simp [hij, hne]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hfinrank
  obtain ⟨U, hU⟩ := orth_of_orthonormalBasis b
  refine ⟨U, fun i j => ?_⟩
  change W i j = σ j * (U : Sq n) i j
  by_cases hj : 0 < σ j
  · have hbj : b j = v j := hb j hj
    rw [hU, hbj]
    simp only [v, PiLp.smul_apply, smul_eq_mul]
    field_simp [hj.ne']
  · have hz : σ j = 0 := le_antisymm (not_lt.mp hj) (Real.sqrt_nonneg _)
    have hs : ∑ k, W k j ^ 2 = σ j ^ 2 := cols_sq S j
    rw [hz, sq, zero_mul] at hs
    have hi : W i j ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (W k j))).mp hs i (mem_univ i)
    rw [hz, zero_mul, sq_eq_zero_iff.mp hi]

noncomputable def pairing {n : ℕ} (S : Sq n) (U : Orth n) (j : Fin n) : ℝ :=
  ∑ k, (U : Sq n) k j * cols S k j

lemma pairing_le {n : ℕ} (S : Sq n) (U : Orth n) (j : Fin n) :
    pairing S U j ≤ sigma S j := by
  have h := cauchy_schwarz_sum (fun k => (U : Sq n) k j) (fun k => cols S k j)
  have hσ : 0 ≤ sigma S j := Real.sqrt_nonneg _
  rw [orth_col_sq_sum U j, Real.sqrt_one, one_mul, cols_sq S j, Real.sqrt_sq hσ] at h
  exact h

lemma pairing_eq_iff {n : ℕ} (S : Sq n) (U : Orth n) (j : Fin n) :
    pairing S U j = sigma S j ↔ ∀ i, cols S i j = sigma S j * (U : Sq n) i j := by
  constructor
  · intro h i
    have hzero : ∑ k, (cols S k j - sigma S j * (U : Sq n) k j) ^ 2 = 0 := by
      calc
        _ = ∑ k, (cols S k j ^ 2 + sigma S j ^ 2 * ((U : Sq n) k j) ^ 2 -
              2 * sigma S j * ((U : Sq n) k j * cols S k j)) :=
          sum_congr rfl fun k _ => by ring
        _ = 0 := by
          unfold pairing at h
          rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            cols_sq, orth_col_sq_sum, h]
          ring
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun k _ => sq_nonneg (cols S k j - sigma S j * (U : Sq n) k j))).mp hzero i (mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · intro h
    calc
      pairing S U j = sigma S j * ∑ i, ((U : Sq n) i j) ^ 2 := by
        unfold pairing
        rw [Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [h i]
        ring
      _ = sigma S j := by rw [orth_col_sq_sum, mul_one]

lemma score_sum {n : ℕ} (S : Sq n) (Q : Orth n) :
    score S Q = ∑ j, pairing S (Q * rightBasis S) j := by
  let V := rightBasis S
  have hVVt := orth_mul_transpose_self V
  have htr : ((Q : Sq n)ᵀ * S).trace =
      (((Q : Sq n) * (V : Sq n))ᵀ * (S * (V : Sq n))).trace := by
    calc
      _ = (((Q : Sq n)ᵀ * S) * ((V : Sq n) * (V : Sq n)ᵀ)).trace := by
        rw [hVVt, mul_one]
      _ = ((V : Sq n)ᵀ * ((Q : Sq n)ᵀ * S * (V : Sq n))).trace := by
        rw [← Matrix.mul_assoc ((Q : Sq n)ᵀ * S) (V : Sq n) (V : Sq n)ᵀ, Matrix.trace_mul_comm]
      _ = _ := by rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  unfold score
  rw [htr]
  unfold Matrix.trace Matrix.diag
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply]
  rfl

lemma score_le {n : ℕ} (S : Sq n) (Q : Orth n) :
    score S Q ≤ ∑ j, sigma S j := by
  rw [score_sum]
  exact sum_le_sum fun j _ => pairing_le S _ j

lemma score_eq_iff {n : ℕ} (S : Sq n) (Q : Orth n) :
    score S Q = ∑ j, sigma S j ↔ Completes S (Q * rightBasis S) := by
  rw [score_sum]
  let U := Q * rightBasis S
  constructor
  · intro h i j
    have hz : ∑ k, (sigma S k - pairing S U k) = 0 := by
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr h.symm
    have hj := (sum_eq_zero_iff_of_nonneg
      (fun k _ => sub_nonneg.mpr (pairing_le S U k))).mp hz j (mem_univ j)
    exact (pairing_eq_iff S U j).mp (sub_eq_zero.mp hj).symm i
  · intro h
    exact sum_congr rfl fun j _ => (pairing_eq_iff S U j).mpr fun i => h i j

end NearestKronecker

open NearestKronecker

theorem OMA.solution : type_of% @OMA.S_mo_228115_c2.main := by
  intro m n A
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_max_image (univ : Finset (Perm m))
    (weight A) ⟨1, mem_univ 1⟩
  have hw : p₀ ∈ winners A := mem_filter.mpr ⟨mem_univ _, fun r => hp₀ r (mem_univ r)⟩
  obtain ⟨U₀, hU₀⟩ := exists_completion (blockSum A p₀)
  let Q₀ := U₀ * (rightBasis (blockSum A p₀))⁻¹
  have hbest : score (blockSum A p₀) Q₀ = weight A p₀ := by
    apply (score_eq_iff _ _).mpr
    simpa only [Q₀, inv_mul_cancel_right] using hU₀
  refine ⟨⟨(p₀, Q₀), hw, U₀, hU₀, rfl⟩, ?_⟩
  ext ⟨p, Q⟩
  change (p ∈ winners A ∧ ∃ U, Completes (blockSum A p) U ∧
      Q = U * (rightBasis (blockSum A p))⁻¹) ↔
    ∀ (r : Perm m) (R : Orth n), frobenius (A - permMatrix p ⊗ₖ (Q : Sq n)) ≤
      frobenius (A - permMatrix r ⊗ₖ (R : Sq n))
  simp_rw [objective_eq, Real.sqrt_le_sqrt_iff (loss_nonneg _ _ _), loss_eq_expansion]
  constructor
  · rintro ⟨hp, U, hU, rfl⟩ r R
    have heq : score (blockSum A p) (U * (rightBasis (blockSum A p))⁻¹) = weight A p := by
      apply (score_eq_iff _ _).mpr
      rwa [inv_mul_cancel_right]
    have hr : score (blockSum A r) R ≤ weight A r := score_le _ _
    have hpr : weight A r ≤ weight A p := (mem_filter.mp hp).2 r
    linarith only [heq, hr, hpr]
  · intro h
    have hopt := h p₀ Q₀
    have hupper : score (blockSum A p) Q ≤ weight A p := score_le _ _
    have hlower : weight A p₀ ≤ score (blockSum A p) Q := by linarith only [hopt, hbest]
    have hwin : ∀ r, weight A r ≤ weight A p :=
      fun r => (hp₀ r (mem_univ r)).trans (hlower.trans hupper)
    have heq := le_antisymm hupper ((hp₀ p (mem_univ p)).trans hlower)
    exact ⟨mem_filter.mpr ⟨mem_univ _, hwin⟩, Q * rightBasis (blockSum A p),
      (score_eq_iff _ _).mp heq, (mul_inv_cancel_right _ _).symm⟩
