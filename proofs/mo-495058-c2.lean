import OMAStatements.S_mo_495058_c2
import Mathlib

namespace Sing495058
open OMA.S_mo_495058_c2 Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

lemma mv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin m) :
    (A *ᵥ v) i = ∑ j, A i j * v j := rfl

lemma mv_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {v : Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hv : ∀ j, 0 ≤ v j) (i : Fin m) : 0 ≤ (A *ᵥ v) i := by
  rw [mv]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hv j)

lemma apply_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ i, (A *ᵥ v) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, v j ^ 2 := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  exact h2

lemma upper {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hx : ∀ j, 0 < x j) (h : ∀ j, ((absM A)ᵀ *ᵥ (absM A *ᵥ x)) j ≤ u * x j) : ‖A‖ ^ 2 ≤ u := by
  have hv : ∀ v : Fin n → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ u * ∑ j, v j ^ 2 := by
    intro v
    have h1 : ∀ i, (A *ᵥ v) i ^ 2 ≤ (absM A *ᵥ x) i * ∑ j, |A i j| * (v j ^ 2 / x j) := by
      intro i
      rw [mv, mv]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _
        (fun j _ => mul_nonneg (abs_nonneg _) (hx j).le)
        (fun j _ => mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hx j).le)) ?_
      intro j _
      have := (hx j).ne'
      change (A i j * v j) ^ 2 = |A i j| * x j * (|A i j| * (v j ^ 2 / x j))
      rw [mul_pow, ← sq_abs (A i j)]
      field_simp
    calc ∑ i, (A *ᵥ v) i ^ 2 ≤ ∑ i, (absM A *ᵥ x) i * ∑ j, |A i j| * (v j ^ 2 / x j) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ j, (v j ^ 2 / x j) * ((absM A)ᵀ *ᵥ (absM A *ᵥ x)) j := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          change _ = (v j ^ 2 / x j) * ∑ i, |A i j| * (absM A *ᵥ x) i
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j, (v j ^ 2 / x j) * (u * x j) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h j) (div_nonneg (sq_nonneg _) (hx j).le)
      _ = u * ∑ j, v j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := (hx j).ne'
          field_simp
  have hn : ‖A‖ ≤ √u := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hu, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact hv v
  calc ‖A‖ ^ 2 ≤ √u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = u := Real.sq_sqrt hu

lemma lower {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (l : ℝ) (hn : 0 < n)
    (hx : ∀ j, 0 < x j) (h : ∀ j, l * x j ≤ (Aᵀ *ᵥ (A *ᵥ x)) j) : l ≤ ‖A‖ ^ 2 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpos : 0 < ∑ j, x j ^ 2 :=
    Finset.sum_pos (fun j _ => pow_pos (hx j) 2) Finset.univ_nonempty
  have h1 : ∑ i, (A *ᵥ x) i ^ 2 = ∑ j, x j * (Aᵀ *ᵥ (A *ᵥ x)) j := by
    have e1 : ∑ j, x j * (Aᵀ *ᵥ (A *ᵥ x)) j = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := rfl
    rw [e1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_congr rfl fun i _ => sq _
  have h2 : l * ∑ j, x j ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, x j ^ 2 := by
    refine le_trans ?_ (apply_le A x)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_le_mul_of_nonneg_left (h j) (hx j).le]
  exact le_of_mul_le_mul_right h2 hpos

lemma cert {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    ‖A‖ < 1 ↔ ∃ x : Fin n → ℝ, (∀ j, 0 < x j) ∧ ∀ j, (Aᵀ *ᵥ (A *ᵥ x)) j < x j := by
  constructor
  · intro h
    set B : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A with hB
    have hBn : ‖B‖ < 1 := by
      have : ‖B‖ = ‖A‖ * ‖A‖ := Matrix.l2_opNorm_conjTranspose_mul_self A
      rw [this]; nlinarith [norm_nonneg A]
    have hB0 : ∀ i j, 0 ≤ B i j := fun i j => by
      rw [hB, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hA k i) (hA k j)
    have hP0 : ∀ k : ℕ, ∀ i, 0 ≤ ((B ^ k) *ᵥ (fun _ => (1 : ℝ))) i := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact mv_nonneg hB0 ih i
    have hlim : Tendsto (fun k : ℕ => (‖B‖ ^ k) ^ 2 * ∑ _j : Fin n, (1 : ℝ) ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B) hBn).pow 2).mul_const
        (∑ _j : Fin n, (1 : ℝ) ^ 2)
      simpa using this
    obtain ⟨N, hN1, hN⟩ := ((eventually_ge_atTop 1).and (hlim.eventually_lt_const one_pos)).exists
    have hsmall : ∀ i, ((B ^ N) *ᵥ (fun _ => (1 : ℝ))) i < 1 := by
      intro i
      have h1 := apply_le (B ^ N) (fun _ => (1 : ℝ))
      have h2 : ‖B ^ N‖ ^ 2 ≤ (‖B‖ ^ N) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_pow_le' B (by omega)) 2
      have h3 : ((B ^ N) *ᵥ (fun _ => (1 : ℝ))) i ^ 2 ≤ ∑ i, ((B ^ N) *ᵥ (fun _ => (1 : ℝ))) i ^ 2 :=
        Finset.single_le_sum (f := fun i => ((B ^ N) *ᵥ (fun _ => (1 : ℝ))) i ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h4 := mul_le_mul_of_nonneg_right h2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _ : 0 ≤ ∑ _j : Fin n, (1 : ℝ) ^ 2)
      nlinarith [hP0 N i]
    refine ⟨(∑ k ∈ Finset.range N, B ^ k) *ᵥ (fun _ => 1), ?_, ?_⟩
    · intro j
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      refine lt_of_lt_of_le one_pos ?_
      have := Finset.single_le_sum (f := fun k => ((B ^ k) *ᵥ (fun _ => (1 : ℝ))) j)
        (fun k _ => hP0 k j) (Finset.mem_range.mpr hN1)
      simpa using this
    · intro j
      have hg := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => (M *ᵥ (fun _ => (1 : ℝ))) j)
        (mul_neg_geom_sum B N)
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
        Pi.sub_apply] at hg
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hB]
      linarith [hsmall j]
  · rintro ⟨x, hx, h⟩
    have habs : absM A = A := by
      funext i j; exact abs_of_nonneg (hA i j)
    obtain ⟨u, hu0, hu1, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ ∀ j, (Aᵀ *ᵥ (A *ᵥ x)) j ≤ u * x j := by
      have h0 : ∀ j, 0 ≤ (Aᵀ *ᵥ (A *ᵥ x)) j := 
        mv_nonneg (fun i j => hA j i) (mv_nonneg hA fun k => (hx k).le)
      rcases isEmpty_or_nonempty (Fin n) with he | he
      · exact ⟨0, le_rfl, one_pos, fun j => he.elim j⟩
      · obtain ⟨j0, hj0⟩ := Finite.exists_max fun j => (Aᵀ *ᵥ (A *ᵥ x)) j / x j
        refine ⟨_, div_nonneg (h0 j0) (hx j0).le, (div_lt_one (hx j0)).mpr (h j0), fun j => ?_⟩
        exact (div_le_iff₀ (hx j)).mp (hj0 j)
    have := upper A x u hu0 hx (by rw [habs]; exact hu)
    nlinarith [norm_nonneg A]

end Sing495058

theorem OMA.solution : type_of% @OMA.S_mo_495058_c2.main :=
  ⟨fun _ _ A x u hu hx h => Sing495058.upper A x u hu hx h,
   fun _ _ A x l hn hx h => Sing495058.lower A x l hn hx h, fun _ _ A hA => Sing495058.cert A hA⟩
