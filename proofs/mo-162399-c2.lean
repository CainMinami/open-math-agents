import OMAStatements.S_mo_162399_c2

open OMA.S_mo_162399_c2
open scoped ComplexConjugate

private theorem charEq (A : M) (z : ℂ) :
    (A - Matrix.scalar (Fin 2) z).det = 0 ↔ A.trace * z = z^2 + A.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.scalar_apply]
  constructor <;> intro h <;> linear_combination -h

private theorem test (t z d : ℂ) (hd : ‖d‖ = 1) (h : t*z = z^2+d) :
    2 < ‖t‖ ↔ ‖z - d * conj z‖ < |‖z‖ ^ 2 - 1| := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
    simp [← h] at hd
  have hp := norm_pos_iff.mpr hz
  have e : ‖z^2+d‖^2 + ‖z-d*conj z‖^2 = (‖z‖^2+1)^2 := by
    have hd' : ‖d‖^2 = 1 := by rw [hd, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply] at hd' ⊢
    simp only [pow_two, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im] at hd' ⊢
    linear_combination (1 + z.re^2 + z.im^2) * hd'
  rw [← h, norm_mul, mul_pow] at e
  rw [← sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
  rw [← sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg t),
    ← mul_lt_mul_iff_left₀ (sq_pos_of_pos hp)]
  constructor <;> intro a <;> nlinarith

private theorem detWord (w : List M) :
    w.reverse.prod.det = (w.map Matrix.det).prod := by
  induction w with
  | nil => simp
  | cons A w ih => simp [Matrix.det_mul, ih, mul_comm]

private theorem spectralIff (w : List M) (hd : ‖w.reverse.prod.det‖ = 1) :
    2 < ‖w.reverse.prod.trace‖ ↔ spectral w := by
  unfold spectral
  rw [← detWord]
  set A := w.reverse.prod
  constructor
  · intro ht
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (A.trace^2 - 4*A.det) (n := 2) (by decide)
    have he : A.trace * ((A.trace + u)/2) = ((A.trace + u)/2)^2 + A.det := by
      linear_combination -hu / 4
    exact ⟨_, (charEq _ _).mpr he, (test _ _ _ hd he).mp ht⟩
  · rintro ⟨z, he, hz⟩
    exact (test _ _ _ hd ((charEq _ _).mp he)).mpr hz

private def large (x : ℝ) := 2*x+1 < x^2

private theorem combine (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : large x) (b : large y) : large (x*y) := by
  unfold large at *
  have h1 : 1 < x := by nlinarith
  have h2 : 1 < y := by nlinarith
  have h3 : x ≤ x*y := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ x*y+x-2 by linarith)]

private theorem triangular (S : Set M) (P : M)
    (hb : ∀ A ∈ S, ∃ B : M, A * P = P * B ∧ B 1 0 = 0 ∧ large ‖B 0 0‖)
    (w : List M) (hne : w ≠ []) (hw : ∀ A ∈ w, A ∈ S) :
    ∃ B : M, w.reverse.prod * P = P * B ∧ B 1 0 = 0 ∧ large ‖B 0 0‖ := by
  induction w with
  | nil => contradiction
  | cons A w ih =>
    obtain ⟨B, hB, b, l⟩ := hb A (hw A (by simp))
    by_cases h : w = []
    · subst w
      simpa using (show ∃ C : M, A * P = P * C ∧ C 1 0 = 0 ∧ large ‖C 0 0‖ from
        ⟨B, hB, b, l⟩)
    obtain ⟨C, hC, c, m⟩ := ih h (fun D hd => hw D (by simp [hd]))
    refine ⟨C*B, ?_, ?_, ?_⟩
    · rw [List.reverse_cons, List.prod_append, List.prod_singleton, mul_assoc, hB,
        ← mul_assoc, hC, mul_assoc]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, c, b]
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, b, norm_mul] using
        combine _ _ (norm_nonneg _) (norm_nonneg _) m l

theorem OMA.solution : type_of% @OMA.S_mo_162399_c2.main := by
  intro S hs
  have hd (w : List M) (hw : ∀ A ∈ w, A ∈ S) : ‖w.reverse.prod.det‖ = 1 := by
    rw [detWord]
    induction w with
    | nil => simp
    | cons A w ih =>
      rw [List.map_cons, List.prod_cons, norm_mul, (hs A (hw A (by simp))).1,
        ih (fun D h => hw D (by simp [h])), one_mul]
  refine ⟨⟨fun g w hn hw => (spectralIff w (hd w hw)).mp (g w hn hw),
    fun g w hn hw => (spectralIff w (hd w hw)).mpr (g w hn hw)⟩, ?_⟩
  rintro ⟨P, hp, hb⟩ w hn hw
  obtain ⟨B, he, b, l⟩ := triangular S P hb w hn hw
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hp
  have ht : w.reverse.prod.trace = B.trace := by
    calc
      _ = (w.reverse.prod * P * P⁻¹).trace := by rw [mul_assoc, Matrix.mul_nonsing_inv P hu, mul_one]
      _ = _ := by rw [he, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P hu, one_mul]
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm P.det] at hdet
  have hnorm : ‖B.det‖ = 1 := (mul_right_cancel₀ hp hdet) ▸ hd w hw
  rw [ht]
  have eq : B 0 0 ^ 2 = B.trace * B 0 0 - B.det := by
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, b]
    ring
  have le := norm_sub_le (B.trace * B 0 0) B.det
  rw [← eq, norm_pow, norm_mul, hnorm] at le
  unfold large at l
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (B 0 0))]
