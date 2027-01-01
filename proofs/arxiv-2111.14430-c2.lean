import OMAStatements.S_arxiv_2111_14430_c2

namespace Proof_arxiv_2111_14430_c2

open OMA.S_arxiv_2111_14430_c2
open scoped BigOperators
open Filter Finset

lemma exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (h : 0 < ∑ x ∈ s, f x) : ∃ x ∈ s, 0 < f x := by
  by_contra hnp
  push Not at hnp
  linarith [sum_nonpos hnp]

@[simp] lemma liftW_of_inBand {m i j : ℕ} {x : ℕ → ℝ} (h : InBand m i j) :
    liftW m x i j = x (i - j) * x j := if_pos h

@[simp] lemma liftW_of_not_inBand {m i j : ℕ} {x : ℕ → ℝ} (h : ¬ InBand m i j) :
    liftW m x i j = 0 := if_neg h

@[simp] lemma liftY_of_inBand {m i j : ℕ} {y x : ℕ → ℝ} (h : InBand m i j) :
    liftY m y x i j = (x (i - j) * x j / autoconv m x i) * y i := if_pos h

@[simp] lemma liftY_of_not_inBand {m i j : ℕ} {y x : ℕ → ℝ} (h : ¬ InBand m i j) :
    liftY m y x i j = 0 := if_neg h

/-! ## Section 1: Scalar, vector, and matrix I-divergence and Pinsker inequality -/

lemma idivTerm_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hdom : 0 < u → 0 < v) :
    0 ≤ idivTerm u v := by
  unfold idivTerm
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp [hv]
  · have hv' : 0 < v := hdom hu'
    have hlog : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv' hu')
    have hneg : Real.log (u / v) = -Real.log (v / u) := by
      rw [← Real.log_inv, inv_div]
    have hmul : u * Real.log (v / u) ≤ v - u := by
      have := mul_le_mul_of_nonneg_left hlog hu'.le
      have heq : u * (v / u - 1) = v - u := by field_simp
      linarith
    rw [hneg]
    linarith

lemma idivTerm_eq_zero_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hdom : 0 < u → 0 < v) :
    idivTerm u v = 0 ↔ u = v := by
  constructor
  · intro h
    unfold idivTerm at h
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp at h; linarith
    · have hv' : 0 < v := hdom hu'
      by_contra hne
      have hne' : v / u ≠ 1 := by
        intro heq
        apply hne
        have := (div_eq_iff hu'.ne').mp heq
        linarith
      have hlog : Real.log (v / u) < v / u - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hv' hu') hne'
      have hneg : Real.log (u / v) = -Real.log (v / u) := by
        rw [← Real.log_inv, inv_div]
      have hmul : u * Real.log (v / u) < v - u := by
        have := mul_lt_mul_of_pos_left hlog hu'
        have heq : u * (v / u - 1) = v - u := by field_simp
        linarith
      rw [hneg] at h
      linarith
  · rintro rfl
    unfold idivTerm
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp
    · simp [div_self hu'.ne']

lemma pinsker_fun_nonneg {t : ℝ} (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * Real.log t - t + 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · norm_num
  · let h : ℝ → ℝ := fun x => x * Real.log x - x + 1 - 3 * (x - 1) ^ 2 / (2 * (x + 2))
    let h' : ℝ → ℝ := fun x => Real.log x - 3 * (x - 1) * (x + 5) / (2 * (x + 2) ^ 2)
    have hd_h : ∀ x > 0, HasDerivAt h (h' x) x := by
      intro x hx
      have hx2 : x + 2 ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x : ℝ => x * Real.log x - x + 1) (Real.log x) x :=
        ((((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id x)).add_const 1).congr_deriv
          (by simp only [id_eq]; field_simp [hx.ne']; ring)
      have hd_num : HasDerivAt (fun x : ℝ => 3 * (x - 1) ^ 2) (6 * (x - 1)) x :=
        ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul (3 : ℝ)).congr_deriv (by simp only [id_eq]; ring)
      have hd_den : HasDerivAt (fun x : ℝ => 2 * (x + 2)) 2 x :=
        (((hasDerivAt_id x).add_const 2).const_mul (2 : ℝ)).congr_deriv (by ring)
      have hd2 := hd_num.div hd_den (mul_ne_zero (by norm_num) hx2)
      exact (hd1.sub hd2).congr_deriv (by dsimp [h']; field_simp [hx2]; ring)
    have hd_h' : ∀ x > 0, HasDerivAt h' ((x - 1) ^ 2 * (x + 8) / (x * (x + 2) ^ 3)) x := by
      intro x hx
      have hx2 : x + 2 ≠ 0 := by linarith
      have hd1 := Real.hasDerivAt_log hx.ne'
      have hd_num : HasDerivAt (fun x : ℝ => 3 * (x - 1) * (x + 5)) (6 * x + 12) x :=
        ((((hasDerivAt_id x).sub_const 1).const_mul (3 : ℝ)).mul
          ((hasDerivAt_id x).add_const 5)).congr_deriv (by simp only [id_eq]; ring)
      have hd_den : HasDerivAt (fun x : ℝ => 2 * (x + 2) ^ 2) (4 * (x + 2)) x :=
        ((((hasDerivAt_id x).add_const 2).pow 2).const_mul (2 : ℝ)).congr_deriv (by simp only [id_eq]; ring)
      have hd2 := hd_num.div hd_den (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx2))
      exact (hd1.sub hd2).congr_deriv (by field_simp [hx.ne', hx2]; ring)
    have h'_mono : MonotoneOn h' (Set.Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      · exact fun x hx => (hd_h' x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hd_h' x (by simpa using hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : 0 < x := by simpa [interior_Ioi] using hx
        rw [(hd_h' x hx').deriv]
        positivity
    have h'_one : h' 1 = 0 := by simp [h']
    have h_ge_one : h 1 ≤ h t := by
      rcases le_total t 1 with ht1 | ht1
      · have hanti : AntitoneOn h (Set.Icc t 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc t 1)
          · exact fun x hx => (hd_h x (lt_of_lt_of_le ht' hx.1)).continuousAt.continuousWithinAt
          · intro x hx
            have hx' : 0 < x := lt_trans ht' (by simpa [interior_Icc] using hx : t < x ∧ x < 1).1
            exact (hd_h x hx').differentiableAt.differentiableWithinAt
          · intro x hx
            have hmem : t < x ∧ x < 1 := by simpa [interior_Icc] using hx
            have hx' : 0 < x := lt_trans ht' hmem.1
            rw [(hd_h x hx').deriv, ← h'_one]
            exact h'_mono hx' (by norm_num) hmem.2.le
        exact hanti ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
      · have hmono : MonotoneOn h (Set.Icc 1 t) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 1 t)
          · exact fun x hx => (hd_h x (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
          · intro x hx
            have hx' : 0 < x := lt_trans zero_lt_one (by simpa [interior_Icc] using hx : 1 < x ∧ x < t).1
            exact (hd_h x hx').differentiableAt.differentiableWithinAt
          · intro x hx
            have hmem : 1 < x ∧ x < t := by simpa [interior_Icc] using hx
            have hx' : 0 < x := lt_trans zero_lt_one hmem.1
            rw [(hd_h x hx').deriv, ← h'_one]
            exact h'_mono (by norm_num) hx' hmem.1.le
        exact hmono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
    have h1 : h 1 = 0 := by simp [h]
    rw [h1] at h_ge_one
    dsimp [h] at h_ge_one
    have hden : 0 < 2 * (t + 2) := by linarith
    have hmul : 3 * (t - 1) ^ 2 / (2 * (t + 2)) ≤ t * Real.log t - t + 1 := by linarith
    have := (div_le_iff₀ hden).mp hmul
    linarith

lemma pinsker_scalar {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hdom : 0 < u → 0 < v) :
    3 * (u - v) ^ 2 ≤ (2 * u + 4 * v) * idivTerm u v := by
  rcases eq_or_lt_of_le hv with rfl | hv'
  · have hu0 : u = 0 := by
      by_contra h
      exact (hdom (lt_of_le_of_ne hu (Ne.symm h))).false
    simp [hu0, idivTerm]
  · have h := pinsker_fun_nonneg (div_nonneg hu hv'.le)
    have hmul := mul_le_mul_of_nonneg_right h (sq_nonneg v)
    have hL : 3 * (u / v - 1) ^ 2 * v ^ 2 = 3 * (u - v) ^ 2 := by field_simp
    have hR : (2 * (u / v) + 4) * (u / v * Real.log (u / v) - u / v + 1) * v ^ 2 =
        (2 * u + 4 * v) * idivTerm u v := by
      unfold idivTerm
      field_simp [hv'.ne']
    linarith

lemma pinsker_vec {n : ℕ} {u v : ℕ → ℝ} (hu : ∀ i < n, 0 ≤ u i) (hv : ∀ i < n, 0 ≤ v i)
    (hdom : DomVec n u v) (hsumu : ∑ i ∈ range n, u i = ∑ i ∈ range n, v i) :
    ∑ i ∈ range n, |u i - v i| ≤
      Real.sqrt (2 * (∑ i ∈ range n, u i) * idivVec n u v) := by
  let c := ∑ i ∈ range n, u i
  have hsum_nonneg : 0 ≤ c := sum_nonneg fun i hi => hu i (mem_range.mp hi)
  have hdiv_nonneg : 0 ≤ idivVec n u v :=
    sum_nonneg fun i hi =>
      idivTerm_nonneg (hu i (mem_range.mp hi)) (hv i (mem_range.mp hi)) (hdom i (mem_range.mp hi))
  apply Real.le_sqrt_of_sq_le
  have hcs := sum_mul_sq_le_sq_mul_sq (range n)
    (fun i => Real.sqrt (2 * u i + 4 * v i))
    (fun i => |u i - v i| / Real.sqrt (2 * u i + 4 * v i))
  have hlhs : ∑ i ∈ range n, Real.sqrt (2 * u i + 4 * v i) *
      (|u i - v i| / Real.sqrt (2 * u i + 4 * v i)) = ∑ i ∈ range n, |u i - v i| := by
    apply sum_congr rfl
    intro i hi
    have hui := hu i (mem_range.mp hi)
    have hvi := hv i (mem_range.mp hi)
    rcases eq_or_lt_of_le (show 0 ≤ 2 * u i + 4 * v i by linarith) with hzero | hpos
    · have : u i = 0 ∧ v i = 0 := ⟨by linarith, by linarith⟩
      simp [this.1, this.2]
    · have hs : Real.sqrt (2 * u i + 4 * v i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
  rw [hlhs] at hcs
  have h1 : ∑ i ∈ range n, Real.sqrt (2 * u i + 4 * v i) ^ 2 = 6 * c := by
    calc ∑ i ∈ range n, Real.sqrt (2 * u i + 4 * v i) ^ 2
        = ∑ i ∈ range n, (2 * u i + 4 * v i) := by
          apply sum_congr rfl
          intro i hi
          exact Real.sq_sqrt (by linarith [hu i (mem_range.mp hi), hv i (mem_range.mp hi)])
      _ = 2 * ∑ i ∈ range n, u i + 4 * ∑ i ∈ range n, v i := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 6 * c := by rw [← hsumu]; dsimp [c]; ring
  have h2 : ∑ i ∈ range n, (|u i - v i| / Real.sqrt (2 * u i + 4 * v i)) ^ 2 ≤
      idivVec n u v / 3 := by
    rw [idivVec, sum_div]
    apply sum_le_sum
    intro i hi
    have hui := hu i (mem_range.mp hi)
    have hvi := hv i (mem_range.mp hi)
    have hdi := hdom i (mem_range.mp hi)
    rcases eq_or_lt_of_le (show 0 ≤ 2 * u i + 4 * v i by linarith) with hzero | hpos
    · have h0 : u i = 0 ∧ v i = 0 := ⟨by linarith, by linarith⟩
      simp [h0.1, h0.2, idivTerm]
    · rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]
      have hps := pinsker_scalar hui hvi hdi
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
      linarith
  rw [h1] at hcs
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * c by linarith)
  linarith

lemma idivVec_nonneg {n : ℕ} {u v : ℕ → ℝ} (hu : ∀ i < n, 0 ≤ u i) (hv : ∀ i < n, 0 ≤ v i)
    (hdom : DomVec n u v) : 0 ≤ idivVec n u v :=
  sum_nonneg fun i hi =>
    idivTerm_nonneg (hu i (mem_range.mp hi)) (hv i (mem_range.mp hi)) (hdom i (mem_range.mp hi))

lemma idivVec_eq_zero_iff {n : ℕ} {u v : ℕ → ℝ} (hu : ∀ i < n, 0 ≤ u i) (hv : ∀ i < n, 0 ≤ v i)
    (hdom : DomVec n u v) : idivVec n u v = 0 ↔ ∀ i < n, u i = v i := by
  rw [idivVec, sum_eq_zero_iff_of_nonneg (fun i hi =>
    idivTerm_nonneg (hu i (mem_range.mp hi)) (hv i (mem_range.mp hi)) (hdom i (mem_range.mp hi)))]
  constructor
  · intro h i hi
    exact (idivTerm_eq_zero_iff (hu i hi) (hv i hi) (hdom i hi)).mp (h i (mem_range.mpr hi))
  · intro h i hi
    exact (idivTerm_eq_zero_iff (hu i (mem_range.mp hi)) (hv i (mem_range.mp hi))
      (hdom i (mem_range.mp hi))).mpr (h i (mem_range.mp hi))

lemma idivMat_nonneg {m : ℕ} {M N : ℕ → ℕ → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j)
    (hdom : DomMat m M N) : 0 ≤ idivMat m M N := by
  apply sum_nonneg; intro j hj
  apply sum_nonneg; intro i hi
  have hb : InBand m i j := by
    simp only [mem_range] at hj
    simp only [mem_Icc] at hi
    exact ⟨by omega, hi.1, hi.2⟩
  exact idivTerm_nonneg (hM i j) (hN i j) (hdom i j hb)

/-! ## Section 2: Autoconvolution and band-sum identities -/

lemma autoconv_nonneg {m : ℕ} {x : ℕ → ℝ} (hx : ∀ j ≤ m, 0 ≤ x j) (i : ℕ) :
    0 ≤ autoconv m x i := by
  apply sum_nonneg; intro a ha
  apply sum_nonneg; intro b hb
  split_ifs
  · exact mul_nonneg (hx a (by have := mem_range.mp ha; omega)) (hx b (by have := mem_range.mp hb; omega))
  · exact le_rfl

lemma autoconv_eq_sum_band (m : ℕ) (x : ℕ → ℝ) (i : ℕ) :
    autoconv m x i = ∑ j ∈ range (m + 1), liftW m x i j := by
  unfold autoconv liftW
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by have := mem_range.mp hj; omega
  by_cases hb : InBand m i j
  · rw [if_pos hb]
    have hmem : i - j ∈ range (m + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single (i - j)]
    · rw [if_pos (by omega)]
    · intro a _ ha
      rw [if_neg (by omega)]
    · intro h; exact absurd hmem h
  · rw [if_neg hb]
    apply sum_eq_zero
    intro a ha
    rw [if_neg]
    intro heq
    apply hb
    have ham : a ≤ m := by have := mem_range.mp ha; omega
    exact ⟨hjm, by omega, by omega⟩

lemma band_sum_fubini (m : ℕ) (a : ℕ → ℕ → ℝ) :
    ∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), a i j =
    ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), a (l + j) j := by
  apply sum_congr rfl
  intro j _
  refine (sum_nbij (fun l => l + j) ?_ ?_ ?_ ?_).symm
  · intro l hl; simp only [mem_range] at hl; simp only [mem_Icc]; omega
  · intro l1 _ l2 _ h; dsimp only at h; omega
  · intro i hi; simp only [mem_coe, mem_Icc] at hi; exact ⟨i - j, mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro l _; rfl

lemma band_sum_swap (m : ℕ) (a : ℕ → ℕ → ℝ) :
    ∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), a i j =
    ∑ i ∈ range (2 * m + 1), ∑ j ∈ range (m + 1), if InBand m i j then a i j else 0 := by
  have hL : ∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), a i j =
      ∑ j ∈ range (m + 1), ∑ i ∈ range (2 * m + 1), if InBand m i j then a i j else 0 := by
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    rw [← sum_filter]
    apply sum_congr
    · ext i; simp only [mem_Icc, mem_filter, mem_range, InBand]; omega
    · intro i _; rfl
  rw [hL, sum_comm]

lemma band_sum_diag_swap (m : ℕ) (a : ℕ → ℕ → ℝ) :
    ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), a (l + j) l =
    ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), a (l + j) j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro j _
  rw [add_comm]

lemma autoconv_sum (m : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range (2 * m + 1), autoconv m x i = (∑ j ∈ range (m + 1), x j) ^ 2 := by
  calc ∑ i ∈ range (2 * m + 1), autoconv m x i
      = ∑ i ∈ range (2 * m + 1), ∑ j ∈ range (m + 1), liftW m x i j := by
        apply sum_congr rfl; intro i _; exact autoconv_eq_sum_band m x i
    _ = ∑ i ∈ range (2 * m + 1), ∑ j ∈ range (m + 1), if InBand m i j then x (i - j) * x j else 0 := by
        rfl
    _ = ∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), x (i - j) * x j := (band_sum_swap m _).symm
    _ = ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), x (l + j - j) * x j := band_sum_fubini m _
    _ = ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), x l * x j := by
        apply sum_congr rfl; intro j _; apply sum_congr rfl; intro l _; simp
    _ = (∑ l ∈ range (m + 1), x l) * (∑ j ∈ range (m + 1), x j) := by
        rw [sum_comm, sum_mul_sum]
    _ = (∑ j ∈ range (m + 1), x j) ^ 2 := (sq _).symm

lemma sum_inY_eq (m : ℕ) {y : ℕ → ℝ} {Y : ℕ → ℕ → ℝ} (hY : InY m y Y) :
    ∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), Y i j = ∑ i ∈ range (2 * m + 1), y i := by
  rw [band_sum_swap]
  apply sum_congr rfl
  intro i hi
  have him : i ≤ 2 * m := by have := mem_range.mp hi; omega
  calc ∑ j ∈ range (m + 1), (if InBand m i j then Y i j else 0)
      = ∑ j ∈ range (m + 1), Y i j := by
        apply sum_congr rfl; intro j _
        split_ifs with hb
        · rfl
        · exact (hY.2.1 i j hb).symm
    _ = y i := hY.2.2 i him

lemma sum_yHat_eq (m : ℕ) {y : ℕ → ℝ} {Y : ℕ → ℕ → ℝ} (hY : InY m y Y) :
    ∑ j ∈ range (m + 1), yHat m Y j = 2 * ∑ i ∈ range (2 * m + 1), y i := by
  unfold yHat
  rw [sum_add_distrib, band_sum_diag_swap, ← band_sum_fubini, sum_inY_eq m hY]
  ring

lemma sum_liftW_eq (m : ℕ) (x : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), liftW m x i j =
      (∑ j ∈ range (m + 1), x j) ^ 2 := by
  rw [← autoconv_sum m x, band_sum_swap]
  apply sum_congr rfl; intro i _; rw [autoconv_eq_sum_band]
  apply sum_congr rfl; intro j _; unfold liftW; split_ifs <;> rfl

lemma dom_of_feas_pos {m : ℕ} {y x : ℕ → ℝ} (hf : Feas m y x) {j l : ℕ}
    (hj : j ≤ m) (hl : l ≤ m) (hyl : 0 < y (l + j)) :
    0 < autoconv m x (l + j) :=
  hf.2 (l + j) (by omega) hyl

/-! ## Section 3: Lifted minimizers and Pythagorean identities (Lemmas 3.3, 3.5) -/

lemma inY_liftY {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hf : Feas m y x) :
    InY m y (liftY m y x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold liftY
    split_ifs with hb
    · have him : i ≤ 2 * m := by exact (by omega)
      exact mul_nonneg
        (div_nonneg (mul_nonneg (hf.1 (i - j) (by omega))
          (hf.1 j hb.1)) (autoconv_nonneg hf.1 i))
        (hy i him)
    · exact le_rfl
  · intro i j hb; simp [liftY_of_not_inBand hb]
  · intro i him
    calc ∑ j ∈ range (m + 1), liftY m y x i j
        = ∑ j ∈ range (m + 1), liftW m x i j * (y i / autoconv m x i) := by
          apply sum_congr rfl; intro j _
          unfold liftY liftW
          split_ifs with hb
          · ring
          · simp
      _ = (∑ j ∈ range (m + 1), liftW m x i j) * (y i / autoconv m x i) := (sum_mul ..).symm
      _ = autoconv m x i * (y i / autoconv m x i) := by rw [← autoconv_eq_sum_band]
      _ = y i := by
          rcases eq_or_lt_of_le (hy i him) with hy0 | hyp
          · simp [← hy0]
          · have hac : 0 < autoconv m x i := hf.2 i (by omega) hyp
            field_simp

lemma liftY_sym {m : ℕ} {y x : ℕ → ℝ} {l j : ℕ} (hl : l ≤ m) (hj : j ≤ m) :
    liftY m y x (j + l) l = liftY m y x (j + l) j := by
  have hb1 : InBand m (j + l) l := ⟨hl, by omega, by omega⟩
  have hb2 : InBand m (j + l) j := ⟨hj, by omega, by omega⟩
  rw [liftY_of_inBand hb1, liftY_of_inBand hb2]
  have h1 : j + l - l = j := by omega
  have h2 : j + l - j = l := by omega
  rw [h1, h2]
  ring

lemma domMat_liftY_liftW' {m : ℕ} {y x : ℕ → ℝ} (_hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hx : ∀ j ≤ m, 0 ≤ x j) :
    DomMat m (liftY m y x) (liftW m x) := by
  intro i j hb hpos
  simp only [liftY_of_inBand hb] at hpos
  simp only [liftW_of_inBand hb]
  have him : i ≤ 2 * m := by omega
  have hwn : 0 ≤ x (i - j) * x j := mul_nonneg (hx (i - j) (by omega)) (hx j hb.1)
  rcases eq_or_lt_of_le hwn with h0 | hp
  · rw [← h0] at hpos; simp at hpos
  · exact hp

lemma idivMat_liftY_liftW {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hf : Feas m y x) :
    idivMat m (liftY m y x) (liftW m x) = obj m y x := by
  rw [idivMat, band_sum_swap, obj, idivVec]
  apply sum_congr rfl
  intro i hi
  have him : i ≤ 2 * m := by have := mem_range.mp hi; omega
  have hfac : ∀ j ∈ range (m + 1),
      (if InBand m i j then idivTerm (liftY m y x i j) (liftW m x i j) else 0) =
      liftW m x i j * (y i / autoconv m x i * Real.log (y i / autoconv m x i) -
        y i / autoconv m x i + 1) := by
    intro j _
    by_cases hb : InBand m i j
    · rw [if_pos hb, liftY_of_inBand hb, liftW_of_inBand hb]
      unfold idivTerm
      rcases eq_or_lt_of_le (mul_nonneg (hf.1 (i - j) (by omega)) (hf.1 j hb.1))
        with h0 | hwp
      · rw [← h0]; simp
      · have hratio : x (i - j) * x j / autoconv m x i * y i / (x (i - j) * x j) =
            y i / autoconv m x i := by
          calc x (i - j) * x j / autoconv m x i * y i / (x (i - j) * x j)
              = (x (i - j) * x j) * (y i / autoconv m x i) / (x (i - j) * x j) := by ring
            _ = y i / autoconv m x i := mul_div_cancel_left₀ _ hwp.ne'
        rw [hratio]; ring
    · rw [if_neg hb, liftW_of_not_inBand hb]; simp
  rw [sum_congr rfl hfac, ← sum_mul, ← autoconv_eq_sum_band]
  unfold idivTerm
  rcases eq_or_lt_of_le (hy i him) with hy0 | hyp
  · simp [← hy0]
  · have hac : 0 < autoconv m x i := hf.2 i (by omega) hyp
    field_simp [hac.ne']

lemma pyth_Y {m : ℕ} {y x : ℕ → ℝ} {Y : ℕ → ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hf : Feas m y x)
    (hY : InY m y Y) (hdom : DomMat m Y (liftW m x)) :
    idivMat m Y (liftW m x) =
      idivMat m Y (liftY m y x) + idivMat m (liftY m y x) (liftW m x) := by
  have hdomYY : DomMat m Y (liftY m y x) := by
    intro i j hb hpos
    have hwp : 0 < liftW m x i j := hdom i j hb hpos
    simp only [liftW_of_inBand hb] at hwp
    have him : i ≤ 2 * m := by omega
    have hyp : 0 < y i := by
      have : Y i j ≤ ∑ k ∈ range (m + 1), Y i k :=
        single_le_sum (fun k _ => hY.1 i k) (mem_range.mpr (by omega))
      linarith [hY.2.2 i him]
    have hac : 0 < autoconv m x i := hf.2 i (by omega) hyp
    simp only [liftY_of_inBand hb]
    exact mul_pos (div_pos hwp hac) hyp
  have hsub : idivMat m Y (liftW m x) - idivMat m Y (liftY m y x) -
      idivMat m (liftY m y x) (liftW m x) = 0 := by
    unfold idivMat
    simp only [band_sum_swap]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_eq_zero
    intro i hi
    have him : i ≤ 2 * m := by have := mem_range.mp hi; omega
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    rcases eq_or_lt_of_le (hy i him) with hy0 | hyp
    · apply sum_eq_zero; intro j hj
      have hY0 : Y i j = 0 := by
        have : Y i j ≤ ∑ k ∈ range (m + 1), Y i k :=
          single_le_sum (fun k _ => hY.1 i k) hj
        linarith [hY.2.2 i him, hy0, hY.1 i j]
      split_ifs with hb
      · simp [liftY_of_inBand hb, ← hy0, hY0, idivTerm]
      · simp
    · have hac : 0 < autoconv m x i := hf.2 i (by omega) hyp
      have hterm : ∀ j ∈ range (m + 1),
          (if InBand m i j then idivTerm (Y i j) (liftW m x i j) else 0) -
          (if InBand m i j then idivTerm (Y i j) (liftY m y x i j) else 0) -
          (if InBand m i j then idivTerm (liftY m y x i j) (liftW m x i j) else 0) =
          (if InBand m i j then Y i j - liftY m y x i j else 0) *
            Real.log (y i / autoconv m x i) := by
        intro j _
        split_ifs with hb
        · unfold idivTerm
          have hYstar : liftY m y x i j = liftW m x i j * (y i / autoconv m x i) := by
            rw [liftY_of_inBand hb, liftW_of_inBand hb]; ring
          rcases eq_or_lt_of_le (show 0 ≤ liftW m x i j by
              simp only [liftW_of_inBand hb]
              exact mul_nonneg (hf.1 (i - j) (by omega)) (hf.1 j hb.1))
            with hw0 | hwp
          · have hY0 : Y i j = 0 := by
              by_contra h
              have := hdom i j hb (lt_of_le_of_ne (hY.1 i j) (Ne.symm h))
              linarith
            simp [hYstar, ← hw0, hY0]
          · have hYstarp : 0 < liftY m y x i j := by
              rw [hYstar]; exact mul_pos hwp (div_pos hyp hac)
            have hlog_star : Real.log (liftY m y x i j / liftW m x i j) =
                Real.log (y i / autoconv m x i) := by
              rw [hYstar]; congr 1; field_simp
            rw [hlog_star]
            rcases eq_or_lt_of_le (hY.1 i j) with hY0 | hYp
            · simp [← hY0]; ring
            · have hsplit : Real.log (Y i j / liftW m x i j) =
                  Real.log (Y i j / liftY m y x i j) + Real.log (y i / autoconv m x i) := by
                rw [← Real.log_mul (div_pos hYp hYstarp).ne' (div_pos hyp hac).ne']
                congr 1; rw [hYstar]; field_simp
              rw [hsplit]; ring
        · simp
      rw [sum_congr rfl hterm, ← sum_mul]
      have hsum_zero : ∑ j ∈ range (m + 1),
          (if InBand m i j then Y i j - liftY m y x i j else 0) = 0 := by
        have hY_in := inY_liftY hy hf
        calc ∑ j ∈ range (m + 1), (if InBand m i j then Y i j - liftY m y x i j else 0)
            = ∑ j ∈ range (m + 1), Y i j - ∑ j ∈ range (m + 1), liftY m y x i j := by
              rw [← sum_sub_distrib]
              apply sum_congr rfl; intro j _
              split_ifs with hb
              · rfl
              · simp [hY.2.1 i j hb, hY_in.2.1 i j hb]
          _ = y i - y i := by rw [hY.2.2 i him, hY_in.2.2 i him]
          _ = 0 := sub_self _
      rw [hsum_zero, zero_mul]
  linarith

lemma yHat_nonneg {m : ℕ} {Y : ℕ → ℕ → ℝ} (hY : ∀ i j, 0 ≤ Y i j) (j : ℕ) :
    0 ≤ yHat m Y j :=
  add_nonneg (sum_nonneg fun _ _ => hY _ _) (sum_nonneg fun _ _ => hY _ _)

lemma inSimplex_xStarOfY {m : ℕ} {y : ℕ → ℝ} {Y : ℕ → ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hY : InY m y Y) :
    InSimplex m y (xStarOfY m y Y) := by
  refine ⟨fun j _ => div_nonneg (yHat_nonneg hY.1 j) (by linarith), ?_⟩
  unfold xStarOfY
  rw [← sum_div, sum_yHat_eq m hY]
  have hsq : Real.sqrt (∑ i ∈ range (2 * m + 1), y i) ^ 2 = ∑ i ∈ range (2 * m + 1), y i :=
    Real.sq_sqrt (sum_nonneg fun i hi => hy i (by have := mem_range.mp hi; omega))
  field_simp
  linarith

lemma pyth_W {m : ℕ} {y x : ℕ → ℝ} {Y : ℕ → ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hY : InY m y Y) (hx : ∀ j ≤ m, 0 ≤ x j) (hdom : DomMat m Y (liftW m x)) :
    idivMat m Y (liftW m x) =
      idivMat m Y (liftW m (xStarOfY m y Y)) +
        idivMat m (liftW m (xStarOfY m y Y)) (liftW m x) := by
  let c := Real.sqrt (∑ i ∈ range (2 * m + 1), y i)
  let xs := xStarOfY m y Y
  have hxs_s : InSimplex m y xs := inSimplex_xStarOfY hy hc hY
  have hxs_nn : ∀ j ≤ m, 0 ≤ xs j := hxs_s.1
  have hxs_sum : ∑ j ∈ range (m + 1), xs j = c := hxs_s.2
  have hcsq : c ^ 2 = ∑ i ∈ range (2 * m + 1), y i :=
    Real.sq_sqrt (sum_nonneg fun i hi => hy i (by have := mem_range.mp hi; omega))
  have hpos_of_Y : ∀ j ≤ m, ∀ l ≤ m, 0 < Y (l + j) j → 0 < xs l ∧ 0 < xs j ∧ 0 < x l ∧ 0 < x j := by
    intro j hj l hl hYp
    have hb : InBand m (l + j) j := ⟨hj, by omega, by omega⟩
    have hwp : 0 < liftW m x (l + j) j := hdom (l + j) j hb hYp
    rw [liftW_of_inBand hb, Nat.add_sub_cancel] at hwp
    have hxl : 0 < x l := by
      rcases eq_or_lt_of_le (hx l hl) with h0 | hp
      · rw [← h0, zero_mul] at hwp; exact hwp.false.elim
      · exact hp
    have hxj : 0 < x j := by
      rcases eq_or_lt_of_le (hx j hj) with h0 | hp
      · rw [← h0, mul_zero] at hwp; exact hwp.false.elim
      · exact hp
    have hyl_ge : Y (l + j) j ≤ yHat m Y l := by
      unfold yHat
      have h1 : Y (j + l) j ≤ ∑ k ∈ range (m + 1), Y (k + l) k :=
        single_le_sum (f := fun k => Y (k + l) k) (fun k _ => hY.1 _ _) (mem_range.mpr (by omega))
      rw [add_comm j l] at h1
      linarith [sum_nonneg (s := Icc l (l + m)) (fun i _ => hY.1 i l)]
    have hyj_ge : Y (l + j) j ≤ yHat m Y j := by
      unfold yHat
      have h2 : Y (l + j) j ≤ ∑ i ∈ Icc j (j + m), Y i j :=
        single_le_sum (fun i _ => hY.1 i j) (mem_Icc.mpr ⟨by omega, by omega⟩)
      linarith [sum_nonneg (s := range (m + 1)) (fun k _ => hY.1 (k + j) k)]
    exact ⟨div_pos (lt_of_lt_of_le hYp hyl_ge) (by linarith),
           div_pos (lt_of_lt_of_le hYp hyj_ge) (by linarith), hxl, hxj⟩
  have hxs_dom_x : ∀ j ≤ m, 0 < xs j → 0 < x j := by
    intro j hj hpos
    have hh : 0 < yHat m Y j := by
      dsimp [xs, xStarOfY] at hpos
      have := (div_pos_iff_of_pos_right (show (0 : ℝ) < 2 * c by linarith)).mp hpos
      exact this
    unfold yHat at hh
    have hor : (0 < ∑ l ∈ range (m + 1), Y (l + j) l) ∨
        (0 < ∑ i ∈ Icc j (j + m), Y i j) := by
      by_contra h
      push Not at h
      linarith
    rcases hor with h1 | h2
    · obtain ⟨l, hl, hYp⟩ := exists_pos_of_sum_pos h1
      have hlm : l ≤ m := by have := mem_range.mp hl; omega
      rw [add_comm] at hYp
      exact (hpos_of_Y l hlm j hj hYp).2.2.1
    · obtain ⟨i, hi, hYp⟩ := exists_pos_of_sum_pos h2
      simp only [mem_Icc] at hi
      have hlm : i - j ≤ m := by omega
      have hYp' : 0 < Y ((i - j) + j) j := by convert hYp using 2; omega
      exact (hpos_of_Y j hj (i - j) hlm hYp').2.2.2
  have hsum_lin :
      ∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m),
        ((-Y i j + liftW m x i j) - (-Y i j + liftW m xs i j) -
          (-liftW m xs i j + liftW m x i j)) = 0 := by
    apply sum_eq_zero; intro j _
    apply sum_eq_zero; intro i _
    ring
  have hsumY_log :
      ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
        (Y (l + j) j * Real.log (Y (l + j) j / (x l * x j)) -
         Y (l + j) j * Real.log (Y (l + j) j / (xs l * xs j))) =
      ∑ j ∈ range (m + 1), yHat m Y j * Real.log (xs j / x j) := by
    have hstep : ∀ j ∈ range (m + 1), ∀ l ∈ range (m + 1),
        Y (l + j) j * Real.log (Y (l + j) j / (x l * x j)) -
        Y (l + j) j * Real.log (Y (l + j) j / (xs l * xs j)) =
        Y (l + j) j * Real.log (xs l / x l) + Y (l + j) j * Real.log (xs j / x j) := by
      intro j hj l hl
      have hjm : j ≤ m := by have := mem_range.mp hj; omega
      have hlm : l ≤ m := by have := mem_range.mp hl; omega
      rcases eq_or_lt_of_le (hY.1 (l + j) j) with h0 | hYp
      · simp [← h0]
      · obtain ⟨hxsl, hxsj, hxl, hxj⟩ := hpos_of_Y j hjm l hlm hYp
        have h1 : Real.log (Y (l + j) j / (x l * x j)) -
            Real.log (Y (l + j) j / (xs l * xs j)) =
            Real.log (xs l / x l) + Real.log (xs j / x j) := by
          rw [← Real.log_div (div_pos hYp (mul_pos hxl hxj)).ne'
            (div_pos hYp (mul_pos hxsl hxsj)).ne',
            ← Real.log_mul (div_pos hxsl hxl).ne' (div_pos hxsj hxj).ne']
          congr 1; field_simp
        rw [← mul_sub, h1, mul_add]
    calc ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
          (Y (l + j) j * Real.log (Y (l + j) j / (x l * x j)) -
           Y (l + j) j * Real.log (Y (l + j) j / (xs l * xs j)))
        = ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
            (Y (l + j) j * Real.log (xs l / x l) + Y (l + j) j * Real.log (xs j / x j)) :=
          sum_congr rfl fun j hj => sum_congr rfl fun l hl => hstep j hj l hl
      _ = (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), Y (l + j) j * Real.log (xs l / x l)) +
          (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), Y (l + j) j * Real.log (xs j / x j)) := by
          simp_rw [sum_add_distrib]
      _ = (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), Y (l + j) l * Real.log (xs j / x j)) +
          (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), Y (l + j) j * Real.log (xs j / x j)) := by
          congr 1
          rw [sum_comm]
          apply sum_congr rfl; intro j _; apply sum_congr rfl; intro l _
          rw [add_comm l j]
      _ = ∑ j ∈ range (m + 1), yHat m Y j * Real.log (xs j / x j) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl; intro j _
          rw [← sum_mul, ← sum_mul, ← add_mul]
          congr 1
          unfold yHat
          congr 1
          have hbij : ∑ l ∈ range (m + 1), Y (l + j) j = ∑ i ∈ Icc j (j + m), Y i j := by
            refine sum_nbij (fun l => l + j) ?_ ?_ ?_ ?_
            · intro l hl; have := mem_range.mp hl; exact mem_Icc.mpr ⟨by omega, by omega⟩
            · intro l1 _ l2 _ h; dsimp only at h; omega
            · intro i hi; simp only [mem_coe, mem_Icc] at hi; exact ⟨i - j, mem_range.mpr (by omega), by dsimp only; omega⟩
            · intro _ _; rfl
          exact hbij
  have hsumW_log :
      ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
        (xs l * xs j) * Real.log ((xs l * xs j) / (x l * x j)) =
      ∑ j ∈ range (m + 1), yHat m Y j * Real.log (xs j / x j) := by
    have hstep : ∀ j ∈ range (m + 1), ∀ l ∈ range (m + 1),
        (xs l * xs j) * Real.log ((xs l * xs j) / (x l * x j)) =
        (xs l * xs j) * Real.log (xs l / x l) + (xs l * xs j) * Real.log (xs j / x j) := by
      intro j hj l hl
      have hjm : j ≤ m := by have := mem_range.mp hj; omega
      have hlm : l ≤ m := by have := mem_range.mp hl; omega
      rcases eq_or_lt_of_le (hxs_nn l hlm) with h0 | hxsl
      · simp [← h0]
      · rcases eq_or_lt_of_le (hxs_nn j hjm) with h0' | hxsj
        · simp [← h0']
        · have hxl := hxs_dom_x l hlm hxsl
          have hxj := hxs_dom_x j hjm hxsj
          rw [← mul_add, ← Real.log_mul (div_pos hxsl hxl).ne' (div_pos hxsj hxj).ne']
          congr 2; ring
    calc ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
          (xs l * xs j) * Real.log ((xs l * xs j) / (x l * x j))
        = (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), (xs l * xs j) * Real.log (xs l / x l)) +
          (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), (xs l * xs j) * Real.log (xs j / x j)) := by
          simp_rw [← sum_add_distrib]
          exact sum_congr rfl fun j hj => sum_congr rfl fun l hl => hstep j hj l hl
      _ = 2 * (∑ l ∈ range (m + 1), xs l) * ∑ j ∈ range (m + 1), xs j * Real.log (xs j / x j) := by
          have hA : ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
              (xs l * xs j) * Real.log (xs l / x l) =
              (∑ l ∈ range (m + 1), xs l) * ∑ j ∈ range (m + 1), xs j * Real.log (xs j / x j) := by
            rw [sum_comm]
            have : ∀ l ∈ range (m + 1),
                ∑ j ∈ range (m + 1), (xs l * xs j) * Real.log (xs l / x l) =
                (xs l * Real.log (xs l / x l)) * ∑ j ∈ range (m + 1), xs j := by
              intro l _; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
            rw [sum_congr rfl this, ← sum_mul, mul_comm]
          have hB : ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
              (xs l * xs j) * Real.log (xs j / x j) =
              (∑ l ∈ range (m + 1), xs l) * ∑ j ∈ range (m + 1), xs j * Real.log (xs j / x j) := by
            rw [mul_sum]
            apply sum_congr rfl; intro j _
            rw [sum_mul]
            apply sum_congr rfl; intro l _; ring
          rw [hA, hB]; ring
      _ = ∑ j ∈ range (m + 1), yHat m Y j * Real.log (xs j / x j) := by
          rw [hxs_sum, mul_sum]
          apply sum_congr rfl; intro j _
          dsimp [xs, xStarOfY, c]
          field_simp
  have hsub : idivMat m Y (liftW m x) - idivMat m Y (liftW m xs) -
      idivMat m (liftW m xs) (liftW m x) = 0 := by
    have hexpand : ∀ (M N : ℕ → ℕ → ℝ),
        idivMat m M N =
        (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), M i j * Real.log (M i j / N i j)) +
        (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), (-M i j + N i j)) := by
      intro M N
      unfold idivMat idivTerm
      simp_rw [← sum_add_distrib]
      apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _; ring
    rw [hexpand Y (liftW m x), hexpand Y (liftW m xs), hexpand (liftW m xs) (liftW m x)]
    have hlogY : (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), Y i j * Real.log (Y i j / liftW m x i j)) -
        (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), Y i j * Real.log (Y i j / liftW m xs i j)) =
        ∑ j ∈ range (m + 1), yHat m Y j * Real.log (xs j / x j) := by
      rw [band_sum_fubini, band_sum_fubini, ← sum_sub_distrib, ← hsumY_log]
      apply sum_congr rfl; intro j hj
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro l hl
      have hjm : j ≤ m := by have := mem_range.mp hj; omega
      have hlm : l ≤ m := by have := mem_range.mp hl; omega
      have hb : InBand m (l + j) j := ⟨hjm, by omega, by omega⟩
      rw [liftW_of_inBand hb, liftW_of_inBand hb, Nat.add_sub_cancel]
    have hlogW : ∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m),
        liftW m xs i j * Real.log (liftW m xs i j / liftW m x i j) =
        ∑ j ∈ range (m + 1), yHat m Y j * Real.log (xs j / x j) := by
      rw [band_sum_fubini, ← hsumW_log]
      apply sum_congr rfl; intro j hj
      apply sum_congr rfl; intro l hl
      have hjm : j ≤ m := by have := mem_range.mp hj; omega
      have hlm : l ≤ m := by have := mem_range.mp hl; omega
      have hb : InBand m (l + j) j := ⟨hjm, by omega, by omega⟩
      rw [liftW_of_inBand hb, liftW_of_inBand hb, Nat.add_sub_cancel]
    have hlin : (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), (-Y i j + liftW m x i j)) -
        (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), (-Y i j + liftW m xs i j)) -
        (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), (-liftW m xs i j + liftW m x i j)) = 0 := by
      simp_rw [← sum_sub_distrib]
      exact hsum_lin
    linarith
  linarith

lemma xStarOfY_liftY_eq_update {m : ℕ} {y x : ℕ → ℝ} {j : ℕ} (hj : j ≤ m) :
    xStarOfY m y (liftY m y x) j = update m y x j := by
  unfold xStarOfY yHat update
  have h1 : ∑ l ∈ range (m + 1), liftY m y x (l + j) l =
      ∑ l ∈ range (m + 1), liftY m y x (l + j) j := by
    apply sum_congr rfl; intro l hl
    rw [add_comm l j]
    exact liftY_sym (by have := mem_range.mp hl; omega) hj
  have hIcc : ∑ i ∈ Icc j (j + m), liftY m y x i j =
      ∑ l ∈ range (m + 1), liftY m y x (l + j) j := by
    refine (sum_nbij (fun l => l + j) ?_ ?_ ?_ ?_).symm
    · intro l hl; simp only [mem_range] at hl; simp only [mem_Icc]; omega
    · intro l1 _ l2 _ h; dsimp only at h; omega
    · intro i hi; simp only [mem_coe, mem_Icc] at hi; exact ⟨i - j, mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  rw [h1, hIcc, show ∀ (a : ℝ), a + a = 2 * a from fun a => by ring]
  have h2 : ∑ l ∈ range (m + 1), liftY m y x (l + j) j =
      x j * ∑ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j) := by
    rw [mul_sum]
    apply sum_congr rfl; intro l hl
    have hb : InBand m (l + j) j := ⟨hj, by omega, by have := mem_range.mp hl; omega⟩
    simp only [liftY_of_inBand hb, Nat.add_sub_cancel]
    ring
  rw [h2]
  have hc : Real.sqrt (∑ i ∈ range (2 * m + 1), y i) = 0 ∨
      Real.sqrt (∑ i ∈ range (2 * m + 1), y i) ≠ 0 := eq_or_ne _ _
  rcases hc with hc0 | hcne
  · simp [hc0]
  · field_simp

/-! ## Section 4: One-step and iterative properties of Algorithm 4.1 -/

lemma feas_update {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (hf : Feas m y x) :
    Feas m y (update m y x) := by
  constructor
  · intro j hj
    rw [← xStarOfY_liftY_eq_update hj]
    exact (inSimplex_xStarOfY hy hc (inY_liftY hy hf)).1 j hj
  · intro i hi hyp
    have hac : 0 < autoconv m x i := hf.2 i hi hyp
    unfold autoconv at hac
    have hex : ∃ a ∈ range (m + 1), ∃ b ∈ range (m + 1),
        a + b = i ∧ 0 < x a ∧ 0 < x b := by
      by_contra h
      push Not at h
      have hz : ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
          (if a + b = i then x a * x b else 0) = 0 := by
        apply sum_eq_zero; intro a ha
        apply sum_eq_zero; intro b hb
        split_ifs with heq
        · have hxa := hf.1 a (by have := mem_range.mp ha; omega)
          have hxb := hf.1 b (by have := mem_range.mp hb; omega)
          rcases eq_or_lt_of_le hxa with h0 | hap
          · simp [← h0]
          · have : x b ≤ 0 := h a ha b hb heq hap
            have : x b = 0 := le_antisymm this hxb
            simp [this]
        · rfl
      linarith
    obtain ⟨a, ha, b, hb, hab, hxa, hxb⟩ := hex
    have ham : a ≤ m := by have := mem_range.mp ha; omega
    have hbm : b ≤ m := by have := mem_range.mp hb; omega
    have hup_pos : ∀ p ≤ m, ∀ q ≤ m, p + q = i → 0 < x p → 0 < x q → 0 < update m y x p := by
      intro p hp q hq hpq hxp hxq
      unfold update
      apply mul_pos (mul_pos hxp (div_pos one_pos hc))
      have hterm : 0 < x q * y (q + p) / autoconv m x (q + p) := by
        rw [add_comm q p, hpq]
        exact div_pos (mul_pos hxq hyp) (hf.2 i hi hyp)
      have hle : x q * y (q + p) / autoconv m x (q + p) ≤
          ∑ l ∈ range (m + 1), x l * y (l + p) / autoconv m x (l + p) :=
        single_le_sum (f := fun l => x l * y (l + p) / autoconv m x (l + p)) (fun l hl =>
          div_nonneg (mul_nonneg (hf.1 l (Nat.le_of_lt_succ (mem_range.mp hl)))
            (hy (l + p) (by have := mem_range.mp hl; omega))) (autoconv_nonneg hf.1 _))
          (mem_range.mpr (by omega))
      linarith
    have hua : 0 < update m y x a := hup_pos a ham b hbm hab hxa hxb
    have hub : 0 < update m y x b := hup_pos b hbm a ham (by omega) hxb hxa
    have hnn : ∀ j ≤ m, 0 ≤ update m y x j := fun j hj => by
      rw [← xStarOfY_liftY_eq_update hj]
      exact (inSimplex_xStarOfY hy hc (inY_liftY hy hf)).1 j hj
    unfold autoconv
    have hle1 : (if a + b = i then update m y x a * update m y x b else 0) ≤
        ∑ q ∈ range (m + 1), if a + q = i then update m y x a * update m y x q else 0 :=
      single_le_sum (f := fun q => if a + q = i then update m y x a * update m y x q else 0)
        (fun q hq => by
          split_ifs
          · exact mul_nonneg (hnn a ham) (hnn q (by have := mem_range.mp hq; omega))
          · exact le_rfl) hb
    have hle2 : ∑ q ∈ range (m + 1), (if a + q = i then update m y x a * update m y x q else 0) ≤
        ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
          if p + q = i then update m y x p * update m y x q else 0 :=
      single_le_sum (f := fun p => ∑ q ∈ range (m + 1), if p + q = i then update m y x p * update m y x q else 0)
        (fun p hp => sum_nonneg fun q hq => by
          split_ifs
          · exact mul_nonneg (hnn p (Nat.le_of_lt_succ (mem_range.mp hp))) (hnn q (Nat.le_of_lt_succ (mem_range.mp hq)))
          · exact le_rfl) ha
    rw [if_pos hab] at hle1
    linarith [mul_pos hua hub]

lemma inSimplex_update {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (hf : Feas m y x) :
    InSimplex m y (update m y x) := by
  have hs := inSimplex_xStarOfY hy hc (inY_liftY hy hf)
  constructor
  · intro j hj; rw [← xStarOfY_liftY_eq_update hj]; exact hs.1 j hj
  · calc ∑ j ∈ range (m + 1), update m y x j
        = ∑ j ∈ range (m + 1), xStarOfY m y (liftY m y x) j :=
          sum_congr rfl fun j hj => (xStarOfY_liftY_eq_update (by have := mem_range.mp hj; omega)).symm
      _ = Real.sqrt (∑ i ∈ range (2 * m + 1), y i) := hs.2

lemma update_descent {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (hf : Feas m y x) :
    obj m y x - obj m y (update m y x) =
      idivMat m (liftY m y x) (liftY m y (update m y x)) +
      idivMat m (liftW m (update m y x)) (liftW m x) := by
  have hY := inY_liftY hy hf
  have hdomYX : DomMat m (liftY m y x) (liftW m x) := domMat_liftY_liftW' hy hf.1
  have hW := pyth_W hy hc hY hf.1 hdomYX
  have hfun : ∀ j ≤ m, xStarOfY m y (liftY m y x) j = update m y x j :=
    fun j hj => xStarOfY_liftY_eq_update hj
  have hliftW_eq : ∀ i j, liftW m (xStarOfY m y (liftY m y x)) i j = liftW m (update m y x) i j := by
    intro i j
    unfold liftW
    split_ifs with hb
    · rw [hfun (i - j) (by omega), hfun j hb.1]
    · rfl
  have hdomYY : DomMat m (liftY m y x) (liftW m (update m y x)) := by
    intro i j hb hpos
    simp only [liftY_of_inBand hb] at hpos
    have hwp : 0 < x (i - j) * x j := by
      have hwn := mul_nonneg (hf.1 (i - j) (by omega)) (hf.1 j hb.1)
      rcases eq_or_lt_of_le hwn with h0 | hp
      · rw [← h0] at hpos; simp at hpos
      · exact hp
    have him : i ≤ 2 * m := by omega
    have hyp : 0 < y i := by
      by_contra h
      have h0 : y i = 0 := le_antisymm (not_lt.mp h) (hy i him)
      rw [h0] at hpos; simp at hpos
    have hpos_ij : 0 < liftY m y x i j := by rw [liftY_of_inBand hb]; exact hpos
    have hYhat1 : 0 < yHat m (liftY m y x) (i - j) := by
      unfold yHat
      have h1 : liftY m y x i j ≤ ∑ k ∈ range (m + 1), liftY m y x (k + (i - j)) k := by
        have := single_le_sum (s := range (m + 1)) (f := fun k => liftY m y x (k + (i - j)) k)
          (fun k _ => hY.1 _ _) (mem_range.mpr (by omega : j < m + 1))
        rwa [show j + (i - j) = i by omega] at this
      linarith [sum_nonneg (s := Icc (i - j) (i - j + m)) (fun r _ => hY.1 r (i - j))]
    have hYhat2 : 0 < yHat m (liftY m y x) j := by
      unfold yHat
      have h2 : liftY m y x i j ≤ ∑ r ∈ Icc j (j + m), liftY m y x r j :=
        single_le_sum (fun r _ => hY.1 r j) (mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩)
      linarith [sum_nonneg (s := range (m + 1)) (fun k _ => hY.1 (k + j) k)]
    simp only [liftW_of_inBand hb]
    rw [← hfun (i - j) (by omega), ← hfun j hb.1]
    exact mul_pos (div_pos hYhat1 (by linarith)) (div_pos hYhat2 (by linarith))
  have hf' : Feas m y (update m y x) := feas_update hy hc hf
  have hY2 := pyth_Y hy hf' hY hdomYY
  have heq1 : idivMat m (liftY m y x) (liftW m x) = obj m y x := idivMat_liftY_liftW hy hf
  have heq2 : idivMat m (liftY m y (update m y x)) (liftW m (update m y x)) = obj m y (update m y x) :=
    idivMat_liftY_liftW hy hf'
  have hW' : idivMat m (liftY m y x) (liftW m x) =
      idivMat m (liftY m y x) (liftW m (update m y x)) +
      idivMat m (liftW m (update m y x)) (liftW m x) := by
    have h1 : idivMat m (liftY m y x) (liftW m (xStarOfY m y (liftY m y x))) =
        idivMat m (liftY m y x) (liftW m (update m y x)) := by
      unfold idivMat; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
      rw [hliftW_eq]
    have h2 : idivMat m (liftW m (xStarOfY m y (liftY m y x))) (liftW m x) =
        idivMat m (liftW m (update m y x)) (liftW m x) := by
      unfold idivMat; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
      rw [hliftW_eq]
    rw [← h1, ← h2]; exact hW
  linarith

lemma domMat_liftW_update_self {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (hf : Feas m y x) :
    DomMat m (liftW m (update m y x)) (liftW m x) := by
  intro i j hb hpos
  simp only [liftW_of_inBand hb] at hpos ⊢
  have hup_pos : ∀ k ≤ m, 0 < update m y x k → 0 < x k := by
    intro k hk h
    unfold update at h
    by_contra hx0
    have : x k = 0 := le_antisymm (not_lt.mp hx0) (hf.1 k hk)
    simp [this] at h
  have hnn : ∀ k ≤ m, 0 ≤ update m y x k := fun k hk => by
    rw [← xStarOfY_liftY_eq_update hk]
    exact (inSimplex_xStarOfY hy hc (inY_liftY hy hf)).1 k hk
  have h1 : 0 < update m y x (i - j) := by
    rcases eq_or_lt_of_le (hnn (i - j) (by omega)) with h0 | hp
    · rw [← h0, zero_mul] at hpos; exact hpos.false.elim
    · exact hp
  have h2 : 0 < update m y x j := by
    rcases eq_or_lt_of_le (hnn j hb.1) with h0 | hp
    · rw [← h0, mul_zero] at hpos; exact hpos.false.elim
    · exact hp
  exact mul_pos (hup_pos (i - j) (by omega) h1) (hup_pos j hb.1 h2)

lemma domMat_liftY_liftY_update {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (hf : Feas m y x) :
    DomMat m (liftY m y x) (liftY m y (update m y x)) := by
  intro i j hb hpos
  simp only [liftY_of_inBand hb] at hpos ⊢
  have hY := inY_liftY hy hf
  have him : i ≤ 2 * m := by omega
  have hyp : 0 < y i := by
    by_contra h
    have : y i = 0 := le_antisymm (not_lt.mp h) (hy i him)
    rw [this] at hpos; simp at hpos
  have hf' := feas_update hy hc hf
  have hac' : 0 < autoconv m (update m y x) i := hf'.2 i (by omega) hyp
  have hpos_ij : 0 < liftY m y x i j := by rw [liftY_of_inBand hb]; exact hpos
  have h1 : 0 < yHat m (liftY m y x) (i - j) := by
    unfold yHat
    have hle : liftY m y x i j ≤ ∑ k ∈ range (m + 1), liftY m y x (k + (i - j)) k := by
      have := single_le_sum (s := range (m + 1)) (f := fun k => liftY m y x (k + (i - j)) k)
        (fun k _ => hY.1 _ _) (mem_range.mpr (by omega : j < m + 1))
      rwa [show j + (i - j) = i by omega] at this
    linarith [sum_nonneg (s := Icc (i - j) (i - j + m)) (fun r _ => hY.1 r (i - j))]
  have h2 : 0 < yHat m (liftY m y x) j := by
    unfold yHat
    have hle : liftY m y x i j ≤ ∑ r ∈ Icc j (j + m), liftY m y x r j :=
      single_le_sum (fun r _ => hY.1 r j) (mem_Icc.mpr ⟨hb.2.1, hb.2.2⟩)
    linarith [sum_nonneg (s := range (m + 1)) (fun k _ => hY.1 (k + j) k)]
  have hu1 : 0 < update m y x (i - j) := by
    rw [← xStarOfY_liftY_eq_update (by omega)]
    exact div_pos h1 (by linarith)
  have hu2 : 0 < update m y x j := by
    rw [← xStarOfY_liftY_eq_update hb.1]
    exact div_pos h2 (by linarith)
  exact mul_pos (div_pos (mul_pos hu1 hu2) hac') hyp

lemma feas_iter {m : ℕ} {y x0 : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (hf : Feas m y x0) :
    ∀ t, Feas m y (iter m y x0 t)
  | 0 => hf
  | t + 1 => feas_update hy hc (feas_iter hy hc hf t)

lemma inSimplex_iter {m : ℕ} {y x0 : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (hf : Feas m y x0) :
    ∀ t, 1 ≤ t → InSimplex m y (iter m y x0 t)
  | 0, h => by omega
  | t + 1, _ => inSimplex_update hy hc (feas_iter hy hc hf t)

lemma iter_pos {m : ℕ} {y x0 : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (hf : Feas m y x0)
    (hpos : ∀ j ≤ m, 0 < x0 j) (hsupp : ∀ j ≤ m, ∃ l ≤ m, 0 < y (l + j)) :
    ∀ t, ∀ j ≤ m, 0 < iter m y x0 t j
  | 0, j, hj => hpos j hj
  | t + 1, j, hj => by
    have ih := iter_pos hy hc hf hpos hsupp t
    have hft := feas_iter hy hc hf t
    obtain ⟨l, hl, hyl⟩ := hsupp j hj
    dsimp [iter]; unfold update
    apply mul_pos (mul_pos (ih j hj) (div_pos one_pos hc))
    have hterm : 0 < iter m y x0 t l * y (l + j) / autoconv m (iter m y x0 t) (l + j) :=
      div_pos (mul_pos (ih l hl) hyl) (hft.2 (l + j) (by omega) hyl)
    have hle : iter m y x0 t l * y (l + j) / autoconv m (iter m y x0 t) (l + j) ≤
        ∑ k ∈ range (m + 1), iter m y x0 t k * y (k + j) / autoconv m (iter m y x0 t) (k + j) :=
      single_le_sum (f := fun k => iter m y x0 t k * y (k + j) / autoconv m (iter m y x0 t) (k + j))
        (fun k hk => div_nonneg (mul_nonneg (hft.1 k (Nat.le_of_lt_succ (mem_range.mp hk)))
          (hy (k + j) (by have := mem_range.mp hk; omega))) (autoconv_nonneg hft.1 _))
        (mem_range.mpr (Nat.lt_succ_of_le hl))
    linarith

lemma update_grad_form {m : ℕ} {y x : ℕ → ℝ} (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hs : ∑ l ∈ range (m + 1), x l = Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) (j : ℕ) :
    update m y x j = x j * (1 - gradJ m y x j / (2 * Real.sqrt (∑ i ∈ range (2 * m + 1), y i))) := by
  unfold update gradJ
  have hg : ∑ l ∈ range (m + 1), (-x l * (y (l + j) / autoconv m x (l + j)) + x l) =
      -(∑ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j)) +
        Real.sqrt (∑ i ∈ range (2 * m + 1), y i) := by
    rw [sum_add_distrib, hs, ← sum_neg_distrib]
    congr 1; apply sum_congr rfl; intro l _; ring
  rw [hg]
  field_simp
  ring

lemma idivMat_W_eq_two_c_idivVec {m : ℕ} {y u v : ℕ → ℝ}
    (hu_nn : ∀ j ≤ m, 0 ≤ u j) (_hv_nn : ∀ j ≤ m, 0 ≤ v j)
    (hu_s : ∑ j ∈ range (m + 1), u j = Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hv_s : ∑ j ∈ range (m + 1), v j = Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hdom : DomVec (m + 1) u v) :
    idivMat m (liftW m u) (liftW m v) =
      2 * Real.sqrt (∑ i ∈ range (2 * m + 1), y i) * idivVec (m + 1) u v := by
  let c := Real.sqrt (∑ i ∈ range (2 * m + 1), y i)
  have hlog : ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
      (u l * u j) * Real.log ((u l * u j) / (v l * v j)) =
      2 * c * ∑ j ∈ range (m + 1), u j * Real.log (u j / v j) := by
    have hstep : ∀ j ∈ range (m + 1), ∀ l ∈ range (m + 1),
        (u l * u j) * Real.log ((u l * u j) / (v l * v j)) =
        (u l * u j) * Real.log (u l / v l) + (u l * u j) * Real.log (u j / v j) := by
      intro j hj l hl
      have hjm : j ≤ m := by have := mem_range.mp hj; omega
      have hlm : l ≤ m := by have := mem_range.mp hl; omega
      rcases eq_or_lt_of_le (hu_nn l hlm) with h0 | hul
      · simp [← h0]
      · rcases eq_or_lt_of_le (hu_nn j hjm) with h0' | huj
        · simp [← h0']
        · have hvl := hdom l (by omega) hul
          have hvj := hdom j (by omega) huj
          rw [← mul_add, ← Real.log_mul (div_pos hul hvl).ne' (div_pos huj hvj).ne']
          congr 2; ring
    calc ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
          (u l * u j) * Real.log ((u l * u j) / (v l * v j))
        = (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), (u l * u j) * Real.log (u l / v l)) +
          (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), (u l * u j) * Real.log (u j / v j)) := by
          simp_rw [← sum_add_distrib]
          exact sum_congr rfl fun j hj => sum_congr rfl fun l hl => hstep j hj l hl
      _ = 2 * c * ∑ j ∈ range (m + 1), u j * Real.log (u j / v j) := by
          have hA : ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), (u l * u j) * Real.log (u l / v l) =
              c * ∑ j ∈ range (m + 1), u j * Real.log (u j / v j) := by
            rw [sum_comm]
            have : ∀ l ∈ range (m + 1),
                ∑ j ∈ range (m + 1), (u l * u j) * Real.log (u l / v l) =
                (u l * Real.log (u l / v l)) * c := by
              intro l _; dsimp only [c]; rw [← hu_s, mul_sum]; apply sum_congr rfl; intro j _; ring
            rw [sum_congr rfl this, ← sum_mul, mul_comm]
          have hB : ∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1), (u l * u j) * Real.log (u j / v j) =
              c * ∑ j ∈ range (m + 1), u j * Real.log (u j / v j) := by
            dsimp only [c]; rw [← hu_s, mul_sum]; apply sum_congr rfl; intro j _
            rw [sum_mul]; apply sum_congr rfl; intro l _; ring
          rw [hA, hB]; ring
  calc idivMat m (liftW m u) (liftW m v)
      = (∑ j ∈ range (m + 1), ∑ l ∈ range (m + 1),
          (u l * u j) * Real.log ((u l * u j) / (v l * v j))) -
        (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), liftW m u i j) +
        (∑ j ∈ range (m + 1), ∑ i ∈ Icc j (j + m), liftW m v i j) := by
        unfold idivMat idivTerm
        simp_rw [sum_add_distrib, sum_sub_distrib]
        congr 2
        rw [band_sum_fubini]
        apply sum_congr rfl; intro j hj; apply sum_congr rfl; intro l hl
        have hb : InBand m (l + j) j := ⟨by have := mem_range.mp hj; omega, by omega, by have := mem_range.mp hl; omega⟩
        simp [liftW_of_inBand hb]
    _ = 2 * c * ∑ j ∈ range (m + 1), u j * Real.log (u j / v j) - c ^ 2 + c ^ 2 := by
        rw [hlog, sum_liftW_eq, sum_liftW_eq, hu_s, hv_s]
    _ = 2 * c * (∑ j ∈ range (m + 1), u j * Real.log (u j / v j) -
          ∑ j ∈ range (m + 1), u j + ∑ j ∈ range (m + 1), v j) := by
        rw [hu_s, hv_s]; ring
    _ = 2 * c * idivVec (m + 1) u v := by
        unfold idivVec idivTerm
        simp_rw [sum_add_distrib, sum_sub_distrib]

/-! ## Section 5: Existence of minimizer, normalization, and lifted equivalence -/

lemma autoconv_lower_bound {m : ℕ} {y x : ℕ → ℝ} {M : ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hf : Feas m y x) (hM : obj m y x ≤ M)
    {i : ℕ} (hi : i ≤ 2 * m) (hyp : 0 < y i) :
    y i * Real.exp (-(M + y i) / y i) ≤ autoconv m x i := by
  have hterm_le : idivTerm (y i) (autoconv m x i) ≤ M := by
    calc idivTerm (y i) (autoconv m x i)
        ≤ obj m y x := single_le_sum (fun k hk =>
          idivTerm_nonneg (hy k (by have := mem_range.mp hk; omega)) (autoconv_nonneg hf.1 k)
            (hf.2 k (mem_range.mp hk))) (mem_range.mpr (by omega))
      _ ≤ M := hM
  have hac : 0 < autoconv m x i := hf.2 i (by omega) hyp
  unfold idivTerm at hterm_le
  have hlog_le : Real.log (y i / autoconv m x i) ≤ (M + y i) / y i := by
    rw [le_div_iff₀ hyp]; linarith
  have hdiv_le : y i / autoconv m x i ≤ Real.exp ((M + y i) / y i) := by
    calc y i / autoconv m x i = Real.exp (Real.log (y i / autoconv m x i)) :=
          (Real.exp_log (div_pos hyp hac)).symm
      _ ≤ Real.exp ((M + y i) / y i) := Real.exp_le_exp.mpr hlog_le
  have h1 : y i ≤ autoconv m x i * Real.exp ((M + y i) / y i) := by
    have := (div_le_iff₀ hac).mp hdiv_le; linarith
  have hneg : -(M + y i) / y i = -((M + y i) / y i) := neg_div _ _
  rw [hneg, Real.exp_neg]
  calc y i * (Real.exp ((M + y i) / y i))⁻¹
      ≤ (autoconv m x i * Real.exp ((M + y i) / y i)) * (Real.exp ((M + y i) / y i))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = autoconv m x i := by field_simp

lemma continuous_autoconv_fin (m i : ℕ) :
    Continuous (fun f : Fin (m + 1) → ℝ =>
      autoconv m (fun j => if h : j < m + 1 then f ⟨j, h⟩ else 0) i) := by
  unfold autoconv
  apply continuous_finsetSum; intro a ha
  apply continuous_finsetSum; intro b hb
  split_ifs
  · have ha' : a < m + 1 := mem_range.mp ha
    have hb' : b < m + 1 := mem_range.mp hb
    simp only [dif_pos ha', dif_pos hb']
    exact (continuous_apply (⟨a, ha'⟩ : Fin (m + 1))).mul (continuous_apply (⟨b, hb'⟩ : Fin (m + 1)))
  · exact continuous_const

lemma autoconv_ext {m : ℕ} {x1 x2 : ℕ → ℝ} (h : ∀ j ≤ m, x1 j = x2 j) (i : ℕ) :
    autoconv m x1 i = autoconv m x2 i := by
  unfold autoconv
  apply sum_congr rfl; intro a ha
  apply sum_congr rfl; intro b hb
  split_ifs
  · rw [h a (by have := mem_range.mp ha; omega), h b (by have := mem_range.mp hb; omega)]
  · rfl

lemma exists_min_obj {m : ℕ} {y : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i) :
    ∃ xs : ℕ → ℝ, Feas m y xs ∧ ∀ x, Feas m y x → obj m y xs ≤ obj m y x := by
  let c := Real.sqrt (∑ i ∈ range (2 * m + 1), y i)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ i ∈ range (2 * m + 1), y i)) with hc0 | hc
  · refine ⟨fun _ => 0, ⟨fun _ _ => le_rfl, ?_⟩, ?_⟩
    · intro i hi hyp
      have hsum0 : ∑ k ∈ range (2 * m + 1), y k = 0 := by
        have := Real.sq_sqrt (sum_nonneg (s := range (2 * m + 1)) fun k hk => hy k (by have := mem_range.mp hk; omega))
        rw [← hc0] at this; linarith
      have : y i ≤ ∑ k ∈ range (2 * m + 1), y k :=
        single_le_sum (fun k hk => hy k (by have := mem_range.mp hk; omega)) (mem_range.mpr hi)
      linarith
    · intro x hx
      have hsum0 : ∑ k ∈ range (2 * m + 1), y k = 0 := by
        have := Real.sq_sqrt (sum_nonneg (s := range (2 * m + 1)) fun k hk => hy k (by have := mem_range.mp hk; omega))
        rw [← hc0] at this; linarith
      have hzero : obj m y (fun _ => 0) = 0 := by
        unfold obj idivVec
        apply sum_eq_zero; intro i hi
        have hyi : y i = 0 := le_antisymm (by
          have := single_le_sum (fun k hk => hy k (by have := mem_range.mp hk; omega)) hi
          linarith) (hy i (by have := mem_range.mp hi; omega))
        simp [hyi, idivTerm, autoconv]
      rw [hzero]
      exact idivVec_nonneg (fun i hi => hy i (by omega)) (fun i _ => autoconv_nonneg hx.1 i) hx.2
  · let x0 : ℕ → ℝ := fun _ => 1
    have hf0 : Feas m y x0 := by
      refine ⟨fun _ _ => zero_le_one, fun i hi _ => ?_⟩
      unfold autoconv
      have ha : min i m ∈ range (m + 1) := mem_range.mpr (by omega)
      have hb : i - min i m ∈ range (m + 1) := mem_range.mpr (by omega)
      have h1 : (1 : ℝ) ≤ ∑ q ∈ range (m + 1), if min i m + q = i then x0 (min i m) * x0 q else 0 := by
        have := single_le_sum (f := fun q => if min i m + q = i then x0 (min i m) * x0 q else 0)
          (fun q _ => by split_ifs <;> norm_num [x0]) hb
        rw [if_pos (by omega)] at this; simpa [x0] using this
      have h2 : ∑ q ∈ range (m + 1), (if min i m + q = i then x0 (min i m) * x0 q else 0) ≤
          ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), if p + q = i then x0 p * x0 q else 0 :=
        single_le_sum (f := fun p => ∑ q ∈ range (m + 1), if p + q = i then x0 p * x0 q else 0)
          (fun p _ => sum_nonneg fun q _ => by split_ifs <;> norm_num [x0]) ha
      linarith
    let M := obj m y x0
    let eps : ℕ → ℝ := fun i => y i * Real.exp (-(M + y i) / y i)
    let emb : (Fin (m + 1) → ℝ) → ℕ → ℝ := fun f j => if h : j < m + 1 then f ⟨j, h⟩ else 0
    let K : Set (Fin (m + 1) → ℝ) :=
      {f | (∀ j, 0 ≤ f j) ∧ (∑ j : Fin (m + 1), f j = c) ∧
        (∀ i ∈ range (2 * m + 1), 0 < y i → eps i ≤ autoconv m (emb f) i)}
    have hK_sub : K ⊆ Set.univ.pi (fun _ : Fin (m + 1) => Set.Icc (0 : ℝ) c) := by
      intro f hf j _
      refine ⟨hf.1 j, ?_⟩
      calc f j ≤ ∑ k : Fin (m + 1), f k := single_le_sum (fun k _ => hf.1 k) (mem_univ j)
        _ = c := hf.2.1
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {f : Fin (m + 1) → ℝ | ∀ j, 0 ≤ f j} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
      have h2 : IsClosed {f : Fin (m + 1) → ℝ | ∑ j : Fin (m + 1), f j = c} :=
        isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
      have h3 : IsClosed {f : Fin (m + 1) → ℝ |
          ∀ i ∈ range (2 * m + 1), 0 < y i → eps i ≤ autoconv m (emb f) i} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_autoconv_fin m i)
      exact h1.inter (h2.inter h3)
    have hK_compact : IsCompact K :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
    have hx1_f : Feas m y (update m y x0) := feas_update hy hc hf0
    have hx1_s : InSimplex m y (update m y x0) := inSimplex_update hy hc hf0
    have hx1_obj : obj m y (update m y x0) ≤ M := by
      have hd := update_descent hy hc hf0
      have hnn1 : 0 ≤ idivMat m (liftY m y x0) (liftY m y (update m y x0)) :=
        idivMat_nonneg (inY_liftY hy hf0).1 (inY_liftY hy hx1_f).1 (domMat_liftY_liftY_update hy hc hf0)
      have hnn2 : 0 ≤ idivMat m (liftW m (update m y x0)) (liftW m x0) :=
        idivMat_nonneg
          (fun i j => by by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg (hx1_f.1 _ (by omega)) (hx1_f.1 _ hb.1); rw [liftW_of_not_inBand hb])
          (fun i j => by by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg (hf0.1 (i - j) (by omega)) (hf0.1 j hb.1); rw [liftW_of_not_inBand hb])
          (domMat_liftW_update_self hy hc hf0)
      linarith
    have hK_ne : K.Nonempty := by
      refine ⟨fun j => update m y x0 j.val, ?_, ?_, ?_⟩
      · intro j; exact hx1_s.1 j.val (by omega)
      · rw [Fin.sum_univ_eq_sum_range (fun j => update m y x0 j)]
        exact hx1_s.2
      · intro i hi hyp
        have heq : autoconv m (emb (fun j => update m y x0 j.val)) i = autoconv m (update m y x0) i :=
          autoconv_ext (fun j hj => by dsimp only [emb]; rw [dif_pos (by omega)]) i
        rw [heq]
        exact autoconv_lower_bound hy hx1_f hx1_obj (by have := mem_range.mp hi; omega) hyp
    have hcont : ContinuousOn (fun f : Fin (m + 1) → ℝ => obj m y (emb f)) K := by
      unfold obj idivVec
      apply continuousOn_finsetSum; intro i hi
      unfold idivTerm
      have hc_ac : ContinuousOn (fun f => autoconv m (emb f) i) K :=
        (continuous_autoconv_fin m i).continuousOn
      rcases eq_or_lt_of_le (hy i (by have := mem_range.mp hi; omega)) with hy0 | hyp
      · have heq : (fun f => idivTerm (y i) (autoconv m (emb f) i)) = (fun f => autoconv m (emb f) i) := by
          ext f; simp [idivTerm, ← hy0]
        change ContinuousOn (fun f => idivTerm (y i) (autoconv m (emb f) i)) K
        rw [heq]; exact hc_ac
      · have heps_pos : 0 < eps i := mul_pos hyp (Real.exp_pos _)
        refine (continuousOn_const.mul ?_).sub continuousOn_const |>.add hc_ac
        refine ContinuousOn.log (continuousOn_const.div hc_ac ?_) ?_
        · intro f hf; linarith [hf.2.2 i hi hyp]
        · intro f hf; exact (div_pos hyp (lt_of_lt_of_le heps_pos (hf.2.2 i hi hyp))).ne'
    obtain ⟨fmin, hfmin_K, hfmin⟩ := hK_compact.exists_isMinOn hK_ne hcont
    have hfmin_feas : Feas m y (emb fmin) := by
      refine ⟨fun j hj => by dsimp only [emb]; rw [dif_pos (by omega)]; exact hfmin_K.1 ⟨j, by omega⟩, ?_⟩
      intro i hi hyp
      exact lt_of_lt_of_le (mul_pos hyp (Real.exp_pos _)) (hfmin_K.2.2 i (mem_range.mpr hi) hyp)
    have hobj_emb : ∀ u, obj m y (emb (fun j : Fin (m + 1) => u j.val)) = obj m y u := by
      intro u; unfold obj idivVec; apply sum_congr rfl; intro i _
      congr 1
      exact autoconv_ext (fun j hj => by dsimp only [emb]; rw [dif_pos (Nat.lt_succ_of_le hj)]) i
    refine ⟨emb fmin, hfmin_feas, fun x hx => ?_⟩
    by_cases hM_le : M < obj m y x
    · obtain ⟨f1, hf1_K, hf1_eq⟩ : ∃ f1 ∈ K, obj m y (emb f1) = obj m y (update m y x0) :=
        ⟨fun j : Fin (m + 1) => update m y x0 j.val,
          ⟨fun j => hx1_s.1 j.val (Nat.le_of_lt_succ j.isLt),
            by rw [Fin.sum_univ_eq_sum_range (fun j => update m y x0 j)]; exact hx1_s.2,
            fun i hi hyp => by
              have hax := autoconv_ext (x1 := emb (fun j : Fin (m + 1) => update m y x0 j.val))
                (x2 := update m y x0) (fun j hj => by dsimp only [emb]; rw [dif_pos (Nat.lt_succ_of_le hj)]) i
              rw [hax]
              exact autoconv_lower_bound hy hx1_f hx1_obj (Nat.le_of_lt_succ (mem_range.mp hi)) hyp⟩,
          hobj_emb (update m y x0)⟩
      have hle_x1 : obj m y (emb fmin) ≤ obj m y (emb f1) := hfmin hf1_K
      linarith only [hM_le, hle_x1, hf1_eq, hx1_obj]
    · push Not at hM_le
      have hx'_f := feas_update hy hc hx
      have hx'_s := inSimplex_update hy hc hx
      have hx'_le : obj m y (update m y x) ≤ obj m y x := by
        have hd := update_descent hy hc hx
        have hnn1 : 0 ≤ idivMat m (liftY m y x) (liftY m y (update m y x)) :=
          idivMat_nonneg (inY_liftY hy hx).1 (inY_liftY hy hx'_f).1 (domMat_liftY_liftY_update hy hc hx)
        have hnn2 : 0 ≤ idivMat m (liftW m (update m y x)) (liftW m x) :=
          idivMat_nonneg
            (fun i j => by unfold liftW; split_ifs with hb; exact mul_nonneg (hx'_f.1 _ (by omega)) (hx'_f.1 _ hb.1); exact le_rfl)
            (fun i j => by unfold liftW; split_ifs with hb; exact mul_nonneg (hx.1 _ (by omega)) (hx.1 _ hb.1); exact le_rfl)
            (domMat_liftW_update_self hy hc hx)
        linarith
      have hmem : (fun j : Fin (m + 1) => update m y x j.val) ∈ K := by
        refine ⟨fun j => hx'_s.1 j.val (Nat.le_of_lt_succ j.isLt), ?_, ?_⟩
        · rw [Fin.sum_univ_eq_sum_range (fun j => update m y x j)]; exact hx'_s.2
        · intro i hi hyp
          have hax := autoconv_ext (x1 := emb (fun j : Fin (m + 1) => update m y x j.val))
            (x2 := update m y x) (fun j hj => by dsimp only [emb]; rw [dif_pos (Nat.lt_succ_of_le hj)]) i
          rw [hax]
          exact autoconv_lower_bound hy hx'_f (le_trans hx'_le hM_le) (Nat.le_of_lt_succ (mem_range.mp hi)) hyp
      have hmin_le : obj m y (emb fmin) ≤ obj m y (update m y x) := by
        obtain ⟨f2, hf2_K, hf2_eq⟩ : ∃ f2 ∈ K, obj m y (emb f2) = obj m y (update m y x) :=
          ⟨fun j : Fin (m + 1) => update m y x j.val, hmem, hobj_emb (update m y x)⟩
        have h1 : obj m y (emb fmin) ≤ obj m y (emb f2) := hfmin hf2_K
        linarith only [h1, hf2_eq]
      linarith only [hmin_le, hx'_le]

lemma min_mass_eq {m : ℕ} {y xs : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (hfs : Feas m y xs) (hmin : ∀ x, Feas m y x → obj m y xs ≤ obj m y x) :
    ∑ i ∈ range (2 * m + 1), autoconv m xs i = ∑ i ∈ range (2 * m + 1), y i ∧
    ∑ j ∈ range (m + 1), xs j = Real.sqrt (∑ i ∈ range (2 * m + 1), y i) := by
  let S := ∑ i ∈ range (2 * m + 1), autoconv m xs i
  let Ysum := ∑ i ∈ range (2 * m + 1), y i
  have hS_nn : 0 ≤ S := sum_nonneg fun i _ => autoconv_nonneg hfs.1 i
  have hY_nn : 0 ≤ Ysum := sum_nonneg fun i hi => hy i (by have := mem_range.mp hi; omega)
  have hSY : S = Ysum := by
    have hscale : ∀ α : ℝ, 0 < α → obj m y xs ≤ obj m y (fun j => α * xs j) := by
      intro α hα
      apply hmin
      refine ⟨fun j hj => mul_nonneg hα.le (hfs.1 j hj), fun i hi hyp => ?_⟩
      have heq : autoconv m (fun j => α * xs j) i = α ^ 2 * autoconv m xs i := by
        unfold autoconv; rw [mul_sum]; apply sum_congr rfl; intro a _
        rw [mul_sum]; apply sum_congr rfl; intro b _; split_ifs <;> ring
      rw [heq]; exact mul_pos (pow_pos hα 2) (hfs.2 i hi hyp)
    have hdiff : ∀ α : ℝ, 0 < α →
        obj m y (fun j => α * xs j) - obj m y xs =
          -2 * Real.log α * Ysum + (α ^ 2 - 1) * S := by
      intro α hα
      have hac : ∀ i, autoconv m (fun j => α * xs j) i = α ^ 2 * autoconv m xs i := by
        intro i; unfold autoconv; rw [mul_sum]; apply sum_congr rfl; intro a _
        rw [mul_sum]; apply sum_congr rfl; intro b _; split_ifs <;> ring
      unfold obj idivVec idivTerm
      rw [← sum_sub_distrib]
      calc ∑ i ∈ range (2 * m + 1),
            ((y i * Real.log (y i / autoconv m (fun j => α * xs j) i) - y i +
              autoconv m (fun j => α * xs j) i) -
             (y i * Real.log (y i / autoconv m xs i) - y i + autoconv m xs i))
          = ∑ i ∈ range (2 * m + 1),
              (-2 * Real.log α * y i + (α ^ 2 - 1) * autoconv m xs i) := by
            apply sum_congr rfl; intro i hi
            rw [hac i]
            rcases eq_or_lt_of_le (hy i (by have := mem_range.mp hi; omega)) with hy0 | hyp
            · simp [← hy0]; ring
            · have hp := hfs.2 i (mem_range.mp hi) hyp
              have hlog : Real.log (y i / (α ^ 2 * autoconv m xs i)) -
                  Real.log (y i / autoconv m xs i) = -2 * Real.log α := by
                rw [← Real.log_div (div_pos hyp (mul_pos (pow_pos hα 2) hp)).ne'
                  (div_pos hyp hp).ne']
                have : y i / (α ^ 2 * autoconv m xs i) / (y i / autoconv m xs i) = (α ^ 2)⁻¹ := by
                  field_simp
                rw [this, Real.log_inv, Real.log_pow]; push_cast; ring
              have hms := mul_sub (y i) (Real.log (y i / (α ^ 2 * autoconv m xs i)))
                (Real.log (y i / autoconv m xs i))
              linarith [hms, congrArg (y i * ·) hlog]
        _ = -2 * Real.log α * Ysum + (α ^ 2 - 1) * S := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    by_contra hne
    have hboth : ∀ (hSp : 0 < S) (hYp : 0 < Ysum), False := by
      intro hSp hYp
      let α := Real.sqrt (Ysum / S)
      have hαp : 0 < α := Real.sqrt_pos.mpr (div_pos hYp hSp)
      have hαsq : α ^ 2 = Ysum / S := Real.sq_sqrt (div_nonneg hYp.le hSp.le)
      have hlog_eq : 2 * Real.log α = Real.log (Ysum / S) := by
        rw [← hαsq, Real.log_pow]; push_cast; ring
      have hne1 : S / Ysum ≠ 1 := by
        intro h; exact hne ((div_eq_iff hYp.ne').mp h |>.trans (one_mul Ysum))
      have hlog_lt := Real.log_lt_sub_one_of_pos (div_pos hSp hYp) hne1
      have hinv : Real.log (Ysum / S) = -Real.log (S / Ysum) := by rw [← Real.log_inv, inv_div]
      have hlog_gt : 1 - S / Ysum < Real.log (Ysum / S) := by linarith only [hlog_lt, hinv]
      have hge := hscale α hαp
      have hd := hdiff α hαp
      rw [hαsq] at hd
      have hsub_eq : (Ysum / S - 1) * S = Ysum - S := by field_simp [hSp.ne']
      have hmul_gt : Ysum - S < Real.log (Ysum / S) * Ysum := by
        have h1 := mul_lt_mul_of_pos_right hlog_gt hYp
        have h2 : (1 - S / Ysum) * Ysum = Ysum - S := by field_simp [hYp.ne']
        linarith only [h1, h2]
      have h2log : -2 * Real.log α * Ysum = -(Real.log (Ysum / S) * Ysum) := by
        linarith only [congrArg (· * Ysum) hlog_eq]
      linarith only [hge, hd, hsub_eq, hmul_gt, h2log]
    rcases eq_or_lt_of_le hS_nn with hS0 | hSp
    · have hYp : 0 < Ysum := lt_of_le_of_ne hY_nn (fun h => hne (by linarith))
      have hge := hscale (Real.exp 1) (Real.exp_pos 1)
      have hd := hdiff (Real.exp 1) (Real.exp_pos 1)
      rw [Real.log_exp, ← hS0] at hd
      linarith only [hge, hd, hYp]
    · rcases eq_or_lt_of_le hY_nn with hY0 | hYp
      · have hge := hscale (1 / 2) (by norm_num)
        have hd := hdiff (1 / 2) (by norm_num)
        rw [← hY0] at hd
        linarith only [hge, hd, hSp]
      · exact hboth hSp hYp
  refine ⟨hSY, ?_⟩
  have hsq : (∑ j ∈ range (m + 1), xs j) ^ 2 = ∑ i ∈ range (2 * m + 1), y i := by
    rw [← autoconv_sum]; exact hSY
  have hnn : 0 ≤ ∑ j ∈ range (m + 1), xs j := sum_nonneg fun j hj => hfs.1 j (by have := mem_range.mp hj; omega)
  rw [← hsq, Real.sqrt_sq hnn]

/-! ## Section 6: Continuity, compactness, limit points, and Kuhn-Tucker analysis -/

lemma exists_limitPt_of_seq {m : ℕ} {y : ℕ → ℝ} {u : ℕ → ℕ → ℝ}
    (hs : ∀ t, InSimplex m y (u t)) :
    ∃ xi : ℕ → ℝ, IsLimitPt m u xi := by
  let c := Real.sqrt (∑ i ∈ range (2 * m + 1), y i)
  let K : Set (Fin (m + 1) → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) c)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let f : ℕ → Fin (m + 1) → ℝ := fun t j => u t j.val
  have hmem : ∀ t, f t ∈ K := by
    intro t j _
    refine ⟨(hs t).1 j.val (by omega), ?_⟩
    calc u t j.val ≤ ∑ k ∈ range (m + 1), u t k :=
          single_le_sum (fun k hk => (hs t).1 k (by have := mem_range.mp hk; omega)) (mem_range.mpr j.isLt)
      _ = c := (hs t).2
  obtain ⟨g, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨fun j => if h : j < m + 1 then g ⟨j, h⟩ else 0, φ, hφ, ?_⟩
  intro j hj
  have hlt : j < m + 1 := by omega
  simp only [dif_pos hlt]
  exact (continuous_apply ⟨j, hlt⟩).continuousAt.tendsto.comp hlim

lemma exists_limitPt_from_subseq {m : ℕ} {y : ℕ → ℝ} {u : ℕ → ℕ → ℝ}
    (hs : ∀ t, 1 ≤ t → InSimplex m y (u t)) {ψ : ℕ → ℕ} (_hψ : StrictMono ψ)
    (hge : ∀ k, 1 ≤ ψ k) :
    ∃ (xi : ℕ → ℝ) (τ : ℕ → ℕ), StrictMono τ ∧ SeqTendsto m (fun k => u (ψ (τ k))) xi := by
  let c := Real.sqrt (∑ i ∈ range (2 * m + 1), y i)
  let K : Set (Fin (m + 1) → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) c)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let f : ℕ → Fin (m + 1) → ℝ := fun k j => u (ψ k) j.val
  have hmem : ∀ k, f k ∈ K := by
    intro k j _
    have hsk := hs (ψ k) (hge k)
    refine ⟨hsk.1 j.val (by omega), ?_⟩
    calc u (ψ k) j.val ≤ ∑ r ∈ range (m + 1), u (ψ k) r :=
          single_le_sum (fun r hr => hsk.1 r (by have := mem_range.mp hr; omega)) (mem_range.mpr j.isLt)
      _ = c := hsk.2
  obtain ⟨g, _, τ, hτ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨fun j => if h : j < m + 1 then g ⟨j, h⟩ else 0, τ, hτ, ?_⟩
  intro j hj
  have hlt : j < m + 1 := by omega
  simp only [dif_pos hlt]
  exact (continuous_apply ⟨j, hlt⟩).continuousAt.tendsto.comp hlim

lemma tendsto_autoconv {m : ℕ} {u : ℕ → ℕ → ℝ} {x : ℕ → ℝ} (hu : SeqTendsto m u x) (i : ℕ) :
    Tendsto (fun t => autoconv m (u t) i) atTop (nhds (autoconv m x i)) := by
  unfold autoconv
  apply tendsto_finsetSum; intro a ha
  apply tendsto_finsetSum; intro b hb
  split_ifs
  · exact (hu a (by have := mem_range.mp ha; omega)).mul (hu b (by have := mem_range.mp hb; omega))
  · exact tendsto_const_nhds

lemma tendsto_obj {m : ℕ} {y : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x : ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hu : SeqTendsto m u x) (hf : Feas m y x) :
    Tendsto (fun t => obj m y (u t)) atTop (nhds (obj m y x)) := by
  unfold obj idivVec
  apply tendsto_finsetSum; intro i hi
  unfold idivTerm
  have hac := tendsto_autoconv hu i
  rcases eq_or_lt_of_le (hy i (by have := mem_range.mp hi; omega)) with hy0 | hyp
  · have heq : (fun b => y i * Real.log (y i / autoconv m (u b) i) - y i + autoconv m (u b) i) =
        (fun b => autoconv m (u b) i) := by
      ext b; simp [← hy0]
    have hval : y i * Real.log (y i / autoconv m x i) - y i + autoconv m x i = autoconv m x i := by
      simp [← hy0]
    rw [heq, hval]; exact hac
  · have hp := hf.2 i (mem_range.mp hi) hyp
    exact ((tendsto_const_nhds.mul ((tendsto_const_nhds.div hac hp.ne').log
      (div_pos hyp hp).ne')).sub tendsto_const_nhds).add hac

lemma tendsto_gradJ {m : ℕ} {y : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x : ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hu : SeqTendsto m u x) (hf : Feas m y x)
    {j : ℕ} (hj : j ≤ m) :
    Tendsto (fun t => gradJ m y (u t) j) atTop (nhds (gradJ m y x j)) := by
  unfold gradJ
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum; intro l hl
  have hlm : l ≤ m := by have := mem_range.mp hl; omega
  have h1 := hu l hlm
  rcases eq_or_lt_of_le (hy (l + j) (by omega)) with hy0 | hyp
  · simp_rw [← hy0, zero_div, mul_zero, zero_add]; exact h1
  · have hp := hf.2 (l + j) (by omega) hyp
    exact (h1.neg.mul (tendsto_const_nhds.div (tendsto_autoconv hu (l + j)) hp.ne')).add h1

lemma tendsto_update {m : ℕ} {y : ℕ → ℝ} {u : ℕ → ℕ → ℝ} {x : ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hu : SeqTendsto m u x) (hf : Feas m y x)
    {j : ℕ} (hj : j ≤ m) :
    Tendsto (fun t => update m y (u t) j) atTop (nhds (update m y x j)) := by
  unfold update
  apply ((hu j hj).mul tendsto_const_nhds).mul
  apply tendsto_finsetSum; intro l hl
  have hlm : l ≤ m := by have := mem_range.mp hl; omega
  rcases eq_or_lt_of_le (hy (l + j) (by omega)) with hy0 | hyp
  · simp_rw [← hy0, mul_zero, zero_div]; exact tendsto_const_nhds
  · have hp := hf.2 (l + j) (by omega) hyp
    exact ((hu l hlm).mul tendsto_const_nhds).div (tendsto_autoconv hu (l + j)) hp.ne'

lemma limitPt_feas_simplex {m : ℕ} {y x0 xi : ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hf0 : Feas m y x0) (hlim : IsLimitPt m (iter m y x0) xi) :
    Feas m y xi ∧ InSimplex m y xi := by
  obtain ⟨φ, hφ, htend⟩ := hlim
  have hnn : ∀ j ≤ m, 0 ≤ xi j := fun j hj =>
    ge_of_tendsto (htend j hj) (Eventually.of_forall fun k => (feas_iter hy hc hf0 (φ k)).1 j hj)
  have hsum : ∑ j ∈ range (m + 1), xi j = Real.sqrt (∑ i ∈ range (2 * m + 1), y i) := by
    have ht1 : Tendsto (fun k => ∑ j ∈ range (m + 1), iter m y x0 (φ k) j) atTop
        (nhds (∑ j ∈ range (m + 1), xi j)) :=
      tendsto_finsetSum _ fun j hj => htend j (by have := mem_range.mp hj; omega)
    have ht2 : ∀ᶠ k in atTop,
        ∑ j ∈ range (m + 1), iter m y x0 (φ k) j = Real.sqrt (∑ i ∈ range (2 * m + 1), y i) :=
      eventually_atTop.mpr ⟨1, fun k hk => (inSimplex_iter hy hc hf0 (φ k) (le_trans hk (hφ.id_le k))).2⟩
    exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' (ht2.mono fun _ h => h.symm))
  have hobj_le : ∀ t, obj m y (iter m y x0 t) ≤ obj m y x0 := by
    intro t; induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have hd := update_descent hy hc (feas_iter hy hc hf0 t)
      have hnn1 := idivMat_nonneg (inY_liftY hy (feas_iter hy hc hf0 t)).1
        (inY_liftY hy (feas_iter hy hc hf0 (t + 1))).1
        (domMat_liftY_liftY_update hy hc (feas_iter hy hc hf0 t))
      have hnn2 := idivMat_nonneg
        (fun i j => by by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg ((feas_iter hy hc hf0 (t + 1)).1 _ (by omega)) ((feas_iter hy hc hf0 (t + 1)).1 _ hb.1); rw [liftW_of_not_inBand hb])
        (fun i j => by by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg ((feas_iter hy hc hf0 t).1 _ (by omega)) ((feas_iter hy hc hf0 t).1 _ hb.1); rw [liftW_of_not_inBand hb])
        (domMat_liftW_update_self hy hc (feas_iter hy hc hf0 t))
      have hnn1' : 0 ≤ idivMat m (liftY m y (iter m y x0 t)) (liftY m y (update m y (iter m y x0 t))) := hnn1
      have hnn2' : 0 ≤ idivMat m (liftW m (update m y (iter m y x0 t))) (liftW m (iter m y x0 t)) := hnn2
      have h1 : obj m y (iter m y x0 (t + 1)) ≤ obj m y (iter m y x0 t) := by
        change obj m y (update m y (iter m y x0 t)) ≤ obj m y (iter m y x0 t)
        linarith only [hd, hnn1', hnn2']
      exact le_trans h1 ih
  have hdom : DomVec (2 * m + 1) y (autoconv m xi) := by
    intro i hi hyp
    have hlb : y i * Real.exp (-(obj m y x0 + y i) / y i) ≤ autoconv m xi i :=
      ge_of_tendsto (tendsto_autoconv htend i) (Eventually.of_forall fun k =>
        autoconv_lower_bound hy (feas_iter hy hc hf0 (φ k)) (hobj_le (φ k)) (by omega) hyp)
    exact lt_of_lt_of_le (mul_pos hyp (Real.exp_pos _)) hlb
  exact ⟨⟨hnn, hdom⟩, ⟨hnn, hsum⟩⟩

lemma limitPt_fixed_and_pos_grad {m : ℕ} {y x0 xi : ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hf0 : Feas m y x0) (hlim : IsLimitPt m (iter m y x0) xi)
    (hdiv0 : Tendsto (fun t => idivVec (m + 1) (iter m y x0 (t + 1)) (iter m y x0 t)) atTop (nhds 0)) :
    (∀ j ≤ m, update m y xi j = xi j) ∧ (∀ j ≤ m, 0 < xi j → gradJ m y xi j = 0) := by
  have ⟨hfx, hsx⟩ := limitPt_feas_simplex hy hc hf0 hlim
  obtain ⟨φ, hφ, htend⟩ := hlim
  let r : (ℕ → ℝ) → ℕ → ℝ := fun x j =>
    (1 / Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) *
      ∑ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j)
  have hrtend : ∀ j ≤ m, Tendsto (fun k => r (iter m y x0 (φ k)) j) atTop (nhds (r xi j)) := by
    intro j hj
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum; intro l hl
    have hlm : l ≤ m := by have := mem_range.mp hl; omega
    rcases eq_or_lt_of_le (hy (l + j) (by omega)) with hy0 | hyp
    · simp_rw [← hy0, mul_zero, zero_div]; exact tendsto_const_nhds
    · have hp := hfx.2 (l + j) (by omega) hyp
      exact ((htend l hlm).mul tendsto_const_nhds).div (tendsto_autoconv htend (l + j)) hp.ne'
  have hr_nn : ∀ j ≤ m, 0 ≤ r xi j := fun j hj => by
    apply mul_nonneg (div_nonneg zero_le_one hc.le)
    apply sum_nonneg; intro l hl
    exact div_nonneg (mul_nonneg (hfx.1 l (by have := mem_range.mp hl; omega)) (hy _ (by have := mem_range.mp hl; omega)))
      (autoconv_nonneg hfx.1 _)
  have hterm_eq' : ∀ k, ∀ j ∈ range (m + 1),
      idivTerm (iter m y x0 (φ k + 1) j) (iter m y x0 (φ k) j) =
      iter m y x0 (φ k) j *
        (r (iter m y x0 (φ k)) j * Real.log (r (iter m y x0 (φ k)) j) -
         r (iter m y x0 (φ k)) j + 1) := by
    intro k j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    have heq : iter m y x0 (φ k + 1) j = iter m y x0 (φ k) j * r (iter m y x0 (φ k)) j := by
      dsimp [iter, update, r]; ring
    rw [heq]; unfold idivTerm
    rcases eq_or_lt_of_le ((feas_iter hy hc hf0 (φ k)).1 j hjm) with h0 | hp
    · simp [← h0]
    · have : iter m y x0 (φ k) j * r (iter m y x0 (φ k)) j / iter m y x0 (φ k) j =
          r (iter m y x0 (φ k)) j := by field_simp [hp.ne']
      rw [this]; ring
  have hlim_div : Tendsto (fun k => idivVec (m + 1) (iter m y x0 (φ k + 1)) (iter m y x0 (φ k)))
      atTop (nhds (∑ j ∈ range (m + 1), xi j * (r xi j * Real.log (r xi j) - r xi j + 1))) := by
    have hrew : ∀ k, idivVec (m + 1) (iter m y x0 (φ k + 1)) (iter m y x0 (φ k)) =
        ∑ j ∈ range (m + 1), iter m y x0 (φ k) j *
          (r (iter m y x0 (φ k)) j * Real.log (r (iter m y x0 (φ k)) j) -
           r (iter m y x0 (φ k)) j + 1) :=
      fun k => sum_congr rfl (hterm_eq' k)
    simp_rw [hrew]
    apply tendsto_finsetSum; intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    have hcont_t : Continuous (fun t : ℝ => t * Real.log t - t + 1) :=
      (Real.continuous_mul_log.sub continuous_id).add continuous_const
    exact (htend j hjm).mul (hcont_t.continuousAt.tendsto.comp (hrtend j hjm))
  have hzero_sum : ∑ j ∈ range (m + 1), xi j * (r xi j * Real.log (r xi j) - r xi j + 1) = 0 :=
    tendsto_nhds_unique hlim_div (hdiv0.comp hφ.tendsto_atTop)
  have hnn_term : ∀ j ∈ range (m + 1), 0 ≤ xi j * (r xi j * Real.log (r xi j) - r xi j + 1) := by
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    apply mul_nonneg (hfx.1 j hjm)
    have := idivTerm_nonneg (hr_nn j hjm) zero_le_one (fun _ => zero_lt_one)
    simpa [idivTerm] using this
  have hterm0 := (sum_eq_zero_iff_of_nonneg hnn_term).mp hzero_sum
  have hfix : ∀ j ≤ m, update m y xi j = xi j := by
    intro j hj
    have heq : update m y xi j = xi j * r xi j := by dsimp [update, r]; ring
    rw [heq]
    rcases eq_or_lt_of_le (hfx.1 j hj) with h0 | hp
    · simp [← h0]
    · have h0' := hterm0 j (mem_range.mpr (by omega))
      have h1 : r xi j * Real.log (r xi j) - r xi j + 1 = 0 :=
        (mul_eq_zero.mp h0').resolve_left hp.ne'
      have hr1 : r xi j = 1 :=
        (idivTerm_eq_zero_iff (hr_nn j hj) zero_le_one (fun _ => zero_lt_one)).mp
          (by simpa [idivTerm] using h1)
      simp [hr1]
  refine ⟨hfix, fun j hj hp => ?_⟩
  have h1 := hfix j hj
  rw [update_grad_form hc hsx.2 j] at h1
  have : 1 - gradJ m y xi j / (2 * Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) = 1 := by
    have := mul_left_cancel₀ hp.ne' (show xi j * (1 - gradJ m y xi j / (2 * Real.sqrt (∑ i ∈ range (2 * m + 1), y i))) = xi j * 1 by linarith)
    exact this
  have : gradJ m y xi j / (2 * Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) = 0 := by linarith
  exact (div_eq_zero_iff.mp this).resolve_right (by linarith)

lemma boundary_limitPt_clause {m : ℕ} {y x0 : ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hf0 : Feas m y x0)
    (hl1 : Tendsto (fun t => ∑ r ∈ range (m + 1), |iter m y x0 (t + 1) r - iter m y x0 t r|)
      atTop (nhds 0))
    (_hdiv0 : Tendsto (fun t => idivVec (m + 1) (iter m y x0 (t + 1)) (iter m y x0 t)) atTop (nhds 0))
    {j : ℕ} (hj : j ≤ m)
    (hinf : ∀ k : ℕ, ∃ t ≥ k, iter m y x0 t j < 1 / ((k : ℝ) + 1))
    (hpos : ∀ t, 0 < iter m y x0 t j) :
    ∃ xi', IsLimitPt m (iter m y x0) xi' ∧ xi' j = 0 ∧ 0 ≤ gradJ m y xi' j := by
  let x := iter m y x0
  have hstep : ∀ M : ℕ, 1 ≤ M → ∀ δ : ℝ, 0 < δ →
      ∃ r ≥ M, 0 ≤ gradJ m y (x r) j ∧ x (r + 1) j < δ := by
    intro M hM δ hδ
    have hm_pos : 0 < x M j := hpos M
    let ε := min δ (x M j)
    have hε : 0 < ε := lt_min hδ hm_pos
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    let k := max K (M + 1)
    obtain ⟨t_end, ht_end, hlt_end⟩ := hinf k
    have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / ε < (K : ℝ) := hK
      have h2 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have h3 : 1 < ε * (K : ℝ) := by have := (div_lt_iff₀ hε).mp h1; linarith
      nlinarith
    have hlt_eps : x t_end j < ε := lt_trans hlt_end hk_lt
    have ht_gt : M < t_end := by omega
    let S := (Ico M t_end).filter (fun t => x (t + 1) j ≤ x t j)
    have hS : S.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hinc : ∀ n, M + n ≤ t_end → x M j ≤ x (M + n) j := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hle
          have hmem : M + n ∈ Ico M t_end := mem_Ico.mpr ⟨by omega, by omega⟩
          have hnot : ¬ (x (M + n + 1) j ≤ x (M + n) j) := by
            intro hle'
            have : M + n ∈ S := mem_filter.mpr ⟨hmem, hle'⟩
            rw [hempty] at this; simp at this
          have := ih (by omega)
          rw [show M + (n + 1) = M + n + 1 by omega]
          linarith
      have := hinc (t_end - M) (by omega)
      rw [show M + (t_end - M) = t_end by omega] at this
      linarith [min_le_right δ (x M j)]
    let r := S.max' hS
    have hr_mem : r ∈ S := max'_mem S hS
    have hr_ico : r ∈ Ico M t_end := (mem_filter.mp hr_mem).1
    have hr_dec : x (r + 1) j ≤ x r j := (mem_filter.mp hr_mem).2
    have hr_ge : M ≤ r := (mem_Ico.mp hr_ico).1
    have hr_lt : r < t_end := (mem_Ico.mp hr_ico).2
    have hr_inc : ∀ n, r + 1 + n ≤ t_end → x (r + 1) j ≤ x (r + 1 + n) j := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hle
        have hnot : ¬ (x (r + 1 + n + 1) j ≤ x (r + 1 + n) j) := by
          intro hle'
          have : r + 1 + n ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hle'⟩
          have := le_max' S _ this
          omega
        rw [show r + 1 + (n + 1) = r + 1 + n + 1 by omega]
        linarith [ih (by omega)]
    have hnext_lt : x (r + 1) j < δ := by
      have := hr_inc (t_end - (r + 1)) (by omega)
      rw [show r + 1 + (t_end - (r + 1)) = t_end by omega] at this
      linarith [min_le_left δ (x M j)]
    have hgrad_nn : 0 ≤ gradJ m y (x r) j := by
      have hform : x (r + 1) j =
          x r j * (1 - gradJ m y (x r) j / (2 * Real.sqrt (∑ i ∈ range (2 * m + 1), y i))) :=
        update_grad_form hc (inSimplex_iter hy hc hf0 r (by omega)).2 j
      have hpr : 0 < x r j := hpos r
      have h1 : 1 - gradJ m y (x r) j / (2 * Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) ≤ 1 := by
        nlinarith
      have h2 : 0 ≤ gradJ m y (x r) j / (2 * Real.sqrt (∑ i ∈ range (2 * m + 1), y i)) := by linarith
      exact (div_nonneg_iff.mp h2).resolve_right (by intro h; linarith) |>.1
    exact ⟨r, hr_ge, hgrad_nn, hnext_lt⟩
  let build : ℕ → ℕ := Nat.rec
    (hstep 1 le_rfl 1 one_pos).choose
    (fun k prev => (hstep (prev + 1) (by omega) (1 / ((k : ℝ) + 2)) (by positivity)).choose)
  have hbuild_mono : StrictMono build :=
    strictMono_nat_of_lt_succ fun k => by
      have := (hstep (build k + 1) (by omega) (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.1
      exact this
  have hbuild_ge : ∀ k, 1 ≤ build k := fun k => by
    induction k with
    | zero => exact (hstep 1 le_rfl 1 one_pos).choose_spec.1
    | succ k _ =>
      have := (hstep (build k + 1) (by omega) (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.1
      exact le_trans (by omega : 1 ≤ build k + 1) this
  have hbuild_grad : ∀ k, 0 ≤ gradJ m y (x (build k)) j := fun k => by
    cases k with
    | zero => exact (hstep 1 le_rfl 1 one_pos).choose_spec.2.1
    | succ k => exact (hstep (build k + 1) (by omega) (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.2.1
  have hbuild_lt : ∀ k, x (build k + 1) j < 1 / ((k : ℝ) + 1) := fun k => by
    cases k with
    | zero =>
      have := (hstep 1 le_rfl 1 one_pos).choose_spec.2.2
      simpa [build] using this
    | succ k =>
      have := (hstep (build k + 1) (by omega) (1 / ((k : ℝ) + 2)) (by positivity)).choose_spec.2.2
      convert this using 1; push_cast; ring
  obtain ⟨xi', τ, hτ, htend⟩ :=
    exists_limitPt_from_subseq (inSimplex_iter hy hc hf0) hbuild_mono hbuild_ge
  have hlim_xi' : IsLimitPt m x xi' := ⟨fun k => build (τ k), hbuild_mono.comp hτ, htend⟩
  have ⟨hfx', _⟩ := limitPt_feas_simplex hy hc hf0 hlim_xi'
  have hnext_zero : Tendsto (fun k => x (build (τ k) + 1) j) atTop (nhds 0) := by
    apply squeeze_zero (fun k => (hpos _).le)
      (fun k => (hbuild_lt (τ k)).le)
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hinv.comp hτ.tendsto_atTop
  have hdiff_zero : Tendsto (fun k => |x (build (τ k) + 1) j - x (build (τ k)) j|) atTop (nhds 0) := by
    apply squeeze_zero (fun k => abs_nonneg _)
      (fun k => single_le_sum (f := fun r => |x (build (τ k) + 1) r - x (build (τ k)) r|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hj)))
    exact hl1.comp (hbuild_mono.comp hτ).tendsto_atTop
  have hxj_eq : xi' j = 0 := by
    have ht1 : Tendsto (fun k => |x (build (τ k) + 1) j - x (build (τ k)) j|) atTop
        (nhds |0 - xi' j|) := (hnext_zero.sub (htend j hj)).abs
    have := tendsto_nhds_unique ht1 hdiff_zero
    simp at this; exact this
  have hgrad_xi' : 0 ≤ gradJ m y xi' j :=
    ge_of_tendsto (tendsto_gradJ hy htend hfx' hj) (Eventually.of_forall fun k => hbuild_grad (τ k))
  exact ⟨xi', hlim_xi', hxj_eq, hgrad_xi'⟩

lemma seqTendsto_isKKT {m : ℕ} {y x0 xi : ℕ → ℝ}
    (hy : ∀ i ≤ 2 * m, 0 ≤ y i) (hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hf0 : Feas m y x0) (hpos0 : ∀ j ≤ m, 0 < x0 j)
    (hl1 : Tendsto (fun t => ∑ r ∈ range (m + 1), |iter m y x0 (t + 1) r - iter m y x0 t r|)
      atTop (nhds 0))
    (hdiv0 : Tendsto (fun t => idivVec (m + 1) (iter m y x0 (t + 1)) (iter m y x0 t)) atTop (nhds 0))
    (hseq : SeqTendsto m (iter m y x0) xi) :
    IsKKT m y xi := by
  have hlim : IsLimitPt m (iter m y x0) xi := ⟨id, strictMono_id, hseq⟩
  have ⟨hfx, _⟩ := limitPt_feas_simplex hy hc hf0 hlim
  have ⟨_, hgrad_pos⟩ := limitPt_fixed_and_pos_grad hy hc hf0 hlim hdiv0
  refine ⟨hfx, hgrad_pos, fun j hj hxj0 => ?_⟩
  by_cases hsupp : ∃ l ≤ m, 0 < y (l + j)
  · obtain ⟨l, hl, hyl⟩ := hsupp
    have hpair_pos : ∀ t, 0 < iter m y x0 t j ∧ 0 < iter m y x0 t l := by
      intro t; induction t with
      | zero => exact ⟨hpos0 j hj, hpos0 l hl⟩
      | succ t ih =>
        have hft := feas_iter hy hc hf0 t
        have hstep_p : ∀ a ≤ m, ∀ b ≤ m, 0 < iter m y x0 t a → 0 < iter m y x0 t b →
            0 < y (b + a) → 0 < iter m y x0 (t + 1) a := by
          intro a ha b hb hta htb hyba
          dsimp [iter]; unfold update
          apply mul_pos (mul_pos hta (div_pos one_pos hc))
          have hterm : 0 < iter m y x0 t b * y (b + a) / autoconv m (iter m y x0 t) (b + a) :=
            div_pos (mul_pos htb hyba) (hft.2 (b + a) (by omega) hyba)
          have hle := single_le_sum (s := range (m + 1))
            (f := fun k => iter m y x0 t k * y (k + a) / autoconv m (iter m y x0 t) (k + a))
            (fun k hk => div_nonneg (mul_nonneg (hft.1 k (Nat.le_of_lt_succ (mem_range.mp hk)))
              (hy (k + a) (by have := mem_range.mp hk; omega))) (autoconv_nonneg hft.1 _))
            (mem_range.mpr (Nat.lt_succ_of_le hb))
          linarith only [hterm, hle]
        exact ⟨hstep_p j hj l hl ih.1 ih.2 hyl, hstep_p l hl j hj ih.2 ih.1 (by rwa [add_comm])⟩
    have hall_pos : ∀ t, 0 < iter m y x0 t j := fun t => (hpair_pos t).1
    have hinf : ∀ k : ℕ, ∃ t ≥ k, iter m y x0 t j < 1 / ((k : ℝ) + 1) := by
      intro k
      have hev := (hseq j hj).eventually (Iio_mem_nhds (show xi j < 1 / ((k : ℝ) + 1) by
        rw [hxj0]; positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      exact ⟨max N k, le_max_right _ _, hN _ (le_max_left _ _)⟩
    obtain ⟨xi', hlim', _, hgnn⟩ := boundary_limitPt_clause hy hc hf0 hl1 hdiv0 hj hinf hall_pos
    have heq : ∀ r ≤ m, xi' r = xi r := by
      intro r hr
      obtain ⟨φ, hφ, htend'⟩ := hlim'
      exact tendsto_nhds_unique (htend' r hr) ((hseq r hr).comp hφ.tendsto_atTop)
    have hgeq : gradJ m y xi' j = gradJ m y xi j := by
      unfold gradJ; congr 1; apply sum_congr rfl; intro l hl
      rw [heq l (by have := mem_range.mp hl; omega), autoconv_ext heq]
    linarith
  · push Not at hsupp
    unfold gradJ
    have hsum_eq : ∑ l ∈ range (m + 1), (-xi l * (y (l + j) / autoconv m xi (l + j)) + xi l) =
        ∑ l ∈ range (m + 1), xi l := by
      apply sum_congr rfl; intro l hl
      have hlm : l ≤ m := by have := mem_range.mp hl; omega
      have : y (l + j) = 0 := le_antisymm (hsupp l hlm) (hy _ (by omega))
      simp [this]
    rw [hsum_eq]
    exact mul_nonneg (by norm_num) (sum_nonneg fun l hl => hfx.1 l (by have := mem_range.mp hl; omega))

/-! ## Section 7: First and second partial derivatives and Hessian positivity (Section 4.3) -/

lemma hasDerivAt_autoconv_update {m : ℕ} (x : ℕ → ℝ) {j : ℕ} (hj : j ≤ m) (k : ℕ) :
    HasDerivAt (fun t => autoconv m (Function.update x j t) k)
      (2 * (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0)) (x j) := by
  have hd : ∀ a ∈ range (m + 1), ∀ b ∈ range (m + 1),
      HasDerivAt (fun t => if a + b = k then
          Function.update x j t a * Function.update x j t b else 0)
        (if a + b = k then
          (if a = j then x b else 0) + (if b = j then x a else 0) else 0) (x j) := by
    intro a _ b _
    by_cases hab : a + b = k
    · simp only [if_pos hab]
      by_cases ha : a = j
      · by_cases hb : b = j
        · rw [ha, hb]
          simp only [Function.update_self, ite_true]
          exact ((hasDerivAt_id (x j)).mul (hasDerivAt_id (x j))).congr_deriv (by simp only [id_eq]; ring)
        · rw [ha]
          simp only [Function.update_self, Function.update_of_ne hb, ite_true, if_neg hb, add_zero]
          exact ((hasDerivAt_id (x j)).mul_const (x b)).congr_deriv (by ring)
      · by_cases hb : b = j
        · rw [hb]
          simp only [Function.update_of_ne ha, Function.update_self, if_neg ha, ite_true, zero_add]
          exact ((hasDerivAt_id (x j)).const_mul (x a)).congr_deriv (by ring)
        · simp only [Function.update_of_ne ha, Function.update_of_ne hb, if_neg ha, if_neg hb, add_zero]
          exact hasDerivAt_const _ _
    · simp only [if_neg hab]
      exact hasDerivAt_const _ _
  have hsum := HasDerivAt.fun_sum (u := range (m + 1)) fun a ha =>
    HasDerivAt.fun_sum (u := range (m + 1)) fun b hb => hd a ha b hb
  have hsum' : HasDerivAt (fun t => autoconv m (Function.update x j t) k) _ (x j) := hsum
  refine hsum'.congr_deriv ?_
  have h1 : ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
      (if a + b = k then if a = j then x b else 0 else 0) =
      if j ≤ k ∧ k - j ≤ m then x (k - j) else 0 := by
    rw [sum_eq_single j]
    · by_cases hk : j ≤ k ∧ k - j ≤ m
      · rw [if_pos hk, sum_eq_single (k - j)]
        · simp only [show j + (k - j) = k by omega, ite_true]
        · intro b _ hb; simp only [show ¬ (j + b = k) by omega, ite_false]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      · rw [if_neg hk]
        apply sum_eq_zero; intro b hb
        have hne : j + b ≠ k := by have := mem_range.mp hb; omega
        simp [hne]
    · intro a _ ha; apply sum_eq_zero; intro b _; split_ifs <;> simp_all
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have h2 : ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1),
      (if a + b = k then if b = j then x a else 0 else 0) =
      if j ≤ k ∧ k - j ≤ m then x (k - j) else 0 := by
    rw [sum_comm]
    rw [sum_eq_single j]
    · by_cases hk : j ≤ k ∧ k - j ≤ m
      · rw [if_pos hk, sum_eq_single (k - j)]
        · simp only [show (k - j) + j = k by omega, ite_true]
        · intro a _ ha; simp only [show ¬ (a + j = k) by omega, ite_false]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      · rw [if_neg hk]
        apply sum_eq_zero; intro a ha
        have hne : a + j ≠ k := by have := mem_range.mp ha; omega
        simp [hne]
    · intro b _ hb; apply sum_eq_zero; intro a _; split_ifs <;> simp_all
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have hsplit : ∀ a b, (if a + b = k then (if a = j then x b else 0) + (if b = j then x a else 0) else 0) =
      (if a + b = k then if a = j then x b else 0 else 0) +
      (if a + b = k then if b = j then x a else 0 else 0) := by
    intro a b; split_ifs <;> ring
  simp_rw [hsplit, sum_add_distrib]
  rw [h1, h2]; ring

lemma hasDerivAt_obj_update {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ k ≤ 2 * m, 0 ≤ y k)
    (hf : Feas m y x) {j : ℕ} (hj : j ≤ m) :
    HasDerivAt (fun t => obj m y (Function.update x j t)) (gradJ m y x j) (x j) := by
  have hd : ∀ k ∈ range (2 * m + 1),
      HasDerivAt (fun t => idivTerm (y k) (autoconv m (Function.update x j t) k))
        (2 * (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0) * (1 - y k / autoconv m x k)) (x j) := by
    intro k hk
    have hd_ac := hasDerivAt_autoconv_update x hj k
    have hupd : Function.update x j (x j) = x := Function.update_eq_self j x
    rcases eq_or_lt_of_le (hy k (by have := mem_range.mp hk; omega)) with hy0 | hyp
    · simp only [idivTerm, ← hy0, zero_mul, zero_add, zero_div, sub_zero, mul_one]
      exact hd_ac
    · have hp : 0 < autoconv m x k := hf.2 k (mem_range.mp hk) hyp
      have hd_ac' : HasDerivAt (fun t => autoconv m (Function.update x j t) k)
          (2 * (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0)) (x j) := hd_ac
      have hd_div : HasDerivAt (fun t => y k / autoconv m (Function.update x j t) k)
          (-(y k * (2 * (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0))) / (autoconv m x k) ^ 2) (x j) :=
        ((hasDerivAt_const (x j) (y k)).div hd_ac' (by rw [hupd]; exact hp.ne')).congr_deriv
          (by rw [hupd]; ring)
      have hd_log : HasDerivAt (fun t => y k * Real.log (y k / autoconv m (Function.update x j t) k))
          (y k * (-(2 * (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0)) / autoconv m x k)) (x j) := by
        have hpos : y k / autoconv m (Function.update x j (x j)) k ≠ 0 := by
          rw [hupd]; exact (div_pos hyp hp).ne'
        exact ((hd_div.log hpos).const_mul (y k)).congr_deriv
          (by rw [hupd]; field_simp [hyp.ne', hp.ne'])
      exact ((hd_log.sub_const (y k)).add hd_ac').congr_deriv (by ring)
  have hsum := HasDerivAt.fun_sum (u := range (2 * m + 1)) hd
  have hsum' : HasDerivAt (fun t => obj m y (Function.update x j t)) _ (x j) := hsum
  refine hsum'.congr_deriv ?_
  unfold gradJ
  rw [mul_sum]
  calc ∑ k ∈ range (2 * m + 1),
        (2 * if j ≤ k ∧ k - j ≤ m then x (k - j) else 0) * (1 - y k / autoconv m x k)
      = ∑ k ∈ Icc j (j + m), 2 * x (k - j) * (1 - y k / autoconv m x k) := by
        have hsub : Icc j (j + m) ⊆ range (2 * m + 1) := by
          intro k hk; simp only [mem_Icc] at hk; exact mem_range.mpr (by omega)
        rw [← sum_subset hsub]
        · apply sum_congr rfl; intro k hk
          simp only [mem_Icc] at hk; rw [if_pos (by omega)]
        · intro k _ hk
          simp only [mem_Icc, not_and_or, not_le] at hk
          have hneg : ¬ (j ≤ k ∧ k - j ≤ m) := by omega
          rw [if_neg hneg]; simp
    _ = ∑ l ∈ range (m + 1), 2 * (-x l * (y (l + j) / autoconv m x (l + j)) + x l) := by
        refine (sum_nbij (fun l => l + j) ?_ ?_ ?_ ?_).symm
        · intro l hl; simp only [mem_range] at hl; simp only [mem_Icc]; omega
        · intro l1 _ l2 _ h; dsimp only at h; omega
        · intro k hk; simp only [mem_coe, mem_Icc] at hk
          exact ⟨k - j, mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro l _; simp only [Nat.add_sub_cancel]; ring

lemma hasDerivAt_gradJ_update {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ k ≤ 2 * m, 0 ≤ y k)
    (hf : Feas m y x) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    HasDerivAt (fun t => gradJ m y (Function.update x i t) j) (hessH m y x i j) (x i) := by
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hd : ∀ l ∈ range (m + 1),
      HasDerivAt (fun t => -Function.update x i t l *
          (y (l + j) / autoconv m (Function.update x i t) (l + j)) + Function.update x i t l)
        ((if l = i then 1 - y (i + j) / autoconv m x (i + j) else 0) +
         2 * (y (l + j) / (autoconv m x (l + j)) ^ 2) * x l *
           (if i ≤ l + j ∧ l + j - i ≤ m then x (l + j - i) else 0)) (x i) := by
    intro l hl
    have hlm : l ≤ m := by have := mem_range.mp hl; omega
    have hd_xl : HasDerivAt (fun t => Function.update x i t l) (if l = i then 1 else 0) (x i) := by
      by_cases hli : l = i
      · subst hli; simp only [Function.update_self, ite_true]; exact hasDerivAt_id _
      · simp only [Function.update_of_ne hli, if_neg hli]; exact hasDerivAt_const _ _
    rcases eq_or_lt_of_le (hy (l + j) (by omega)) with hy0 | hyp
    · simp only [← hy0, zero_div, mul_zero, zero_add, zero_mul, add_zero]
      have : (fun t => -Function.update x i t l * 0 + Function.update x i t l) =
          (fun t => Function.update x i t l) := by ext t; ring
      refine hd_xl.congr_deriv ?_
      by_cases hli : l = i
      · subst hli; simp [← hy0]
      · simp [hli]
    · have hp : 0 < autoconv m x (l + j) := hf.2 (l + j) (by omega) hyp
      have hd_ac := hasDerivAt_autoconv_update x hi (l + j)
      have hd_q : HasDerivAt (fun t => y (l + j) / autoconv m (Function.update x i t) (l + j))
          (-(y (l + j) * (2 * (if i ≤ l + j ∧ l + j - i ≤ m then x (l + j - i) else 0))) /
            (autoconv m x (l + j)) ^ 2) (x i) := by
        exact ((hasDerivAt_const (x i) (y (l + j))).div hd_ac (by rw [hupd]; exact hp.ne')).congr_deriv (by rw [hupd]; ring)
      refine ((hd_xl.neg.mul hd_q).add hd_xl).congr_deriv ?_
      rw [hupd]
      by_cases hli : l = i
      · rw [hli]; simp only [ite_true, neg_mul, one_mul, Pi.neg_apply, Function.update_self]; ring
      · simp only [if_neg hli, neg_zero, zero_mul, zero_add, add_zero, Pi.neg_apply, Function.update_of_ne hli]; ring
  have hsum := (HasDerivAt.fun_sum (u := range (m + 1)) hd).const_mul (2 : ℝ)
  have hsum' : HasDerivAt (fun t => gradJ m y (Function.update x i t) j) _ (x i) := hsum
  refine hsum'.congr_deriv ?_
  unfold hessH hessP
  rw [sum_add_distrib, mul_add]
  have h1 : 2 * ∑ l ∈ range (m + 1), (if l = i then 1 - y (i + j) / autoconv m x (i + j) else 0) =
      2 * (1 - y (i + j) / autoconv m x (i + j)) := by
    rw [sum_eq_single i]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  have h2 : 2 * ∑ l ∈ range (m + 1), 2 * (y (l + j) / (autoconv m x (l + j)) ^ 2) * x l *
        (if i ≤ l + j ∧ l + j - i ≤ m then x (l + j - i) else 0) =
      4 * ∑ k ∈ range (2 * m + 1), (y k / (autoconv m x k) ^ 2) *
        (if i ≤ k ∧ k - i ≤ m then x (k - i) else 0) *
        (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0) := by
    rw [mul_sum, mul_sum]
    calc ∑ l ∈ range (m + 1), 2 * (2 * (y (l + j) / (autoconv m x (l + j)) ^ 2) * x l *
            (if i ≤ l + j ∧ l + j - i ≤ m then x (l + j - i) else 0))
        = ∑ k ∈ Icc j (j + m), 4 * (y k / (autoconv m x k) ^ 2 *
            (if i ≤ k ∧ k - i ≤ m then x (k - i) else 0) *
            (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0)) := by
          refine sum_nbij (fun l => l + j) ?_ ?_ ?_ ?_
          · intro l hl; simp only [mem_range] at hl; simp only [mem_Icc]; omega
          · intro l1 _ l2 _ h; dsimp only at h; omega
          · intro k hk; simp only [mem_coe, mem_Icc] at hk
            exact ⟨k - j, mem_range.mpr (by omega), by dsimp only; omega⟩
          · intro l hl
            have hlm : l ≤ m := Nat.le_of_lt_succ (mem_range.mp hl)
            have hcond : j ≤ l + j ∧ l + j - j ≤ m := by omega
            have hsub : l + j - j = l := Nat.add_sub_cancel l j
            rw [if_pos hcond, hsub]; ring
      _ = ∑ k ∈ range (2 * m + 1), 4 * (y k / (autoconv m x k) ^ 2 *
            (if i ≤ k ∧ k - i ≤ m then x (k - i) else 0) *
            (if j ≤ k ∧ k - j ≤ m then x (k - j) else 0)) := by
          apply sum_subset (fun k hk => by simp only [mem_Icc] at hk; exact mem_range.mpr (by omega))
          intro k _ hk
          simp only [mem_Icc, not_and_or, not_le] at hk
          have hneg : ¬ (j ≤ k ∧ k - j ≤ m) := by omega
          rw [if_neg hneg]; simp
  rw [h1, h2]; ring

lemma hessP_posDef {m : ℕ} {y x : ℕ → ℝ} (hy : ∀ k ≤ 2 * m, 0 ≤ y k) (hf : Feas m y x)
    (hsup : (0 < x 0 ∧ ∀ k ≤ m, 0 < y k) ∨ (0 < x m ∧ ∀ k, m ≤ k ∧ k ≤ 2 * m → 0 < y k))
    (v : ℕ → ℝ) (hv : ∃ i ≤ m, v i ≠ 0) :
    0 < ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), v i * hessP m y x i j * v j := by
  let ξ : ℕ → ℕ → ℝ := fun k i => if i ≤ k ∧ k - i ≤ m then x (k - i) else 0
  have hquad : ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), v i * hessP m y x i j * v j =
      4 * ∑ k ∈ range (2 * m + 1), (y k / (autoconv m x k) ^ 2) *
        (∑ i ∈ range (m + 1), v i * ξ k i) ^ 2 := by
    calc ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), v i * hessP m y x i j * v j
        = ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), ∑ k ∈ range (2 * m + 1),
            4 * (y k / (autoconv m x k) ^ 2) * ((v i * ξ k i) * (v j * ξ k j)) := by
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
          unfold hessP
          calc v i * (4 * ∑ k ∈ range (2 * m + 1), y k / autoconv m x k ^ 2 * ξ k i * ξ k j) * v j
              = (4 * v i * v j) * ∑ k ∈ range (2 * m + 1), y k / autoconv m x k ^ 2 * ξ k i * ξ k j := by ring
            _ = ∑ k ∈ range (2 * m + 1), (4 * v i * v j) * (y k / autoconv m x k ^ 2 * ξ k i * ξ k j) := mul_sum .. 
            _ = ∑ k ∈ range (2 * m + 1), 4 * (y k / autoconv m x k ^ 2) * (v i * ξ k i * (v j * ξ k j)) := by
                apply sum_congr rfl; intro k _; ring
      _ = ∑ k ∈ range (2 * m + 1), ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1),
            4 * (y k / (autoconv m x k) ^ 2) * ((v i * ξ k i) * (v j * ξ k j)) := by
          calc ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), ∑ k ∈ range (2 * m + 1), _
              = ∑ i ∈ range (m + 1), ∑ k ∈ range (2 * m + 1), ∑ j ∈ range (m + 1), _ :=
                sum_congr rfl fun _ _ => sum_comm
            _ = ∑ k ∈ range (2 * m + 1), ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), _ := sum_comm
      _ = 4 * ∑ k ∈ range (2 * m + 1), (y k / (autoconv m x k) ^ 2) *
            (∑ i ∈ range (m + 1), v i * ξ k i) ^ 2 := by
          rw [mul_sum]
          apply sum_congr rfl; intro k _
          have hr : (∑ i ∈ range (m + 1), v i * ξ k i) ^ 2 =
              ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), (v i * ξ k i) * (v j * ξ k j) := by
            rw [sq, sum_mul_sum]
          rw [hr, mul_sum, mul_sum]
          apply sum_congr rfl; intro i _; rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro j _; ring
  rw [hquad]
  have hnn : ∀ k ∈ range (2 * m + 1),
      0 ≤ (y k / (autoconv m x k) ^ 2) * (∑ i ∈ range (m + 1), v i * ξ k i) ^ 2 :=
    fun k hk => mul_nonneg (div_nonneg (hy k (by have := mem_range.mp hk; omega)) (sq_nonneg _)) (sq_nonneg _)
  suffices hne : ∑ k ∈ range (2 * m + 1),
      (y k / (autoconv m x k) ^ 2) * (∑ i ∈ range (m + 1), v i * ξ k i) ^ 2 ≠ 0 by
    have := sum_nonneg hnn; positivity
  intro hzero
  have hterm0 := (sum_eq_zero_iff_of_nonneg hnn).mp hzero
  obtain ⟨i0, hi0, hvi0⟩ := hv
  rcases hsup with ⟨hx0, hylow⟩ | ⟨hxm, hyhigh⟩
  · have hvan : ∀ k ≤ m, v k = 0 := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hkm
        have hyp : 0 < y k := hylow k hkm
        have hc_pos : 0 < y k / (autoconv m x k) ^ 2 :=
          div_pos hyp (pow_pos (hf.2 k (by omega) hyp) 2)
        have hsq0 := (mul_eq_zero.mp (hterm0 k (mem_range.mpr (by omega)))).resolve_left hc_pos.ne'
        have hlin0 : ∑ i ∈ range (m + 1), v i * ξ k i = 0 := sq_eq_zero_iff.mp hsq0
        rw [sum_eq_single k] at hlin0
        · simp only [ξ, show k ≤ k ∧ k - k ≤ m by omega, Nat.sub_self] at hlin0
          exact (mul_eq_zero.mp hlin0).resolve_right hx0.ne'
        · intro i _ hik
          by_cases hle : i ≤ k
          · rw [ih i (lt_of_le_of_ne hle hik) (by omega), zero_mul]
          · simp [ξ, hle]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
    exact hvi0 (hvan i0 hi0)
  · have hvan : ∀ d ≤ m, v (m - d) = 0 := by
      intro d; induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hdm
        let k := 2 * m - d
        have hyp : 0 < y k := hyhigh k ⟨by omega, by omega⟩
        have hc_pos : 0 < y k / (autoconv m x k) ^ 2 :=
          div_pos hyp (pow_pos (hf.2 k (by omega) hyp) 2)
        have hsq0 := (mul_eq_zero.mp (hterm0 k (mem_range.mpr (by omega)))).resolve_left hc_pos.ne'
        have hlin0 : ∑ i ∈ range (m + 1), v i * ξ k i = 0 := sq_eq_zero_iff.mp hsq0
        rw [sum_eq_single (m - d)] at hlin0
        · simp only [ξ, show m - d ≤ k ∧ k - (m - d) ≤ m by omega,
            show k - (m - d) = m by omega] at hlin0
          simp only [true_and, show m ≤ m from le_rfl, ite_true] at hlin0
          exact (mul_eq_zero.mp hlin0).resolve_right hxm.ne'
        · intro i hi hne'
          have him : i ≤ m := by have := mem_range.mp hi; omega
          by_cases hlt : m - d < i
          · have : v i = v (m - (m - i)) := by congr 1; omega
            rw [this, ih (m - i) (by omega) (by omega), zero_mul]
          · simp only [ξ, show ¬ (i ≤ k ∧ k - i ≤ m) by omega, ite_false, mul_zero]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
    have := hvan (m - i0) (by omega)
    rw [show m - (m - i0) = i0 by omega] at this
    exact hvi0 this

lemma isMin_isKKT {m : ℕ} {y xs : ℕ → ℝ} (hy : ∀ i ≤ 2 * m, 0 ≤ y i)
    (_hc : 0 < Real.sqrt (∑ i ∈ range (2 * m + 1), y i))
    (hfs : Feas m y xs) (hmin : ∀ x, Feas m y x → obj m y xs ≤ obj m y x) :
    IsKKT m y xs := by
  have hfeas_upd : ∀ j ≤ m, ∀ t : ℝ, 0 < t → Feas m y (Function.update xs j t) := by
    intro j hj t ht
    refine ⟨fun k hk => ?_, fun i hi hyp => ?_⟩
    · by_cases hkj : k = j
      · subst hkj; simp [ht.le]
      · simp [hkj, hfs.1 k hk]
    · have hac := hfs.2 i hi hyp
      by_cases htj : xs j ≤ t
      · have hle : autoconv m xs i ≤ autoconv m (Function.update xs j t) i := by
          unfold autoconv
          apply sum_le_sum; intro a ha; apply sum_le_sum; intro b hb
          split_ifs
          · apply mul_le_mul
            · by_cases ha' : a = j <;> simp [ha', htj]
            · by_cases hb' : b = j <;> simp [hb', htj]
            · exact hfs.1 b (by have := mem_range.mp hb; omega)
            · by_cases ha' : a = j
              · simp [ha', ht.le]
              · simp [ha', hfs.1 a (by have := mem_range.mp ha; omega)]
          · exact le_rfl
        linarith
      · have hxjp : 0 < xs j := lt_trans ht (not_le.mp htj)
        let α := t / xs j
        have hαp : 0 < α := div_pos ht hxjp
        have hαle : α ≤ 1 := (div_le_one hxjp).mpr (not_le.mp htj).le
        have hle : α ^ 2 * autoconv m xs i ≤ autoconv m (Function.update xs j t) i := by
          unfold autoconv; rw [mul_sum]; apply sum_le_sum; intro a ha
          rw [mul_sum]; apply sum_le_sum; intro b hb
          split_ifs
          · have h1 : α * xs a ≤ Function.update xs j t a := by
              by_cases ha' : a = j
              · subst ha'; simp [α, div_mul_cancel₀ _ hxjp.ne']
              · simp [ha']; nlinarith [hfs.1 a (by have := mem_range.mp ha; omega)]
            have h2 : α * xs b ≤ Function.update xs j t b := by
              by_cases hb' : b = j
              · subst hb'; simp [α, div_mul_cancel₀ _ hxjp.ne']
              · simp [hb']; nlinarith [hfs.1 b (by have := mem_range.mp hb; omega)]
            calc α ^ 2 * (xs a * xs b) = (α * xs a) * (α * xs b) := by ring
              _ ≤ Function.update xs j t a * Function.update xs j t b :=
                mul_le_mul h1 h2 (mul_nonneg hαp.le (hfs.1 b (by have := mem_range.mp hb; omega)))
                  (by by_cases ha' : a = j <;> simp [ha', ht.le, hfs.1 a (by have := mem_range.mp ha; omega)])
          · simp
        exact lt_of_lt_of_le (mul_pos (pow_pos hαp 2) hac) hle
  refine ⟨hfs, ?_, ?_⟩
  · intro j hj hpos
    have hd := hasDerivAt_obj_update hy hfs hj
    have hloc : IsLocalMin (fun t => obj m y (Function.update xs j t)) (xs j) := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      have hupd := Function.update_eq_self j xs
      change obj m y (Function.update xs j (xs j)) ≤ obj m y (Function.update xs j t)
      rw [hupd]; exact hmin _ (hfeas_upd j hj t ht)
    exact hloc.hasDerivAt_eq_zero hd
  · intro j hj h0
    have hd := hasDerivAt_obj_update hy hfs hj
    rw [h0] at hd
    have hd_within : HasDerivWithinAt (fun t => obj m y (Function.update xs j t))
        (gradJ m y xs j) (Set.Ici 0) 0 := hd.hasDerivWithinAt
    by_contra hneg
    push Not at hneg
    have htend : Tendsto (fun t : ℝ => (obj m y (Function.update xs j t) - obj m y xs) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (gradJ m y xs j)) := by
      have h1 := hd.tendsto_slope_zero_right
      refine h1.congr fun t => ?_
      have hupd : Function.update xs j 0 = xs := by rw [← h0]; exact Function.update_eq_self j xs
      simp [smul_eq_mul, hupd, div_eq_inv_mul]
    have hev := htend.eventually (Iio_mem_nhds hneg)
    have hmem : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and hmem).exists
    have hle := hmin _ (hfeas_upd j hj t ht_pos)
    have : 0 ≤ (obj m y (Function.update xs j t) - obj m y xs) / t :=
      div_nonneg (sub_nonneg.mpr hle) ht_pos.le
    linarith

/-! ## Section 8: Example 2.6 and Remark 4.2 (m = 1 exact solution) -/

lemma m_eq_one_exact (y : ℕ → ℝ) (hy : ∀ i ≤ 2, 0 ≤ y i) (hpos : 0 < y 0 + y 1 + y 2) :
    let c := Real.sqrt (y 0 + y 1 + y 2)
    let xs : ℕ → ℝ := fun j => if j = 0 then (2 * y 0 + y 1) / (2 * c)
      else if j = 1 then (2 * y 2 + y 1) / (2 * c) else 0
    Feas 1 y xs ∧
    (∀ x, Feas 1 y x → obj 1 y xs ≤ obj 1 y x) ∧
    (∀ x, Feas 1 y x → obj 1 y x = obj 1 y xs → x 0 = xs 0 ∧ x 1 = xs 1) ∧
    ((∃ x, (∀ j ≤ 1, 0 ≤ x j) ∧ ∀ i ≤ 2, autoconv 1 x i = y i) ↔ y 1 ^ 2 = 4 * y 0 * y 2) ∧
    (∀ x0, 0 < x0 0 → 0 < x0 1 → update 1 y x0 0 = xs 0 ∧ update 1 y x0 1 = xs 1) := by
  intro c xs
  have hc : 0 < c := Real.sqrt_pos.mpr hpos
  have hcsq : c ^ 2 = y 0 + y 1 + y 2 := Real.sq_sqrt hpos.le
  have hsum_y : ∑ i ∈ range 3, y i = y 0 + y 1 + y 2 := by
    simp [Finset.sum_range_succ]
  have hy0 := hy 0 (by omega)
  have hy1 := hy 1 (by omega)
  have hy2 := hy 2 (by omega)
  have hac1 : ∀ x : ℕ → ℝ, autoconv 1 x 0 = x 0 ^ 2 ∧
      autoconv 1 x 1 = 2 * x 0 * x 1 ∧ autoconv 1 x 2 = x 1 ^ 2 := by
    intro x; refine ⟨?_, ?_, ?_⟩ <;> (simp [autoconv, Finset.sum_range_succ]; try ring)
  have hxs0_eq : xs 0 = (2 * y 0 + y 1) / (2 * c) := by simp [xs]
  have hxs1_eq : xs 1 = (2 * y 2 + y 1) / (2 * c) := by simp [xs]
  have hxs_nn : ∀ j ≤ 1, 0 ≤ xs j := by
    intro j hj; interval_cases j
    · rw [hxs0_eq]; exact div_nonneg (by linarith) (by linarith)
    · rw [hxs1_eq]; exact div_nonneg (by linarith) (by linarith)
  have hxs_feas : Feas 1 y xs := by
    refine ⟨hxs_nn, fun i hi hyp => ?_⟩
    have ⟨h0, h1, h2⟩ := hac1 xs
    interval_cases i
    · rw [h0, hxs0_eq]; exact pow_pos (div_pos (by linarith) (by linarith)) 2
    · rw [h1, hxs0_eq, hxs1_eq]
      exact mul_pos (mul_pos (by norm_num) (div_pos (by linarith) (by linarith)))
        (div_pos (by linarith) (by linarith))
    · rw [h2, hxs1_eq]; exact pow_pos (div_pos (by linarith) (by linarith)) 2
  have hxs_sum : xs 0 + xs 1 = c := by
    rw [hxs0_eq, hxs1_eq]; field_simp; linarith
  have hxs_dom_all : ∀ x, Feas 1 y x → (0 < 2 * y 0 + y 1 → 0 < x 0) ∧ (0 < 2 * y 2 + y 1 → 0 < x 1) := by
    intro x hx
    have ⟨h0, h1, h2⟩ := hac1 x
    constructor
    · intro hp
      by_contra hx0; have hx0' : x 0 = 0 := le_antisymm (not_lt.mp hx0) (hx.1 0 (by omega))
      by_cases hy0p : 0 < y 0
      · have := hx.2 0 (by omega) hy0p; rw [h0, hx0'] at this; simp at this
      · have hy1p : 0 < y 1 := by linarith
        have := hx.2 1 (by omega) hy1p; rw [h1, hx0'] at this; simp at this
    · intro hp
      by_contra hx1; have hx1' : x 1 = 0 := le_antisymm (not_lt.mp hx1) (hx.1 1 (by omega))
      by_cases hy2p : 0 < y 2
      · have := hx.2 2 (by omega) hy2p; rw [h2, hx1'] at this; simp at this
      · have hy1p : 0 < y 1 := by linarith
        have := hx.2 1 (by omega) hy1p; rw [h1, hx1'] at this; simp at this
  have hdiff_id : ∀ x, Feas 1 y x →
      obj 1 y x - obj 1 y xs =
        2 * c * (idivTerm (xs 0) (x 0) + idivTerm (xs 1) (x 1)) +
        (x 0 + x 1 - c) ^ 2 := by
    intro x hx
    have ⟨hx0_ac, hx1_ac, hx2_ac⟩ := hac1 x
    have ⟨hs0_ac, hs1_ac, hs2_ac⟩ := hac1 xs
    have ⟨hd0, hd1⟩ := hxs_dom_all x hx
    have hlog_part :
        (y 0 * Real.log (y 0 / x 0 ^ 2) + y 1 * Real.log (y 1 / (2 * x 0 * x 1)) +
          y 2 * Real.log (y 2 / x 1 ^ 2)) -
        (y 0 * Real.log (y 0 / xs 0 ^ 2) + y 1 * Real.log (y 1 / (2 * xs 0 * xs 1)) +
          y 2 * Real.log (y 2 / xs 1 ^ 2)) =
        (2 * y 0 + y 1) * Real.log (xs 0 / x 0) + (2 * y 2 + y 1) * Real.log (xs 1 / x 1) := by
      have hL0 : y 0 * Real.log (y 0 / x 0 ^ 2) - y 0 * Real.log (y 0 / xs 0 ^ 2) =
          2 * y 0 * Real.log (xs 0 / x 0) := by
        rcases eq_or_lt_of_le hy0 with h0 | hp
        · simp [← h0]
        · have hx0p := hd0 (by linarith)
          have hs0p : 0 < xs 0 := by rw [hxs0_eq]; exact div_pos (by linarith) (by linarith)
          rw [← mul_sub, ← Real.log_div (div_pos hp (pow_pos hx0p 2)).ne'
            (div_pos hp (pow_pos hs0p 2)).ne']
          have : y 0 / x 0 ^ 2 / (y 0 / xs 0 ^ 2) = (xs 0 / x 0) ^ 2 := by field_simp
          rw [this, Real.log_pow]; ring
      have hL2 : y 2 * Real.log (y 2 / x 1 ^ 2) - y 2 * Real.log (y 2 / xs 1 ^ 2) =
          2 * y 2 * Real.log (xs 1 / x 1) := by
        rcases eq_or_lt_of_le hy2 with h0 | hp
        · simp [← h0]
        · have hx1p := hd1 (by linarith)
          have hs1p : 0 < xs 1 := by rw [hxs1_eq]; exact div_pos (by linarith) (by linarith)
          rw [← mul_sub, ← Real.log_div (div_pos hp (pow_pos hx1p 2)).ne'
            (div_pos hp (pow_pos hs1p 2)).ne']
          have : y 2 / x 1 ^ 2 / (y 2 / xs 1 ^ 2) = (xs 1 / x 1) ^ 2 := by field_simp
          rw [this, Real.log_pow]; ring
      have hL1 : y 1 * Real.log (y 1 / (2 * x 0 * x 1)) -
          y 1 * Real.log (y 1 / (2 * xs 0 * xs 1)) =
          y 1 * Real.log (xs 0 / x 0) + y 1 * Real.log (xs 1 / x 1) := by
        rcases eq_or_lt_of_le hy1 with h0 | hp
        · simp [← h0]
        · have hx0p := hd0 (by linarith)
          have hx1p := hd1 (by linarith)
          have hs0p : 0 < xs 0 := by rw [hxs0_eq]; exact div_pos (by linarith) (by linarith)
          have hs1p : 0 < xs 1 := by rw [hxs1_eq]; exact div_pos (by linarith) (by linarith)
          rw [← mul_sub, ← Real.log_div (div_pos hp (by positivity)).ne'
            (div_pos hp (by positivity)).ne', ← mul_add,
            ← Real.log_mul (div_pos hs0p hx0p).ne' (div_pos hs1p hx1p).ne']
          congr 2; field_simp
      linarith
    have hcoeff0 : 2 * c * xs 0 = 2 * y 0 + y 1 := by rw [hxs0_eq]; field_simp
    have hcoeff1 : 2 * c * xs 1 = 2 * y 2 + y 1 := by rw [hxs1_eq]; field_simp
    simp only [obj, idivVec, idivTerm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hx0_ac, hx1_ac, hx2_ac, hs0_ac, hs1_ac, hs2_ac]
    have hlhs :
        (y 0 * Real.log (y 0 / x 0 ^ 2) - y 0 + x 0 ^ 2 +
          (y 1 * Real.log (y 1 / (2 * x 0 * x 1)) - y 1 + 2 * x 0 * x 1) +
          (y 2 * Real.log (y 2 / x 1 ^ 2) - y 2 + x 1 ^ 2)) -
        (y 0 * Real.log (y 0 / xs 0 ^ 2) - y 0 + xs 0 ^ 2 +
          (y 1 * Real.log (y 1 / (2 * xs 0 * xs 1)) - y 1 + 2 * xs 0 * xs 1) +
          (y 2 * Real.log (y 2 / xs 1 ^ 2) - y 2 + xs 1 ^ 2)) =
        (2 * y 0 + y 1) * Real.log (xs 0 / x 0) + (2 * y 2 + y 1) * Real.log (xs 1 / x 1) +
          (x 0 + x 1) ^ 2 - (xs 0 + xs 1) ^ 2 := by
      linarith
    rw [hlhs, hxs_sum, ← hcoeff0, ← hcoeff1]
    have hsq : (x 0 + x 1 - c) ^ 2 = (x 0 + x 1) ^ 2 - 2 * c * (x 0 + x 1) + c ^ 2 := by ring
    rw [hsq, ← hxs_sum]; ring
  have hdom_xs_x : ∀ x, Feas 1 y x → (0 < xs 0 → 0 < x 0) ∧ (0 < xs 1 → 0 < x 1) := by
    intro x hx
    have ⟨hd0, hd1⟩ := hxs_dom_all x hx
    exact ⟨fun hp => hd0 (by rw [hxs0_eq] at hp; exact (div_pos_iff_of_pos_right (by linarith)).mp hp),
           fun hp => hd1 (by rw [hxs1_eq] at hp; exact (div_pos_iff_of_pos_right (by linarith)).mp hp)⟩
  refine ⟨hxs_feas, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have ⟨hd0, hd1⟩ := hdom_xs_x x hx
    have h0 := idivTerm_nonneg (hxs_nn 0 (by omega)) (hx.1 0 (by omega)) hd0
    have h1 := idivTerm_nonneg (hxs_nn 1 (by omega)) (hx.1 1 (by omega)) hd1
    have := hdiff_id x hx
    nlinarith [sq_nonneg (x 0 + x 1 - c)]
  · intro x hx heq
    have ⟨hd0, hd1⟩ := hdom_xs_x x hx
    have h0 := idivTerm_nonneg (hxs_nn 0 (by omega)) (hx.1 0 (by omega)) hd0
    have h1 := idivTerm_nonneg (hxs_nn 1 (by omega)) (hx.1 1 (by omega)) hd1
    have h := hdiff_id x hx
    rw [heq, sub_self] at h
    have ht0 : idivTerm (xs 0) (x 0) = 0 := by nlinarith [sq_nonneg (x 0 + x 1 - c)]
    have ht1 : idivTerm (xs 1) (x 1) = 0 := by nlinarith [sq_nonneg (x 0 + x 1 - c)]
    exact ⟨((idivTerm_eq_zero_iff (hxs_nn 0 (by omega)) (hx.1 0 (by omega)) hd0).mp ht0).symm,
           ((idivTerm_eq_zero_iff (hxs_nn 1 (by omega)) (hx.1 1 (by omega)) hd1).mp ht1).symm⟩
  · constructor
    · rintro ⟨x, _, hmatch⟩
      have ⟨h0, h1, h2⟩ := hac1 x
      have e0 := hmatch 0 (by omega); have e1 := hmatch 1 (by omega); have e2 := hmatch 2 (by omega)
      rw [h0] at e0; rw [h1] at e1; rw [h2] at e2
      rw [← e0, ← e1, ← e2]; ring
    · intro hdisc
      refine ⟨xs, hxs_nn, fun i hi => ?_⟩
      have ⟨h0, h1, h2⟩ := hac1 xs
      interval_cases i
      · rw [h0, hxs0_eq]; field_simp; nlinarith [hcsq, hdisc]
      · rw [h1, hxs0_eq, hxs1_eq]; field_simp; nlinarith [hcsq, hdisc]
      · rw [h2, hxs1_eq]; field_simp; nlinarith [hcsq, hdisc]
  · intro x0 hx00 hx01
    have ⟨h0, h1, h2⟩ := hac1 x0
    constructor
    · simp only [update, hxs0_eq, hsum_y, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        h0, h1, Nat.add_zero, Nat.add_comm]
      have hne0 : x0 0 ≠ 0 := hx00.ne'
      have hne1 : x0 1 ≠ 0 := hx01.ne'
      field_simp [hc.ne', hne0, hne1]; ring
    · simp only [update, hxs1_eq, hsum_y, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        h1, h2, Nat.add_comm]
      have hne0 : x0 0 ≠ 0 := hx00.ne'
      have hne1 : x0 1 ≠ 0 := hx01.ne'
      field_simp [hc.ne', hne0, hne1]; ring

end Proof_arxiv_2111_14430_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14430_c2.main := by
  open Proof_arxiv_2111_14430_c2 OMA.S_arxiv_2111_14430_c2 Finset Filter in
  refine ⟨?_, ?_, ?_⟩
  · -- (0) Parent statement verbatim
    intro m x y
    refine ⟨autoconv_sum m x, fun hx hy => ?_⟩
    have hc_nn : 0 ≤ Real.sqrt (∑ i ∈ range (2 * m + 1), y i) := Real.sqrt_nonneg _
    have hnn : ∀ j ≤ m, 0 ≤ update m y x j := by
      intro j hj; unfold update
      exact mul_nonneg (mul_nonneg (hx j hj).le (div_nonneg zero_le_one hc_nn))
        (sum_nonneg fun l hl => div_nonneg (mul_nonneg (hx l (by have := mem_range.mp hl; omega)).le
          (hy (l + j) (by have := mem_range.mp hl; omega))) (autoconv_nonneg (fun k hk => (hx k hk).le) _))
    refine ⟨hnn, ?_, ?_⟩
    · rcases eq_or_lt_of_le hc_nn with hc0 | hcp
      · rw [← hc0]; unfold update; apply sum_eq_zero; intro j _; simp [← hc0]
      · have hfx : Feas m y x := ⟨fun j hj => (hx j hj).le, fun i hi _ => by
          unfold autoconv
          have ha : min i m ∈ range (m + 1) := mem_range.mpr (by omega)
          have hb : i - min i m ∈ range (m + 1) := mem_range.mpr (by omega)
          have h1 : x (min i m) * x (i - min i m) ≤
              ∑ q ∈ range (m + 1), if min i m + q = i then x (min i m) * x q else 0 := by
            have := single_le_sum (f := fun q => if min i m + q = i then x (min i m) * x q else 0)
              (fun q hq => by split_ifs; exact mul_nonneg (hx _ (by omega)).le (hx q (by have := mem_range.mp hq; omega)).le; exact le_rfl) hb
            rw [if_pos (by omega)] at this; exact this
          have h2 : ∑ q ∈ range (m + 1), (if min i m + q = i then x (min i m) * x q else 0) ≤
              ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), if p + q = i then x p * x q else 0 :=
            single_le_sum (f := fun p => ∑ q ∈ range (m + 1), if p + q = i then x p * x q else 0)
              (fun p hp => sum_nonneg fun q hq => by
                split_ifs; exact mul_nonneg (hx p (Nat.le_of_lt_succ (mem_range.mp hp))).le (hx q (Nat.le_of_lt_succ (mem_range.mp hq))).le; exact le_rfl) ha
          linarith [mul_pos (hx (min i m) (by omega)) (hx (i - min i m) (by omega))]⟩
        exact (inSimplex_update hy hcp hfx).2
    · intro hmatch j hj
      have hsq : ∑ i ∈ range (2 * m + 1), y i = (∑ k ∈ range (m + 1), x k) ^ 2 := by
        rw [← autoconv_sum m x]; exact sum_congr rfl fun i hi => hmatch i (by have := mem_range.mp hi; omega)
      have hsum_pos : 0 < ∑ k ∈ range (m + 1), x k :=
        sum_pos (fun k hk => hx k (by have := mem_range.mp hk; omega)) (Finset.nonempty_range_iff.mpr (by omega))
      unfold update
      rw [hsq, Real.sqrt_sq hsum_pos.le]
      have hinner : ∑ l ∈ range (m + 1), x l * y (l + j) / autoconv m x (l + j) =
          ∑ l ∈ range (m + 1), x l := by
        apply sum_congr rfl; intro l hl
        have hlm : l ≤ m := by have := mem_range.mp hl; omega
        have hac_pos : 0 < autoconv m x (l + j) := by
          unfold autoconv
          have h1 : x l * x j ≤ ∑ b ∈ range (m + 1), if l + b = l + j then x l * x b else 0 := by
            have := single_le_sum (f := fun b => if l + b = l + j then x l * x b else 0)
              (fun b hb => by split_ifs; exact mul_nonneg (hx l hlm).le (hx b (Nat.le_of_lt_succ (mem_range.mp hb))).le; exact le_rfl)
              (mem_range.mpr (Nat.lt_succ_of_le hj))
            simpa using this
          have h2 : ∑ b ∈ range (m + 1), (if l + b = l + j then x l * x b else 0) ≤
              ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), if a + b = l + j then x a * x b else 0 :=
            single_le_sum (f := fun a => ∑ b ∈ range (m + 1), if a + b = l + j then x a * x b else 0)
              (fun a ha => sum_nonneg fun b hb => by
                split_ifs; exact mul_nonneg (hx a (Nat.le_of_lt_succ (mem_range.mp ha))).le (hx b (Nat.le_of_lt_succ (mem_range.mp hb))).le; exact le_rfl) hl
          linarith [mul_pos (hx l hlm) (hx j hj)]
        rw [hmatch (l + j) (by omega)]; field_simp [hac_pos.ne']
      rw [hinner]; field_simp [hsum_pos.ne']
  · -- (1) Main results for general m and nonnegative data y
    intro m y hy
    dsimp only
    let c := Real.sqrt (∑ i ∈ range (2 * m + 1), y i)
    refine ⟨exists_min_obj hy,
      fun xs hfs hmin => min_mass_eq hy hfs hmin,
      fun x hx => (idivVec_eq_zero_iff (fun i hi => hy i (Nat.le_of_lt_succ hi))
        (fun i _ => autoconv_nonneg hx.1 i) hx.2).trans ⟨fun h i hi => (h i (Nat.lt_succ_of_le hi)).symm, fun h i hi => (h i (Nat.le_of_lt_succ hi)).symm⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1d) Lemma 3.3 and Remark 3.4
      intro x hx
      refine ⟨inY_liftY hy hx, fun l hl j hj => liftY_sym hl hj, (idivMat_liftY_liftW hy hx).symm,
        fun Y hY hdom => ?_⟩
      have hpyth := pyth_Y hy hx hY hdom
      have heq := idivMat_liftY_liftW hy hx
      have hnn := idivMat_nonneg hY.1 (inY_liftY hy hx).1 (by
        intro i j hb hp
        have hwp : 0 < liftW m x i j := hdom i j hb hp
        simp only [liftW_of_inBand hb] at hwp
        have hyp : 0 < y i := by
          have := single_le_sum (f := fun k => Y i k) (fun k _ => hY.1 i k) (mem_range.mpr (Nat.lt_succ_of_le hb.1))
          linarith [hY.2.2 i (by omega)]
        simp only [liftY_of_inBand hb]
        exact mul_pos (div_pos hwp (hx.2 i (by omega) hyp)) hyp)
      exact ⟨hpyth, by linarith⟩
    · -- (1e) Lemma 3.5
      intro hc Y hY
      refine ⟨inSimplex_xStarOfY hy hc hY, fun x hx hdom => ?_⟩
      have hpyth := pyth_W hy hc hY hx hdom
      have hxs := inSimplex_xStarOfY hy hc hY
      have hnn := idivMat_nonneg (M := liftW m (xStarOfY m y Y)) (N := liftW m x)
        (fun i j => by by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg (hxs.1 (i - j) (by omega)) (hxs.1 j hb.1); rw [liftW_of_not_inBand hb])
        (fun i j => by by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg (hx (i - j) (by omega)) (hx j hb.1); rw [liftW_of_not_inBand hb])
        (by
          intro i j hb hp
          rw [liftW_of_inBand hb] at hp ⊢
          have hpos_of_Y : ∀ a ≤ m, ∀ b ≤ m, 0 < Y (b + a) a → 0 < x b ∧ 0 < x a := by
            intro a ha b hb' hYp
            have hwp := hdom (b + a) a ⟨ha, by omega, by omega⟩ hYp
            simp only [liftW_of_inBand (show InBand m (b + a) a from ⟨ha, by omega, by omega⟩), Nat.add_sub_cancel] at hwp
            exact ⟨by rcases eq_or_lt_of_le (hx b hb') with h0 | hp'; rw [← h0, zero_mul] at hwp; exact hwp.false.elim; exact hp',
                   by rcases eq_or_lt_of_le (hx a ha) with h0 | hp'; rw [← h0, mul_zero] at hwp; exact hwp.false.elim; exact hp'⟩
          have hxs_d : ∀ k ≤ m, 0 < xStarOfY m y Y k → 0 < x k := by
            intro k hk hkp
            have hh : 0 < yHat m Y k := (div_pos_iff_of_pos_right (by linarith)).mp hkp
            unfold yHat at hh
            have hor : 0 < ∑ l ∈ range (m + 1), Y (l + k) l ∨ 0 < ∑ r ∈ Icc k (k + m), Y r k := by
              by_contra h; push Not at h; linarith
            rcases hor with h1 | h2
            · obtain ⟨l, hl, hYp⟩ := exists_pos_of_sum_pos h1
              rw [add_comm] at hYp; exact (hpos_of_Y l (by have := mem_range.mp hl; omega) k hk hYp).1
            · obtain ⟨r, hr, hYp⟩ := exists_pos_of_sum_pos h2
              simp only [mem_Icc] at hr
              exact (hpos_of_Y k hk (r - k) (by omega) (by convert hYp using 2; omega)).2
          have h1 : 0 < xStarOfY m y Y (i - j) := by
            rcases eq_or_lt_of_le (hxs.1 (i - j) (by omega)) with h0 | hp'
            rw [← h0, zero_mul] at hp; exact hp.false.elim; exact hp'
          have h2 : 0 < xStarOfY m y Y j := by
            rcases eq_or_lt_of_le (hxs.1 _ hb.1) with h0 | hp'
            rw [← h0, mul_zero] at hp; exact hp.false.elim; exact hp'
          exact mul_pos (hxs_d _ (by omega) h1) (hxs_d _ hb.1 h2))
      exact ⟨hpyth, by linarith⟩
    · -- (1f) Proposition 3.8
      intro xs hfs hmin
      refine ⟨fun Y hY x hx hdom => ?_,
        ⟨liftY m y xs, inY_liftY hy hfs, domMat_liftY_liftW' hy hfs.1, idivMat_liftY_liftW hy hfs⟩⟩
      have hdom_ac : DomVec (2 * m + 1) y (autoconv m x) := by
        intro i hi hyp
        have hpos_sum : 0 < ∑ j ∈ range (m + 1), Y i j := by rw [hY.2.2 i (by omega)]; exact hyp
        obtain ⟨j, hj, hYp⟩ := exists_pos_of_sum_pos hpos_sum
        have hb : InBand m i j := by
          by_contra hnb; rw [hY.2.1 i j hnb] at hYp; exact hYp.false
        have hwp := hdom i j hb hYp
        rw [autoconv_eq_sum_band]
        have hle := single_le_sum (s := range (m + 1)) (f := fun k => liftW m x i k)
          (fun k _ => by unfold liftW; split_ifs with hb'; exact mul_nonneg (hx _ (by omega)) (hx _ hb'.1); exact le_rfl) hj
        linarith
      have hfx : Feas m y x := ⟨hx, hdom_ac⟩
      have hpyth := pyth_Y hy hfx hY hdom
      have heq := idivMat_liftY_liftW hy hfx
      have hnn := idivMat_nonneg hY.1 (inY_liftY hy hfx).1 (by
        intro i j hb hp
        have hwp := hdom i j hb hp
        simp only [liftW_of_inBand hb] at hwp
        have hyp : 0 < y i := by
          have := single_le_sum (f := fun k => Y i k) (fun k _ => hY.1 i k) (mem_range.mpr (Nat.lt_succ_of_le hb.1))
          linarith [hY.2.2 i (by omega)]
        simp only [liftY_of_inBand hb]
        exact mul_pos (div_pos hwp (hfx.2 i (by omega) hyp)) hyp)
      linarith only [hpyth, heq, hnn, hmin x hfx]
    · -- (1g) Algorithm 4.1 portmanteau (Props 4.3, 4.6, 4.8, 4.9, Lemmas 4.4, 4.5)
      intro hc x0 hf0
      let x := iter m y x0
      let Yt := fun t => liftY m y (x t)
      let Wt := fun t => liftW m (x t)
      have hfeas : ∀ t, Feas m y (x t) := feas_iter hy hc hf0
      have hsimp : ∀ t, 1 ≤ t → InSimplex m y (x t) := inSimplex_iter hy hc hf0
      have hdesc : ∀ t, obj m y (x t) - obj m y (x (t + 1)) =
          idivMat m (Yt t) (Yt (t + 1)) + idivMat m (Wt (t + 1)) (Wt t) ∧
          obj m y (x (t + 1)) ≤ obj m y (x t) := by
        intro t
        have heq := update_descent hy hc (hfeas t)
        have hnn1 : 0 ≤ idivMat m (Yt t) (Yt (t + 1)) := idivMat_nonneg (inY_liftY hy (hfeas t)).1 (inY_liftY hy (hfeas (t + 1))).1
          (domMat_liftY_liftY_update hy hc (hfeas t))
        have hnn2 : 0 ≤ idivMat m (Wt (t + 1)) (Wt t) := idivMat_nonneg (M := Wt (t + 1)) (N := Wt t)
          (fun i j => by dsimp only [Wt]; by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg ((hfeas (t + 1)).1 (i - j) (by omega)) ((hfeas (t + 1)).1 j hb.1); rw [liftW_of_not_inBand hb])
          (fun i j => by dsimp only [Wt]; by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg ((hfeas t).1 (i - j) (by omega)) ((hfeas t).1 j hb.1); rw [liftW_of_not_inBand hb])
          (domMat_liftW_update_self hy hc (hfeas t))
        have heq' : obj m y (x t) - obj m y (x (t + 1)) =
            idivMat m (Yt t) (Yt (t + 1)) + idivMat m (Wt (t + 1)) (Wt t) := heq
        exact ⟨heq', by linarith only [heq', hnn1, hnn2]⟩
      have hanti : Antitone (fun t => obj m y (x t)) :=
        antitone_nat_of_succ_le fun t => (hdesc t).2
      have hbdd : BddBelow (Set.range (fun t => obj m y (x t))) :=
        ⟨0, by rintro _ ⟨t, rfl⟩; exact idivVec_nonneg (fun i hi => hy i (Nat.le_of_lt_succ hi)) (fun i _ => autoconv_nonneg (hfeas t).1 i) (hfeas t).2⟩
      have hobj_tend : Tendsto (fun t => obj m y (x t)) atTop (nhds (⨅ t, obj m y (x t))) :=
        tendsto_atTop_ciInf hanti hbdd
      have hdiff_tend : Tendsto (fun t => obj m y (x t) - obj m y (x (t + 1))) atTop (nhds 0) := by
        simpa using hobj_tend.sub (hobj_tend.comp (tendsto_add_atTop_nat 1))
      have hW_tend : Tendsto (fun t => idivMat m (Wt (t + 1)) (Wt t)) atTop (nhds 0) := by
        refine squeeze_zero (fun t => ?_) (fun t => ?_) hdiff_tend
        · exact idivMat_nonneg (M := Wt (t + 1)) (N := Wt t)
            (fun i j => by dsimp only [Wt]; by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg ((hfeas (t + 1)).1 (i - j) (by omega)) ((hfeas (t + 1)).1 j hb.1); rw [liftW_of_not_inBand hb])
            (fun i j => by dsimp only [Wt]; by_cases hb : InBand m i j; rw [liftW_of_inBand hb]; exact mul_nonneg ((hfeas t).1 (i - j) (by omega)) ((hfeas t).1 j hb.1); rw [liftW_of_not_inBand hb])
            (domMat_liftW_update_self hy hc (hfeas t))
        · have hnn1 := idivMat_nonneg (inY_liftY hy (hfeas t)).1 (inY_liftY hy (hfeas (t + 1))).1
            (domMat_liftY_liftY_update hy hc (hfeas t))
          linarith [(hdesc t).1]
      have hdom_step : ∀ t, DomVec (m + 1) (x (t + 1)) (x t) := by
        intro t j hj hp
        dsimp [x, iter] at hp; unfold update at hp
        by_contra h
        have : x t j = 0 := le_antisymm (not_lt.mp h) ((hfeas t).1 j (Nat.le_of_lt_succ hj))
        simp [show iter m y x0 t j = 0 from this] at hp
      have hW_eq : ∀ t, 1 ≤ t →
          idivMat m (Wt (t + 1)) (Wt t) = 2 * c * idivVec (m + 1) (x (t + 1)) (x t) :=
        fun t ht => idivMat_W_eq_two_c_idivVec
          (fun j hj => (hfeas (t + 1)).1 j hj) (fun j hj => (hfeas t).1 j hj)
          (hsimp (t + 1) (by omega)).2 (hsimp t ht).2 (hdom_step t)
      have hpinsker : ∀ t, 1 ≤ t →
          ∑ j ∈ range (m + 1), |x (t + 1) j - x t j| ≤
            Real.sqrt (idivMat m (Wt (t + 1)) (Wt t)) := by
        intro t ht
        rw [hW_eq t ht]
        have hp := pinsker_vec (n := m + 1)
          (fun j hj => (hfeas (t + 1)).1 j (by omega))
          (fun j hj => (hfeas t).1 j (by omega))
          (hdom_step t)
          (by rw [(hsimp (t + 1) (by omega)).2, (hsimp t ht).2])
        rw [(hsimp (t + 1) (by omega)).2] at hp
        exact hp
      have hdiv0 : Tendsto (fun t => idivVec (m + 1) (x (t + 1)) (x t)) atTop (nhds 0) := by
        have h1 : Tendsto (fun t => idivMat m (Wt (t + 1)) (Wt t) / (2 * c)) atTop (nhds 0) := by
          simpa using hW_tend.div_const (2 * c)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with t ht
        rw [hW_eq t ht]; dsimp only [c]; field_simp [hc.ne']
      have hl1 : Tendsto (fun t => ∑ j ∈ range (m + 1), |x (t + 1) j - x t j|) atTop (nhds 0) := by
        have hs_tend : Tendsto (fun t => Real.sqrt (idivMat m (Wt (t + 1)) (Wt t))) atTop (nhds 0) := by
          simpa using hW_tend.sqrt
        refine squeeze_zero' (Eventually.of_forall fun t => sum_nonneg fun _ _ => abs_nonneg _)
          (eventually_atTop.mpr ⟨1, fun t ht => hpinsker t ht⟩) hs_tend
      have htele : ∀ t T, t ≤ T → obj m y (x t) - obj m y (x T) =
          ∑ k ∈ Ico t T, (idivMat m (Yt k) (Yt (k + 1)) + idivMat m (Wt (k + 1)) (Wt k)) := by
        intro t T htT
        induction T, htT using Nat.le_induction with
        | base => simp
        | succ T hle ih =>
          rw [sum_Ico_succ_top hle]
          linarith [ih, (hdesc T).1]
      have hlim_obj : ∀ xi, IsLimitPt m x xi → obj m y xi = ⨅ t, obj m y (x t) := by
        intro xi hlim
        have ⟨hfx, _⟩ := limitPt_feas_simplex hy hc hf0 hlim
        obtain ⟨φ, hφ, htend⟩ := hlim
        exact tendsto_nhds_unique (tendsto_obj hy htend hfx) (hobj_tend.comp hφ.tendsto_atTop)
      refine ⟨fun hpos hsupp => iter_pos hy hc hf0 hpos hsupp,
        hfeas, hsimp, hdesc, hW_tend, ?_, ?_, ?_, ?_, hW_eq, hpinsker, hdiv0, hl1, ?_, ?_,
        htele, ?_, ?_, ?_, ?_, ?_⟩
      · -- (iv) exact matches are fixed points
        intro t hmatch j hj
        have hsq : ∑ i ∈ range (2 * m + 1), y i = (∑ k ∈ range (m + 1), x t k) ^ 2 := by
          rw [← autoconv_sum m (x t)]; exact sum_congr rfl fun i hi => (hmatch i (Nat.le_of_lt_succ (mem_range.mp hi))).symm
        have hsum_eq : ∑ k ∈ range (m + 1), x t k = c := by
          have hnn : 0 ≤ ∑ k ∈ range (m + 1), x t k := sum_nonneg fun k hk => (hfeas t).1 k (Nat.le_of_lt_succ (mem_range.mp hk))
          dsimp only [c]; rw [hsq, Real.sqrt_sq hnn]
        change update m y (x t) j = x t j
        unfold update
        rcases eq_or_lt_of_le ((hfeas t).1 j hj) with h0 | hjp
        · simp [← h0]
        · have hinner : ∑ l ∈ range (m + 1), x t l * y (l + j) / autoconv m (x t) (l + j) =
              ∑ l ∈ range (m + 1), x t l := by
            apply sum_congr rfl; intro l hl
            have hlm : l ≤ m := Nat.le_of_lt_succ (mem_range.mp hl)
            rcases eq_or_lt_of_le ((hfeas t).1 l hlm) with hl0 | hlp
            · simp [← hl0]
            · have hac_pos : 0 < autoconv m (x t) (l + j) := by
                unfold autoconv
                have h1 : x t l * x t j ≤ ∑ b ∈ range (m + 1), if l + b = l + j then x t l * x t b else 0 := by
                  have := single_le_sum (f := fun b => if l + b = l + j then x t l * x t b else 0)
                    (fun b hb => by split_ifs; exact mul_nonneg hlp.le ((hfeas t).1 b (Nat.le_of_lt_succ (mem_range.mp hb))); exact le_rfl)
                    (mem_range.mpr (Nat.lt_succ_of_le hj))
                  simpa using this
                have h2 : ∑ b ∈ range (m + 1), (if l + b = l + j then x t l * x t b else 0) ≤
                    ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), if a + b = l + j then x t a * x t b else 0 :=
                  single_le_sum (f := fun a => ∑ b ∈ range (m + 1), if a + b = l + j then x t a * x t b else 0)
                    (fun a ha => sum_nonneg fun b hb => by
                      split_ifs; exact mul_nonneg ((hfeas t).1 a (Nat.le_of_lt_succ (mem_range.mp ha))) ((hfeas t).1 b (Nat.le_of_lt_succ (mem_range.mp hb))); exact le_rfl) hl
                linarith [mul_pos hlp hjp]
              have hypos : 0 < y (l + j) := by rwa [← hmatch (l + j) (by omega)]
              rw [hmatch (l + j) (by omega)]; field_simp [hypos.ne']
          rw [hinner, hsum_eq]; dsimp only [c]; field_simp [hc.ne']
      · -- (v) gradient form
        intro t ht j _
        exact update_grad_form hc (hsimp t ht).2 j
      · -- (vi) stationary fixed points
        intro t ht j _ hgj
        change update m y (x t) j = x t j
        rw [update_grad_form hc (hsimp t ht).2 j, hgj]; simp
      · -- (vii) coordinate monotonicity
        intro t ht j _ hjp
        have hf' : x (t + 1) j = x t j * (1 - gradJ m y (x t) j / (2 * c)) :=
          update_grad_form hc (hsimp t ht).2 j
        constructor
        · intro hgp; change x (t + 1) j < x t j; rw [hf']; nlinarith [div_pos hgp (show (0 : ℝ) < 2 * c by linarith)]
        · intro hgn; change x t j < x (t + 1) j; rw [hf']
          have : gradJ m y (x t) j / (2 * c) < 0 := div_neg_of_neg_of_pos hgn (by linarith)
          nlinarith
      · -- existence of a limit point
        obtain ⟨xi, τ, hτ, htend⟩ := exists_limitPt_from_subseq hsimp (ψ := fun k => k + 1) (strictMono_nat_of_lt_succ fun _ => by omega) (fun _ => by omega)
        exact ⟨xi, fun k => τ k + 1, (strictMono_nat_of_lt_succ fun _ => by omega).comp hτ, htend⟩
      · -- Lemma 4.5
        intro xi hlim
        have ⟨hfx, hsx⟩ := limitPt_feas_simplex hy hc hf0 hlim
        exact ⟨hfx, hsx, (limitPt_fixed_and_pos_grad hy hc hf0 hlim hdiv0).1⟩
      · -- Proposition 4.6
        intro xi xi' hlim hlim'
        rw [hlim_obj xi hlim, hlim_obj xi' hlim']
      · -- Proposition 4.8 (positive coords)
        intro xi hlim j hj hp
        exact (limitPt_fixed_and_pos_grad hy hc hf0 hlim hdiv0).2 j hj hp
      · -- Proposition 4.8 (boundary limit point clause)
        intro j hj hinf hpos
        exact boundary_limitPt_clause hy hc hf0 hl1 hdiv0 hj hinf hpos
      · -- Proposition 4.8 (convergent sequence => full KKT)
        intro hpos0 xi hseq
        exact seqTendsto_isKKT hy hc hf0 hpos0 hl1 hdiv0 hseq
      · -- Proposition 4.9 (monotone I(xi || x^t) => full convergence)
        intro xi hlim hmono
        have ⟨hfx, hsx⟩ := limitPt_feas_simplex hy hc hf0 hlim
        obtain ⟨φ, hφ, htend⟩ := hlim
        have hdom_xi : ∀ t, 1 ≤ t → DomVec (m + 1) xi (x t) := by
          intro t ht j hj hjp
          have hpos_of_le : ∀ r ≤ m, ∀ s, 1 ≤ s → 0 < xi r → 0 < x s r := by
            intro r hr s hs hxp
            -- If x s r = 0, then x t r = 0 for all t >= s, contradicting xi r > 0!
            by_contra h0
            have hzr : x s r = 0 := le_antisymm (not_lt.mp h0) ((hfeas s).1 r hr)
            have hstay : ∀ n, x (s + n) r = 0 := by
              intro n; induction n with
              | zero => exact hzr
              | succ n ih =>
                rw [show s + (n + 1) = s + n + 1 by omega]
                change update m y (x (s + n)) r = 0; unfold update; rw [ih]; simp
            have hev : ∀ᶠ k in atTop, x (φ k) r = 0 := by
              obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually_ge_atTop s)
              exact eventually_atTop.mpr ⟨N, fun k hk => by
                have hle := hN k hk
                have := hstay (φ k - s)
                rwa [show s + (φ k - s) = φ k by omega] at this⟩
            have h0' := tendsto_nhds_unique (htend r hr) (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
            linarith
          exact hpos_of_le j (by omega) t ht hjp
        have hsub_zero : Tendsto (fun k => idivVec (m + 1) xi (x (φ k))) atTop (nhds 0) := by
          have hrew : ∀ j ∈ range (m + 1),
              Tendsto (fun k => idivTerm (xi j) (x (φ k) j)) atTop (nhds 0) := by
            intro j hj
            have hjm : j ≤ m := by have := mem_range.mp hj; omega
            rcases eq_or_lt_of_le (hfx.1 j hjm) with h0 | hp
            · have heq : (fun k => idivTerm (xi j) (x (φ k) j)) = fun k => x (φ k) j := by
                ext k; simp [idivTerm, ← h0]
              rw [heq]; simpa [← h0] using htend j hjm
            · unfold idivTerm
              have ht1 : Tendsto (fun k => xi j / x (φ k) j) atTop (nhds (xi j / xi j)) :=
                tendsto_const_nhds.div (htend j hjm) hp.ne'
              have ht2 : Tendsto (fun k => xi j * Real.log (xi j / x (φ k) j) - xi j + x (φ k) j)
                  atTop (nhds (xi j * Real.log (xi j / xi j) - xi j + xi j)) :=
                ((tendsto_const_nhds.mul (ht1.log (div_pos hp hp).ne')).sub tendsto_const_nhds).add (htend j hjm)
              simpa [idivTerm, div_self hp.ne'] using ht2
          simpa [idivVec] using tendsto_finsetSum (range (m + 1)) hrew
        have hanti_d : ∀ t T, 1 ≤ t → t ≤ T →
            idivVec (m + 1) xi (x T) ≤ idivVec (m + 1) xi (x t) := by
          intro t T ht htT
          induction T, htT using Nat.le_induction with
          | base => exact le_rfl
          | succ T hle ih => exact le_trans (hmono T (by omega)) ih
        have hdiv_tend : Tendsto (fun t => idivVec (m + 1) xi (x t)) atTop (nhds 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K0, hK⟩ := (Metric.tendsto_atTop.mp hsub_zero) ε hε
          let K := K0 + 1
          refine ⟨max 1 (φ K), fun t ht => ?_⟩
          have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
          have hle1 : 0 ≤ idivVec (m + 1) xi (x t) :=
            idivVec_nonneg (fun j hj => hfx.1 j (by omega)) (fun j hj => (hfeas t).1 j (by omega))
              (hdom_xi t ht1)
          have hK' : 1 ≤ φ K := le_trans (by omega : 1 ≤ K) (hφ.id_le K)
          have hle2 : idivVec (m + 1) xi (x t) ≤ idivVec (m + 1) xi (x (φ K)) :=
            hanti_d (φ K) t hK' (le_trans (le_max_right _ _) ht)
          have hK_lt := hK K (Nat.le_succ K0)
          have hnn_K : 0 ≤ idivVec (m + 1) xi (x (φ K)) := by
            refine idivVec_nonneg (fun j hj => hfx.1 j (by omega))
              (fun j hj => (hfeas (φ K)).1 j (by omega)) (fun j hj hjp => ?_)
            by_contra h0
            have hzr := le_antisymm (not_lt.mp h0) ((hfeas (φ K)).1 j (by omega))
            have hstay : ∀ n, x (φ K + n) j = 0 := fun n => by
              induction n with
              | zero => exact hzr
              | succ n ih =>
                rw [show φ K + (n + 1) = φ K + n + 1 by omega]
                change update m y (x (φ K + n)) j = 0; unfold update; rw [ih]; simp
            have hev : ∀ᶠ k in atTop, x (φ k) j = 0 := by
              obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually_ge_atTop (φ K))
              exact eventually_atTop.mpr ⟨N, fun k hk => by
                have hge : φ K ≤ φ k := hN k hk
                have := hstay (φ k - φ K)
                rwa [show φ K + (φ k - φ K) = φ k by omega] at this⟩
            linarith [tendsto_nhds_unique (htend j (by omega))
              (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))]
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_K] at hK_lt
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hle1]
          linarith
        have hseq : SeqTendsto m x xi := by
          intro j hj
          have hbound : ∀ t, 1 ≤ t →
              |xi j - x t j| ≤ Real.sqrt (2 * c * idivVec (m + 1) xi (x t)) := by
            intro t ht
            calc |xi j - x t j| ≤ ∑ r ∈ range (m + 1), |xi r - x t r| :=
                  single_le_sum (f := fun r => |xi r - x t r|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hj))
              _ ≤ Real.sqrt (2 * (∑ r ∈ range (m + 1), xi r) * idivVec (m + 1) xi (x t)) :=
                  pinsker_vec (fun r hr => hfx.1 r (by omega)) (fun r hr => (hfeas t).1 r (by omega))
                    (hdom_xi t ht) (by rw [hsx.2, (hsimp t ht).2])
              _ = Real.sqrt (2 * c * idivVec (m + 1) xi (x t)) := by rw [hsx.2]
          have h0 : Tendsto (fun t => |x t j - xi j|) atTop (nhds 0) := by
            have hg : Tendsto (fun t => Real.sqrt (2 * c * idivVec (m + 1) xi (x t))) atTop (nhds 0) := by
              have h1 := (tendsto_const_nhds (x := 2 * c).mul hdiv_tend).sqrt
              simpa [mul_zero, Real.sqrt_zero] using h1
            exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
              (eventually_atTop.mpr ⟨1, fun t ht => by rw [abs_sub_comm]; exact hbound t ht⟩) hg
          exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
        refine ⟨hseq, fun hpos0 => seqTendsto_isKKT hy hc hf0 hpos0 hl1 hdiv0 hseq,
          fun xi' ⟨ψ, hψ, htend'⟩ j hj =>
            tendsto_nhds_unique (htend' j hj) ((hseq j hj).comp hψ.tendsto_atTop)⟩
    · -- (1h) global minimizer KKT
      exact fun hc xs hfs hmin => isMin_isKKT hy hc hfs hmin
    · -- (1i) Section 4.3 Hessian and gradient
      intro x hx
      refine ⟨fun j hj => hasDerivAt_obj_update hy hx hj,
        fun i hi j hj => hasDerivAt_gradJ_update hy hx hi hj,
        fun j _ => by
          unfold gradJ; congr 1; apply sum_congr rfl; intro i _; ring,
        fun hsup v hv => hessP_posDef hy hx hsup v hv⟩
  · -- (2) Example 2.6 and Remark 4.2
    exact m_eq_one_exact
