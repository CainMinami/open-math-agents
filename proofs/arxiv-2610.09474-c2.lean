import OMAStatements.S_arxiv_2610_09474_c2
import Mathlib

namespace L3KB09474

open OMA.S_arxiv_2610_09474_c2

lemma pow_step {q : ℂ} {n : ℕ} (hq : q ^ n = 1) (k : ℤ) : (q ^ k) ^ n = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq, one_zpow]

lemma neg_pow_step {q : ℂ} {n : ℕ} (hq : q ^ n = 1) (hn : Even n) (k : ℤ) : (-q ^ k) ^ n = 1 := by
  rw [hn.neg_pow, pow_step hq]

/-- Every step of `G_q` has the form `w` with `w ^ n = 1`. -/
lemma adj_step {q : ℂ} {n : ℕ} (hq : q ^ n = 1) (hn : Even n) {a b : ℂ} (h : (monCay q).Adj a b) :
    ∃ w : ℂ, w ^ n = 1 ∧ (b = a + w ∨ a = b + w) := by
  rw [monCay, SimpleGraph.fromRel_adj] at h
  obtain ⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩ := h
  · rcases hk with hk | hk
    · exact ⟨q ^ k, pow_step hq k, Or.inl (by rw [← hk]; ring)⟩
    · exact ⟨-q ^ k, neg_pow_step hq hn k, Or.inl (by rw [← hk]; ring)⟩
  · rcases hk with hk | hk
    · exact ⟨q ^ k, pow_step hq k, Or.inr (by rw [← hk]; ring)⟩
    · exact ⟨-q ^ k, neg_pow_step hq hn k, Or.inr (by rw [← hk]; ring)⟩

lemma four_roots {w : ℂ} (h : w ^ 4 = 1) : w = 1 ∨ w = -1 ∨ w = Complex.I ∨ w = -Complex.I := by
  have : (w - 1) * (w + 1) * ((w - Complex.I) * (w + Complex.I)) = 0 := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination h + (1 - w ^ 2) * hI
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · left; linear_combination h2
    · right; left; linear_combination h2
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · right; right; left; linear_combination h2
    · right; right; right; linear_combination h2

noncomputable def col2 (z : ℂ) : ZMod 2 := ((⌊z.re⌋ + ⌊z.im⌋ : ℤ) : ZMod 2)

lemma col2_step (a w : ℂ) (hw : w ^ 4 = 1) : col2 (a + w) = col2 a + 1 := by
  rcases four_roots hw with rfl | rfl | rfl | rfl
  · simp only [col2, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    rw [Int.floor_add_one]; push_cast; ring
  · simp only [col2, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.add_im,
      Complex.neg_im, Complex.one_im, neg_zero, add_zero]
    rw [← sub_eq_add_neg, Int.floor_sub_one]; push_cast
    have : (-1 : ZMod 2) = 1 := by decide
    linear_combination this
  · simp only [col2, Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    rw [Int.floor_add_one]; push_cast; ring
  · simp only [col2, Complex.add_re, Complex.neg_re, Complex.I_re, Complex.add_im,
      Complex.neg_im, Complex.I_im, neg_zero, add_zero]
    rw [← sub_eq_add_neg, Int.floor_sub_one]; push_cast
    have : (-1 : ZMod 2) = 1 := by decide
    linear_combination this

lemma colorable2 {q : ℂ} (hq : q ^ 4 = 1) : (monCay q).Colorable 2 := by
  have C : (monCay q).Coloring (ZMod 2) := SimpleGraph.Coloring.mk col2 (by
    intro a b hab
    obtain ⟨w, hw, hb | ha⟩ := adj_step hq (by decide) hab
    · subst hb; rw [col2_step a w hw]
      intro h; have := congrArg (· - col2 a) h; simp at this
    · subst ha; rw [col2_step b w hw]
      intro h; have := congrArg (· - col2 b) h; simp at this)
  simpa using C.colorable

/-- `ζ = e^{iπ/3}`. -/
noncomputable def ζ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma ζ_sq : ζ ^ 2 = ζ - 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [ζ, sq] <;> nlinarith [h3]

lemma six_roots {w : ℂ} (h : w ^ 6 = 1) :
    w = 1 ∨ w = -1 ∨ w = ζ ∨ w = -ζ ∨ w = ζ - 1 ∨ w = 1 - ζ := by
  have : (w ^ 2 - 1) * (w ^ 2 + w + 1) * (w ^ 2 - w + 1) = 0 := by linear_combination h
  have hz := ζ_sq
  rcases mul_eq_zero.mp this with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · have : (w - 1) * (w + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp this with h3 | h3
      · left; linear_combination h3
      · right; left; linear_combination h3
    · have : (w + ζ) * (w - ζ + 1) = 0 := by linear_combination h2 - hz
      rcases mul_eq_zero.mp this with h3 | h3
      · right; right; right; left; linear_combination h3
      · right; right; right; right; left; linear_combination h3
  · have : (w - ζ) * (w - 1 + ζ) = 0 := by linear_combination h1 - hz
    rcases mul_eq_zero.mp this with h3 | h3
    · right; right; left; linear_combination h3
    · right; right; right; right; right; linear_combination h3

noncomputable def cx (z : ℂ) : ℝ := z.re - z.im / Real.sqrt 3
noncomputable def cy (z : ℂ) : ℝ := 2 * z.im / Real.sqrt 3

lemma cx_add (a b : ℂ) : cx (a + b) = cx a + cx b := by simp [cx]; ring
lemma cy_add (a b : ℂ) : cy (a + b) = cy a + cy b := by simp [cy]; ring

noncomputable def col3 (z : ℂ) : ZMod 3 := ((⌊cx z⌋ + 2 * ⌊cy z⌋ : ℤ) : ZMod 3)

lemma step6 {w : ℂ} (hw : w ^ 6 = 1) :
    ∃ dx dy : ℤ, cx w = dx ∧ cy w = dy ∧ ((dx + 2 * dy : ℤ) : ZMod 3) ≠ 0 := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rcases six_roots hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, by simp [cx], by simp [cy], by decide⟩
  · exact ⟨-1, 0, by simp [cx], by simp [cy], by decide⟩
  · refine ⟨0, 1, ?_, ?_, by decide⟩
    · simp [cx, ζ]; field_simp; ring
    · simp [cy, ζ]; field_simp
  · refine ⟨0, -1, ?_, ?_, by decide⟩
    · simp [cx, ζ]; field_simp; ring
    · simp [cy, ζ]; field_simp
  · refine ⟨-1, 1, ?_, ?_, by decide⟩
    · simp [cx, ζ]; field_simp; ring
    · simp [cy, ζ]; field_simp
  · refine ⟨1, -1, ?_, ?_, by decide⟩
    · simp [cx, ζ]; field_simp; ring
    · simp [cy, ζ]; field_simp

lemma col3_step (a w : ℂ) (hw : w ^ 6 = 1) : col3 (a + w) ≠ col3 a := by
  obtain ⟨dx, dy, hx, hy, hd⟩ := step6 hw
  simp only [col3, cx_add, cy_add, hx, hy, Int.floor_add_intCast]
  intro h
  apply hd
  have := congrArg (· - ((⌊cx a⌋ + 2 * ⌊cy a⌋ : ℤ) : ZMod 3)) h
  simp only [sub_self] at this
  rw [← this]; push_cast; ring

lemma colorable3 {q : ℂ} (hq : q ^ 6 = 1) : (monCay q).Colorable 3 := by
  have C : (monCay q).Coloring (ZMod 3) := SimpleGraph.Coloring.mk col3 (by
    intro a b hab
    obtain ⟨w, hw, hb | ha⟩ := adj_step hq (by decide) hab
    · subst hb; exact (col3_step a w hw).symm
    · subst ha; exact col3_step b w hw)
  simpa using C.colorable

lemma adj_of {q : ℂ} {a b : ℂ} (hne : a ≠ b) (k : ℤ) (h : b - a = q ^ k ∨ b - a = -q ^ k) :
    (monCay q).Adj a b := by
  rw [monCay, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl ⟨k, h⟩⟩

lemma not_colorable_of_triangle {G : SimpleGraph ℂ} {a b c : ℂ} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) : ¬ G.Colorable 2 := by
  rintro ⟨C⟩
  have h1 := C.valid hab
  have h2 := C.valid hbc
  have h3 := C.valid hac
  have e1 := (C a).isLt
  have e2 := (C b).isLt
  have e3 := (C c).isLt
  rw [Ne, Fin.ext_iff] at h1 h2 h3
  omega

end L3KB09474

open L3KB09474 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_09474_c2.main := by
  intro q
  refine ⟨fun hq => ?_, fun hq hq2 => ?_⟩
  · have : (OMA.S_arxiv_2610_09474_c2.monCay q).chromaticNumber = ((1 : ℕ) : ℕ∞) + 1 := by
      rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
      refine ⟨colorable2 hq, ?_⟩
      rintro ⟨C⟩
      have hadj : (OMA.S_arxiv_2610_09474_c2.monCay q).Adj 0 1 :=
        adj_of (by norm_num) 0 (Or.inl (by simp))
      exact C.valid hadj (Subsingleton.elim _ _)
    rw [this]; norm_num
  · have hq0 : q ≠ 0 := by rintro rfl; norm_num at hq
    have : (OMA.S_arxiv_2610_09474_c2.monCay q).chromaticNumber = ((2 : ℕ) : ℕ∞) + 1 := by
      rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
      refine ⟨colorable3 hq, ?_⟩
      have hf : (q ^ 2 - 1) * (q ^ 2 + q + 1) * (q ^ 2 - q + 1) = 0 := by linear_combination hq
      have hq1 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq2
      rcases mul_eq_zero.mp hf with h1 | h1
      · have h2 := (mul_eq_zero.mp h1).resolve_left hq1
        -- the triangle 0, 1, 1 + q
        have hqm1 : q ≠ -1 := by rintro rfl; norm_num at hq2
        apply not_colorable_of_triangle (a := 0) (b := 1) (c := 1 + q)
        · exact adj_of (by norm_num) 0 (Or.inl (by simp))
        · exact adj_of (by intro h; apply hq0; linear_combination -h) 1 (Or.inl (by simp))
        · refine adj_of (by intro h; apply hqm1; linear_combination -h) 2 (Or.inr ?_)
          simp only [zpow_ofNat]; linear_combination h2
      · -- triangle 0, 1, q
        have hq1' : q ≠ 1 := by rintro rfl; norm_num at hq2
        apply not_colorable_of_triangle (a := 0) (b := 1) (c := q)
        · exact adj_of (by norm_num) 0 (Or.inl (by simp))
        · refine adj_of (Ne.symm hq1') 2 (Or.inl ?_)
          simp only [zpow_ofNat]; linear_combination -h1
        · exact adj_of (Ne.symm hq0) 1 (Or.inl (by simp))
    rw [this]; norm_num
