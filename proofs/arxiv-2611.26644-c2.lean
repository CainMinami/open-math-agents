import OMAStatements.S_arxiv_2611_26644_c2
import Mathlib

namespace Lane3KA.Arxiv261126644

open OMA.S_arxiv_2611_26644_c2

lemma no_neg_real {P : Set ℂ} (hP : IsCompatibleCone P) (hR : IsRealCone P) {w : ℂ}
    (hw : w ∈ P) (him : w.im = 0) (hre : w.re < 0) : False := by
  obtain ⟨_, _, hmul, hanti⟩ := hP
  have h1 : ((-w.re : ℝ) : ℂ) * w ∈ P := hR (-w.re) (by linarith) w hw
  have h2 : w * w ∈ P := hmul w hw w hw
  have h3 : ((-w.re : ℝ) : ℂ) * w = -(w * w) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, him]
  rw [h3] at h1
  have h4 : w * w = 0 := hanti (w * w) h2 h1
  have h5 : w = 0 := mul_self_eq_zero.mp h4
  rw [h5] at hre
  simp at hre

lemma re_pos {P : Set ℂ} (hP : IsCompatibleCone P) (hR : IsRealCone P) {z : ℂ}
    (hz : z ∈ P) (hne : z ≠ 0) : 0 < z.re := by
  by_contra hle'
  have hle : z.re ≤ 0 := not_lt.mp hle'
  have hadd := hP.2.1
  have hmul := hP.2.2.1
  have h1 : ((-2 * z.re : ℝ) : ℂ) * z ∈ P := hR (-2 * z.re) (by linarith) z hz
  have h2 : z * z ∈ P := hmul z hz z hz
  have h3 : ((-2 * z.re : ℝ) : ℂ) * z + z * z ∈ P := hadd _ h1 _ h2
  have hn : 0 < z.re * z.re + z.im * z.im := by
    have := Complex.normSq_pos.mpr hne
    rwa [Complex.normSq_apply] at this
  apply no_neg_real hP hR h3
  · simp [Complex.mul_im]
    ring
  · simp [Complex.mul_re]
    nlinarith

lemma im_lt_re {P : Set ℂ} (hP : IsCompatibleCone P) (hR : IsRealCone P) {z : ℂ}
    (hz : z ∈ P) (hne : z ≠ 0) : |z.im| < z.re := by
  have h0 := re_pos hP hR hz hne
  have h2 : z * z ∈ P := hP.2.2.1 z hz z hz
  have h3 : z * z ≠ 0 := mul_ne_zero hne hne
  have h4 := re_pos hP hR h2 h3
  simp only [Complex.mul_re] at h4
  rw [abs_lt]
  constructor <;> nlinarith

lemma doubling {P : Set ℂ} (hP : IsCompatibleCone P) (hR : IsRealCone P) {z : ℂ}
    (hz : z ∈ P) (hne : z ≠ 0) : ∀ k : ℕ,
    z ^ (2 ^ k) ∈ P ∧ z ^ (2 ^ k) ≠ 0 ∧
      (2 : ℝ) ^ k * |z.im| * (z ^ (2 ^ k)).re ≤ |(z ^ (2 ^ k)).im| * z.re := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simpa using hz, by simpa using hne, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨hwP, hw0, hineq⟩ := ih
    set w := z ^ (2 ^ k) with hw
    have hsq : z ^ (2 ^ (k + 1)) = w * w := by
      rw [hw, pow_succ, pow_mul, sq]
    rw [hsq]
    refine ⟨hP.2.2.1 w hwP w hwP, mul_ne_zero hw0 hw0, ?_⟩
    have ha := re_pos hP hR hwP hw0
    have hb := im_lt_re hP hR hwP hw0
    have hzr := re_pos hP hR hz hne
    simp only [Complex.mul_re, Complex.mul_im]
    have habs : |w.re * w.im + w.im * w.re| = 2 * w.re * |w.im| := by
      rw [show w.re * w.im + w.im * w.re = (2 * w.re) * w.im by ring, abs_mul,
        abs_of_pos (by linarith : (0 : ℝ) < 2 * w.re)]
    rw [habs, pow_succ]
    have hc : 0 ≤ (2 : ℝ) ^ k * |z.im| := by positivity
    have hbb : 0 ≤ w.im * w.im := mul_self_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hineq (by linarith : (0 : ℝ) ≤ 2 * w.re),
      mul_nonneg hc hbb]

lemma in_ray {P : Set ℂ} (hP : IsCompatibleCone P) (hR : IsRealCone P) {z : ℂ}
    (hz : z ∈ P) : z.im = 0 ∧ 0 ≤ z.re := by
  by_cases hne : z = 0
  · subst hne
    simp
  have hzr := re_pos hP hR hz hne
  have key : ∀ k : ℕ, (2 : ℝ) ^ k * |z.im| < z.re := by
    intro k
    obtain ⟨hwP, hw0, hineq⟩ := doubling hP hR hz hne k
    have hwr := re_pos hP hR hwP hw0
    have hwi := im_lt_re hP hR hwP hw0
    have h1 : |(z ^ (2 ^ k)).im| * z.re < (z ^ (2 ^ k)).re * z.re :=
      mul_lt_mul_of_pos_right hwi hzr
    have h2 : (2 : ℝ) ^ k * |z.im| * (z ^ (2 ^ k)).re < z.re * (z ^ (2 ^ k)).re := by
      linarith
    exact lt_of_mul_lt_mul_right h2 hwr.le
  refine ⟨?_, hzr.le⟩
  by_contra him
  have hpos : 0 < |z.im| := abs_pos.mpr him
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (z.re / |z.im|) (by norm_num : (1 : ℝ) < 2)
  have := key n
  rw [div_lt_iff₀ hpos] at hn
  linarith

end Lane3KA.Arxiv261126644

open Lane3KA.Arxiv261126644 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26644_c2.main := by
  intro P hP hR
  have hray : ∀ z ∈ P, z.im = 0 ∧ 0 ≤ z.re := fun z hz => in_ray hP hR hz
  have hdir : ¬ OMA.S_arxiv_2611_26644_c2.IsDirectedCone P := by
    intro hD
    obtain ⟨s, hs1, hs2⟩ := hD Complex.I 0
    have h1 := (hray _ hs1).1
    have h2 := (hray _ hs2).1
    simp at h1 h2
    rw [h2] at h1
    norm_num at h1
  refine ⟨hray, hdir, ?_⟩
  intro hL
  apply hdir
  intro x y
  obtain ⟨⟨s, hs1, hs2, _⟩, _⟩ := hL x y
  exact ⟨s, hs1, hs2⟩
