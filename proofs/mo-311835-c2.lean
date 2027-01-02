import OMAStatements.S_mo_311835_c2
import Mathlib

namespace HodgeSL2Aux

open OMA.S_mo_311835_c2

theorem ident (a b c : ℝ) (h : a ^ 2 + b * c = 0) (z w : ℂ) :
    (num a b z w * (starRingEnd ℂ) (den a c z w)).im = w.im + z.im * K a b c w := by
  simp only [num, den, K, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
  linear_combination (-(z.re ^ 2 + z.im ^ 2) * w.im) * h

theorem act_im (a b c : ℝ) (z w : ℂ) :
    (act a b c z w).im =
      (num a b z w * (starRingEnd ℂ) (den a c z w)).im / Complex.normSq (den a c z w) := by
  unfold act
  rw [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem pos_of (a b c : ℝ) (h : a ^ 2 + b * c = 0) (z w : ℂ)
    (hpos : 0 < w.im + z.im * K a b c w) : 0 < (act a b c z w).im := by
  rw [act_im, ident a b c h]
  have hden : den a c z w ≠ 0 := by
    intro h0
    have := ident a b c h z w
    rw [h0] at this
    simp at this
    linarith
  exact div_pos hpos (Complex.normSq_pos.2 hden)

theorem num_pos_of (a b c : ℝ) (h : a ^ 2 + b * c = 0) (z w : ℂ)
    (hpos : 0 < (act a b c z w).im) : 0 < w.im + z.im * K a b c w := by
  rw [act_im, ident a b c h] at hpos
  have hn : 0 ≤ Complex.normSq (den a c z w) := Complex.normSq_nonneg _
  rcases hn.lt_or_eq with hn | hn
  · exact (div_pos_iff_of_pos_right hn).1 hpos
  · rw [← hn, div_zero] at hpos
    exact absurd hpos (lt_irrefl 0)

theorem part2 (a b c : ℝ) (h : a ^ 2 + b * c = 0) (w : ℂ) :
    (∃ T : ℝ, ∀ z : ℂ, T < z.im → 0 < (act a b c z w).im) ↔
      (0 < K a b c w ∨ (K a b c w = 0 ∧ 0 < w.im)) := by
  constructor
  · rintro ⟨T, hT⟩
    rcases lt_trichotomy (K a b c w) 0 with hK | hK | hK
    · exfalso
      set t : ℝ := max (T + 1) ((|w.im| + 1) / (-K a b c w)) with ht
      have h1 : T < t := by
        have := le_max_left (T + 1) ((|w.im| + 1) / (-K a b c w))
        linarith
      have h2 : (|w.im| + 1) / (-K a b c w) ≤ t := le_max_right _ _
      have hnK : 0 < -K a b c w := by linarith
      have h3 : |w.im| + 1 ≤ t * (-K a b c w) := by
        rwa [div_le_iff₀ hnK] at h2
      have := num_pos_of a b c h (Complex.I * t) w (hT _ (by simpa using h1))
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im] at this
      have hab := le_abs_self w.im
      nlinarith
    · right
      refine ⟨hK, ?_⟩
      have := num_pos_of a b c h (Complex.I * (T + 1)) w (hT _ (by simp))
      rw [hK] at this
      simpa using this
    · exact Or.inl hK
  · rintro (hK | ⟨hK, hw⟩)
    · refine ⟨|w.im| / K a b c w, fun z hz => pos_of a b c h z w ?_⟩
      rw [div_lt_iff₀ hK] at hz
      have hab := neg_abs_le w.im
      linarith
    · refine ⟨0, fun z _ => pos_of a b c h z w ?_⟩
      rw [hK]
      simpa using hw

theorem K_sign (a b c : ℝ) (h : a ^ 2 + b * c = 0) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (w : ℂ)
    (hw : w.im ≠ 0) : K a b c w ≠ 0 ∧ (0 < K a b c w ↔ (c < 0 ∨ (c = 0 ∧ 0 < b))) := by
  have key : -c * K a b c w = (a - c * w.re) ^ 2 + c ^ 2 * w.im ^ 2 := by
    simp only [K, Complex.normSq_apply]
    linear_combination (-1) * h
  have hw2 : 0 < w.im ^ 2 := by positivity
  have hcw : c ≠ 0 → 0 < c ^ 2 * w.im ^ 2 := fun hc0 => by positivity
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have hpos : 0 < -c * K a b c w := by
      rw [key]; have := hcw hc.ne; have := sq_nonneg (a - c * w.re); linarith
    have : 0 < K a b c w := by nlinarith
    exact ⟨this.ne', by simp [this, hc]⟩
  · subst hc
    have ha : a = 0 := by nlinarith
    subst ha
    have hb : b ≠ 0 := by tauto
    have hK : K 0 b 0 w = b := by simp [K]
    rw [hK]
    exact ⟨hb, by simp⟩
  · have hneg : -c * K a b c w > 0 := by
      rw [key]; have := hcw hc.ne'; have := sq_nonneg (a - c * w.re); linarith
    have : K a b c w < 0 := by nlinarith
    refine ⟨this.ne, ?_⟩
    constructor
    · intro h'; linarith
    · rintro (h' | ⟨h', _⟩) <;> linarith

theorem orbit (a b c : ℝ) (h : a ^ 2 + b * c = 0) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (∃ g : Matrix (Fin 2) (Fin 2) ℝ, g.det = 1 ∧ g * !![0, 1; 0, 0] = !![a, b; c, -a] * g) ↔
      (c < 0 ∨ (c = 0 ∧ 0 < b)) := by
  constructor
  · rintro ⟨g, hdet, hg⟩
    rw [Matrix.det_fin_two] at hdet
    have e00 := congrFun (congrFun hg 0) 0
    have e01 := congrFun (congrFun hg 0) 1
    have e10 := congrFun (congrFun hg 1) 0
    have e11 := congrFun (congrFun hg 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    have hb : b = g 0 0 ^ 2 := by
      linear_combination (-(g 0 0)) * e01 + (g 0 1) * e00 - b * hdet
    have hc : c = -(g 1 0) ^ 2 := by
      linear_combination (g 1 0) * e11 - (g 1 1) * e10 - c * hdet
    rcases lt_or_eq_of_le (show c ≤ 0 by rw [hc]; nlinarith) with h' | h'
    · exact Or.inl h'
    · right
      refine ⟨h', ?_⟩
      have hq : g 1 0 = 0 := by nlinarith
      rw [hq] at hdet
      have hp : g 0 0 ≠ 0 := by
        intro hp; rw [hp] at hdet; simp at hdet
      rw [hb]; positivity
  · rintro (hc | ⟨hc, hb⟩)
    · set q : ℝ := Real.sqrt (-c) with hqdef
      have hq2 : q ^ 2 = -c := Real.sq_sqrt (by linarith)
      have hq : 0 < q := Real.sqrt_pos.2 (by linarith)
      clear_value q
      have hc' : c = -q ^ 2 := by linarith
      subst hc'
      refine ⟨!![-a / q, -1 / q; q, 0], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]; field_simp; ring
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
          linarith [h]
    · subst hc
      have ha : a = 0 := by nlinarith
      subst ha
      set p : ℝ := Real.sqrt b with hpdef
      have hp2 : p ^ 2 = b := Real.sq_sqrt hb.le
      have hp : 0 < p := Real.sqrt_pos.2 hb
      refine ⟨!![p, 0; 0, 1 / p], ?_, ?_⟩
      · norm_num [Matrix.det_fin_two_of, hp.ne']
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith [hp2]

end HodgeSL2Aux

theorem OMA.solution : type_of% @OMA.S_mo_311835_c2.main := by
  intro a b c h hne
  refine ⟨HodgeSL2Aux.ident a b c h, HodgeSL2Aux.part2 a b c h, fun w hw => ?_⟩
  rw [HodgeSL2Aux.part2 a b c h, HodgeSL2Aux.orbit a b c h hne]
  obtain ⟨hK0, hK⟩ := HodgeSL2Aux.K_sign a b c h hne w hw
  rw [← hK]
  constructor
  · rintro (h' | ⟨h', _⟩)
    · exact h'
    · exact absurd h' hK0
  · exact Or.inl
