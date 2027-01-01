import OMAStatements.S_arxiv_2207_11505_c2
import Mathlib

namespace P2207
open OMA.S_arxiv_2207_11505_c2 MeasureTheory

lemma two_div : (1:ℝ) / √2 + 1 / √2 = √2 := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  field_simp; nlinarith

lemma ftc {a b : ℝ} {f f' : ℝ → ℝ} (h : Adm a b f f') : ∫ x in a..b, f' x = f b - f a := by
  obtain ⟨hab, hd, hc, -, -⟩ := h
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
  · exact fun x hx => (hd x hx).continuousWithinAt
  · exact fun x hx => (hd x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · exact (by rwa [Set.uIcc_of_le hab.le] : ContinuousOn f' (Set.uIcc a b)).intervalIntegrable

lemma key {a b : ℝ} {f f' : ℝ → ℝ} (h : Adm a b f f') :
    len a b f' + ∫ x in a..b, (1 - √(-f' x)) ^ 2 = (b - f b) + (f a - a) := by
  have hF := ftc h
  obtain ⟨hab, hd, hc, hn, -⟩ := h
  have hs : ContinuousOn (fun x => √(-f' x)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]; exact hc.neg.sqrt
  have hc' : ContinuousOn f' (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab.le]
  have e : ∫ x in a..b, (1 - √(-f' x)) ^ 2 = ∫ x in a..b, ((1 - f' x) - 2 * √(-f' x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have := Real.sq_sqrt (show 0 ≤ -f' x by linarith [hn x hx])
    simp only; nlinarith
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hF]
  · simp [len]; ring
  · simp
  · exact hc'.intervalIntegrable
  · exact (continuousOn_const.sub hc').intervalIntegrable
  · exact (continuousOn_const.mul hs).intervalIntegrable

lemma ends {a b : ℝ} {f f' : ℝ → ℝ} (h : Adm a b f f') : b - f b ≤ 1 / √2 ∧ f a - a ≤ 1 / √2 := by
  have h1 := h.2.2.2.2 a (Set.left_mem_Icc.2 h.1.le)
  have h2 := h.2.2.2.2 b (Set.right_mem_Icc.2 h.1.le)
  constructor
  · linarith [le_abs_self b, neg_abs_le (f b)]
  · linarith [neg_abs_le a, le_abs_self (f a)]

lemma bound {a b : ℝ} {f f' : ℝ → ℝ} (h : Adm a b f f') : len a b f' ≤ √2 := by
  have h1 := key h
  have h2 := ends h
  have h3 : 0 ≤ ∫ x in a..b, (1 - √(-f' x)) ^ 2 :=
    intervalIntegral.integral_nonneg h.1.le fun x _ => sq_nonneg _
  linarith [two_div]

lemma seg (c : ℝ) (hc : |c| < 1 / √2) : ∃ a b f', Adm a b (fun x => c - x) f' ∧ len a b f' = √2 := by
  have h2 := two_div
  set s := 1 / √2
  have hs : 0 < s := by positivity
  obtain ⟨h3, h4⟩ := abs_lt.1 hc
  refine ⟨(c - s) / 2, (c + s) / 2, fun _ => -1, ⟨by linarith, ?_, continuousOn_const, by simp, ?_⟩, ?_⟩
  · intro x _
    simpa using ((hasDerivAt_id x).const_sub c).hasDerivWithinAt
  · rintro x ⟨hx1, hx2⟩
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases (c - x) with ⟨e', _⟩ | ⟨e', _⟩ <;>
      simp only [e, e'] <;> linarith
  · simp [len]; linarith

lemma eqcase {a b : ℝ} {f f' : ℝ → ℝ} (h : Adm a b f f') : len a b f' = √2 ↔
        (∃ c, ∀ x ∈ Set.Icc a b, f x = c - x) ∧ f a - a = 1 / √2 ∧ b - f b = 1 / √2 := by
  have h1 := key h
  have h2 := ends h
  have h3 : 0 ≤ ∫ x in a..b, (1 - √(-f' x)) ^ 2 :=
    intervalIntegral.integral_nonneg h.1.le fun x _ => sq_nonneg _
  have h4 := two_div
  have hF := ftc h
  obtain ⟨hab, hd, hc, hn, hD⟩ := h
  have ma := Set.left_mem_Icc.2 hab.le
  have mb := Set.right_mem_Icc.2 hab.le
  constructor
  · intro hL
    refine ⟨?_, by linarith, by linarith⟩
    have h0 : ∫ x in a..b, (1 - √(-f' x)) ^ 2 = 0 := by linarith
    have hcs : ContinuousOn (fun x => (1 - √(-f' x)) ^ 2) (Set.Icc a b) :=
      (continuousOn_const.sub hc.neg.sqrt).pow 2
    have hz : ∀ x ∈ Set.Icc a b, f' x = -1 := by
      intro x hx
      by_contra hne
      have hpos : 0 < ∫ x in a..b, (1 - √(-f' x)) ^ 2 := by
        apply intervalIntegral.integral_pos hab hcs (fun x _ => sq_nonneg _)
        refine ⟨x, hx, ?_⟩
        apply lt_of_le_of_ne (sq_nonneg _)
        intro h5
        have h6 : √(-f' x) = 1 := by
          have := pow_eq_zero_iff (two_ne_zero) |>.1 h5.symm
          linarith
        have h7 := Real.sq_sqrt (show 0 ≤ -f' x by linarith [hn x hx])
        rw [h6] at h7
        apply hne; linarith
      linarith
    refine ⟨f a + a, ?_⟩
    have hk := constant_of_has_deriv_right_zero (f := fun x => f x + x) (a := a) (b := b)
      (fun x hx => ((hd x hx).continuousWithinAt).add continuousWithinAt_id) (fun x hx => by
        have hx' := Set.Ico_subset_Icc_self hx
        have := ((hd x hx').add (hasDerivWithinAt_id x _))
        rw [hz x hx'] at this
        rw [neg_add_cancel] at this
        exact this.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
    intro x hx
    have := hk x hx
    linarith
  · rintro ⟨⟨c, hx⟩, h5, h6⟩
    have hz : ∀ x ∈ Set.Icc a b, f' x = -1 := by
      intro x hxx
      have h7 : HasDerivWithinAt f (-1) (Set.Icc a b) x := by
        have : HasDerivWithinAt (fun x => c - x) (-1) (Set.Icc a b) x := by
          simpa using ((hasDerivAt_id x).const_sub c).hasDerivWithinAt
        exact this.congr hx (hx x hxx)
      exact (uniqueDiffOn_Icc hab x hxx).eq_deriv _ (hd x hxx) h7
    have h0 : ∫ x in a..b, (1 - √(-f' x)) ^ 2 = 0 := by
      rw [show (0:ℝ) = ∫ x in a..b, (0:ℝ) by simp]
      apply intervalIntegral.integral_congr
      intro x hxx
      rw [Set.uIcc_of_le hab.le] at hxx
      simp [hz x hxx]
    linarith

end P2207

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11505_c2.main := by
  refine ⟨⟨?_, ?_⟩, fun a b f f' h => P2207.eqcase h, P2207.seg⟩
  · obtain ⟨a, b, f', h, e⟩ := P2207.seg 0 (by simp)
    exact ⟨a, b, _, f', h, e.symm⟩
  · rintro _ ⟨a, b, f, f', h, rfl⟩
    exact P2207.bound h
