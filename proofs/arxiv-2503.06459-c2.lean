import OMAStatements.S_arxiv_2503_06459_c2
import Mathlib

namespace Y3_06459
open MeasureTheory OMA.S_arxiv_2503_06459_c2

lemma img (l m : Fin 3 → ℝ) : (fun p : ℝ × ℝ × ℝ => p.2.1) '' GT3 l m =
    Set.Icc (max (max (l 1) (m 0)) (max (m 1) (m 0 + m 1 - l 1))) (min (l 0) (m 0 + m 1 - l 2)) := by
  ext a
  constructor
  · rintro ⟨⟨x, a, b⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, rfl⟩
    simp only at *
    exact ⟨max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith)), le_min (by linarith) (by linarith)⟩
  · rintro ⟨h, h'⟩
    have a1 := (le_max_left _ _).trans ((le_max_left _ _).trans h)
    have a2 := (le_max_right _ _).trans ((le_max_left _ _).trans h)
    have a3 := (le_max_left _ _).trans ((le_max_right _ _).trans h)
    have a4 := (le_max_right _ _).trans ((le_max_right _ _).trans h)
    have a5 := h'.trans (min_le_left _ _)
    have a6 := h'.trans (min_le_right _ _)
    refine ⟨(m 0, a, m 0 + m 1 - a), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp only <;> linarith

/-- the length, for patterns with the same total sum -/
noncomputable def len (l m : Fin 3 → ℝ) : ℝ := min (min (l 0 - l 1) (l 1 - l 2))
      (min (l 0 - max (m 0) (max (m 1) (m 2))) (min (m 0) (min (m 1) (m 2)) - l 2))

lemma le_len (l m : Fin 3 → ℝ) (t : ℝ) : t ≤ len l m ↔
    t ≤ l 0 - l 1 ∧ t ≤ l 1 - l 2 ∧ ∀ i, t ≤ l 0 - m i ∧ t ≤ m i - l 2 := by
  have e1 : ∀ s, t ≤ l 0 - s ↔ s ≤ l 0 - t := fun s => ⟨fun h => by linarith, fun h => by linarith⟩
  have e2 : ∀ s, t ≤ s - l 2 ↔ t + l 2 ≤ s := fun s => ⟨fun h => by linarith, fun h => by linarith⟩
  unfold len
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero_pi, le_min_iff, e1 (max _ _), e2 (min _ _), max_le_iff]
  simp only [e1, e2, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff]
  tauto

lemma len_eq (l m : Fin 3 → ℝ) (hs : ∑ i, m i = ∑ i, l i) :
    min (l 0) (m 0 + m 1 - l 2) - max (max (l 1) (m 0)) (max (m 1) (m 0 + m 1 - l 1)) = len l m := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
  refine eq_of_forall_le_iff fun t => ?_
  have e : ∀ A B : ℝ, t ≤ A - B ↔ B ≤ A - t := fun A B => ⟨fun h => by linarith, fun h => by linarith⟩
  have e' : ∀ s A : ℝ, s ≤ A - t ↔ s + t ≤ A := fun A B => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [le_len, e, max_le_iff, max_le_iff, max_le_iff, e', e', e', e', le_min_iff, le_min_iff, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨b1, b2⟩, b3, b4⟩
    refine ⟨by linarith, by linarith, fun i => ?_⟩
    fin_cases i <;> constructor <;> simp <;> linarith
  · rintro ⟨a, b, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

lemma vol_eq (l m : Fin 3 → ℝ) (hs : ∑ i, m i = ∑ i, l i) : vol l m = ENNReal.ofReal (len l m) := by
  unfold vol
  rw [img, Real.volume_Icc, len_eq l m hs]

lemma len_perm (l m : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : len l (m ∘ σ) = len l m := by
  refine eq_of_forall_le_iff fun t => ?_
  rw [le_len, le_len]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact σ.forall_congr_left.trans (by simp)

lemma len_pos (l m : Fin 3 → ℝ) : 0 < len l m ↔ l 2 < l 1 ∧ l 1 < l 0 ∧ ∀ i, l 2 < m i ∧ m i < l 0 := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := (le_len l m _).1 le_rfl
    exact ⟨by linarith, by linarith, fun i => ⟨by linarith [(c i).2], by linarith [(c i).1]⟩⟩
  · rintro ⟨a, b, c⟩
    have c0 := c 0; have c1 := c 1; have c2 := c 2
    unfold len
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min ?_ ?_)
    · exact sub_pos.2 (max_lt c0.2 (max_lt c1.2 c2.2))
    · exact sub_pos.2 (lt_min c0.1 (lt_min c1.1 c2.1))

end Y3_06459

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459_c2.main := by
  intro l m _ _ hs
  refine ⟨?_, Y3_06459.vol_eq l m hs, fun σ => ?_, ?_⟩
  · rintro ⟨x, a, b⟩ ⟨-, -, -, -, -, -, h7, h8⟩ ⟨x', a', b'⟩ ⟨-, -, -, -, -, -, h7', h8'⟩ h
    simp only at h h7 h8 h7' h8'
    subst h
    have : b = b' := by linarith
    rw [h7, h7', this]
  · have hs' : ∑ i, (m ∘ σ) i = ∑ i, l i := by rw [← hs]; exact Equiv.sum_comp σ m
    rw [Y3_06459.vol_eq l m hs, Y3_06459.vol_eq l _ hs', Y3_06459.len_perm]
  · rw [Y3_06459.vol_eq l m hs, ENNReal.ofReal_pos, Y3_06459.len_pos]
