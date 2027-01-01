import OMAStatements.S_arxiv_2610_35567_c2

namespace Lane_arxiv_2610_35567_c2

open OMA.S_arxiv_2610_35567_c2

noncomputable def seg (t : ℝ) : FreeAbelianGroup Seg :=
  if h : 0 < t then FreeAbelianGroup.of ⟨t, h⟩ else 0

theorem seg_pos {t : ℝ} (h : 0 < t) : seg t = FreeAbelianGroup.of ⟨t, h⟩ := dif_pos h

theorem seg_zero : seg 0 = 0 := dif_neg (lt_irrefl 0)

theorem seg_nonpos {t : ℝ} (h : t ≤ 0) : seg t = 0 := dif_neg (not_lt.2 h)

theorem length_seg {t : ℝ} (h : 0 ≤ t) : length (seg t) = t := by
  rcases h.lt_or_eq with h' | h'
  · rw [seg_pos h', length, FreeAbelianGroup.lift_apply_of]
  · rw [← h', seg_zero, map_zero]

theorem sound : ∀ z ∈ cutRel, length z = 0 := by
  intro z hz
  have : cutRel ≤ length.ker := by
    rw [cutRel]
    refine AddSubgroup.closure_le _ |>.2 ?_
    rintro w ⟨a, b, rfl⟩
    simp [AddMonoidHom.mem_ker, length, FreeAbelianGroup.lift_apply_of]
  exact this hz

theorem seg_add {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    seg p + seg q - seg (p + q) ∈ cutRel := by
  rcases hp.lt_or_eq with hp' | hp'
  · rcases hq.lt_or_eq with hq' | hq'
    · have hpq : 0 < p + q := add_pos hp' hq'
      rw [seg_pos hp', seg_pos hq', seg_pos hpq]
      have hmem : FreeAbelianGroup.of (⟨p + q, hpq⟩ : Seg)
          - FreeAbelianGroup.of (⟨p, hp'⟩ : Seg) - FreeAbelianGroup.of (⟨q, hq'⟩ : Seg) ∈ cutRel := by
        refine AddSubgroup.subset_closure ?_
        exact ⟨⟨p, hp'⟩, ⟨q, hq'⟩, rfl⟩
      have : FreeAbelianGroup.of (⟨p, hp'⟩ : Seg) + FreeAbelianGroup.of (⟨q, hq'⟩ : Seg)
          - FreeAbelianGroup.of (⟨p + q, hpq⟩ : Seg)
          = -(FreeAbelianGroup.of (⟨p + q, hpq⟩ : Seg)
          - FreeAbelianGroup.of (⟨p, hp'⟩ : Seg) - FreeAbelianGroup.of (⟨q, hq'⟩ : Seg)) := by
        abel
      rw [this]
      exact neg_mem hmem
    · rw [← hq', seg_zero, add_zero, add_zero, sub_self]
      exact zero_mem _
  · rw [← hp', seg_zero, zero_add, zero_add, sub_self]
    exact zero_mem _

theorem normal (x : FreeAbelianGroup Seg) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ length x = p - q ∧ x - (seg p - seg q) ∈ cutRel := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, 0, le_rfl, le_rfl, by simp, by simp [seg_zero]⟩
  | of a =>
      refine ⟨a.1, 0, a.2.le, le_rfl, ?_, ?_⟩
      · rw [length, FreeAbelianGroup.lift_apply_of]; ring
      · rw [seg_zero, seg_pos a.2, sub_zero]
        have : (FreeAbelianGroup.of (⟨a.1, a.2⟩ : Seg)) = FreeAbelianGroup.of a := by
          congr 1
        rw [this, sub_self]
        exact zero_mem _
  | neg a _ =>
      refine ⟨0, a.1, le_rfl, a.2.le, ?_, ?_⟩
      · rw [map_neg, length, FreeAbelianGroup.lift_apply_of]; ring
      · rw [seg_zero, seg_pos a.2, zero_sub, sub_neg_eq_add]
        have : (FreeAbelianGroup.of (⟨a.1, a.2⟩ : Seg)) = FreeAbelianGroup.of a := by
          congr 1
        rw [this]
        have : -FreeAbelianGroup.of a + FreeAbelianGroup.of a = 0 := by abel
        rw [this]
        exact zero_mem _
  | add u v hu hv =>
      obtain ⟨p₁, q₁, hp₁, hq₁, hl₁, hm₁⟩ := hu
      obtain ⟨p₂, q₂, hp₂, hq₂, hl₂, hm₂⟩ := hv
      refine ⟨p₁ + p₂, q₁ + q₂, by linarith, by linarith, by rw [map_add, hl₁, hl₂]; ring, ?_⟩
      have key : u + v - (seg (p₁ + p₂) - seg (q₁ + q₂))
          = (u - (seg p₁ - seg q₁)) + (v - (seg p₂ - seg q₂))
            + (seg p₁ + seg p₂ - seg (p₁ + p₂))
            - (seg q₁ + seg q₂ - seg (q₁ + q₂)) := by abel
      rw [key]
      exact sub_mem (add_mem (add_mem hm₁ hm₂) (seg_add hp₁ hp₂)) (seg_add hq₁ hq₂)


end Lane_arxiv_2610_35567_c2

open Lane_arxiv_2610_35567_c2 OMA.S_arxiv_2610_35567_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35567_c2.main := by
  refine ⟨sound, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨p, q, hp, hq, hl, hm⟩ := normal (x - y)
    have h0 : length (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hpq : p = q := by rw [h0] at hl; linarith
    have : x - y - (seg p - seg q) ∈ cutRel := hm
    rw [hpq, sub_self, sub_zero] at this
    exact this
  · intro t
    rcases lt_trichotomy 0 t with h | h | h
    · exact ⟨FreeAbelianGroup.of ⟨t, h⟩, by rw [length, FreeAbelianGroup.lift_apply_of]⟩
    · exact ⟨0, by rw [map_zero, h]⟩
    · refine ⟨-FreeAbelianGroup.of ⟨-t, by linarith⟩, ?_⟩
      rw [map_neg, length, FreeAbelianGroup.lift_apply_of]
      ring

