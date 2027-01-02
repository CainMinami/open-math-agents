import OMAStatements.S_arxiv_1803_06728_c2
import Mathlib

namespace AxA1803

open OMA.S_arxiv_1803_06728_c2

lemma hdir_cases (y : ℤ) : (hdir y = 1 ∧ y % 2 = 0) ∨ (hdir y = -1 ∧ y % 2 = 1) := by
  unfold hdir; split_ifs with h <;> omega

lemma vdir_cases (x : ℤ) : (vdir x = 1 ∧ x % 2 = 0) ∨ (vdir x = -1 ∧ x % 2 = 1) := by
  unfold vdir; split_ifs with h <;> omega

lemma hstep_inj {A B : ℤ × ℤ} (h : hstep A = hstep B) : A = B := by
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  simp only [hstep, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h2
  ext <;> simp <;> omega

lemma vstep_inj {A B : ℤ × ℤ} (h : vstep A = vstep B) : A = B := by
  obtain ⟨a1, a2⟩ := A
  obtain ⟨b1, b2⟩ := B
  simp only [vstep, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  ext <;> simp <;> omega

lemma hstep_ne_vstep (P : ℤ × ℤ) : hstep P ≠ vstep P := by
  obtain ⟨a, b⟩ := P
  intro h
  simp only [hstep, vstep, Prod.mk.injEq] at h
  rcases hdir_cases b with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

lemma cross {P R1 R2 : ℤ × ℤ} (h1 : hstep P = vstep R1) (h2 : vstep P = hstep R2) : R1 = R2 := by
  obtain ⟨a, b⟩ := P
  obtain ⟨r, s⟩ := R1
  obtain ⟨t, u⟩ := R2
  simp only [hstep, vstep, Prod.mk.injEq] at h1 h2
  obtain ⟨e1, e2⟩ := h1
  obtain ⟨e3, e4⟩ := h2
  have hv := vdir_cases a
  have hh := hdir_cases b
  have hu := hdir_cases u
  have hr := vdir_cases r
  ext <;> simp <;> omega

lemma entered (n : ℕ) (ω : ℕ → ℤ × ℤ)
    (hs : ∀ k < n, ω (k + 1) = hstep (ω k) ∨ ω (k + 1) = vstep (ω k))
    (hinj : ∀ i ≤ n, ∀ j ≤ n, ω i = ω j → i = j) (j : ℕ) (hj : j ≤ n) (hj0 : j ≠ 0) :
    ∃ k < n, ω k ≠ ω n ∧ ω j = (ω (k + 1)) ∧ (ω (k + 1) = hstep (ω k) ∨ ω (k + 1) = vstep (ω k)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  refine ⟨k, by omega, fun h => ?_, rfl, hs k (by omega)⟩
  have := hinj k (by omega) n le_rfl h
  omega

theorem aux : type_of% @OMA.S_arxiv_1803_06728_c2.main := by
  intro n ω h0 hs hD hinj
  have hP := hD n le_rfl
  have F1 : ∀ j ≤ n, ω j = hstep (ω n) → ∃ k < n, InWedge (ω k) ∧ hstep (ω n) = vstep (ω k) ∧ ω (k + 1) = hstep (ω n) := by
    intro j hj hjq
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [h0] at hjq
      generalize ω n = P at hjq hP
      obtain ⟨p1, p2⟩ := P
      simp only [hstep, Prod.mk.injEq, InWedge] at hjq hP
      rcases hdir_cases p2 with ⟨e, e2⟩ | ⟨e, e2⟩ <;> omega
    obtain ⟨k, hk, hne, hjk, hst⟩ := entered n ω hs hinj j hj hj0
    refine ⟨k, hk, hD k hk.le, ?_, hjk ▸ hjq⟩
    rcases hst with h | h
    · exact absurd (hstep_inj (hjq.symm.trans (hjk.trans h))).symm hne
    · rw [← hjq, hjk, h]
  have F2 : ∀ j ≤ n, ω j = vstep (ω n) → ∃ k < n, InWedge (ω k) ∧ vstep (ω n) = hstep (ω k) ∧ ω (k + 1) = vstep (ω n) := by
    intro j hj hjq
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [h0] at hjq
      generalize ω n = P at hjq hP
      obtain ⟨p1, p2⟩ := P
      simp only [vstep, Prod.mk.injEq, InWedge] at hjq hP
      rcases vdir_cases p1 with ⟨e, e2⟩ | ⟨e, e2⟩ <;> omega
    obtain ⟨k, hk, hne, hjk, hst⟩ := entered n ω hs hinj j hj hj0
    refine ⟨k, hk, hD k hk.le, ?_, hjk ▸ hjq⟩
    rcases hst with h | h
    · rw [← hjq, hjk, h]
    · exact absurd (vstep_inj (hjq.symm.trans (hjk.trans h))).symm hne
  by_contra H
  push Not at H
  by_cases A1 : InWedge (hstep (ω n))
  · by_cases A2 : InWedge (vstep (ω n))
    · obtain ⟨i1, hi1, e1⟩ := H _ (Or.inl rfl) A1
      obtain ⟨i2, hi2, e2⟩ := H _ (Or.inr rfl) A2
      obtain ⟨k1, hk1, -, c1, d1⟩ := F1 i1 hi1 e1
      obtain ⟨k2, hk2, -, c2, d2⟩ := F2 i2 hi2 e2
      have hq := cross c1 c2
      have hkk := hinj k1 hk1.le k2 hk2.le hq
      subst hkk
      exact hstep_ne_vstep (ω n) (d1.symm.trans d2)
    · obtain ⟨i1, hi1, e1⟩ := H _ (Or.inl rfl) A1
      obtain ⟨k1, hk1, W, c1, -⟩ := F1 i1 hi1 e1
      generalize ω n = P at A1 A2 c1 hP
      generalize ω k1 = R at c1 W
      obtain ⟨p1, p2⟩ := P
      obtain ⟨r1, r2⟩ := R
      simp only [hstep, vstep, Prod.mk.injEq, InWedge] at A1 A2 c1 W hP
      have := hdir_cases p2
      have := vdir_cases p1
      have := vdir_cases r1
      omega
  · have A2 : InWedge (vstep (ω n)) := by
      generalize ω n = P at A1 hP ⊢
      obtain ⟨p1, p2⟩ := P
      simp only [hstep, vstep, InWedge] at A1 hP ⊢
      have := hdir_cases p2
      have := vdir_cases p1
      omega
    obtain ⟨i2, hi2, e2⟩ := H _ (Or.inr rfl) A2
    obtain ⟨k2, hk2, W, c2, -⟩ := F2 i2 hi2 e2
    generalize ω n = P at A1 A2 c2 hP
    generalize ω k2 = R at c2 W
    obtain ⟨p1, p2⟩ := P
    obtain ⟨r1, r2⟩ := R
    simp only [hstep, vstep, Prod.mk.injEq, InWedge] at A1 A2 c2 W hP
    have := hdir_cases p2
    have := vdir_cases p1
    have := hdir_cases r2
    omega

end AxA1803

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728_c2.main := AxA1803.aux
