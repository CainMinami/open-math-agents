import OMAStatements.S_mo_344209_c2
import Mathlib

namespace W344209
open Polynomial OMA.S_mo_344209_c2

lemma sq {g : MvPolynomial (Fin 2) ℂ} {h : ℂ[X]} (H : SplitsBy g h) (t : ℂ) :
    MvPolynomial.eval ![t ^ 2 - 1, t ^ 3 - t] g = h.eval t ^ 2 := by
  have e := congrArg (Polynomial.aeval t) H
  rw [MvPolynomial.comp_aeval_apply] at e
  have : (fun i => (Polynomial.aeval t) ((![(X ^ 2 - 1 : ℂ[X]), X ^ 3 - X]) i)) = ![t ^ 2 - 1, t ^ 3 - t] := by
    ext i; fin_cases i <;> simp
  rw [this, MvPolynomial.aeval_eq_eval] at e
  simpa [Polynomial.aeval_def] using e

lemma param {s t : ℂ} (h1 : s ^ 2 - 1 = t ^ 2 - 1) (h2 : s ^ 3 - s = t ^ 3 - t) :
    s = t ∨ (s = 1 ∧ t = -1) ∨ (s = -1 ∧ t = 1) := by
  have h3 : (s - t) * (s + t) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h | h
  · left; linear_combination h
  · have hs : s = -t := by linear_combination h
    subst hs
    have h4 : t * ((t - 1) * (t + 1)) = 0 := by linear_combination (-1 / 2) * h2
    rcases mul_eq_zero.1 h4 with h | h
    · left; simp [h]
    · rcases mul_eq_zero.1 h with h | h
      · right; right; have : t = 1 := by linear_combination h
        simp [this]
      · right; left; have : t = -1 := by linear_combination h
        simp [this]

lemma pre {g : MvPolynomial (Fin 2) ℂ} {h : ℂ[X]} (H : SplitsBy g h) :
    preimage g = Set.range (lift h) ∪ Set.range (lift (-h)) := by
  ext ⟨x, y, w⟩
  simp only [preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_range, lift, Prod.mk.injEq, eval_neg]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl, rfl⟩ : ∃ t : ℂ, t ^ 2 - 1 = x ∧ t ^ 3 - t = y := by
      by_cases hx : x = 0
      · subst hx
        have : y = 0 := by simpa using h1
        exact ⟨1, by norm_num, by rw [this]; norm_num⟩
      · refine ⟨y / x, ?_, ?_⟩
        · field_simp; linear_combination h1
        · field_simp; linear_combination y * h1
    rw [sq H] at h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact .inl ⟨t, rfl, rfl, h.symm⟩
    · exact .inr ⟨t, rfl, rfl, h.symm⟩
  · rintro (⟨t, rfl, rfl, rfl⟩ | ⟨t, rfl, rfl, rfl⟩)
    · exact ⟨by ring, (sq H t).symm⟩
    · exact ⟨by ring, by rw [sq H t]; ring⟩

lemma inj (h : ℂ[X]) : Function.Injective (lift h) ↔ h.eval 1 ≠ h.eval (-1) := by
  constructor
  · intro hi he
    have : (1 : ℂ) = -1 := hi (by simp only [lift, he]; norm_num)
    norm_num at this
  · intro hne s t e
    simp only [lift, Prod.mk.injEq] at e
    rcases param e.1 e.2.1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact absurd e.2.2 hne
    · exact absurd e.2.2.symm hne

lemma meet {g : MvPolynomial (Fin 2) ℂ} {h : ℂ[X]} (H : SplitsBy g h) (hi : h.eval 1 ≠ h.eval (-1)) :
    (Set.range (lift h) ∩ Set.range (lift (-h))).ncard = 2 + h.roots.toFinset.card := by
  classical
  have hh : h ≠ 0 := by rintro rfl; simp at hi
  have a := sq H 1
  have b := sq H (-1)
  norm_num at a b
  have hs : h.eval 1 = -h.eval (-1) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (a.symm.trans b) with h | h
    · exact absurd h hi
    · exact h
  have h0 : h.eval 1 ≠ 0 := by
    intro h; apply hi; rw [h] at hs ⊢; linear_combination -hs
  have e : Set.range (lift h) ∩ Set.range (lift (-h))
      = ↑((({1, -1} : Finset ℂ) ∪ h.roots.toFinset).image (lift h)) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_range, Finset.coe_image, Set.mem_image, Finset.coe_union,
      Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Multiset.mem_toFinset,
      mem_roots hh, IsRoot.def]
    constructor
    · rintro ⟨⟨t, rfl⟩, s, hst⟩
      refine ⟨t, ?_, rfl⟩
      simp only [lift, Prod.mk.injEq, eval_neg] at hst
      rcases param hst.1 hst.2.1 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · subst h; right; linear_combination (-1 / 2) * hst.2.2
      · left; right; rfl
      · left; left; rfl
    · rintro ⟨t, (rfl | rfl) | ht, rfl⟩
      · exact ⟨⟨_, rfl⟩, -1, by simp only [lift, eval_neg, hs]; norm_num⟩
      · exact ⟨⟨_, rfl⟩, 1, by simp only [lift, eval_neg, hs]; norm_num⟩
      · exact ⟨⟨_, rfl⟩, t, by simp only [lift, eval_neg, ht]; norm_num⟩
  rw [e, Set.ncard_coe_finset, Finset.card_image_of_injective _ ((inj h).2 hi), Finset.card_union_of_disjoint,
    Finset.card_pair (by norm_num)]
  rw [Finset.disjoint_left]
  intro x hx hr
  rw [Multiset.mem_toFinset, mem_roots hh, IsRoot.def] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact h0 hr
  · rw [hr] at hs; simp at hs; exact h0 hs

lemma root {h : ℂ[X]} (hi : h.eval 1 ≠ h.eval (-1)) : 1 ≤ h.roots.toFinset.card := by
  classical
  have hh : h ≠ 0 := by rintro rfl; simp at hi
  have hd : h.degree ≠ 0 := by
    intro hd
    rw [eq_C_of_degree_eq_zero hd] at hi
    simp at hi
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root h hd
  exact Finset.card_pos.2 ⟨z, by rw [Multiset.mem_toFinset, mem_roots hh]; exact hz⟩

lemma ex : SplitsBy (MvPolynomial.X 0 + 1) X := by
  simp [SplitsBy]

end W344209

open W344209 Polynomial OMA.S_mo_344209_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_344209_c2.main := by
  refine ⟨fun g h H => ⟨pre H, inj h, fun hi => ?_⟩, _, X, rfl, ex, ?_, ?_⟩
  · have hi := (inj h).1 hi
    have := root hi
    rw [meet H hi]
    exact ⟨rfl, by omega⟩
  · rw [inj]; norm_num
  · rw [meet ex (by norm_num)]; simp
