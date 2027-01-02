import OMAStatements.S_arxiv_2512_24221_c2
import Mathlib

open OMA.S_arxiv_2512_24221_c2

namespace Y5_24221

theorem mex_eq (s : Finset ℕ) (k : ℕ) (hk : k ∉ s) (hlt : ∀ j < k, j ∈ s) : mex s = k := by
  unfold mex
  apply le_antisymm (Nat.sInf_le hk)
  by_contra h
  push Not at h
  have hm : sInf {n | n ∉ s} ∈ {n | n ∉ s} := Nat.sInf_mem ⟨k, hk⟩
  exact hm (hlt _ h)

theorem indep {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∀ n (S : Finset α), S.card = n → (∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w) → grundy G S = S.card % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hind
    rw [grundy]
    have hmove : ∀ v ∈ S, move G S v = S.erase v := by
      intro v hv
      ext w
      simp only [move, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hw, hne, _⟩; exact ⟨hne, hw⟩
      · rintro ⟨hne, hw⟩; exact ⟨hw, hne, hind v hv w hw⟩
    have hval : ∀ v ∈ S, grundy G (move G S v) = (S.card - 1) % 2 := by
      intro v hv
      rw [hmove v hv]
      have hc : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
      rw [ih (S.card - 1) (by have := Finset.card_pos.mpr ⟨v, hv⟩; omega) (S.erase v) hc
        (fun x hx y hy => hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)), hc]
    rcases S.eq_empty_or_nonempty with h0 | ⟨v0, hv0⟩
    · subst h0
      simp only [Finset.attach_empty, Finset.image_empty, Finset.card_empty]
      exact mex_eq ∅ 0 (by simp) (fun j hj => absurd hj (Nat.not_lt_zero _))
    · have himg : S.attach.image (fun v => grundy G (move G S v.1)) = {(S.card - 1) % 2} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨v, rfl⟩; exact hval v.1 v.2
        · rintro rfl; exact ⟨⟨v0, hv0⟩, hval v0 hv0⟩
      rw [himg]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v0, hv0⟩
      rcases Nat.even_or_odd S.card with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h1 : (S.card - 1) % 2 = 1 := by omega
        have h2 : S.card % 2 = 0 := by omega
        rw [h1, h2]
        exact mex_eq _ 0 (by simp) (fun j hj => absurd hj (Nat.not_lt_zero _))
      · have h1 : (S.card - 1) % 2 = 0 := by omega
        have h2 : S.card % 2 = 1 := by omega
        rw [h1, h2]
        exact mex_eq _ 1 (by simp) (fun j hj => by simp; omega)

theorem adj_iff (a : ℕ) (i j : Fin (a + 1)) : (starTree a).Adj i j ↔ (i ≠ j ∧ (i = 0 ∨ j = 0)) :=
  Iff.rfl

end Y5_24221

open Y5_24221 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24221_c2.main := by
  refine ⟨fun α _ G _ S h => indep G S.card S rfl h, ?_⟩
  intro a ha
  rw [grundy]
  have hleaves : ∀ T : Finset (Fin (a + 1)), (0 : Fin (a + 1)) ∉ T →
      ∀ v ∈ T, ∀ w ∈ T, ¬ (starTree a).Adj v w := by
    intro T hT v hv w hw hadj
    rw [adj_iff] at hadj
    rcases hadj.2 with h | h
    · exact hT (h ▸ hv)
    · exact hT (h ▸ hw)
  have hc : move (starTree a) Finset.univ 0 = ∅ := by
    ext w
    simp only [move, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hne, hn⟩
    exact hn ((adj_iff _ _ _).mpr ⟨hne.symm, Or.inl rfl⟩)
  have hl : ∀ v : Fin (a + 1), v ≠ 0 →
      move (starTree a) Finset.univ v = (Finset.univ.erase 0).erase v := by
    intro v hv
    ext w
    simp only [move, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨hne, hn⟩
      refine ⟨hne, fun h0 => hn ((adj_iff _ _ _).mpr ⟨fun h => hne h.symm, Or.inr h0⟩)⟩
    · rintro ⟨hne, h0⟩
      refine ⟨hne, fun h => ?_⟩
      rw [adj_iff] at h
      rcases h.2 with h' | h'
      · exact hv h'
      · exact h0 h'
  have hcard : ∀ v : Fin (a + 1), v ≠ 0 → ((Finset.univ.erase 0).erase v).card = a - 1 := by
    intro v hv
    rw [Finset.card_erase_of_mem (by simp [hv]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hval : ∀ v : Fin (a + 1), v ≠ 0 →
      grundy (starTree a) (move (starTree a) Finset.univ v) = (a - 1) % 2 := by
    intro v hv
    rw [hl v hv, indep (starTree a) _ _ rfl (hleaves _ (by simp)), hcard v hv]
  have h0val : grundy (starTree a) (move (starTree a) Finset.univ 0) = 0 := by
    rw [hc, indep (starTree a) _ _ rfl (by simp)]; rfl
  have h1 : (1 : Fin (a + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    exact one_ne_zero this
  have himg : Finset.univ.attach.image (fun v => grundy (starTree a) (move (starTree a) Finset.univ v.1))
      = {0, (a - 1) % 2} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨v, _⟩, rfl⟩
      by_cases hv : v = 0
      · subst hv; exact Or.inl h0val
      · exact Or.inr (hval v hv)
    · rintro (rfl | rfl)
      · exact ⟨⟨0, Finset.mem_univ _⟩, h0val⟩
      · exact ⟨⟨1, Finset.mem_univ _⟩, hval 1 h1⟩
  rw [himg]
  split_ifs with he
  · have : (a - 1) % 2 = 1 := by omega
    rw [this]
    exact mex_eq _ 2 (by simp) (fun j hj => by simp; omega)
  · have : (a - 1) % 2 = 0 := by omega
    rw [this]
    exact mex_eq _ 1 (by simp) (fun j hj => by simp; omega)
