import OMAStatements.S_arxiv_2408_09589_c2
import Mathlib

section

open Finset OMA.S_arxiv_2408_09589_c2

namespace KB1_2408

variable {n : ℕ} {H M : Finset (Finset (Fin n))}

/-- Neighbours of `x` in a graph given as a finset of 2-sets. -/
def nbr (H : Finset (Finset (Fin n))) (x : Fin n) : Finset (Fin n) := {w | {x, w} ∈ H}

lemma mem_nbr {x w : Fin n} : w ∈ nbr H x ↔ {x, w} ∈ H := by
  simp [nbr]

lemma codeg_le (hU : IsUniform 2 H) (x : Fin n) : codeg H {x} ≤ (nbr H x).card := by
  refine card_le_card_of_surjOn (fun w => {x, w}) fun e he => ?_
  simp at he
  obtain ⟨w, hw⟩ := card_eq_one.1 (show (e.erase x).card = 1 by rw [card_erase_of_mem he.2, hU _ he.1])
  have h : {x, w} = e := by rw [← insert_erase he.2, hw]
  exact ⟨w, mem_nbr.2 (h ▸ he.1), h⟩

/-- In a pairwise disjoint family covering `S`, `S` is counted by its pieces. -/
lemma card_eq_sum_inter (hM : (M : Set (Finset (Fin n))).PairwiseDisjoint id) (S : Finset (Fin n))
    (hS : S ⊆ M.biUnion id) : S.card = ∑ f ∈ M, (S ∩ f).card := by
  rw [← card_biUnion (hM.mono fun f => (inter_subset_right : S ∩ f ⊆ f)), ← inter_biUnion]
  exact congrArg card (inter_eq_left.2 hS).symm

end KB1_2408

open KB1_2408

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09589_c2.main := by
  intro n hn2 hn
  rw [Nat.even_iff] at hn
  refine IsLeast.csInf_eq ⟨fun H hU hdeg => ?_, fun t ht => not_lt.1 fun hlt => ?_⟩
  · obtain ⟨M, ⟨hMH, hMd⟩, hmax⟩ := Set.exists_max_image
      {M : Finset _ | M ⊆ H ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id} card (Set.toFinite _) ⟨∅, by simp⟩
    refine ⟨M, hMH, hMd, fun u => by_contra fun hu => ?_⟩
    set C := M.biUnion id
    have huC : u ∉ C := by simpa [C] using hu
    have key : ∀ N ⊆ M, ∀ P ⊆ H, (P : Set (Finset (Fin n))).PairwiseDisjoint id → N.card < P.card →
        (∀ p ∈ P, ∀ z ∈ p, z ∈ C → ∃ f ∈ N, z ∈ f) → False := by
      intro N hN P hP hPd hlt h
      have hd : ∀ p ∈ P, ∀ g ∈ M \ N, Disjoint p g := fun p hp g hg => disjoint_left.2 fun z hz hzg => by
        obtain ⟨hg, hgN⟩ := mem_sdiff.1 hg
        obtain ⟨f, hf, hzf⟩ := h p hp z hz (mem_biUnion.2 ⟨g, hg, hzg⟩)
        exact disjoint_left.1 (hMd (hN hf) hg (ne_of_mem_of_not_mem hf hgN)) hzf hzg
      have := hmax (P ∪ (M \ N)) ⟨union_subset hP (sdiff_subset.trans hMH), by
        rw [coe_union]
        exact hPd.union (hMd.subset (coe_subset.2 sdiff_subset)) fun p hp g hg _ => hd p hp g hg⟩
      rw [card_union_of_disjoint, card_sdiff_of_subset hN] at this
      · have := card_le_card hN
        omega
      · refine disjoint_left.2 fun p hp hg => ?_
        simpa [disjoint_self.1 (hd p hp p hg)] using hU p (hP hp)
    have hNC : ∀ x ∉ C, nbr H x ⊆ C := fun x hx w hw => by_contra fun hwC =>
      key ∅ (empty_subset _) {{x, w}} (by simpa using mem_nbr.1 hw) (by simp) (by simp) (by simp [hx, hwC])
    have h2 : C.card = M.card * 2 := (card_biUnion hMd).trans (sum_const_nat fun e he => hU e (hMH he))
    have := (card_lt_univ_of_notMem huC).trans_eq (Fintype.card_fin n)
    obtain ⟨v, hv, hvu⟩ := exists_mem_ne (show 1 < Cᶜ.card by simp [card_compl]; omega) u
    rw [mem_compl] at hv
    have aug : ∀ f ∈ M, ∀ a ∈ f, ∀ b ∈ f, a ≠ b → {u, a} ∈ H → {v, b} ∈ H → False :=
      fun f hf a ha b hb hab h h' => by
      have haC : a ∈ C := mem_biUnion.2 ⟨f, hf, ha⟩
      have hbC : b ∈ C := mem_biUnion.2 ⟨f, hf, hb⟩
      have hd : Disjoint ({u, a} : Finset (Fin n)) {v, b} := by
        rw [disjoint_left]; grind
      exact key {f} (singleton_subset_iff.2 hf) {{u, a}, {v, b}} (by simp [insert_subset_iff, *])
        (by rw [coe_pair]; exact (Set.pairwiseDisjoint_singleton _ id).insert fun _ h _ => h ▸ hd)
        (by simp [card_pair (hd.ne (insert_ne_empty _ _))]) (by simp [*])
    have hedge : ∀ f ∈ M, (nbr H u ∩ f).card + (nbr H v ∩ f).card ≤ 2 := fun f hf => by
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hU _ (hMH hf))
      have A1 := aug _ hf a (by simp) b (by simp) hab
      have A2 := aug _ hf b (by simp) a (by simp) hab.symm
      rw [inter_comm, inter_comm (nbr H v)]
      simp only [← filter_mem_eq_inter, card_filter, sum_pair hab, mem_nbr]
      grind
    have := sum_le_card_nsmul M _ 2 hedge
    rw [sum_add_distrib, ← card_eq_sum_inter hMd _ (hNC u huC), ← card_eq_sum_inter hMd _ (hNC v hv),
      smul_eq_mul] at this
    have := (hdeg {u} (card_singleton u)).trans (codeg_le hU u)
    have := (hdeg {v} (card_singleton v)).trans (codeg_le hU v)
    omega
  · obtain ⟨A, -, hA⟩ := exists_subset_card_eq (show n / 2 - 1 ≤ (univ : Finset (Fin n)).card by
      simp; omega)
    let H := (A ×ˢ Aᶜ).image fun p => ({p.1, p.2} : Finset (Fin n))
    have hU : IsUniform 2 H := forall_mem_image.2 fun p h =>
      card_pair (ne_of_mem_of_not_mem (mem_product.1 h).1 (mem_compl.1 (mem_product.1 h).2))
    obtain ⟨M, hMH, hMd, hcov⟩ := ht H hU fun S hS => by
      obtain ⟨w, rfl⟩ := card_eq_one.1 hS
      have key : ∀ T : Finset (Fin n), w ∉ T → (∀ x ∈ T, {w, x} ∈ H) → T.card ≤ codeg H {w} := fun T hw h =>
        card_le_card_of_injOn (fun x => {w, x}) (fun x hx => mem_filter.2 ⟨h x hx, by simp⟩) fun x hx y _ e => by
          have := Finset.ext_iff.1 e x
          grind
      by_cases hw : w ∈ A
      · exact le_trans (by simp [card_compl]; omega)
          (key Aᶜ (by simpa) fun x hx => mem_image.2 ⟨(w, x), mem_product.2 ⟨hw, hx⟩, rfl⟩)
      · exact le_trans (by omega)
          (key A hw fun x hx => mem_image.2 ⟨(x, w), mem_product.2 ⟨hx, mem_compl.2 hw⟩, pair_comm _ _⟩)
    have : A.card = Aᶜ.card := by
      rw [card_eq_sum_inter hMd A fun x _ => mem_biUnion.2 (hcov x),
        card_eq_sum_inter hMd Aᶜ fun x _ => mem_biUnion.2 (hcov x)]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨⟨a, b⟩, h, rfl⟩ := mem_image.1 (hMH he)
      simp at h
      simp [h.1, h.2]
    simp [card_compl] at this
    omega

end
