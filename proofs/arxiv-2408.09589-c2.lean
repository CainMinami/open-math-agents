import OMAStatements.S_arxiv_2408_09589_c2
import Mathlib

namespace KB1_2408

open Finset OMA.S_arxiv_2408_09589_c2

variable {n : ℕ}

/-- Neighbours of `x` in a graph given as a finset of 2-sets. -/
def nbr (H : Finset (Finset (Fin n))) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun w => ({x, w} : Finset (Fin n)) ∈ H

lemma mem_nbr {H : Finset (Finset (Fin n))} {x w : Fin n} : w ∈ nbr H x ↔ ({x, w} : Finset (Fin n)) ∈ H := by
  simp [nbr]

lemma codeg_le (H : Finset (Finset (Fin n))) (hU : IsUniform 2 H) (x : Fin n) :
    codeg H {x} ≤ (nbr H x).card := by
  unfold codeg
  calc (H.filter fun e => {x} ⊆ e).card
      ≤ ((nbr H x).image fun w => ({x, w} : Finset (Fin n))).card := by
        apply card_le_card
        intro e he
        rw [mem_filter, singleton_subset_iff] at he
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hU _ he.1)
        rw [mem_image]
        rcases mem_insert.mp he.2 with rfl | hb
        · exact ⟨b, mem_nbr.2 he.1, rfl⟩
        · rw [mem_singleton] at hb
          subst hb
          exact ⟨a, mem_nbr.2 (by rw [pair_comm]; exact he.1), pair_comm _ _⟩
    _ ≤ _ := card_image_le

/-- In a family of pairwise disjoint sets, a set inside their union is counted by its pieces. -/
lemma card_eq_sum_inter (M : Finset (Finset (Fin n)))
    (hM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) (S : Finset (Fin n))
    (hS : ∀ x ∈ S, ∃ e ∈ M, x ∈ e) : S.card = ∑ f ∈ M, (S ∩ f).card := by
  have hSeq : S = M.biUnion fun f => S ∩ f := by
    ext x
    simp only [mem_biUnion, mem_inter]
    constructor
    · intro hx
      obtain ⟨e, he, hxe⟩ := hS x hx
      exact ⟨e, he, hx, hxe⟩
    · rintro ⟨e, -, hx, -⟩
      exact hx
  conv_lhs => rw [hSeq]
  rw [card_biUnion]
  intro e he f hf hef
  exact Disjoint.mono inter_subset_right inter_subset_right (hM e he f hf hef)

lemma card_inter_pair (s : Finset (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    (s ∩ {a, b}).card = (if a ∈ s then 1 else 0) + (if b ∈ s then 1 else 0) := by
  rw [inter_comm, ← filter_mem_eq_inter, card_filter, sum_pair hab]

lemma pos (hn : Even n) (H : Finset (Finset (Fin n))) (hU : IsUniform 2 H)
    (hdeg : ∀ S : Finset (Fin n), S.card = 1 → n / 2 ≤ codeg H S) : HasPerfectMatching H := by
  set F := H.powerset.filter (fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) with hF
  have hne : F.Nonempty := ⟨∅, by simp [hF]⟩
  obtain ⟨M, hMF, hmax⟩ := F.exists_max_image Finset.card hne
  simp only [hF, mem_filter, mem_powerset] at hMF
  obtain ⟨hMH, hMd⟩ := hMF
  have hmax' : ∀ M', M' ⊆ H → (∀ e ∈ M', ∀ f ∈ M', e ≠ f → Disjoint e f) → M'.card ≤ M.card :=
    fun M' h1 h2 => hmax M' (by rw [hF]; exact mem_filter.2 ⟨mem_powerset.2 h1, h2⟩)
  refine ⟨M, hMH, hMd, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu⟩ := hcon
  set C := M.biUnion id with hC
  have h2 : ∀ e ∈ M, e.card = 2 := fun e he => hU e (hMH he)
  have hCcard : C.card = 2 * M.card := by
    rw [hC, card_biUnion (t := id) (fun e he f hf hef => hMd e he f hf hef)]
    simp only [id]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have memC : ∀ x, x ∈ C ↔ ∃ e ∈ M, x ∈ e := fun x => by simp [hC]
  have huC : u ∉ C := fun h => by
    obtain ⟨e, he, hue⟩ := (memC u).1 h
    exact hu e he hue
  -- the uncovered vertices
  have hCle : C.card ≤ n := by
    simpa using card_le_univ C
  have hUcard : Cᶜ.card = n - 2 * M.card := by
    rw [card_compl, Fintype.card_fin, hCcard]
  have hU2 : 1 < Cᶜ.card := by
    have h1 : 0 < Cᶜ.card := card_pos.2 ⟨u, mem_compl.2 huC⟩
    obtain ⟨r, hr⟩ := hn
    omega
  obtain ⟨v, hvU, hvu⟩ := (one_lt_card_iff_nontrivial.1 hU2).exists_ne u
  have hvC : v ∉ C := mem_compl.1 hvU
  -- maximality: no edge between two uncovered vertices
  have noext : ∀ x w, x ∉ C → w ∉ C → ({x, w} : Finset (Fin n)) ∈ H → False := by
    intro x w hx hw hxw
    have hxe : ∀ e ∈ M, x ∉ e := fun e he h => hx ((memC x).2 ⟨e, he, h⟩)
    have hwe : ∀ e ∈ M, w ∉ e := fun e he h => hw ((memC w).2 ⟨e, he, h⟩)
    have hnot : ({x, w} : Finset (Fin n)) ∉ M := fun h => hxe _ h (by simp)
    have hd : ∀ e ∈ M, Disjoint ({x, w} : Finset (Fin n)) e := by
      intro e he
      rw [disjoint_left]
      intro z hz hze
      rcases mem_insert.1 hz with rfl | hz
      · exact hxe e he hze
      · rw [mem_singleton] at hz; subst hz; exact hwe e he hze
    have := hmax' (insert {x, w} M) (insert_subset hxw hMH) (by
      intro e he g hg heg
      rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 hg with rfl | hg
      · exact absurd rfl heg
      · exact hd g hg
      · exact (hd e he).symm
      · exact hMd e he g hg heg)
    rw [card_insert_of_notMem hnot] at this
    omega
  -- augmentation: no alternating path u - a - b - v through a matching edge {a, b}
  have aug : ∀ f ∈ M, ∀ a b : Fin n, f = {a, b} → a ≠ b → ∀ x y : Fin n, x ∉ C → y ∉ C → x ≠ y →
      ({x, a} : Finset (Fin n)) ∈ H → ({y, b} : Finset (Fin n)) ∈ H → False := by
    intro f hf a b hfab hab x y hx hy hxy hxa hyb
    have hxe : ∀ e ∈ M, x ∉ e := fun e he h => hx ((memC x).2 ⟨e, he, h⟩)
    have hye : ∀ e ∈ M, y ∉ e := fun e he h => hy ((memC y).2 ⟨e, he, h⟩)
    have haf : a ∈ f := by rw [hfab]; simp
    have hbf : b ∈ f := by rw [hfab]; simp
    have hax : a ≠ x := fun h => hxe f hf (h ▸ haf)
    have hay : a ≠ y := fun h => hye f hf (h ▸ haf)
    have hbx : b ≠ x := fun h => hxe f hf (h ▸ hbf)
    have hby : b ≠ y := fun h => hye f hf (h ▸ hbf)
    have hoth : ∀ g ∈ M.erase f, a ∉ g ∧ b ∉ g := by
      intro g hg
      have hgf : g ≠ f := ne_of_mem_erase hg
      have hdis := hMd f hf g (mem_of_mem_erase hg) hgf.symm
      exact ⟨disjoint_left.1 hdis haf, disjoint_left.1 hdis hbf⟩
    have hd1 : ∀ g ∈ M.erase f, Disjoint ({x, a} : Finset (Fin n)) g := by
      intro g hg
      rw [disjoint_left]
      intro z hz hzg
      rcases mem_insert.1 hz with rfl | hz
      · exact hxe g (mem_of_mem_erase hg) hzg
      · rw [mem_singleton] at hz; subst hz; exact (hoth g hg).1 hzg
    have hd2 : ∀ g ∈ M.erase f, Disjoint ({y, b} : Finset (Fin n)) g := by
      intro g hg
      rw [disjoint_left]
      intro z hz hzg
      rcases mem_insert.1 hz with rfl | hz
      · exact hye g (mem_of_mem_erase hg) hzg
      · rw [mem_singleton] at hz; subst hz; exact (hoth g hg).2 hzg
    have hd12 : Disjoint ({x, a} : Finset (Fin n)) {y, b} := by
      rw [disjoint_left]
      intro z hz hz'
      simp only [mem_insert, mem_singleton] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with h | h
      · exact hxy h
      · exact hbx h.symm
      · exact hay h
      · exact hab h
    have h1 : ({y, b} : Finset (Fin n)) ∉ M.erase f := fun h => hye _ (mem_of_mem_erase h) (by simp)
    have h2' : ({x, a} : Finset (Fin n)) ∉ insert {y, b} (M.erase f) := by
      rw [mem_insert]
      rintro (h | h)
      · have : x ∈ ({y, b} : Finset (Fin n)) := h ▸ (by simp)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h'
        · exact hxy h'
        · exact hbx h'.symm
      · exact hxe _ (mem_of_mem_erase h) (by simp)
    have hcard := hmax' (insert {x, a} (insert {y, b} (M.erase f)))
      (by
        intro e he
        rcases mem_insert.1 he with rfl | he
        · exact hxa
        rcases mem_insert.1 he with rfl | he
        · exact hyb
        · exact hMH (mem_of_mem_erase he))
      (by
        intro e he g hg heg
        rcases mem_insert.1 he with rfl | he
        · rcases mem_insert.1 hg with rfl | hg
          · exact absurd rfl heg
          rcases mem_insert.1 hg with rfl | hg
          · exact hd12
          · exact hd1 g hg
        rcases mem_insert.1 he with rfl | he
        · rcases mem_insert.1 hg with rfl | hg
          · exact hd12.symm
          rcases mem_insert.1 hg with rfl | hg
          · exact absurd rfl heg
          · exact hd2 g hg
        · rcases mem_insert.1 hg with rfl | hg
          · exact (hd1 e he).symm
          rcases mem_insert.1 hg with rfl | hg
          · exact (hd2 e he).symm
          · exact hMd e (mem_of_mem_erase he) g (mem_of_mem_erase hg) heg)
    rw [card_insert_of_notMem h2', card_insert_of_notMem h1, card_erase_of_mem hf] at hcard
    have : 0 < M.card := card_pos.mpr ⟨f, hf⟩
    omega
  -- neighbourhoods of the two uncovered vertices lie in the covered set
  have hNsub : ∀ x, x ∉ C → ∀ w ∈ nbr H x, ∃ e ∈ M, w ∈ e := by
    intro x hx w hw
    by_contra hw'
    exact noext x w hx (fun h => hw' ((memC w).1 h)) (mem_nbr.1 hw)
  have hedge : ∀ f ∈ M, (nbr H u ∩ f).card + (nbr H v ∩ f).card ≤ 2 := by
    intro f hf
    obtain ⟨a, b, hab, hfab⟩ := card_eq_two.mp (h2 f hf)
    have A1 := aug f hf a b hfab hab u v huC hvC hvu.symm
    have A2 := aug f hf b a (by rw [hfab, pair_comm]) hab.symm u v huC hvC hvu.symm
    rw [hfab, card_inter_pair _ hab, card_inter_pair _ hab]
    simp only [mem_nbr]
    split_ifs with c1 c2 c3 c4 c3 c4 c2 c3 c4 c3 c4 <;> first | omega | (exfalso; tauto)
  have hsum : (nbr H u).card + (nbr H v).card ≤ 2 * M.card := by
    rw [card_eq_sum_inter M hMd _ (hNsub u huC), card_eq_sum_inter M hMd _ (hNsub v hvC),
      ← sum_add_distrib]
    calc ∑ f ∈ M, ((nbr H u ∩ f).card + (nbr H v ∩ f).card) ≤ ∑ _f ∈ M, 2 := sum_le_sum hedge
      _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have du := le_trans (hdeg {u} (card_singleton u)) (codeg_le H hU u)
  have dv := le_trans (hdeg {v} (card_singleton v)) (codeg_le H hU v)
  obtain ⟨r, hr⟩ := hn
  omega

lemma neg (hn2 : 2 ≤ n) (hn : Even n) : ∃ H : Finset (Finset (Fin n)), IsUniform 2 H ∧
    (∀ S : Finset (Fin n), S.card = 1 → n / 2 - 1 ≤ codeg H S) ∧ ¬ HasPerfectMatching H := by
  set A : Finset (Fin n) := univ.filter fun i => (i : ℕ) < n / 2 - 1 with hA
  have hAcard : A.card = n / 2 - 1 := by
    rw [hA, Fin.card_filter_val_lt]; omega
  refine ⟨(univ.powersetCard 2).filter fun e => 0 < (e ∩ A).card, ?_, ?_, ?_⟩
  · intro e he
    exact (mem_powersetCard.1 (mem_filter.1 he).1).2
  · intro S hS
    obtain ⟨w, rfl⟩ := card_eq_one.1 hS
    have key : ∀ T : Finset (Fin n), w ∉ T → (∀ x ∈ T, 0 < (({w, x} : Finset (Fin n)) ∩ A).card) →
        T.card ≤ codeg ((univ.powersetCard 2).filter fun e => 0 < (e ∩ A).card) {w} := by
      intro T hwT hT
      unfold codeg
      rw [← card_image_of_injOn (f := fun x => ({w, x} : Finset (Fin n)))]
      · apply card_le_card
        intro e he
        obtain ⟨x, hx, rfl⟩ := mem_image.1 he
        have hxw : w ≠ x := fun h => hwT (h ▸ hx)
        simp only [mem_filter, mem_powersetCard, subset_univ, true_and, singleton_subset_iff]
        exact ⟨⟨card_pair hxw, hT x hx⟩, by simp⟩
      · intro x hx y hy hxy
        have hxw : x ≠ w := fun h => hwT (h ▸ hx)
        have : x ∈ ({w, y} : Finset (Fin n)) := by
          have h' : ({w, x} : Finset (Fin n)) = {w, y} := hxy
          rw [← h']; simp
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h
        · exact absurd h hxw
        · exact h
    by_cases hwA : w ∈ A
    · have := key (univ.erase w) (by simp) (by
        intro x _
        exact card_pos.2 ⟨w, by simp [hwA]⟩)
      rw [card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin] at this
      omega
    · have := key A hwA (by
        intro x hx
        exact card_pos.2 ⟨x, by simp [hx]⟩)
      omega
  · rintro ⟨M, hMH, hMd, hcov⟩
    have hsA := card_eq_sum_inter M hMd A (fun x _ => hcov x)
    have hsB := card_eq_sum_inter M hMd Aᶜ (fun x _ => hcov x)
    have hge : ∀ e ∈ M, 1 ≤ (A ∩ e).card := by
      intro e he
      have := (mem_filter.1 (hMH he)).2
      rw [inter_comm]; exact this
    have hle : ∀ e ∈ M, (Aᶜ ∩ e).card ≤ 1 := by
      intro e he
      have h1 := (mem_filter.1 (hMH he)).2
      have h2 := (mem_powersetCard.1 (mem_filter.1 (hMH he)).1).2
      have h3 := card_inter_add_card_sdiff e A
      have h4 : Aᶜ ∩ e = e \ A := by ext; simp [and_comm]
      rw [h4]; omega
    have c1 : M.card ≤ A.card := by
      rw [hsA]
      calc M.card = ∑ _e ∈ M, 1 := by simp
        _ ≤ _ := sum_le_sum hge
    have c2 : Aᶜ.card ≤ M.card := by
      rw [hsB]
      calc ∑ e ∈ M, (Aᶜ ∩ e).card ≤ ∑ _e ∈ M, 1 := sum_le_sum hle
        _ = M.card := by simp
    rw [card_compl, Fintype.card_fin] at c2
    obtain ⟨r, hr⟩ := hn
    omega

end KB1_2408

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09589_c2.main := by
  intro n hn2 hn
  unfold OMA.S_arxiv_2408_09589_c2.m
  apply le_antisymm
  · apply Nat.sInf_le
    intro H hU hdeg
    exact KB1_2408.pos hn H hU hdeg
  · apply le_csInf
    · exact ⟨n / 2, fun H hU hdeg => KB1_2408.pos hn H hU hdeg⟩
    · intro t ht
      by_contra hlt
      push Not at hlt
      obtain ⟨H, hU, hdeg, hno⟩ := KB1_2408.neg hn2 hn
      exact hno (ht H hU (fun S hS => le_trans (by omega) (hdeg S hS)))
