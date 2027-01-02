import OMAStatements.S_arxiv_2108_04075_c2
import Mathlib

namespace QS21
open OMA.S_arxiv_2108_04075_c2 Classical

variable {V : Type} [Fintype V] (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ)

lemma bit_mem {S : Finset V} {i : V} (h : i ∈ S) : bit S i = 1 := if_pos h
lemma bit_not {S : Finset V} {i : V} (h : i ∉ S) : bit S i = 0 := if_neg h
lemma bit_nonneg (S : Finset V) (i : V) : 0 ≤ bit S i := by unfold bit; split_ifs <;> norm_num
lemma bit_le (S : Finset V) (i : V) : bit S i ≤ 1 := by unfold bit; split_ifs <;> norm_num

lemma cost_eq (S : Finset V) : ∑ i, c i * bit S i = ∑ i ∈ S, c i := by
  simp [bit, Finset.sum_ite_mem]

lemma card_eq (S : Finset V) : ∑ i, bit S i = S.card := by
  simp [bit, Finset.sum_ite_mem]

lemma bit_mono {S T : Finset V} (h : S ⊆ T) (i : V) : bit S i ≤ bit T i := by
  by_cases hi : i ∈ S
  · rw [bit_mem hi, bit_mem (h hi)]
  · rw [bit_not hi]; exact bit_nonneg _ _

lemma H_cover (S : Finset V) (h : IsCover E S) : H E w c S = ∑ i ∈ S, c i := by
  unfold H
  rw [cost_eq, Finset.sum_eq_zero, zero_add]
  intro e he
  rcases h e he with h | h <;> rw [bit_mem h] <;> ring

lemma term_mono (hw : ∀ e ∈ E, 0 ≤ w e) {S T : Finset V} (h : S ⊆ T) :
    ∀ e ∈ E, w e * (1 - bit T e.1) * (1 - bit T e.2) ≤ w e * (1 - bit S e.1) * (1 - bit S e.2) := by
  intro e he
  have h1 := bit_mono h e.1
  have h2 := bit_mono h e.2
  have h3 := bit_le T e.1
  have h4 := bit_le T e.2
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) (hw e he)

/-- adding an endpoint `i` of an uncovered edge -/
lemma H_insert (hw : ∀ e ∈ E, 0 ≤ w e) (S : Finset V) (i : V) (hi : i ∉ S) :
    H E w c (insert i S) ≤ H E w c S + c i ∧
    ∀ e ∈ E, e.1 ∉ S → e.2 ∉ S → (i = e.1 ∨ i = e.2) → H E w c (insert i S) ≤ H E w c S + c i - w e := by
  have hm := term_mono E w hw (Finset.subset_insert i S)
  constructor
  · unfold H
    rw [cost_eq, cost_eq, Finset.sum_insert hi]
    linarith [Finset.sum_le_sum hm]
  · intro e he h1 h2 h3
    unfold H
    rw [cost_eq, cost_eq, Finset.sum_insert hi, ← Finset.add_sum_erase _ _ he,
      ← Finset.add_sum_erase E (fun e => w e * (1 - bit S e.1) * (1 - bit S e.2)) he]
    have h4 := Finset.sum_le_sum (s := E.erase e) (fun e' he' => hm e' (Finset.mem_of_mem_erase he'))
    have h5 : w e * (1 - bit (insert i S) e.1) * (1 - bit (insert i S) e.2) = 0 := by
      rcases h3 with h | h
      · rw [bit_mem (i := e.1) (by rw [h]; exact Finset.mem_insert_self _ _)]; ring
      · rw [bit_mem (i := e.2) (by rw [h]; exact Finset.mem_insert_self _ _)]; ring
    have h6 : w e * (1 - bit S e.1) * (1 - bit S e.2) = w e := by rw [bit_not h1, bit_not h2]; ring
    simp only [h5, h6]
    linarith

lemma H_erase (hw : ∀ e ∈ E, 0 ≤ w e) (hc : ∀ i, 0 ≤ c i) (S : Finset V) (i : V) (hi : i ∈ S) :
    H E w c (S.erase i) ≤ H E w c S + ∑ e ∈ E with e.1 = i ∨ e.2 = i, w e := by
  unfold H
  rw [cost_eq, cost_eq, ← Finset.add_sum_erase S _ hi, Finset.sum_filter]
  have : ∑ e ∈ E, w e * (1 - bit (S.erase i) e.1) * (1 - bit (S.erase i) e.2) ≤
      (∑ e ∈ E, w e * (1 - bit S e.1) * (1 - bit S e.2)) + ∑ e ∈ E, if e.1 = i ∨ e.2 = i then w e else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hwe := hw e he
    split_ifs with h
    · have h1 := bit_le S e.1
      have h2 := bit_le S e.2
      have h3 := bit_nonneg (S.erase i) e.1
      have h4 := bit_nonneg (S.erase i) e.2
      have h5 := bit_le (S.erase i) e.1
      have h6 := bit_le (S.erase i) e.2
      have a1 : w e * (1 - bit (S.erase i) e.1) * (1 - bit (S.erase i) e.2) ≤ w e := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right hwe (by nlinarith)
      have a2 : 0 ≤ w e * (1 - bit S e.1) * (1 - bit S e.2) :=
        mul_nonneg (mul_nonneg hwe (by linarith)) (by linarith)
      linarith
    · push Not at h
      have h1 : bit (S.erase i) e.1 = bit S e.1 := by simp [bit, h.1]
      have h2 : bit (S.erase i) e.2 = bit S e.2 := by simp [bit, h.2]
      rw [h1, h2, add_zero]
  linarith [hc i]

/-- general scheme: if every minimiser of `F` is feasible, and `F = G` on feasible points, minimisers agree -/
lemma scheme (F G : Finset V → ℝ) (P : Finset V → Prop) (h1 : ∀ S, (∀ T, F S ≤ F T) → P S)
    (h2 : ∀ S, P S → F S = G S) (S : Finset V) :
    (∀ T, F S ≤ F T) ↔ P S ∧ ∀ T, P T → G S ≤ G T := by
  constructor
  · intro h
    have hS := h1 S h
    exact ⟨hS, fun T hT => by rw [← h2 S hS, ← h2 T hT]; exact h T⟩
  · rintro ⟨hS, h⟩ T
    obtain ⟨M, hM⟩ := Finite.exists_min F
    have hP := h1 M hM
    exact ((h2 S hS).le.trans ((h M hP).trans (h2 M hP).ge)).trans (hM T)

end QS21

open QS21 OMA.S_arxiv_2108_04075_c2 Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_04075_c2.main := by
  refine ⟨fun V _ E w c hw hc => ⟨fun hA S => ?_, fun B s hs hB1 hB2 S => ?_⟩, ?_⟩
  · refine scheme (H E w c) (fun S => ∑ i ∈ S, c i) (IsCover E) (fun S hS e he => ?_)
      (fun S hS => H_cover E w c S hS) S
    by_contra hcon
    push Not at hcon
    have := hA e he
    rcases min_lt_iff.1 this with h | h
    · linarith [(H_insert E w c hw S e.1 hcon.1).2 e he hcon.1 hcon.2 (Or.inl rfl), hS (insert e.1 S)]
    · linarith [(H_insert E w c hw S e.2 hcon.2).2 e he hcon.1 hcon.2 (Or.inr rfl), hS (insert e.2 S)]
  · refine scheme (HB E w c B s) (H E w c) (fun S => S.card = s) (fun S hS => ?_)
      (fun S hS => by simp only [HB, card_eq, hS]; ring) S
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
        by_contra hall
        push Not at hall
        rw [(Finset.eq_univ_iff_forall).2 hall, Finset.card_univ] at h
        omega
      have h1 := hS (insert i S)
      have h2 := (H_insert E w c hw S i hi).1
      have h3 := hB1 i
      have hB : 0 < B := lt_of_le_of_lt (hc i) h3
      simp only [HB, card_eq, Finset.card_insert_of_notMem hi] at h1
      push_cast at h1
      have h4 : (S.card : ℝ) + 1 ≤ s := by exact_mod_cast h
      nlinarith
    · obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      have h1 := hS (S.erase i)
      have h2 := H_erase E w c hw hc S i hi
      have h3 := hB2 i
      have hB : 0 < B := lt_of_le_of_lt (hc i) (hB1 i)
      have h5 : ((S.erase i).card : ℝ) = S.card - 1 := by
        rw [Finset.card_erase_of_mem hi, Nat.cast_sub (by omega)]; simp
      simp only [HB, card_eq, h5] at h1
      have h4 : (s : ℝ) + 1 ≤ S.card := by exact_mod_cast h
      nlinarith
  · refine ⟨4, {(0, 1), (2, 3)}, fun _ => 10, fun _ _ => by norm_num, fun S hS hcard => ?_⟩
    have h1 := hS {0, 2}
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard
    have h02 : ({0, 2} : Finset (Fin 4)).card = 2 := Finset.card_pair (by decide)
    simp only [HB, card_eq, h02, Finset.card_singleton] at h1
    have n1 : (0 : Fin 4) ≠ 1 := by decide
    have n2 : (0 : Fin 4) ≠ 2 := by decide
    have n3 : (0 : Fin 4) ≠ 3 := by decide
    have n4 : (1 : Fin 4) ≠ 2 := by decide
    have n5 : (1 : Fin 4) ≠ 3 := by decide
    have n6 : (2 : Fin 4) ≠ 3 := by decide
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;>
      norm_num [H, bit, n1, n2, n3, n4, n5, n6, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm] at h1
