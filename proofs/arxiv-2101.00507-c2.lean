import OMAStatements.S_arxiv_2101_00507_c2
import Mathlib

namespace WE02a

open OMA.S_arxiv_2101_00507_c2 SimpleGraph Finset

lemma adj_iff {n s : ℕ} {u v : Fin n} :
    (satGraph n s).Adj u v ↔ u ≠ v ∧ (u.val < s - 2 ∨ v.val < s - 2) := Iff.rfl

lemma card_low (n k : ℕ) (h : k ≤ n) : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  rw [Fin.card_filter_val_lt]; omega

lemma cliqueFree (n s : ℕ) (_hs : 3 ≤ s) (hn : s ≤ n) : (satGraph n s).CliqueFree s := by
  intro S hS
  have hc := hS.card_eq
  set A := S.filter (fun i : Fin n => i.val < s - 2)
  set B := S.filter (fun i : Fin n => ¬ i.val < s - 2)
  have hAB : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
  have hA : A.card ≤ s - 2 := by
    calc A.card ≤ (Finset.univ.filter (fun i : Fin n => i.val < s - 2)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [A, Finset.mem_filter] at hx
          simp [hx.2]
      _ = s - 2 := card_low n (s - 2) (by omega)
  have hB : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    simp only [B, Finset.mem_filter] at ha hb
    have := adj_iff.1 (hS.isClique ha.1 hb.1 hab)
    rcases this.2 with h | h
    · exact ha.2 h
    · exact hb.2 h
  omega

lemma saturated (n s : ℕ) (_hs : 3 ≤ s) (hn : s ≤ n) (u v : Fin n) (huv : u ≠ v)
    (hnot : ¬ (satGraph n s).Adj u v) : ¬ (satGraph n s ⊔ edge u v).CliqueFree s := by
  have hu : ¬ u.val < s - 2 := fun h => hnot (adj_iff.2 ⟨huv, Or.inl h⟩)
  have hv : ¬ v.val < s - 2 := fun h => hnot (adj_iff.2 ⟨huv, Or.inr h⟩)
  intro hfree
  apply hfree (insert u (insert v ({i : Fin n | i.val < s - 2} : Finset (Fin n))))
  constructor
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_ofPred_eq] at ha hb
    rw [sup_adj]
    by_cases ha' : a.val < s - 2
    · exact Or.inl (adj_iff.2 ⟨hab, Or.inl ha'⟩)
    by_cases hb' : b.val < s - 2
    · exact Or.inl (adj_iff.2 ⟨hab, Or.inr hb'⟩)
    right
    rw [edge_adj]
    refine ⟨?_, hab⟩
    rcases ha with rfl | rfl | ha
    · rcases hb with rfl | rfl | hb
      · exact absurd rfl hab
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd hb hb'
    · rcases hb with rfl | rfl | hb
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hab
      · exact absurd hb hb'
    · exact absurd ha ha'
  · have hvn : v ∉ ({i : Fin n | i.val < s - 2} : Finset (Fin n)) := by simp [hv]
    have hun : u ∉ insert v ({i : Fin n | i.val < s - 2} : Finset (Fin n)) := by
      simp [hu, huv]
    rw [Finset.card_insert_of_notMem hun, Finset.card_insert_of_notMem hvn,
      card_low n (s - 2) (by omega)]
    omega

lemma degree_eq (n s : ℕ) (hn : s ≤ n) (v : Fin n) :
    (satGraph n s).degree v = if v.val < s - 2 then n - 1 else s - 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  split_ifs with hv
  · have : ({w | (satGraph n s).Adj v w} : Finset (Fin n)) = Finset.univ.erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, adj_iff]
      constructor
      · intro h; exact ⟨fun e => h.1 e.symm, trivial⟩
      · intro h; exact ⟨fun e => h.1 e.symm, Or.inl hv⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · have : ({w | (satGraph n s).Adj v w} : Finset (Fin n)) =
        ({i : Fin n | i.val < s - 2} : Finset (Fin n)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj_iff]
      constructor
      · intro h
        rcases h.2 with h2 | h2
        · exact absurd h2 hv
        · exact h2
      · intro h
        refine ⟨?_, Or.inr h⟩
        rintro rfl
        exact hv h
    rw [this, card_low n (s - 2) (by omega)]

end WE02a

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00507_c2.main := by
  intro n s hs hn
  refine ⟨⟨WE02a.cliqueFree n s hs hn, WE02a.saturated n s hs hn⟩, ?_⟩
  intro t
  simp_rw [WE02a.degree_eq n s hn, apply_ite (fun x => Nat.choose x t)]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    WE02a.card_low n (s - 2) (by omega)]
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n => i.val < s - 2)
  rw [WE02a.card_low n (s - 2) (by omega), Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (Finset.univ.filter (fun i : Fin n => ¬ i.val < s - 2)).card = n - s + 2 := by
    omega
  rw [h3]
