import OMAStatements.S_arxiv_2312_16776_c2
import Mathlib

namespace Y6_16776
open OMA.S_arxiv_2312_16776_c2

variable {n : ℕ}

lemma ne (i : Fin n) : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne

lemma inv1 (i : Fin n) (S T : Finset (Fin (n + 1))) (h : raise i S = some T) : lower i T = some S := by
  have hn := ne i
  unfold raise at h
  split_ifs at h with h1 h2 <;> cases h
  · have a : i.castSucc ∈ S.erase i.succ := Finset.mem_erase.2 ⟨hn, h2⟩
    have b : i.succ ∉ S.erase i.succ := Finset.notMem_erase _ _
    rw [lower, if_pos a, if_neg b, Finset.insert_erase h1]
  · have a : i.castSucc ∈ insert i.castSucc S := Finset.mem_insert_self _ _
    have b : i.succ ∈ insert i.castSucc S := Finset.mem_insert_of_mem h1
    rw [lower, if_pos a, if_pos b, Finset.erase_insert h2]

lemma inv2 (i : Fin n) (S T : Finset (Fin (n + 1))) (h : lower i T = some S) : raise i S = some T := by
  have hn := (ne i).symm
  unfold lower at h
  split_ifs at h with h1 h2 <;> cases h
  · have a : i.succ ∈ T.erase i.castSucc := Finset.mem_erase.2 ⟨hn, h2⟩
    have b : i.castSucc ∉ T.erase i.castSucc := Finset.notMem_erase _ _
    rw [raise, if_pos a, if_neg b, Finset.insert_erase h1]
  · have a : i.succ ∈ insert i.succ T := Finset.mem_insert_self _ _
    have b : i.castSucc ∈ insert i.succ T := Finset.mem_insert_of_mem h1
    rw [raise, if_pos a, if_pos b, Finset.erase_insert h2]

lemma nonem (i : Fin n) (S T : Finset (Fin (n + 1))) (h : raise i S = some T) : S.Nonempty ∧ T.Nonempty := by
  unfold raise at h
  split_ifs at h with h1 h2 <;> cases h
  · exact ⟨⟨_, h1⟩, ⟨i.castSucc, Finset.mem_erase.2 ⟨ne i, h2⟩⟩⟩
  · exact ⟨⟨_, h1⟩, ⟨i.castSucc, Finset.mem_insert_self _ _⟩⟩

lemma eq_zero (S : Finset (Fin (n + 1))) (hS : S.Nonempty) (h : ∀ i : Fin n, i.succ ∉ S) : S = {0} := by
  refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hS, fun x hx => ?_⟩
  by_contra h0
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 h0
  exact h i hx

lemma reach (S : Finset (Fin (n + 1))) (hS : S.Nonempty) : Relation.ReflTransGen Step S {0} := by
  induction h : ∑ s ∈ S, s.val using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    subst h
    by_cases h0 : ∀ i : Fin n, i.succ ∉ S
    · rw [eq_zero S hS h0]
    push Not at h0
    obtain ⟨i, hi⟩ := h0
    by_cases hc : i.castSucc ∈ S
    · have e : raise i S = some (S.erase i.succ) := by rw [raise, if_pos hi, if_pos hc]
      refine Relation.ReflTransGen.head ⟨i, e⟩ (ih _ ?_ _ (nonem i _ _ e).2 rfl)
      have := Finset.add_sum_erase S (fun s => s.val) hi
      simp only [Fin.val_succ] at this
      omega
    · have e : raise i S = some (insert i.castSucc S) := by rw [raise, if_pos hi, if_neg hc]
      have e' : raise i (insert i.castSucc S) = some ((insert i.castSucc S).erase i.succ) := by
        rw [raise, if_pos (Finset.mem_insert_of_mem hi), if_pos (Finset.mem_insert_self _ _)]
      refine Relation.ReflTransGen.head ⟨i, e⟩ (Relation.ReflTransGen.head ⟨i, e'⟩ (ih _ ?_ _ (nonem i _ _ e').2 rfl))
      have h1 := Finset.add_sum_erase (insert i.castSucc S) (fun s => s.val) (Finset.mem_insert_of_mem hi)
      have h2 := Finset.sum_insert (f := fun s : Fin (n + 1) => s.val) hc
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
      omega

lemma top (S : Finset (Fin (n + 1))) (hS : S.Nonempty) : (∀ i : Fin n, raise i S = none) ↔ S = {0} := by
  constructor
  · intro h
    refine eq_zero S hS fun i hi => ?_
    have := h i
    rw [raise, if_pos hi] at this
    split_ifs at this
  · rintro rfl i
    rw [raise, if_neg]
    rw [Finset.mem_singleton]; exact Fin.succ_ne_zero i

lemma cyc (hn : 2 ≤ n) : ∃ S T : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ T ∧ Step S T ∧ Step T S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let i : Fin (m + 2) := 0
  let j : Fin (m + 2) := 1
  have hij : i.succ = j.castSucc := rfl
  have h02 : i.castSucc ≠ j.castSucc := by simp [i, j, Fin.ext_iff]
  have h12 : j.castSucc ≠ j.succ := ne j
  have hT : j.castSucc ∉ ({i.castSucc, j.succ} : Finset (Fin (m + 2 + 1))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h02.symm, h12⟩
  refine ⟨insert j.castSucc {i.castSucc, j.succ}, {i.castSucc, j.succ}, ⟨_, Finset.mem_insert_self _ _⟩, fun e => ?_, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · exact hT (e ▸ Finset.mem_insert_self _ _)
  · rw [raise, hij, if_pos (Finset.mem_insert_self _ _), if_pos (by simp), Finset.erase_insert hT]
  · rw [raise, if_pos (by simp), if_neg hT]

end Y6_16776

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_16776_c2.main := fun _ =>
  ⟨fun i S T => ⟨⟨Y6_16776.inv1 i S T, Y6_16776.inv2 i S T⟩, Y6_16776.nonem i S T⟩, Y6_16776.reach, Y6_16776.top, Y6_16776.cyc⟩
