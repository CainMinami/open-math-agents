import OMAStatements.S_mo_337619_c2

namespace OMA.S_mo_337619_c2

variable {n m : ℕ} (A : Network n) (B : Network m)

private theorem penalty_zero {α : Type} (s : Finset α) (d w : ℚ) :
    penalty s.card d w = 0 ↔ s.Nonempty ∧ d < w := by
  rw [← Finset.card_pos]
  unfold penalty
  split
  · simp_all
  · split <;> simp_all [Nat.pos_of_ne_zero]

private theorem exact_loss (f : Plan n m) : loss A B f = 0 ↔ Valid A B f := by
  unfold loss
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a c hac
      apply Finset.disjoint_left.mpr
      intro b ha hc
      exact hac (Option.some.inj ((Finset.mem_filter.mp ha).2.symm.trans
        (Finset.mem_filter.mp hc).2))
    · intro a
      simpa only [cost, penalty_zero] using h (.inl a) (Finset.mem_univ _)
    · intro a c hac he
      simpa only [cost, if_pos (And.intro hac he), penalty_zero] using
        h (.inr (a,c)) (Finset.mem_univ _)
  · rintro ⟨_, hn, he⟩ (a | ⟨a,c⟩) _
    · simpa only [cost, penalty_zero] using hn a
    · by_cases h : a < c ∧ A.graph.Adj a c
      · simpa only [cost, if_pos h, penalty_zero] using he a c h.1 h.2
      · simp only [cost, if_neg h]

private theorem bound (f : Plan n m) : loss A B f ≤ 102 * (n + n * n) := by
  have hp (k : ℕ) (d w : ℚ) : penalty k d w ≤ 102 := by
    unfold penalty
    split_ifs <;> omega
  calc
    loss A B f ≤ ∑ _t : Task n, (102 : ℕ) := by
      apply Finset.sum_le_sum
      rintro (a | ⟨a,c⟩) _
      · exact hp _ _ _
      · rw [cost]
        split
        · exact hp _ _ _
        · exact Nat.zero_le _
    _ = _ := by simp [Task, Nat.mul_comm 102]

private theorem best_le (f : Plan n m) (xs : List (Fin m × Option (Fin n)))
    (b : Fin m) (a : Option (Fin n)) (h : (b,a) ∈ xs) :
    loss A B (best A B f xs) ≤ loss A B (Function.update f b a) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨i,j⟩ := x
    rw [best]
    rcases List.mem_cons.mp h with e | hm
    · cases e
      split <;> omega
    · have := ih hm
      split <;> omega

private theorem descent (k : ℕ) (f : Plan n m) (hk : loss A B f ≤ k) :
    (∀ b a, loss A B (descend A B k f) ≤
      loss A B (Function.update (descend A B k f) b a)) ∧
    loss A B (descend A B k f) ≤ loss A B f := by
  induction k generalizing f with
  | zero =>
    rw [descend]
    exact ⟨fun _ _ => hk.trans (Nat.zero_le _), le_rfl⟩
  | succ k ih =>
    rw [descend]
    split
    next h =>
      obtain ⟨hl, hd⟩ := ih (best A B f (moves n m)) (by omega)
      exact ⟨hl, hd.trans h.le⟩
    next h =>
      refine ⟨fun b a => (le_of_not_gt h).trans (best_le A B f _ b a ?_), le_rfl⟩
      apply List.mem_flatMap.mpr
      refine ⟨b, List.mem_finRange _, List.mem_map.mpr ⟨a, ?_, rfl⟩⟩
      cases a <;> simp [List.mem_finRange]

end OMA.S_mo_337619_c2

open OMA.S_mo_337619_c2

theorem OMA.solution : type_of% @OMA.S_mo_337619_c2.main := by
  intro n m A B
  obtain ⟨hl, hd⟩ := descent A B _ (fun _ => none) le_rfl
  exact ⟨exact_loss A B _, hl, hd, bound A B _⟩
