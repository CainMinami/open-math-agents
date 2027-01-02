import OMAReductions.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1_H2_R1_H1_R1
-- Credit: @Qwert-ly

/-!
# Averaging over vertex permutations

Every ordered quadruple of distinct vertices lands in the prescribed set equally
often. Summing over all such quadruples first bounds the contribution of each
disjoint edge pair, even when there are fewer than four vertices.
-/

section

open Classical Finset

variable {V : Type}

private def relabel (σ : Equiv.Perm V) (p : V × V × V × V) : V × V × V × V :=
  (σ p.1, σ p.2.1, σ p.2.2.1, σ p.2.2.2)

private lemma four_injective {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> grind

private lemma count_relabel [Fintype V] (T : Set (V × V × V × V)) (x : Fin 4 ↪ V) :
    (∑ σ : Equiv.Perm V, if relabel σ (x 0, x 1, x 2, x 3) ∈ T then 1 else 0) *
      (Fintype.card V).descFactorial 4 ≤ ∑ _σ : Equiv.Perm V, T.ncard := by
  let f (σ : Equiv.Perm V) (y : Fin 4 ↪ V) := relabel σ (y 0, y 1, y 2, y 3)
  have same (y : Fin 4 ↪ V) :
      (∑ σ : Equiv.Perm V, if f σ y ∈ T then 1 else 0) =
      ∑ σ : Equiv.Perm V, if f σ x ∈ T then 1 else 0 := by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair x y x.injective y.injective
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
    simp only [f, relabel, Equiv.coe_mulRight, Equiv.Perm.mul_apply, hτ]
    by_cases h : (σ (y 0), σ (y 1), σ (y 2), σ (y 3)) ∈ T <;> simp [h]
  calc
    _ = ∑ y : Fin 4 ↪ V, ∑ σ : Equiv.Perm V, if f σ y ∈ T then 1 else 0 := by
      rw [sum_const_nat (s := univ) (fun y _ => same y), card_univ,
        Fintype.card_embedding_eq, Fintype.card_fin, Nat.mul_comm]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun σ _ => ?_
      rw [← card_filter, Set.ncard_eq_toFinset_card']
      refine card_le_card_of_injOn (f σ) (fun y hy =>
        Set.mem_toFinset.mpr (mem_filter.mp hy).2) ?_
      intro y _ z _ h
      simp only [f, relabel, Prod.mk.injEq, σ.injective.eq_iff] at h
      apply Function.Embedding.ext
      intro i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2

end

theorem OMA.solution : OMA.R_opg_are_different_notions_of_the_crossing_number_the_same_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro V _ G r T hT
  let B := {q : V × V × V × V | G.Adj q.1 q.2.2.1 ∧ G.Adj q.2.1 q.2.2.2 ∧
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2}
  let hits (σ : Equiv.Perm V) := B.toFinset.filter fun p => relabel σ p ∈ T
  have avg : (∑ σ : Equiv.Perm V, (hits σ).card * (Fintype.card V).descFactorial 4) ≤
      ∑ _σ : Equiv.Perm V, T.ncard * B.ncard := by
    simp only [hits, Finset.card_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _p ∈ B.toFinset, ∑ _σ : Equiv.Perm V, T.ncard := by
        refine Finset.sum_le_sum ?_
        rintro ⟨a, b, c, d⟩ hp
        obtain ⟨hac, hbd, hab, had, hcb, hcd⟩ := Set.mem_toFinset.mp hp
        rw [← Finset.sum_mul]
        exact count_relabel T ⟨![a, b, c, d], four_injective hab hac.ne had hcb.symm hbd.ne hcd⟩
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card' B, Nat.mul_comm]
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  refine ⟨σ, le_trans (Nat.mul_le_mul_right _ ?_) hσ⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  rintro ⟨a, b, c, d⟩ ⟨ht, hac, hbd⟩
  obtain ⟨hab, hbc, hcd⟩ := hT (σ a, σ b, σ c, σ d) ht
  refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr ⟨hac, hbd, ?_, ?_, ?_, ?_⟩, ht⟩
  · exact fun e => hab.ne (congrArg (r ∘ σ) e)
  · exact fun e => ((hab.trans hbc).trans hcd).ne (congrArg (r ∘ σ) e)
  · exact fun e => hbc.ne' (congrArg (r ∘ σ) e)
  · exact fun e => hcd.ne (congrArg (r ∘ σ) e)
