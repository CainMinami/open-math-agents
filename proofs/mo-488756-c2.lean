import OMAStatements.S_mo_488756_c2
open OMA.S_mo_488756_c2

namespace FragmentProof
variable {α : Type} [DecidableEq α] {r : Finset α → α → α → ℕ}
  {s : Finset α}

private theorem step (h : ¬ s.card ≤ 2) :
    Fragmented r s ↔ ∃ v, FullCount r s v ∧ Fragmented r (s.erase v) := by
  classical
  rw [Fragmented.eq_1, if_neg h]
  split
  · rename_i e
    refine ⟨fun f => ⟨_, e.choose_spec, f⟩, ?_⟩
    rintro ⟨v, hv, f⟩
    have eq : e.choose = v := by
      by_contra ne
      have lt : ({e.choose, v} : Finset α).card < s.card :=
        lt_of_le_of_lt (Finset.card_insert_le _ _)
          (by simpa using Nat.lt_of_not_ge h)
      obtain ⟨x, hx, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact lt_asymm (e.choose_spec.2 x hx hn.1 v hv.1 (Ne.symm ne) x hx hn.1 (Ne.symm hn.2))
        (hv.2 x hx hn.2 _ e.choose_spec.1 ne x hx hn.2 (Ne.symm hn.1))
    rwa [eq]
  · rename_i e
    exact ⟨False.elim, fun ⟨v, hv, _⟩ => e ⟨v, hv⟩⟩

private theorem small (h : s.card ≤ 2) : Fragmented r s := by
  rw [Fragmented.eq_1, if_pos h]
  trivial

private def bad : Finset (Fin 5) := {0,1,2,3}

private def policy (t : Finset (Fin 5)) (x y : Fin 5) : ℕ :=
  if t = bad then (max x y).val * 5 + (min x y).val
  else (min x y).val * 5 + (max x y).val

set_option maxHeartbeats 2000000 in
private theorem valid : Sorts (fun _ _ : Fin 5 => (0 : ℕ)) policy := by
  intro t x _ y _ h
  refine ⟨by simp [policy, min_comm x y, max_comm x y], ?_⟩
  intro a _ b _ k
  refine ⟨by simp, ?_⟩
  unfold policy
  split <;> revert k h <;> clear * - x y a b <;> revert x y a b <;> decide

private theorem stuck : ¬ Fragmented policy bad := by
  rw [step (by unfold bad; decide)]
  rintro ⟨v,h,_⟩
  have hn : ∀ i, ¬ FullCount policy bad i := by
    unfold FullCount bad policy
    decide
  exact hn v h

private theorem good : Fragmented policy (insert 4 bad) := by
  unfold bad
  apply (step (by decide)).2
  refine ⟨0, by unfold FullCount policy bad; decide, ?_⟩
  apply (step (by decide)).2
  refine ⟨1, by unfold FullCount policy bad; decide, ?_⟩
  apply (step (by decide)).2
  exact ⟨2, by unfold FullCount policy bad; decide, small (by decide)⟩

end FragmentProof
open FragmentProof

theorem OMA.solution : type_of% @OMA.S_mo_488756_c2.main := by
  constructor
  · intro α β inst ord w _ r _ stable s a _ hs hf
    apply hs
    suffices ∀ u : Finset α, Fragmented r u → ∀ t ⊆ u, Fragmented r t from
      this _ hf s (Finset.subset_insert _ _)
    intro u
    induction u using Finset.strongInductionOn with
    | _ u ih =>
      intro hu t sub
      by_cases ht : t.card ≤ 2
      · exact small ht
      obtain ⟨v, hv, rest⟩ := (step (fun le => ht ((Finset.card_le_card sub).trans le))).1 hu
      have recu := ih _ (Finset.erase_ssubset hv.1) rest
      by_cases mem : v ∈ t
      · apply (step ht).2
        refine ⟨v, ⟨mem, ?_⟩, recu _ (Finset.erase_subset_erase v sub)⟩
        intro x hx nx i hi ni j hj nj ne
        exact stable u t sub v mem x hx nx.symm i hi j hj ne
          (hv.2 x (sub hx) nx i (sub hi) ni j (sub hj) nj ne)
      · exact recu t (fun x hx => Finset.mem_erase.mpr
          ⟨by rintro rfl; exact mem hx, sub hx⟩)
  · exact ⟨fun _ _ => 0, fun _ _ => rfl, policy, valid,
      fun hp => hp bad 4 (by unfold bad; decide) stuck good⟩
