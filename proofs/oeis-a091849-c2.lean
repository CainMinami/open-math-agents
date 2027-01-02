import OMAStatements.S_oeis_a091849_c2

open OMA.S_oeis_a091849_c2

private def fits : ℕ → List ℕ → Bool
  | 0, _ => true
  | k+1, L => L.any fun x => fits k (L.filter fun y => x &&& y == 0)

private theorem completeSearch (k : ℕ) (L C : List ℕ)
    (len : k ≤ C.length) (mem : ∀ w ∈ C, w ∈ L)
    (pw : C.Pairwise (fun x y => x &&& y = 0)) : fits k L = true := by
  induction k generalizing L C with
  | zero => rfl
  | succ k ih =>
    cases C with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨hx, ht⟩ := List.pairwise_cons.mp pw
      rw [fits, List.any_eq_true]
      refine ⟨x, mem x (by simp), ih _ xs (Nat.le_of_succ_le_succ len) ?_ ht⟩
      intro y hy
      exact List.mem_filter.mpr ⟨mem y (by simp [hy]), beq_iff_eq.mpr (hx y hy)⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem noFour : fits 4 (masks 12) = false := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091849_c2.main) := by
  intro h
  have bound : sSup (sizes 12) ≤ 3 := by
    apply csSup_le
    · exact ⟨0, [], rfl, by simp, by simp⟩
    · rintro k ⟨C, rfl, mem, pw⟩
      by_contra! ht
      have t := completeSearch 4 _ C ht mem pw
      rw [noFour] at t
      contradiction
  rw [(h 12 (by decide)).mpr (by decide)] at bound
  exact (by decide : ¬ johnson 12 ≤ 3) bound
