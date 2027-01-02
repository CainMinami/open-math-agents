import OMAStatements.S_mo_275240_c2

open OMA.S_mo_275240_c2

theorem OMA.solution : type_of% @OMA.S_mo_275240_c2.main := by
  intro n d hn hd G inst reg
  have two (s : Fin n → Fin n → ℤ) (hs : Signing s) :
      closedSum G s 2 = (n : ℤ) * d := by
    have diag (i : Fin n) : walks G s 2 i i = (d : ℤ) := by
      rw [walks]
      calc
        _ = ∑ _v ∈ G.neighborFinset i, (1 : ℤ) := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          have hi : i ∈ G.neighborFinset v :=
            (G.mem_neighborFinset v i).mpr ((G.mem_neighborFinset i v).mp hv).symm
          have one : walks G s 1 v i = s v i := by
            simp [walks, hi]
          rw [one, hs.1 v i]
          rcases hs.2 i v with h | h <;> simp [h]
        _ = _ := by simp [G.card_neighborFinset_eq_degree, reg i]
    simp [closedSum, diag]
  constructor
  · intro s hs
    refine ⟨?_, two s hs, two _ ⟨fun _ _ => rfl, fun _ _ => Or.inl rfl⟩⟩
    have bound (k : ℕ) (i j : Fin n) :
        |walks G s k i j| ≤ walks G (fun _ _ => 1) k i j := by
      induction k generalizing i with
      | zero => simp [walks, apply_ite abs]
      | succ k ih =>
        rw [walks, walks]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro v _
        rw [abs_mul]
        rcases hs.2 i v with h | h <;> simpa [h] using ih v
    intro k
    unfold total closedSum
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => bound k i i)
  · rintro ⟨s, hs, h⟩
    have eq := h 2 (by decide)
    rw [two s hs] at eq
    exact (ne_of_gt (by positivity : (0 : ℤ) < n * (d : ℤ))) eq
