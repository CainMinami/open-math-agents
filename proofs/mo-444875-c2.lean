import OMAStatements.S_mo_444875_c2

open OMA.S_mo_444875_c2

namespace SignSearchProof

variable {n : ℕ}

private theorem optimal (f : (Fin n → Bool) → ℕ) (l : List (Fin n))
    (x z : Fin n → Bool) (h : ∀ j, j ∉ l → x j = z j) :
    f (search f l x) ≤ f z := by
  induction l generalizing x with
  | nil =>
    have e : x = z := funext fun j => h j (by simp)
    simp [search, e]
  | cons i l ih =>
    have bound := ih (Function.update x i (z i)) (by
      intro j hj
      by_cases e : j = i
      · subst j
        simp
      · rw [Function.update_of_ne e]
        exact h j (by simp [e, hj]))
    rw [search]
    dsimp only
    split
    · rename_i hz
      rw [hz]
      exact Nat.zero_le _
    · split
      · rename_i hab
        cases e : z i <;> rw [e] at bound
        · exact bound
        · exact hab.trans bound
      · rename_i hab
        cases e : z i <;> rw [e] at bound
        · exact (le_of_not_ge hab).trans bound
        · exact bound

private theorem exactCost (W : Matrix (Fin n) (Fin n) ℝ) (y x : Fin n → Bool) :
    (cost (signs W) y x : ℝ) = loss W y x := by
  unfold cost loss
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold signs sign0
  dsimp only
  split_ifs <;> cases y i <;> norm_num [penalty, bit]

theorem result (n : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (y z : Fin n → Bool) :
    loss W y (solve (signs W) y) ≤ loss W y z := by
  rw [← exactCost, ← exactCost]
  apply Nat.cast_le.mpr
  exact optimal _ (List.finRange n) (fun _ => false) z (by simp)

end SignSearchProof

theorem OMA.solution : type_of% @OMA.S_mo_444875_c2.main :=
  SignSearchProof.result
