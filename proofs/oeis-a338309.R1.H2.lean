import OMAReductions.R_oeis_a338309_R1

-- Credit: @sashaMSU
-- The subtype maintains semiprimality even before the recurrence
-- for the completed sequence has been established.
theorem OMA.solution : OMA.R_oeis_a338309_R1.H2 := by
  classical
  intro supply
  let S := {x : ℕ // x.IsSemiprime}
  have step (n : ℕ) (f : Fin (n+1) → S) :
      ∃ y : S, IsLeast {m : ℕ | m.IsSemiprime ∧ ((f (Fin.last n)).val + m).IsSemiprime ∧
        ∀ i, (f i).val ≠ m} y.val := by
    let T := {m : ℕ | m.IsSemiprime ∧ ((f (Fin.last n)).val + m).IsSemiprime ∧
      ∀ i, (f i).val ≠ m}
    have ht : T.Nonempty := by
      obtain ⟨y,hy,hs,hsy⟩ := supply _ (f (Fin.last n)).property
        (Finset.univ.sup fun i => (f i).val)
      refine ⟨y,hs,hsy,fun i => ne_of_lt (lt_of_le_of_lt ?_ hy)⟩
      exact Finset.le_sup (f := fun i => (f i).val) (Finset.mem_univ i)
    have h := ht.isLeast_natFind
    exact ⟨⟨_,h.1.1⟩,h⟩
  choose pick least using step
  let next : (n : ℕ) → ((i : ℕ) → i < n → S) → S
    | 0, _ => ⟨4, by unfold Nat.IsSemiprime Nat.IsAlmostPrime; decide +kernel⟩
    | n+1, f => pick n (fun i => f i i.isLt)
  let a : ℕ → S := fun n => Nat.strongRecOn (motive := fun _ => S) n next
  have recEq (n : ℕ) : a n = next n (fun i _ => a i) := Nat.strongRecOn_eq next n
  refine ⟨fun i => (a (i.val-1)).val, ?_, ?_⟩
  · change (a 0).val = 4
    rw [recEq]
  · intro j
    obtain ⟨_ | n,hj⟩ := j
    · omega
    change IsLeast {m : ℕ | m.IsSemiprime ∧ ((a n).val + m).IsSemiprime ∧
      ∀ i : ℕ+, i ≤ ⟨n+1,hj⟩ → (a (i.val-1)).val ≠ m} (a (n+1)).val
    rw [recEq (n+1)]
    have h := least n (fun i => a i)
    refine ⟨⟨h.1.1,h.1.2.1,?_⟩,?_⟩
    · intro i hi
      change i.val ≤ n+1 at hi
      exact h.1.2.2 ⟨i.val-1,by omega⟩
    · rintro m ⟨hm,hadd,hfresh⟩
      refine h.2 ⟨hm,hadd,fun i => ?_⟩
      exact hfresh ⟨i.val+1,Nat.succ_pos _⟩ (show i.val+1 ≤ n+1 from i.isLt)

