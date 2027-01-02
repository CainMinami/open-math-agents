import OMAStatements.S_oeis_a190640

open OMA.S_oeis_a190640

namespace OMA.P_oeis_a190640

def ok (q : ℕ) : Prop := ∀ d ∈ Nat.digits 3 q, d = 0 ∨ d = 2

lemma d2 (p : ℕ) : Nat.digits 3 (3 * p + 2) = 2 :: Nat.digits 3 p := by
  rw [add_comm]
  exact Nat.digits_add 3 (by decide) 2 p (by decide) (Or.inl (by decide))

lemma dg {p : ℕ} (h : CantorParent p) : ok p := by
  induction h with
  | root => simp [ok]
  | @left p _ ih =>
    rcases p with _|p
    · simp [ok]
    · simpa [ok,Nat.digits_base_mul (by decide : 1 < 3) (Nat.succ_pos p)] using ih
  | right _ ih => rw [ok,d2,List.forall_mem_cons]; exact ⟨.inr rfl,ih⟩

lemma pd (q : ℕ) : ok q → CantorParent q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact fun _ => CantorParent.root
    · intro h
      rw [ok,Nat.digits_def' (by decide) hq,List.forall_mem_cons] at h
      have hp : CantorParent (q / 3) := ih _ (by omega) h.2
      rcases h.1 with h1 | h1
      · rw [show q = 3 * (q / 3) by omega]; exact CantorParent.left hp
      · rw [show q = 3 * (q / 3) + 2 by omega]; exact CantorParent.right hp

lemma key (m : ℕ) : digitTerm (m + 1) ↔ gapNumerator m := by
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨(m + 1) / 3, pd _ ?_, by omega⟩
    rw [Nat.digits_def' (by decide) (Nat.succ_pos m),List.forall_mem_cons] at hd
    exact hd.2
  · rintro ⟨p, hp, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [show 3 * p + 1 + 1 = 3 * p + 2 by omega, d2, List.forall_mem_cons]
    exact ⟨Or.inr rfl, dg hp⟩

lemma dti : (Set.ofPred digitTerm).Infinite := by
  have big (n : ℕ) : ∃ p, n ≤ p ∧ CantorParent p := by
    induction n with
    | zero => exact ⟨0, le_rfl, .root⟩
    | succ n ih =>
      obtain ⟨p,h,t⟩ := ih
      exact ⟨_,by show n+1 ≤ 3*p+2;omega,.right t⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p,h,t⟩ := big n
  exact ⟨3*p+1+1, (key _).2 ⟨_,t,rfl⟩, by omega⟩

end OMA.P_oeis_a190640

open OMA.P_oeis_a190640 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190640.main := by
  intro i
  have h0 : ¬ digitTerm 0 := by simp [digitTerm]
  have hi : Nat.nth digitTerm i ≠ 0 := by
    have := (Nat.nth_mem_of_infinite dti i).1
    omega
  simpa only [key] using (Nat.nth_add_one h0 hi).symm
