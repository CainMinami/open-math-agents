import OMAStatements.S_mo_483088_c2

namespace OMA.P_mo_483088_c2

open OMA.S_mo_483088_c2
open scoped Classical

private lemma stage_eq_of_lt (P : SeqN → Prop) {i n m : ℕ} (hi : i < n) (hnm : n ≤ m) :
    stage P m i = stage P n i := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    have hne : i ≠ k := Nat.ne_of_lt (lt_of_lt_of_le hi hnk)
    change advance P k (stage P k) i = stage P n i
    unfold advance
    rw [Function.update_of_ne hne, ih]

private lemma leftmostBranch_eq_stage (P : SeqN → Prop) {i n : ℕ} (hi : i < n) :
    leftmostBranch P i = stage P n i := by
  unfold leftmostBranch
  exact (stage_eq_of_lt P (Nat.lt_succ_self i) hi).symm

private lemma extendsTo_stage (P : SeqN → Prop) (hne : ∃ y, P y) (n : ℕ) :
    ExtendsTo P (stage P n) n := by
  induction n with
  | zero =>
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨y, hy, hprefix⟩ := ih
    have hex : ∃ d : ℕ, ExtendsTo P (Function.update (stage P k) k d) (k + 1) := by
      refine ⟨y k, y, hy, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
        exact hprefix i hlt
      · rw [Function.update_self]
    change ExtendsTo P (advance P k (stage P k)) (k + 1)
    unfold advance
    simp only [dif_pos hex]
    exact Nat.find_spec hex

private lemma leftmostBranch_mem (P : SeqN → Prop)
    (hclosed : ∀ y, (∀ n, ExtendsTo P y n) → P y) (hne : ∃ y, P y) :
    P (leftmostBranch P) := by
  apply hclosed
  intro n
  obtain ⟨y, hy, hprefix⟩ := extendsTo_stage P hne n
  exact ⟨y, hy, fun i hi => (hprefix i hi).trans (leftmostBranch_eq_stage P hi).symm⟩

private lemma leftmostBranch_le (P : SeqN → Prop) (y : SeqN) (n : ℕ)
    (hy : P y) (hprefix : ∀ i < n, y i = leftmostBranch P i) :
    leftmostBranch P n ≤ y n := by
  have hQ : ExtendsTo P (Function.update (stage P n) n (y n)) (n + 1) := by
    refine ⟨y, hy, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hlt), ← leftmostBranch_eq_stage P hlt]
      exact hprefix i hlt
    · rw [Function.update_self]
  have hex : ∃ d : ℕ, ExtendsTo P (Function.update (stage P n) n d) (n + 1) := ⟨y n, hQ⟩
  change advance P n (stage P n) n ≤ y n
  unfold advance
  rw [Function.update_self, dif_pos hex]
  exact Nat.find_min' hex hQ

end OMA.P_mo_483088_c2

theorem OMA.solution : type_of% @OMA.S_mo_483088_c2.main := by
  intro I rank A hclosed
  refine ⟨fun x hne => OMA.P_mo_483088_c2.leftmostBranch_mem (A (rank x)) (hclosed (rank x)) hne,
          fun r y n hy hpre => OMA.P_mo_483088_c2.leftmostBranch_le (A r) y n hy hpre⟩
