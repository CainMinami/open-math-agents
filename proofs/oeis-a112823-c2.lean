import OMAStatements.S_oeis_a112823_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a112823_c2

private theorem bound (n k : Nat) : best n k ≤ k ∧
    (best n k = 0 ∨ good n (best n k)) ∧
    ∀ p, p ≤ k → good n p → p ≤ best n k := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Or.inl rfl,fun _ hp _ => hp⟩
  | succ k ih =>
    rw [best]
    split
    · rename_i h
      exact ⟨Nat.le_refl _,Or.inr h,fun _ hp _ => hp⟩
    · rename_i h
      refine ⟨by omega,ih.2.1,?_⟩
      intro p hp hg
      have he : p ≠ k+1 := by intro e; subst p; exact h hg
      exact ih.2.2 p (by omega) hg

theorem OMA.solution : type_of% @OMA.S_oeis_a112823_c2.main := by
  have spec (n : Nat) : a n ≤ n ∧ (a n = 0 ∨ good n (a n)) ∧
      (∀ p, p ≤ n → good n p → p ≤ a n) := bound n n
  refine ⟨spec,⟨?_,?_⟩,?_,by decide +kernel⟩
  · intro h n hn
    obtain ⟨hl,ha,_⟩ := spec n
    have hpos := h n hn
    rcases ha with hz | hg
    · omega
    · exact ⟨a n,2*n-a n,hg.1,hg.2,by omega⟩
  · intro h n hn
    obtain ⟨p,q,hp,hq,he⟩ := h n hn
    by_cases hl : p ≤ n
    · have hg : good n p := ⟨hp,by rw [show 2*n-p = q by omega]; exact hq⟩
      exact Nat.lt_of_lt_of_le hp.pos ((spec n).2.2 _ hl hg)
    · have hg : good n q := ⟨hq,by rw [show 2*n-q = p by omega]; exact hp⟩
      exact Nat.lt_of_lt_of_le hq.pos ((spec n).2.2 _ (by omega) hg)
  · intro n hn
    obtain ⟨hl,ha,hm⟩ := spec n
    constructor
    · intro he
      rw [he] at ha
      exact (ha.resolve_left (by omega)).1
    · intro hp
      have hg : good n n := ⟨hp,by rw [show 2*n-n=n by omega]; exact hp⟩
      exact Nat.le_antisymm hl (hm _ (Nat.le_refl _) hg)
