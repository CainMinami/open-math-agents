import OMAReductions.R_oeis_a398130_c2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a398130_c2_R1_H1_R1.H3 := by
  intro A f r desc proper
  let path := fun x j (b : ℕ → ℕ) => b 0 = r ∧ b j = x ∧
      ∀ i < j, A (b (i+1)) ∧ b i < b (i+1) ∧ f (b (i+1)) = b i
  have extend (x : ℕ) (hx : A x) (j : ℕ) (b : ℕ → ℕ) (h : path (f x) j b) :
      ∃ c, path x (j+1) c := by
    let c := fun i => if i ≤ j then b i else x
    have head (i) (hi : i ≤ j) : c i = b i := if_pos hi
    have last : c (j+1) = x := if_neg (by omega)
    refine ⟨c,(head 0 (by omega)).trans h.1,last,?_⟩
    intro i hi
    by_cases eq : i = j
    · subst i
      rw [last,head j le_rfl,h.2.1]
      exact ⟨hx,(desc x hx).1,rfl⟩
    · rw [head (i+1) (by omega),head i (by omega)]
      exact h.2.2 i (by omega)
  have reach (x : ℕ) (hx : A x) : ∃ j b, path x j b := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      obtain ⟨lt,h⟩ := desc x hx
      obtain ⟨j,b,hb⟩ : ∃ j b, path (f x) j b := by
        rcases h with base | step
        · exact ⟨0,fun _ => r,rfl,base.symm,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
        · exact ih _ lt step
      exact ⟨j+1,extend x hx j b hb⟩
  intro k
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    intro x hx _
    obtain ⟨j,b,hb⟩ := reach x hx
    exact ⟨j,b,Nat.zero_le _,hb⟩
  | succ k ih =>
    obtain ⟨K,hK⟩ := ih
    obtain ⟨M,hM⟩ := proper (max r K)
    refine ⟨M,?_⟩
    intro x hx high
    have gt : max r K < f x := lt_of_not_ge (fun le => high.not_ge (hM x hx le))
    have parent := (desc x hx).2.resolve_left (by omega)
    obtain ⟨j,b,le,hb⟩ := hK _ parent (by omega)
    obtain ⟨c,hc⟩ := extend x hx j b hb
    exact ⟨j+1,c,by omega,hc⟩
