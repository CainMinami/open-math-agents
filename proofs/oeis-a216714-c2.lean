import OMAStatements.S_oeis_a216714_c2
import Mathlib.Init

open OMA.S_oeis_a216714_c2

private theorem recurrence : law seq := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro n
  have h₁ : pad (n+3+5) = pad (n+1+5) + pad (n+5) := by rw [pad]
  have h₂ : pad (n+4+5) = pad (n+2+5) + pad (n+1+5) := by rw [pad]
  unfold seq
  simp only [Int.pow_succ]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a216714_c2.main := by
  refine ⟨recurrence, ?_, ?_⟩
  · intro f hf
    obtain ⟨h₀,h₁,h₂,h₃,hr⟩ := hf
    obtain ⟨s₀,s₁,s₂,s₃,sr⟩ := recurrence
    have h (k : Nat) : f k = seq k ∧ f (k+1) = seq (k+1) ∧
        f (k+2) = seq (k+2) ∧ f (k+3) = seq (k+3) := by
      induction k with
      | zero => exact ⟨h₀.trans s₀.symm,h₁.trans s₁.symm,h₂.trans s₂.symm,h₃.trans s₃.symm⟩
      | succ k ih =>
        obtain ⟨a,b,c,d⟩ := ih
        refine ⟨b,c,d,?_⟩
        rw [hr k,sr k,a,b,c,d]
    exact fun n => (h n).1
  · intro n hn
    unfold other seq
    rw [show n-2+5 = n+3 by omega]
