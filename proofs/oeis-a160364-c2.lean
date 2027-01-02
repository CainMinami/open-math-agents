import OMAStatements.S_oeis_a160364_c2
import Mathlib.Init

open OMA.S_oeis_a160364_c2

private theorem doubled (x e : Nat) (h : reaches x) : reaches (2^e*x) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^e),Nat.mul_assoc]
    exact reaches.even _ ih

theorem OMA.solution : type_of% @OMA.S_oeis_a160364_c2.main := by
  intro F a b hf hd
  have pull (k n : Nat) (h : reaches (2*run F k n+1)) : reaches (2*n+1) := by
    induction k generalizing n with
    | zero => exact h
    | succ k ih =>
      obtain ⟨e,he⟩ := hf n
      apply reaches.odd
      rw [he]
      exact doubled _ e (ih (F n) h)
  have oddInputs (r n : Nat) (hr : a n + b n ≤ r) : reaches (2*n+1) := by
    induction r generalizing n with
    | zero =>
      by_cases hn : n = 0
      · subst n; exact reaches.one
      · obtain ⟨k,hk⟩ := hd n (by omega)
        unfold drops at hk
        omega
    | succ r ih =>
      by_cases hn : n = 0
      · subst n; exact reaches.one
      obtain ⟨k,hk⟩ := hd n (by omega)
      unfold drops at hk
      exact pull k n (ih (run F k n) (by omega))
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases he : m%2 = 0
    · have h := reaches.even _ (ih (m/2) (by omega) (by omega))
      rwa [show 2*(m/2) = m by omega] at h
    · have h := oddInputs _ (m/2) (Nat.le_refl _)
      rwa [show 2*(m/2)+1 = m by omega] at h
