import OMAStatements.S_oeis_a339909_c2
import Mathlib.Init

open OMA.S_oeis_a339909_c2

private theorem chainBound (k m : Nat) (h : chain k m) : k < m := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,b,ha,rfl,hb⟩ := h
    have h₁ := ih b hb
    have h₂ := Nat.mul_le_mul_right b (show 2 ≤ a by omega)
    omega

private theorem best (P : Nat → Prop) (h : P 0) (t : Nat) :
    ∃ r : Nat, P r ∧ ∀ i, i ≤ t → P i → i ≤ r := by
  induction t with
  | zero => exact ⟨0,h,fun _ hi _ => hi⟩
  | succ t ih =>
    by_cases hs : P (t+1)
    · exact ⟨t+1,hs,fun _ hi _ => hi⟩
    obtain ⟨r,hr,hh⟩ := ih
    refine ⟨r,hr,?_⟩
    intro i hi hP
    have hne : i ≠ t+1 := fun he => hs (he ▸ hP)
    exact hh i (by omega) hP

private theorem existsOmega (m : Nat) (hm : 0 < m) : ∃ k, bigOmega m k := by
  obtain ⟨k,hk,h⟩ := best (fun i => chain i m) hm m
  exact ⟨k,hk,fun i hi => h i (Nat.le_of_lt (chainBound i m hi)) hi⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a339909_c2.main := by
  intro n y hn hy h
  have hφ : 0 < phi n := by
    by_cases hz : phi n = 0
    · rw [hz,Nat.mul_zero] at h
      omega
    · omega
  obtain ⟨r,hr⟩ := existsOmega (phi n) hφ
  obtain ⟨s,hs⟩ := existsOmega (n-1) (by omega)
  have hc : chain (r+1) (n-1) := ⟨y,phi n,hy,h.symm,hr.1⟩
  exact ⟨r,s,hr,hs,hs.2 _ hc⟩
