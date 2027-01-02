import OMAReductions.R_oeis_a261541_R1_H1_R1_H1_R1
import Mathlib

/-! Exact inclusion-exclusion for sextuplets on dyadic intervals. -/

open OMA.R_oeis_a261541_R1_H1_R1 Finset ArithmeticFunction

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a261541_R1_H1_R1_H1_R1.H1 := by
  intro m
  let T := {t ∈ Ico m (2*m) | (30*t+7).Prime ∧ (30*t+11).Prime ∧ (30*t+13).Prime ∧
    (30*t+17).Prime ∧ (30*t+19).Prime ∧ (30*t+23).Prime}
  let c := Nat.count Nat.Prime
  have jump (t : ℕ) (ht : t ∈ T) : c (30*t+24) = c (30*t+7)+6 := by
    obtain ⟨_,p,q,r,s,v,w⟩ := mem_filter.mp ht
    let V := (range 17).filter fun j => (30*t+7+j).Prime
    have he : V = {0,4,6,10,12,16} := by
      apply Subset.antisymm (OMA.R_oeis_a261541_R1.wheel_support t)
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
        apply mem_filter.mpr <;> exact ⟨by decide,by assumption⟩
    have h := Nat.count_add Nat.Prime (30*t+7) 17
    rw [Nat.count_eq_card_filter_range (fun j => (30*t+7+j).Prime)] at h
    change c (30*t+24) = c (30*t+7)+V.card at h
    rw [he] at h
    exact h
  have strict (t u : ℕ) (ht : t ∈ T) (h : t < u) : c (30*t+7)+2 < c (30*u+7)+2 := by
    have le : c (30*t+24) ≤ c (30*u+7) := Nat.count_monotone Nat.Prime (by omega)
    rw [jump t ht] at le
    omega
  apply card_le_card_of_injOn (fun t => c (30*t+7)+2)
  · intro t ht
    have hu := (mem_Ico.mp (mem_filter.mp ht).1).2
    have hc : c (30*t+7) ≤ 30*t+7 := Nat.count_le Nat.Prime
    obtain ⟨hl,hr⟩ := (span_iff (c (30*t+7)+2)).mpr ⟨t,jump t ht,rfl⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,show c (30*t+7)+2 ≤ 60*m by omega⟩,hr⟩
  · intro t ht u hu eqn
    rcases lt_trichotomy t u with h|h|h
    · exact False.elim ((strict t u ht h).ne eqn)
    · exact h
    · exact False.elim ((strict u t hu h).ne eqn.symm)
