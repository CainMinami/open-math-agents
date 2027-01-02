import OMAReductions.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open OMA.S_oeis_a077714

theorem OMA.solution : OMA.R_oeis_a077714_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x
  let S := {p : ℕ | p.Prime ∧ ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
    (Nat.digits 10 x).length ≤ k ∧ p = d * 10^k + x}
  change sInf S ≠ 0 ↔ _
  constructor
  · intro h
    have ne : S.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn,Nat.sInf_empty] at h
      exact h rfl
    obtain ⟨hp,d,k,hd,hu,hk,eq⟩ := Nat.sInf_mem ne
    exact ⟨d,k,hd,hu,hk,eq ▸ hp⟩
  · rintro ⟨d,k,hd,hu,hk,hp⟩
    have ne : S.Nonempty := ⟨_,hp,d,k,hd,hu,hk,rfl⟩
    exact (Nat.sInf_mem ne).1.ne_zero
