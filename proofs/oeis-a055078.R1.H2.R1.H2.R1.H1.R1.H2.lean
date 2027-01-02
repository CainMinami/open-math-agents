import OMAReductions.R_oeis_a055078_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Detect representations by the convolution of ordered pair counts. -/

open Finset

theorem count055 : ∀ (N : ℕ) (A B : Finset (ℕ × ℕ)),
    let F (S : Finset (ℕ × ℕ)) (t : ℕ) := #(S.filter fun u => u.1^2+u.2^2 = t)
    0 < ∑ t ∈ range (N+1), F A t * F B (N-t) ↔
    ∃ a ∈ A, ∃ b ∈ B, a.1^2+a.2^2+b.1^2+b.2^2 = N := by
  intro N A B F
  constructor
  · intro hp
    obtain ⟨t,ht,hm⟩ : ∃ t ∈ range (N+1), 0 < F A t * F B (N-t) := by
      by_contra! h
      have hz : (∑ t ∈ range (N+1), F A t * F B (N-t)) = 0 :=
        sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h i hi)
      omega
    have ha := Nat.pos_of_mul_pos_right hm
    have hb := Nat.pos_of_mul_pos_left hm
    obtain ⟨u,hu⟩ := card_pos.mp ha
    obtain ⟨v,hv⟩ := card_pos.mp hb
    obtain ⟨hu,h1⟩ := mem_filter.mp hu
    obtain ⟨hv,h2⟩ := mem_filter.mp hv
    rw [mem_range] at ht
    exact ⟨u,hu,v,hv,by omega⟩
  · rintro ⟨a,ha,b,hb,h⟩
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    refine ⟨a.1^2+a.2^2,mem_range.mpr (by omega),Nat.mul_pos ?_ ?_⟩
    · exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    · exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,by omega⟩⟩

theorem OMA.solution : OMA.R_oeis_a055078_R1_H2_R1_H2_R1_H1_R1.H2 := count055
