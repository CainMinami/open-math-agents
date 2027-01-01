import OMAReductions.R_oeis_a000041_R1_H2_R1_H1_R1
import Mathlib

/-! Adding a part of size one misses the single-part partition. -/

open OMA.S_oeis_a000041

theorem OMA.solution : OMA.R_oeis_a000041_R1_H2_R1_H1_R1.H1 := by
  have hs : StrictMono (fun n : ℕ => a (n+1)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    let addOne : Nat.Partition (n+1) → Nat.Partition (n+1+1) := fun p =>
      ⟨1 ::ₘ p.parts, by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | h
        · decide
        · exact p.parts_pos h, by rw [Multiset.sum_cons, p.parts_sum, add_comm]⟩
    apply Fintype.card_lt_of_injective_not_surjective addOne
    · intro p q he
      exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp
        (congrArg Nat.Partition.parts he))
    · intro hsurj
      let single : Nat.Partition (n+1+1) :=
        ⟨{n+1+1}, by simp, by simp⟩
      obtain ⟨p, hp⟩ := hsurj single
      have hone : 1 ∈ (addOne p).parts := Multiset.mem_cons_self _ _
      rw [hp] at hone
      change 1 ∈ ({n+1+1} : Multiset ℕ) at hone
      have := Multiset.mem_singleton.mp hone
      omega
  constructor
  · rintro (_ | k)
    · exact Nat.zero_le _
    · have h : k ≤ a (k+1) := hs.id_le k
      omega
  · rintro (_ | k) (_ | l) hk hkl
    all_goals try omega
    have h : a (k+1) < a (l+1) := hs (show k < l by omega)
    omega
