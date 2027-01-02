import OMAReductions.R_oeis_a144104_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a144104 OMA.R_oeis_a144104_R1_H2_R1
open Finset

namespace FirstBlock

lemma preceding {x : ℕ} (hx : 2 ≤ x) :
    ∃ i : ℕ, 1 ≤ i ∧ prime i ≤ x ∧ x < prime (i+1) := by
  let A := (Icc 2 x).filter Nat.Prime
  have ne : A.Nonempty := ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hx⟩,Nat.prime_two⟩⟩
  let r := A.max' ne
  obtain ⟨rr,rp⟩ := mem_filter.mp (A.max'_mem ne)
  have eq : prime (Nat.count Nat.Prime r + 1) = r := by
    unfold prime
    rw [Nat.add_sub_cancel,Nat.nth_count rp]
  let i := Nat.count Nat.Prime r + 1
  refine ⟨i,by unfold i; omega,eq.le.trans (mem_Icc.mp rr).2,?_⟩
  by_contra! h
  have hmem : prime (i+1) ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨two_le _,h⟩,isprime _⟩
  have : prime (i+1) ≤ r := le_max' A _ hmem
  exact (prime_lt (n:=i+1) (m:=i) (by unfold i; omega) (by omega)).not_ge (this.trans eq.ge)

end FirstBlock

theorem OMA.solution : OMA.R_oeis_a144104_R1_H2_R1_H2_R1.H2 := by
  intro n hn earlier
  constructor
  · refine ⟨two_le _,?_⟩
    intro j hj jlt hp
    have := next_le hn hp (by omega)
    omega
  · rintro x ⟨hx,all⟩
    by_contra! lt
    obtain ⟨i,hi,hix,hxi⟩ := FirstBlock.preceding hx
    have ilt : i < n := by
      by_contra! le
      exact lt.not_ge ((prime_mono le).trans hix)
    have gap := earlier i hi ilt
    apply all (prime (i+1)-x) (by omega) (by omega)
    rw [Nat.add_sub_of_le hxi.le]
    exact isprime _
