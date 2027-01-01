import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace Ends

def oddSet (t : ℕ) := (Finset.range 410).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1

def fine (t : ℕ) := (oddSet t).card ≤ 143 ∧ ∀ r ∈ Finset.range 37, ∃ i ∈ oddSet t, (r+i)%37 = 0

instance (t : ℕ) : Decidable (fine t) := by unfold fine; infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case0 : PLift (fine 63971880005) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case1 : PLift (fine 70441573235) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case2 : PLift (fine 57056001035) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case3 : PLift (fine 18237841655) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case4 : PLift (fine 63525694265) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case5 : PLift (fine 43224243620) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case6 : PLift (fine 36754550390) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case7 : PLift (fine 82042403000) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case8 : PLift (fine 36308364650) := ⟨by decide +kernel⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
private def case9 : PLift (fine 29838671420) := ⟨by decide +kernel⟩


lemma exceptional : ∀ t ∈ ([63971880005, 70441573235, 57056001035, 18237841655,
      63525694265, 43224243620, 36754550390, 82042403000,
      36308364650, 29838671420] : List ℕ), ∀ r : ℕ, r < 37 →
    ((Finset.range 410).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1 ∧
      (r+i)%37 ≠ 0).card ≤ 142 := by
  intro t ht r hr
  have hf : fine t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact case0.down
    · exact case1.down
    · exact case2.down
    · exact case3.down
    · exact case4.down
    · exact case5.down
    · exact case6.down
    · exact case7.down
    · exact case8.down
    · exact case9.down
  obtain ⟨hle,hn⟩ := hf
  obtain ⟨i,hi,he⟩ := hn r (Finset.mem_range.mpr hr)
  suffices ((Finset.range 410).filter fun j => Nat.gcd (2*(t+j)+1) 200560490130 = 1 ∧
      (r+j)%37 ≠ 0).card < (oddSet t).card by omega
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨hj,hg,_⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,hg⟩
  · intro hs
    exact (Finset.mem_filter.mp (hs hi)).2.2 he

end Ends

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := Ends.exceptional

