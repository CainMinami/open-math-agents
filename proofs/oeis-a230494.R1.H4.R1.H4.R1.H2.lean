import OMAReductions.R_oeis_a230494_R1_H4_R1_H4_R1
import Mathlib

private theorem readD (k r w : ℕ) (l : List ℕ)
    (h : (l.foldr (fun x a => (w >>> ((k*(k+1)/2)-(x*(x+1)/2))) ||| a) 0).testBit r = true) :
    ∃ x ∈ l, w.testBit (((k*(k+1)/2)-(x*(x+1)/2))+r) = true := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, by simp, h⟩
    obtain ⟨y,hy,he⟩ := ih h
    exact ⟨y,List.mem_cons_of_mem _ hy,he⟩

theorem OMA.solution : OMA.R_oeis_a230494_R1_H4_R1_H4_R1.H2 := by
  intro k r s w l hr hl h
  have e := congrArg (fun n => Nat.testBit n r) h
  simp [Nat.testBit_two_pow_sub_one,hr] at e
  obtain ⟨x,hx,hb⟩ := readD k r w l e
  obtain ⟨hp,hu⟩ := hl x hx
  have hle : (x*(x+1)/2) ≤ (k*(k+1)/2) := by exact Nat.div_le_div_right (Nat.mul_le_mul hu (by omega))
  refine ⟨x,_,hp,?_,hb⟩
  omega
