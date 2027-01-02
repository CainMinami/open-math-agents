import OMAReductions.R_oeis_a338162_R1_H1_R1
import Mathlib

open OMA.S_oeis_a338162

private theorem readBandD (xs : List ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h : (xs.foldr (fun i acc => f i ||| acc) 0).testBit n = true) :
    ∃ i ∈ xs, (f i).testBit n = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨x,by simp,h⟩
    obtain ⟨j,hj,hj'⟩ := ih h
    exact ⟨j,by simp [hj],hj'⟩

private theorem bandD : ∀ t d P Q : ℕ,
    let M := (List.range (d+1)).foldr (fun i acc =>
      let a := t-i
      let w := t^2-a^2
      (P >>> w) ||| ((Q <<< a) >>> w) ||| acc) 0
    ∀ r : ℕ, M.testBit r = true →
      (∃ a z : ℕ, t^2+r = a^2+z ∧ P.testBit z = true) ∨
      (∃ a z : ℕ, t^2+r = a*(a+1)+z ∧ Q.testBit z = true) := by
  intro t d P Q M r h
  obtain ⟨i,_,hi⟩ := readBandD (List.range (d+1)) (fun i =>
    (P >>> (t^2-(t-i)^2)) ||| ((Q <<< (t-i)) >>> (t^2-(t-i)^2))) r h
  let a := t-i
  have ha : a^2 ≤ t^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  change ((P >>> (t^2-a^2)) ||| ((Q <<< a) >>> (t^2-a^2))).testBit r = true at hi
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
  rcases hi with hp|hq
  · exact Or.inl ⟨a,t^2-a^2+r,by omega,hp⟩
  · exact Or.inr ⟨a,t^2-a^2+r-a,by rw [show a*(a+1)=a^2+a by ring]; omega,hq.2⟩

theorem OMA.solution : OMA.R_oeis_a338162_R1_H1_R1.H3 := bandD
