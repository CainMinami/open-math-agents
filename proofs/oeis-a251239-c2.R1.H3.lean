import OMAReductions.R_oeis_a251239_c2_R1
import Mathlib

/-!
# Greedy choice in the Yellowstone permutation

The prefix of length n+3 records exactly the first n+3 one-based
terms. To show that the next choice always exists, multiply the
penultimate entry by one more than a large multiple of the last entry.
-/

open OMA.S_oeis_a251239_c2

private lemma rowLen (n : ℕ) : (rowList n).length = n+3 := by
  induction n with
  | zero => simp [rowList]
  | succ n ih => simp [rowList,ih]

private lemma start : Y 1 = 1 ∧ Y 2 = 2 ∧ Y 3 = 3 := by
  simp only [Y, rowList]
  exact ⟨rfl,rfl,rfl⟩

private lemma advance (n : ℕ) :
    Y (n+4) = OMA.S_oeis_a251239_c2.next (rowList n) := by
  unfold Y
  rw [show n+4-1 = n+3 by omega, rowList, List.getD_append _ _ _ _ (by rw [rowLen]; omega),
    rowList, List.getD_append _ _ _ _ (by rw [rowLen]; omega),
    rowList, List.getD_append _ _ _ _ (by rw [rowLen]; omega), rowList,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [rowLen]),rowLen,
    Nat.sub_self]
  rfl

private def valid (n m : ℕ) : Prop :=
  m ∉ rowList n ∧ Nat.gcd (Y (n+3)) m = 1 ∧ 1 < Nat.gcd (Y (n+2)) m

private lemma history (n : ℕ) :
    (∀ m : ℕ, m ∈ rowList n ↔ ∃ j, 1 ≤ j ∧ j ≤ n+3 ∧ Y j = m) ∧
    (rowList n).getLastD 0 = Y (n+3) ∧
    (rowList n).dropLast.getLastD 0 = Y (n+2) := by
  induction n with
  | zero =>
    obtain ⟨o,t,s⟩ := start
    refine ⟨?_,by rw [rowList,show 0+3=3 by rfl,s]; rfl,
      by rw [rowList,show 0+2=2 by rfl,t]; rfl⟩
    intro m
    simp only [rowList,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨1,by decide,by decide,o⟩
      · exact ⟨2,by decide,by decide,t⟩
      · exact ⟨3,by decide,by decide,s⟩
    · rintro ⟨j,l,u,rfl⟩
      interval_cases j <;> simp [o,t,s]
  | succ n ih =>
    have h : rowList (n+1) = rowList n ++ [Y (n+4)] := by
      rw [rowList,advance n]
    rw [h]
    refine ⟨?_,?_,?_⟩
    · intro m
      rw [List.mem_append, List.mem_singleton, ih.1]
      constructor
      · rintro (⟨j,l,u,rfl⟩|rfl)
        · exact ⟨j,l,by omega,rfl⟩
        · exact ⟨n+4,by omega,by omega,rfl⟩
      · rintro ⟨j,l,u,rfl⟩
        by_cases e : j = n+4
        · exact Or.inr (by rw [e])
        exact Or.inl ⟨j,l,by omega,rfl⟩
    · rw [List.getLastD_concat]
    · rw [List.dropLast_concat]
      exact ih.2.1

private lemma least (n : ℕ) (a : 1 < Y (n+2)) (b : 1 < Y (n+3))
    (c : (Y (n+3)).Coprime (Y (n+2))) :
    valid n (Y (n+4)) ∧ ∀ m, valid n m → Y (n+4) ≤ m := by
  have hx : {m | valid n m}.Nonempty := by
    let t := (rowList n).sum
    let k := 1 + t * Y (n+3)
    have l : t < Y (n+2) * k := by
      have h := Nat.le_mul_of_pos_right t (by omega : 0 < Y (n+3))
      exact lt_of_lt_of_le (by unfold k; omega : t < k)
        (Nat.le_mul_of_pos_left k (by omega))
    refine ⟨Y (n+2)*k,fun h => (Nat.not_le_of_lt l) (List.le_sum_of_mem h),?_,?_⟩
    · apply Nat.Coprime.gcd_eq_one
      apply Nat.coprime_mul_iff_right.mpr
      exact ⟨c, by unfold k; rw [Nat.coprime_add_mul_right_right]; simp⟩
    · rw [Nat.gcd_mul_right_right]
      exact a
  rw [advance, OMA.S_oeis_a251239_c2.next,(history n).2.1,(history n).2.2]
  exact ⟨Nat.sInf_mem hx, fun _ h => Nat.sInf_le (show _ ∈ {m | valid n m} from h)⟩

private lemma inv (n : ℕ) :
    1 < Y (n+2) ∧ 1 < Y (n+3) ∧ (Y (n+3)).Coprime (Y (n+2)) := by
  induction n with
  | zero =>
    change 1 < Y 2 ∧ 1 < Y 3 ∧ (Y 3).Coprime (Y 2)
    rw [start.2.1, start.2.2]
    decide
  | succ n ih =>
    have h := (least n ih.1 ih.2.1 ih.2.2).1
    have cop : (Y (n+3)).Coprime (Y (n+4)) := h.2.1
    refine ⟨ih.2.1,?_, cop.symm⟩
    change 1 < Y (n+4)
    by_contra! bad
    rcases (show Y (n+4) = 0 ∨ Y (n+4) = 1 by omega) with z|z
    · have := cop.gcd_eq_one
      rw [z,Nat.gcd_zero_right] at this
      omega
    · have := h.2.2
      simp [z] at this

private lemma greedy : OMA.R_oeis_a251239_c2_R1.H3 := by
  intro i hi
  obtain ⟨n,rfl⟩ : ∃ n, i = n+4 := ⟨i-4, by omega⟩
  have c := inv n
  obtain ⟨h,le⟩ := least n c.1 c.2.1 c.2.2
  have cop : (Y (n+3)).Coprime (Y (n+4)) := h.2.1
  rw [show n+4-1=n+3 by omega,show n+4-2=n+2 by omega]
  refine ⟨lt_trans Nat.zero_lt_one (inv (n+1)).2.1,cop.symm,?_,?_,?_⟩
  · intro e
    exact (Nat.ne_of_gt h.2.2) e.symm.gcd_eq_one
  · intro j lj uj eq
    exact h.1 ((history n).1 _ |>.mpr ⟨j,lj,by omega,eq⟩)
  · intro m pos lt last prev
    have mem : m ∈ rowList n := by
      by_contra hm
      apply (Nat.not_le_of_lt lt) (le m ⟨hm,last.symm.gcd_eq_one,?_⟩)
      have ne : Nat.gcd (Y (n+2)) m ≠ 1 := fun e => prev (Nat.Coprime.symm e)
      have hp := Nat.gcd_pos_of_pos_right (Y (n+2)) pos
      omega
    obtain ⟨j,l,u,eq⟩ := ((history n).1 m).mp mem
    exact ⟨j,l,by omega,eq⟩

theorem OMA.solution : OMA.R_oeis_a251239_c2_R1.H3 := greedy
