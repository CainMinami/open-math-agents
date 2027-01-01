import OMAReductions.R_oeis_a332604_R1_H1_R1
import Mathlib

open OMA.S_oeis_a332604

namespace Created

lemma comes_from {w v : List ℕ} (h : step w = some v) :
    SqFree v ∧ ∃ j : ℕ, j < v.length ∧ v.eraseIdx j = w := by
  unfold step at h
  have hv := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  unfold cands at hm
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  refine ⟨of_decide_eq_true hv, (w.take (w.length - k)).length, ?_, ?_⟩
  · simp
  · rw [List.append_assoc, List.eraseIdx_append_of_length_le (by omega)]
    simp


open OMA.R_oeis_a332604_R1

lemma run_free {n w} (h : run n = some w) : SqFree w := by
  cases n with
  | zero =>
    simp [run] at h
    subst w
    exact start.2
  | succ n =>
    rw [run] at h
    cases hw : run n with
    | none => simp [hw] at h
    | some u =>
      rw [hw] at h
      exact (comes_from (w := u) h).1

lemma slice_free {x u y : List ℕ} (h : SqFree (x ++ u ++ y)) : SqFree u := by
  have sl (i m : ℕ) (hi : i+m ≤ u.length) :
      ((x ++ u ++ y).drop (x.length+i)).take m = (u.drop i).take m := by
    rw [List.append_assoc, ← List.drop_drop, List.drop_left]
    have ht := inside (u ++ y) u.length i m hi
    rw [List.take_left] at ht
    exact ht.symm
  intro i hi m hm hpos hle he
  have len : (x ++ u ++ y).length = x.length + u.length + y.length := by simp [Nat.add_assoc]
  apply h (x.length+i) (by omega) m (by omega) hpos (by omega)
  rw [sl _ _ (by omega), Nat.add_assoc, sl _ _ (by omega), he]

lemma blocked {w : List ℕ} (hw : SqFree w) (hs : step w = some (w ++ [2])) :
    ∃ z t : List ℕ, 0 < t.length ∧ w ++ [1] = z ++ t ++ t := by
  have hb : ¬ SqFree (w ++ [1]) := by
    intro h
    unfold step cands at hs
    rw [List.range_succ_eq_map] at hs
    simp [List.flatMap_cons, List.find?] at hs
    rw [show decide (SqFree (w ++ [1])) = true from decide_eq_true h] at hs
    simp at hs
  let s := w ++ [1]
  change ¬ SqFree s at hb
  unfold SqFree at hb
  push Not at hb
  obtain ⟨i,hi,m,hm,hp,hl,he⟩ := hb
  have sl : s.length = w.length + 1 := by simp [s]
  have hend : i+2*m = s.length := by
    by_contra hn
    have ht : w.take w.length = s.take w.length := by simp [s]
    apply hw i (by omega) m (by omega) hp (by omega)
    rw [same_slice ht i m (by omega), same_slice ht (i+m) m (by omega), he]
  have he' : (s.drop i).take m = s.drop (i+m) := by
    rw [he, List.take_of_length_le (by rw [List.length_drop]; omega)]
  refine ⟨s.take i, (s.drop i).take m, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]
    omega
  · change s = _
    rw [List.append_assoc]
    conv =>
      rhs
      arg 2
      arg 2
      rw [he', ← List.drop_drop]
    rw [List.take_append_drop, List.take_append_drop]

private def pat : List ℕ := [3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2]

lemma possible (j : ℕ) (hj : j < 21) (hs : SqFree (pat.eraseIdx j)) :
    j ∈ ([0,4,6,13,20] : List ℕ) := by
  interval_cases j
  · decide
  · exact (hs 0 (by decide) 2 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 1 (by decide) 3 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 2 (by decide) 1 (by decide) (by decide) (by decide) rfl).elim
  · decide
  · exact (hs 2 (by decide) 2 (by decide) (by decide) (by decide) rfl).elim
  · decide
  · exact (hs 6 (by decide) 1 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 7 (by decide) 2 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 6 (by decide) 2 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 9 (by decide) 1 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 9 (by decide) 4 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 9 (by decide) 2 (by decide) (by decide) (by decide) rfl).elim
  · decide
  · exact (hs 13 (by decide) 1 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 10 (by decide) 3 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 15 (by decide) 1 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 16 (by decide) 2 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 15 (by decide) 2 (by decide) (by decide) (by decide) rfl).elim
  · exact (hs 18 (by decide) 1 (by decide) (by decide) (by decide) rfl).elim
  · decide

private def B : List ℕ := pat.take 20 ++ [1]

lemma long_period {x z t : List ℕ} (ht : 0 < t.length) (he : x ++ B = z ++ t ++ t) :
    21 ≤ t.length := by
  by_contra! h
  have bl : B.length = 21 := rfl
  have hl := congrArg List.length he
  simp only [List.length_append] at hl
  have eq : B.drop (21 - t.length) = t := by
    rw [← List.drop_left (l₁ := x) (l₂ := B), List.drop_drop, he,
      show x.length + (21 - t.length) = (z ++ t).length by rw [List.length_append]; omega,
      List.drop_left]
  have eq' : B.drop (21-2*t.length) = (t ++ t).drop (2*t.length-21) := by
    rw [← List.drop_left (l₁ := x) (l₂ := B), List.drop_drop, he, List.append_assoc,
      show x.length + (21-2*t.length) = z.length + (2*t.length-21) by omega,
      ← List.drop_drop, List.drop_left]
  have table : ∀ i : Fin 21, 0 < i.val →
      B.drop (21-2*i.val) ≠
        (B.drop (21-i.val) ++ B.drop (21-i.val)).drop (2*i.val-21) := by decide
  apply table ⟨t.length, h⟩ ht
  dsimp only
  rw [eq]
  exact eq'

end Created

open Created

theorem OMA.solution : OMA.R_oeis_a332604_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a332604_R1_H1_R1.H1
  intro F n w hw v hs avoid i found
  have hf := run_free hw
  obtain ⟨hv, k, _, he⟩ := comes_from hs
  let x := v.take i
  let y := (v.drop i).drop 21
  have hv' : v = x ++ F ++ y := by
    unfold x y
    rw [← found, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hlen : F.length = 21 := rfl
  rw [hv', List.append_assoc] at he
  have bad (a b : List ℕ) (heq : w = a ++ F ++ b) : False := by
    apply avoid a.length
    rw [heq, List.append_assoc, List.drop_left, ← hlen, List.take_left]
  by_cases hlt : k < x.length
  · rw [List.eraseIdx_append_of_lt_length hlt, ← List.append_assoc] at he
    exact (bad _ _ he.symm).elim
  rw [List.eraseIdx_append_of_length_le (le_of_not_gt hlt)] at he
  let j := k - x.length
  by_cases hj : j < F.length
  · rw [List.eraseIdx_append_of_lt_length hj, ← List.append_assoc] at he
    have hf' : SqFree (F.eraseIdx j) := slice_free (x := x) (y := y) (he.symm ▸ hf)
    have hposs := possible j (by omega) hf'
    by_cases hi : j < 20 ∨ y ≠ []
    · exact Or.inr ⟨x,y,j,hposs,hi,he.symm,hv'⟩
    push Not at hi
    have hj' : j = 20 := by omega
    change x ++ F.eraseIdx j ++ y = w at he
    rw [hj', hi.2, List.append_nil] at he
    have hw' : w = x ++ F.take 20 := he.symm
    have hwv : v = w ++ [2] := by
      rw [hv',hi.2,List.append_nil,hw',List.append_assoc]
      rfl
    rw [hwv] at hs hv
    obtain ⟨z,t,ht,heq⟩ := blocked hf hs
    refine Or.inl ⟨x,hw',hv,z,t,?_,heq⟩
    rw [hw', List.append_assoc] at heq
    exact long_period (x := x) ht heq
  · rw [List.eraseIdx_append_of_length_le (le_of_not_gt hj), ← List.append_assoc] at he
    exact (bad _ _ he.symm).elim
