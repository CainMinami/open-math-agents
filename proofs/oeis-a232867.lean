import OMAStatements.S_oeis_a232867

/-! The list is built one distance layer at a time. The distance is the
Manhattan distance plus the number of quarter-turns needed for the quadrant. -/

namespace A232867Proof

open OMA.S_oeis_a232867

def distance (z : GaussianInt) : ℤ :=
  if z.im < 0 then 3 - z.im + if z.re < 0 then -z.re else z.re
  else if z.re < 0 then 2 - z.re + z.im else if z.im = 0 then z.re else 1 + z.re + z.im

theorem mem_lst (n : ℕ) (z : GaussianInt) : z ∈ Lst n ↔ distance z ≤ n := by
  induction n generalizing z with
  | zero =>
    obtain ⟨x,y⟩ := z
    simp [Lst, distance, Zsqrtd.ext_iff]
    split_ifs <;> omega
  | succ n ih =>
    simp [Lst, step, ih]
    constructor
    · rintro ⟨w, hw, h⟩
      have : distance (w+1) ≤ distance w + 1 ∧ distance (iu*w) ≤ distance w + 1 := by
        simp [distance, iu]
        split_ifs <;> omega
      rcases h with rfl | rfl | rfl <;> omega
    · intro hz
      by_cases h : distance z ≤ n
      · exact ⟨z, h, .inl rfl⟩
      obtain ⟨x,y⟩ := z
      refine ⟨if 0 < x then ⟨x-1,y⟩ else ⟨y,-x⟩, ?_⟩
      simp only [distance] at h hz ⊢
      split_ifs at h hz ⊢ <;> simp [Zsqrtd.ext_iff, iu] at * <;> omega

theorem nodup_eraseDups (l : List GaussianInt) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: l =>
    simp [List.eraseDups_cons]
    exact nodup_eraseDups _
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem eraseDups_of_nodup (l : List GaussianInt) (h : l.Nodup) : l.eraseDups = l := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [List.eraseDups_cons, List.filter_eq_self.2 fun b hb => by simpa using (h b hb).symm, ih]

theorem frontier (t : ℕ) (ht : 2 ≤ t) :
    ∃ s, Lst (t+1) = Lst t ++ [⟨t+1,0⟩, ⟨0,t⟩, ⟨1,t-1⟩] ++ ⟨1-t,0⟩ :: s := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨[], by decide⟩
  | succ t ht ih =>
    obtain ⟨s, hs⟩ := ih
    let N := fun x : GaussianInt => [x,x+1,iu*x]
    have hm (z) : z ∈ (Lst t).flatMap N ↔ distance z ≤ (t+1 : ℕ) := by
      rw [← mem_lst, ← List.mem_eraseDups]
      rfl
    have key : (List.flatMap N [⟨t+1,0⟩, ⟨0,t⟩]).removeAll (List.flatMap N (Lst t)) =
        [⟨t+1+1,0⟩, ⟨0,t+1⟩, ⟨1,t+1-1⟩, ⟨1-(t+1),0⟩] := by
      rw [show List.flatMap N [⟨t+1,0⟩, ⟨0,t⟩] =
          [⟨t+1,0⟩, ⟨t+1+1,0⟩, ⟨0,t+1⟩, ⟨0,t⟩, ⟨1,t+1-1⟩, ⟨1-(t+1),0⟩] by
        simp [N, iu, Zsqrtd.ext_iff], List.removeAll,
        List.filter_cons_of_neg, List.filter_cons_of_pos, List.filter_cons_of_pos,
        List.filter_cons_of_neg, List.filter_cons_of_pos, List.filter_cons_of_pos, List.filter_nil]
      all_goals simp [-List.mem_flatMap, hm, distance] <;> (try split_ifs) <;> omega
    rw [show Lst (t+1+1) = (List.flatMap N (Lst (t+1))).eraseDups from rfl]
    nth_rw 1 [hs]
    rw [List.append_assoc, List.flatMap_append, List.eraseDups_append,
      show [⟨t+1,0⟩, ⟨0,t⟩, ⟨1,t-1⟩] ++ ⟨1-t,0⟩ :: s = [⟨t+1,0⟩, ⟨0,t⟩] ++ ⟨1,t-1⟩ :: ⟨1-t,0⟩ :: s from rfl,
      List.flatMap_append, List.removeAll, List.filter_append, ← List.removeAll, ← List.removeAll,
      key, List.eraseDups_append, show (List.flatMap N (Lst t)).eraseDups = Lst (t+1) from rfl,
      eraseDups_of_nodup]
    · push_cast
      simp only [List.append_assoc]
      exact ⟨_, rfl⟩
    · simp [Zsqrtd.ext_iff]
      omega

theorem lst_nodup : ∀ t, (Lst t).Nodup
  | 0 => List.nodup_singleton _
  | _+1 => nodup_eraseDups _

theorem length_step (t : ℕ) (ht : 3 ≤ t) :
    (Lst (t+1)).length = (Lst t).length + (4*t-5) := by
  have key : (Lst (t+1)).toFinset \ (Lst t).toFinset = insert ⟨t+1,0⟩
      ((Finset.Icc (1-t : ℤ) (t-1)).image (fun x => (⟨x, if x < 0 then t+x-1 else t-x⟩ : GaussianInt)) ∪
       (Finset.Icc (3-t : ℤ) (t-3)).image (fun x => ⟨x, if x < 0 then 2-x-t else x+2-t⟩)) := by
    ext ⟨x,y⟩
    simp [mem_lst, distance, Zsqrtd.ext_iff]
    split_ifs <;> omega
  have h := Finset.card_sdiff_add_card_eq_card
    (show (Lst t).toFinset ⊆ (Lst (t+1)).toFinset from fun z => by simp [mem_lst]; omega)
  rw [key, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective, Finset.card_image_of_injective, Int.card_Icc, Int.card_Icc,
    List.toFinset_card_of_nodup (lst_nodup _), List.toFinset_card_of_nodup (lst_nodup _)] at h
  · omega
  · exact fun _ _ h => congrArg Zsqrtd.re h
  · exact fun _ _ h => congrArg Zsqrtd.re h
  · simp [Finset.disjoint_left, Zsqrtd.ext_iff]
    intros
    split_ifs at * <;> omega
  · simp [Zsqrtd.ext_iff]

theorem formula (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = 2*n^2+n+9 := by
  have h : (Lst (n+2)).length = 2*n^2+n+5 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [length_step _ (by omega), ih, show 4*(n+2)-5 = 4*n+3 by omega]
      ring
  obtain ⟨s, hs⟩ := frontier (n+2) (by omega)
  rw [a, show (-((n+1 : ℕ) : ℤ) : GaussianInt) = ⟨1-(n+2 : ℕ),0⟩ by ext <;> simp <;> omega,
    hs, List.idxOf_append_of_notMem, List.idxOf_cons_self]
  · simp [h]
  · simp [mem_lst, distance, Zsqrtd.ext_iff]
    split_ifs <;> omega

theorem aOne : a 1 = 8 := by decide

theorem closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℤ) = 2*(n:ℤ)^2-3*n+10 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [formula m (by omega)]
  push_cast
  ring

end A232867Proof

open A232867Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a232867.main := by
  refine ⟨formula,?_,?_⟩
  · ring_nf
    ext (_|_|_|_|_|m) <;>
      simp (disch := omega) [-eq_intCast,←map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,
        aOne,closed] <;> ring
  · intro n hn
    simp (disch := omega) only [closed,Nat.cast_sub,Nat.cast_one,Nat.cast_ofNat]
    ring
