import OMAStatements.S_mo_218623_c2

namespace OMA.S_mo_218623_c2
open Filter

private def Good (L : ℕ) (t : Table) : Prop :=
  (t.map Prod.fst).Nodup ∧ ∀ k ∈ t.map Prod.fst, k ∣ L

private lemma keys (d : ℕ) (c : ℤ) (t : Table) : (addRow d c t).map Prod.fst =
    if d ∈ t.map Prod.fst then t.map Prod.fst else t.map Prod.fst ++ [d] := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    by_cases h : d = p.1 <;> simp [addRow, h, ih, -List.mem_map, apply_ite (List.cons _)]

private lemma insert_good {L d : ℕ} (hd : d ∣ L) (c : ℤ) {t : Table}
    (ht : Good L t) : Good L (addRow d c t) := by
  unfold Good
  rw [keys]
  split
  · exact ht
  · next h => exact ⟨by simpa using ht.1.concat h, List.forall_mem_append.2 ⟨ht.2, by simpa⟩⟩

private lemma scan_good {L a : ℕ} (ha : a ∣ L) {s t : Table} (ht : Good L t) (hs : s ⊆ t) :
    Good L (s.foldl (fun u p => addRow (Nat.lcm a p.1) (-p.2) u) t) :=
  List.foldlRecOn s _ ht fun _ hu _ hp =>
    insert_good (Nat.lcm_dvd ha (ht.2 _ (List.mem_map_of_mem (hs hp)))) _ hu

private lemma table_good {L : ℕ} (xs : List ℕ) (h : ∀ a ∈ xs, a ∣ L) : Good L (table xs) :=
  List.foldlRecOn xs _ (by simp [Good]) fun _ ht a ha =>
    scan_good (h a ha) ht (List.Subset.refl _)

private lemma size {L : ℕ} (hl : 0 < L) {t : Table} (ht : Good L t) : bounded L t :=
  ⟨ht.1, by simpa using (ht.1.subperm (l₂ := L.divisors.toList)
    fun d hd => by simp [ht.2 d hd, hl.ne']).length_le⟩

private def value (n : ℕ) (t : Table) : ℝ :=
  (t.map fun p => if p.1 ∣ n then (p.2 : ℝ) else 0).sum

private lemma insert_value (n d : ℕ) (c : ℤ) (t : Table) :
    value n (addRow d c t) = value n t + if d ∣ n then (c : ℝ) else 0 := by
  induction t with
  | nil => simp [value, addRow]
  | cons p t ih =>
    unfold value at *
    by_cases h : d = p.1 <;> simp [addRow, h, ih, add_assoc]
    split <;> ring

private lemma scan_value (n a : ℕ) (s t : Table) :
    value n (s.foldl (fun u p => addRow (Nat.lcm a p.1) (-p.2) u) t) =
      value n t - if a ∣ n then value n s else 0 := by
  induction s generalizing t with
  | nil => simp [value]
  | cons p s ih =>
    rw [List.foldl_cons, ih, insert_value]
    by_cases ha : a ∣ n <;> simp [value, Nat.lcm_dvd_iff, ha]
    split <;> ring

open Classical in
private lemma complement (n : ℕ) (xs : List ℕ) :
    value n (table xs) = if ∃ a ∈ xs, a ∣ n then 0 else 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp [table, value]
  | append_singleton xs a ih =>
    rw [show table (xs ++ [a]) = update a (table xs) by simp [table], update, scan_value, ih]
    by_cases ha : a ∣ n <;> simp [ha, or_and_right, exists_or]

private lemma ratio (d : ℕ) (b : ℝ) : Tendsto (fun N : ℕ =>
    (∑ i ∈ Finset.range N, if d ∣ i+1 then b else 0) / N) atTop (nhds (b / d)) := by
  have h := ((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (d : ℝ)⁻¹) (by positivity)).comp
    tendsto_natCast_atTop_atTop).const_mul b
  simpa [Function.comp_def, ← Finset.sum_filter, Nat.card_multiples, inv_mul_eq_div,
    Nat.floor_div_eq_div, mul_comm, ← mul_div_assoc, ← div_eq_mul_inv] using h

private lemma average (t : Table) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, value (i+1) t) / N)
      atTop (nhds (((t.map fun p => (p.2 : ℚ) / p.1).sum : ℚ) : ℝ)) := by
  induction t with
  | nil => simp [value]
  | cons p t ih =>
    simpa [value, Finset.sum_add_distrib, add_div] using (ratio p.1 p.2).add ih

end OMA.S_mo_218623_c2

open OMA.S_mo_218623_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_218623_c2.main := by
  refine fun xs _ => ⟨?_, fun L hl hd =>
    ⟨fun ys hy => size hl (table_good ys fun b hb => hd b (hy.subset hb)), fun ys a hy s hs => ?_⟩⟩
  · simp only [density, Rat.cast_sub, Rat.cast_one]
    refine (tendsto_const_nhds.sub (average (table xs))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [eq_comm, ← Finset.sum_boole, eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib,
      div_eq_one_iff_eq (by positivity)]
    simp [complement, multiples, ite_add_ite]
  · exact size hl (scan_good (hd a (hy.subset (by simp)))
      (table_good ys fun b hb => hd b (hy.subset (by simp [hb]))) hs.subset)
