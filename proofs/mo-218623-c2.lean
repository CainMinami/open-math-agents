import OMAStatements.S_mo_218623_c2

namespace OMA.S_mo_218623_c2
open Filter

private def Good (L : ℕ) (t : Table) : Prop :=
  (t.map Prod.fst).Nodup ∧ ∀ p ∈ t, p.1 ∣ L

private lemma keys (d e : ℕ) (c : ℤ) (t : Table) :
    e ∈ (addRow d c t).map Prod.fst ↔ e = d ∨ e ∈ t.map Prod.fst := by
  induction t with
  | nil => simp [addRow]
  | cons p t ih =>
    rcases p with ⟨k,b⟩
    by_cases h : d = k
    · subst k
      simp [addRow]
    · simp [addRow, h, ih, or_left_comm]

private lemma insert_good {L d : ℕ} (hd : d ∣ L) (c : ℤ) {t : Table}
    (ht : Good L t) : Good L (addRow d c t) := by
  induction t with
  | nil => simp [Good, addRow, hd]
  | cons p t ih =>
    rcases p with ⟨k,b⟩
    simp only [Good, List.map_cons, List.nodup_cons, List.forall_mem_cons] at ht
    obtain ⟨⟨hn,hu⟩,hk,hs⟩ := ht
    by_cases h : d = k
    · subst k
      simp [Good, addRow, hn, hu, hk]
      exact fun a b => hs (a,b)
    · obtain ⟨hx,hy⟩ := ih ⟨hu,hs⟩
      simp [Good, addRow, h, keys, Ne.symm h, hn, hx, hk]
      exact fun a b => hy (a,b)

private lemma scan_good {L a : ℕ} (ha : a ∣ L) (s t : Table)
    (hs : ∀ p ∈ s, p.1 ∣ L) (ht : Good L t) :
    Good L (s.foldl (fun u p => addRow (Nat.lcm a p.1) (-p.2) u) t) := by
  induction s generalizing t with
  | nil => exact ht
  | cons p s ih =>
    exact ih _ (fun q h => hs q (List.mem_cons_of_mem _ h))
      (insert_good (Nat.lcm_dvd ha (hs p (by simp))) _ ht)

private lemma table_good {L : ℕ} (xs : List ℕ) (h : ∀ a ∈ xs, a ∣ L) :
    Good L (table xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [table, Good]
  | append_singleton xs a ih =>
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [table, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact scan_good (h a (by simp)) _ _ ht.2 ht

private lemma size {L : ℕ} (hl : 0 < L) {t : Table} (ht : Good L t) :
    bounded L t := by
  refine ⟨ht.1, ?_⟩
  have h : (t.map Prod.fst).toFinset ⊆ L.divisors := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact Nat.mem_divisors.mpr ⟨ht.2 p hp, hl.ne'⟩
  simpa [List.toFinset_card_of_nodup ht.1] using Finset.card_le_card h

private def value (n : ℕ) (t : Table) : ℝ :=
  (t.map fun p => if p.1 ∣ n then (p.2 : ℝ) else 0).sum

private lemma insert_value (n d : ℕ) (c : ℤ) (t : Table) :
    value n (addRow d c t) = value n t + if d ∣ n then (c : ℝ) else 0 := by
  induction t with
  | nil => simp [value, addRow]
  | cons p t ih =>
    rcases p with ⟨k,b⟩
    unfold value at *
    by_cases h : d = k
    · subst k
      by_cases hk : d ∣ n <;> simp [addRow, hk]
      ring
    · simp [addRow, h, ih, add_assoc]

private lemma scan_value (n a : ℕ) (s t : Table) :
    value n (s.foldl (fun u p => addRow (Nat.lcm a p.1) (-p.2) u) t) =
      value n t - if a ∣ n then value n s else 0 := by
  induction s generalizing t with
  | nil => simp [value]
  | cons p s ih =>
    rw [List.foldl_cons, ih, insert_value]
    by_cases ha : a ∣ n <;> by_cases hp : p.1 ∣ n <;>
      simp [value, Nat.lcm_dvd_iff, ha, hp]
    ring

open Classical in
private lemma complement (n : ℕ) (xs : List ℕ) :
    value n (table xs) = if ∃ a ∈ xs, a ∣ n then 0 else 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp [table, value]
  | append_singleton xs a ih =>
    have he : table (xs ++ [a]) = update a (table xs) := by simp [table]
    rw [he, update, scan_value, ih]
    by_cases ha : a ∣ n
    · simp [ha]
    · simp [ha, or_and_right, exists_or]


private lemma ratio (d : ℕ) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / N) atTop (nhds (1 / (d : ℝ))) := by
  by_cases h : d = 0
  · simp [h]
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero h
  have hl := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hd)
  convert hl.div_const (d : ℝ) using 1
  funext n
  simp [Function.comp, Nat.floor_div_natCast, div_div_eq_mul_div]
  rw [div_right_comm (_ * (d : ℝ)), mul_div_cancel_right₀ _ hd.ne']

private lemma count (d N : ℕ) (b : ℤ) :
    (∑ i ∈ Finset.range N, if d ∣ i+1 then (b : ℝ) else 0) =
      b * ((N / d : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_div]
    split <;> simp [mul_add]

private lemma average (t : Table) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, value (i+1) t) / N)
      atTop (nhds (((t.map fun p => (p.2 : ℚ) / p.1).sum : ℚ) : ℝ)) := by
  induction t with
  | nil => simp [value]
  | cons p t ih =>
    rcases p with ⟨d,b⟩
    have h := ((ratio d).const_mul (b : ℝ)).add ih
    simp only [value, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      count, add_div, mul_div_assoc, Rat.cast_add, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_natCast, mul_one_div] at h ⊢
    exact h

open Classical in
private lemma total (xs : List ℕ) (N : ℕ) :
    (((Finset.range N).filter (fun i => (i+1) ∈ multiples xs)).card : ℝ) =
      N - ∑ i ∈ Finset.range N, value (i+1) (table xs) := by
  rw [← Finset.sum_boole]
  have he : (N : ℝ) = ∑ _i ∈ Finset.range N, (1 : ℝ) := by simp
  conv => rhs; lhs; rw [he]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [complement]
  by_cases h : ∃ a ∈ xs, a ∣ i+1 <;> simp [multiples, h]

end OMA.S_mo_218623_c2

open OMA.S_mo_218623_c2 Filter

theorem OMA.solution : type_of% @OMA.S_mo_218623_c2.main := by
  intro xs _hpos
  constructor
  · simp only [density, Rat.cast_sub, Rat.cast_one]
    refine (tendsto_const_nhds.sub (average (table xs))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [total, sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]
  · intro L hl hd
    constructor
    · intro ys hy
      exact size hl (table_good ys (fun b hb => hd b (hy.subset hb)))
    · intro ys a hy s hs
      have ht := table_good (L := L) ys (fun b hb => hd b (hy.subset (by simp [hb])))
      exact size hl (scan_good (hd a (hy.subset (by simp))) s _
        (fun p hp => ht.2 p (hs.subset hp)) ht)
