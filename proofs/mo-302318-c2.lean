import OMAStatements.S_mo_302318_c2
open OMA.S_mo_302318_c2

private theorem bounded {k d : ℕ} {r : List Slot} {u : Slot}
    (hr : r ∈ rows k d) (hu : u ∈ r) :
    1 ≤ u.1 ∧ u.1 ≤ k ∧ 1 ≤ u.2 ∧ u.1*u.2 ≤ d := by
  induction k generalizing d r with
  | zero =>
    simp only [rows] at hr
    split at hr <;> simp_all
  | succ k ih =>
    rw [rows, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨a,b,c,f⟩ := ih hr hu
      exact ⟨a, by omega, c, f⟩
    obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    rcases List.mem_cons.mp hu with rfl | hu
    · have hj' := (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mp
        (show j+1 ≤ d / (k+1) from List.mem_range.mp hj)
      rw [Nat.mul_comm] at hj'
      exact ⟨by simp, le_rfl, by simp, hj'⟩
    obtain ⟨a,b,c,f⟩ := ih hs hu
    exact ⟨a, by omega, c, by omega⟩

private theorem agree {m d : ℕ} (hd : d ≤ 2*m) {e f : Signs}
    (h : ∀ u ∈ slots m, e u = f u) :
    partialCoeff e m d = partialCoeff f m d := by
  unfold partialCoeff
  congr 1
  apply List.map_congr_left
  intro r hr
  congr 1
  apply List.map_congr_left
  intro u hu
  obtain ⟨a,b,c,g⟩ := bounded hr hu
  have hi := Nat.mul_le_mul_right u.2 a
  rw [one_mul] at hi
  rw [sign, sign, h u (by simp [slots]; omega)]


private theorem lowerScore (m : ℕ) (e : Signs) :
    minimumFormula m ≤ coefficient m e := by
  let t := (slots m).filter fun u => e u = true
  let f : Signs := fun u => decide (u ∈ t)
  have hf : ∀ u ∈ slots m, f u = e u := by
    intro u hu
    simp [f, t, hu]
  refine le_trans (Finset.inf'_le (f := score m)
    (Finset.mem_powerset.mpr (show t ⊆ slots m from Finset.filter_subset _ _))) ?_
  change partialCoeff f m (2*m) - (∑ d ∈ Finset.range m, |partialCoeff f m d|) ≤ _
  rw [agree le_rfl hf, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_range] at hd
  rw [agree (by omega : d ≤ 2*m) hf]
  unfold sign
  split
  · rw [neg_one_mul]
    exact neg_le_neg (le_abs_self _)
  · rw [one_mul]
    exact neg_abs_le _

private theorem realize (m : ℕ) (t : Finset Slot) :
    score m t ∈ Set.range (coefficient m) := by
  let f : Signs := fun u => decide (u ∈ t)
  let e : Signs := fun u => if u.1 ≤ m then f u else
    decide (0 ≤ partialCoeff f m (2*m-u.1))
  have he : ∀ u ∈ slots m, e u = f u := by
    intro u hu
    have hu' := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1).2
    simp [e, hu']
  refine ⟨e, ?_⟩
  unfold coefficient
  change _ = partialCoeff f m (2*m) -
    (∑ d ∈ Finset.range m, |partialCoeff f m d|)
  rw [agree le_rfl he, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_range] at hd
  rw [agree (by omega : d ≤ 2*m) he]
  simp only [sign, e, if_neg (by omega : ¬ 2*m-d ≤ m),
    show 2*m-(2*m-d) = d by omega, decide_eq_true_eq]
  split
  · rename_i h
    rw [neg_one_mul, abs_of_nonneg h]
  · rename_i h
    rw [one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]

private theorem least (m : ℕ) :
    IsLeast (Set.range (coefficient m)) (minimumFormula m) := by
  refine ⟨?_, ?_⟩
  · unfold minimumFormula
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_inf'
      (show (slots m).powerset.Nonempty from
        ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩) (score m)
    rw [ht]
    exact realize m t
  · rintro _ ⟨e,rfl⟩
    exact lowerScore m e

private theorem unitProd (e : Signs) (r : List Slot) :
    (r.map (sign e)).prod = 1 ∨ (r.map (sign e)).prod = -1 := by
  induction r with
  | nil => simp
  | cons u r ih =>
    rw [List.map_cons, List.prod_cons]
    rcases ih with h | h <;> rw [h] <;> unfold sign <;> split <;> simp

private theorem bounds (e : Signs) (l : List (List Slot)) :
    let z := (l.map fun r => (r.map (sign e)).prod).sum;
    -(l.length : ℤ) ≤ z ∧ z ≤ l.length ∧
      (z = -(l.length : ℤ) → ∀ r ∈ l, (r.map (sign e)).prod = -1) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    obtain ⟨ha,hb,hc⟩ := ih
    have hr := unitProd e r
    refine ⟨by omega, by omega, ?_⟩
    intro h s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · exact hc (by omega) s hs

private theorem totalBound (m : ℕ) (e : Signs) :
    -(partitionCount m : ℤ) ≤ coefficient m e ∧
    (coefficient m e = -(partitionCount m : ℤ) →
      ∀ r ∈ rows m (2*m), (r.map (sign e)).prod = -1) := by
  have htail : -(∑ d ∈ Finset.range m, ((rows m d).length : ℤ)) ≤
      ∑ d ∈ Finset.range m, sign e (2*m-d,1) * partialCoeff e m d := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro d _
    obtain ⟨a,b,_⟩ := bounds e (rows m d)
    rw [sign]
    unfold partialCoeff
    split <;> simp only [neg_mul, one_mul] <;> omega
  obtain ⟨a,_,h⟩ := bounds e (rows m (2*m))
  simp only [partitionCount, Nat.cast_add, Nat.cast_sum, coefficient, partialCoeff] at *
  exact ⟨by omega, fun he => h (by omega)⟩

private theorem skipRows {k l d : ℕ} {r : List Slot} (h : k ≤ l)
    (hr : r ∈ rows k d) : r ∈ rows l d := by
  induction l, h using Nat.le_induction with
  | base => exact hr
  | succ i _ ih => rw [rows]; exact List.mem_append_left _ ih

private theorem takeRow {k a d t : ℕ} {r : List Slot}
    (hk : 0 < k) (ha : 0 < a) (hd : d = k*a+t)
    (hr : r ∈ rows (k-1) t) : (k,a)::r ∈ rows k d := by
  cases k with
  | zero => omega
  | succ k =>
    cases a with
    | zero => omega
    | succ a =>
      rw [rows, List.mem_append]
      right
      apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_range.mpr ?_,List.mem_map.mpr ⟨r,?_,rfl⟩⟩
      · apply (Nat.le_div_iff_mul_le hk).mpr
        rw [Nat.mul_comm]
        rw [hd]
        exact Nat.le_add_right _ _
      · rw [show d - (k+1)*(a+1) = t by omega]
        exact hr

private theorem onesRow {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m) :
    [(1,m)] ∈ rows k m :=
  skipRows hk (takeRow (t := 0) (by decide) hm (by simp) (by simp [rows]))

private theorem middle {m : ℕ} (hm : 4 ≤ m) :
    ∃ r ∈ rows (m-1) m, r ++ [(1,m)] ∈ rows m (2*m) := by
  by_cases h : m = 4
  · subst m
    exact ⟨[(2,2)], by decide, by decide⟩
  refine ⟨[(m-2,1),(2,1)], ?_, ?_⟩
  · apply skipRows (k := m-2) (by omega)
    apply takeRow (t := 2) (by omega) (by decide) (by omega)
    apply skipRows (k := 2) (by omega)
    apply takeRow (t := 0) (by decide) (by decide) (by decide)
    exact skipRows (k := 0) (by omega) (by simp [rows])
  · apply skipRows (k := m-2) (by omega)
    apply takeRow (t := 2+m) (by omega) (by decide) (by omega)
    apply skipRows (k := 2) (by omega)
    apply takeRow (t := m) (by decide) (by decide) (by omega)
    exact onesRow (by decide) (by omega)

private theorem obstruction {m : ℕ} (hm : 4 ≤ m) (e : Signs) :
    coefficient m e ≠ -(partitionCount m : ℤ) := by
  intro eq
  have h := (totalBound m e).2 eq
  obtain ⟨r,hr,hr'⟩ := middle hm
  have ab := h _ (takeRow (k := m) (a := 1) (t := m) (by omega)
    (by decide) (by omega) (onesRow (by omega) (by omega)))
  have ac := h _ (takeRow (k := m) (a := 1) (t := m) (by omega)
    (by decide) (by omega) hr)
  have bc := h _ hr'
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, List.map_append, List.prod_append] at ab ac bc
  rcases unitProd e r with h' | h' <;>
    rw [h'] at ac bc <;> simp at ac bc <;> simp [ac,bc] at ab

private theorem small {m : ℕ} (hm : 0 < m) (h : m ≤ 3) :
    ∃ e, coefficient m e = -(partitionCount m : ℤ) := by
  interval_cases m
  · exact ⟨fun _ => true, by decide⟩
  · exact ⟨fun u => decide (u ∈ ([(1,1),(1,2),(1,4),(2,2),(4,1)] : List Slot)),
      by decide⟩
  · exact ⟨fun u => decide (u ∈ ([(1,1),(1,2),(1,6),(2,1),(2,3),(3,1),(3,2),(6,1)] :
      List Slot)), by decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_302318_c2.main := by
  intro m hm
  obtain ⟨e,he⟩ := (least m).1
  refine ⟨least m, ?_⟩
  rw [← he]
  constructor
  · intro eq
    by_contra! h
    exact obstruction h e eq
  · intro h
    obtain ⟨f,hf⟩ := small hm h
    apply le_antisymm _ (totalBound m e).1
    rw [he, ← hf]
    exact lowerScore m f
