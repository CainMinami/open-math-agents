import OMAStatements.S_mo_165782_c2

open OMA.S_mo_165782_c2
namespace HyperplaneSearch

variable {P : Type} [DecidableEq P]

lemma size (ps : List P) : (subsets ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => simp [subsets]
  | cons p ps ih => simp [subsets, ih, pow_succ, Nat.mul_two]

lemma mem (ps : List P) (s : Finset P) : s ∈ subsets ps ↔ s ⊆ ps.toFinset := by
  induction ps generalizing s with
  | nil => simp [subsets]
  | cons p ps ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.toFinset_cons]
    constructor
    · rintro (h | ⟨t, ht, rfl⟩)
      · exact h.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert p ht
    · intro h
      by_cases hp : p ∈ s
      · refine Or.inr ⟨s.erase p, ?_, Finset.insert_erase hp⟩
        intro a ha
        have ⟨hne, hs⟩ := Finset.mem_erase.mp ha
        exact (Finset.mem_insert.mp (h hs)).resolve_left hne
      · left
        intro a ha
        exact (Finset.mem_insert.mp (h ha)).resolve_left (by rintro rfl; contradiction)

lemma unique (ps : List P) (h : ps.Nodup) : (subsets ps).Nodup := by
  induction ps with
  | nil => simp [subsets]
  | cons p ps ih =>
    obtain ⟨hp, hn⟩ := List.nodup_cons.mp h
    have avoid : ∀ s ∈ subsets ps, p ∉ s :=
      fun s hs hps => hp (List.mem_toFinset.mp ((mem ps s).mp hs hps))
    simp only [subsets]
    apply (ih hn).append
    · apply List.Nodup.map_on _ (ih hn)
      intro x hx y hy he
      simpa [avoid x hx, avoid y hy] using congrArg (fun s : Finset P => s.erase p) he
    · rw [List.disjoint_left]
      intro x hx hx'
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx'
      exact avoid _ hx (Finset.mem_insert_self _ _)

lemma splitSize {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter f).length + (xs.filter fun x => !(f x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h] <;> omega

variable (r : ℕ) (ts : List (Finset P × ℕ)) (xs ys : List (Finset P))

lemma cost : (search r ts xs ys).1 ≤ 2 * ts.length * (xs.length + ys.length) := by
  induction ts generalizing xs ys with
  | nil => simp [search]
  | cons t ts ih =>
    rw [search]
    split
    · exact Nat.zero_le _
    · simp only [List.length_cons]
      refine le_trans (Nat.add_le_add (Nat.add_le_add_left (ih _ _) _) (ih _ _)) ?_
      have hx := splitSize (leftBit r t) xs
      have hy := splitSize (rightBit r t) ys
      rw [← hx, ← hy]
      exact le_of_eq (by ring)

lemma memSearch (x y : Finset P) :
    (x, y) ∈ (search r ts xs ys).2 ↔ x ∈ xs ∧ y ∈ ys ∧
      ∀ t ∈ ts, leftBit r t x = rightBit r t y := by
  induction ts generalizing xs ys with
  | nil => simp [search, List.mem_product]
  | cons t ts ih =>
    rw [search]
    split
    · rename_i h
      simp at h
      rcases h with rfl | rfl <;> simp
    · cases hx : leftBit r t x <;> cases hy : rightBit r t y <;>
        simp [ih, hx, hy]

lemma distinct (hx : xs.Nodup) (hy : ys.Nodup) : (search r ts xs ys).2.Nodup := by
  induction ts generalizing xs ys with
  | nil => exact hx.product hy
  | cons t ts ih =>
    rw [search]
    split
    · exact List.nodup_nil
    · apply List.Nodup.append (ih _ _ (hx.filter _) (hy.filter _))
        (ih _ _ (hx.filter _) (hy.filter _))
      rw [List.disjoint_left]
      rintro ⟨x, y⟩ ha hb
      have a := (List.mem_filter.mp ((memSearch ..).mp ha).1).2
      have b := (List.mem_filter.mp ((memSearch ..).mp hb).1).2
      simp [a] at b

omit [DecidableEq P] in
lemma bitsSize (es : List (Finset P)) : (bits r es).length = es.length * (r - 1) := by
  induction es with
  | nil => simp [bits]
  | cons e es ih =>
    unfold bits at *
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

lemma residue (hr : 4 ≤ r) (a b : ℕ) (hab : a + b ≤ r) :
    a % (r - 1) = (r - b) % (r - 1) ↔ a + b = 1 ∨ a + b = r := by
  have reduce (n : ℕ) (hn : n ≤ r) :
      n % (r - 1) = if n < r - 1 then n else n - (r - 1) := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (show n ≥ r - 1 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [reduce a (by omega), reduce (r - b) (by omega)]
  split_ifs <;> omega

lemma signature (hr : 4 ≤ r) (es : List (Finset P)) (he : ∀ e ∈ es, e.card = r)
    (x y : Finset P) (hd : Disjoint x y) :
    (∀ t ∈ bits r es, leftBit r t x = rightBit r t y) ↔
    ∀ e ∈ es, (e ∩ (x ∪ y)).card = 1 ∨ e ⊆ x ∪ y := by
  simp only [bits, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro h
  have dc : Disjoint (e ∩ x) (e ∩ y) :=
    hd.mono (Finset.inter_subset_right) (Finset.inter_subset_right)
  have c : (e ∩ (x ∪ y)).card = (e ∩ x).card + (e ∩ y).card := by
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint dc]
  have sub : e ∩ (x ∪ y) ⊆ e := Finset.inter_subset_left
  have eq : e ⊆ x ∪ y ↔ (e ∩ (x ∪ y)).card = r := by
    rw [← he e h]
    constructor
    · intro hs
      rw [Finset.inter_eq_left.mpr hs]
    · intro hc
      exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le sub hc.ge)
  have le := Finset.card_le_card sub
  rw [c, he e h] at le
  rw [eq, c, ← residue r hr _ _ le]
  simp only [leftBit, rightBit, decide_eq_decide]
  constructor
  · intro hall
    exact ((hall _ (Nat.mod_lt _ (by omega : 0 < r - 1))).mp rfl).symm
  · intro hmod k _
    rw [hmod]

lemma recover {A B x y : Finset P} (d : Disjoint A B) (hx : x ⊆ A) (hy : y ⊆ B) :
    (x ∪ y) ∩ A = x := by
  ext a
  simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨h, ha⟩ => h.resolve_right (fun hb => Finset.disjoint_left.mp d ha (hy hb)),
    fun ha => ⟨Or.inl ha, hx ha⟩⟩

end HyperplaneSearch

open HyperplaneSearch

theorem OMA.solution : type_of% @OMA.S_mo_165782_c2.main := by
  intro P inst r hr points edges hp he
  let n := points.length / 2
  let A := points.take n
  let B := points.drop n
  have ab : A ++ B = points := List.take_append_drop n points
  have ⟨ha, hb, sep⟩ := List.nodup_append.mp (ab.symm ▸ hp : (A ++ B).Nodup)
  have d : Disjoint A.toFinset B.toFinset := by
    rw [Finset.disjoint_left]
    intro a h k
    exact sep a (List.mem_toFinset.mp h) a (List.mem_toFinset.mp k) rfl
  have cover : points.toFinset = A.toFinset ∪ B.toFinset := by
    rw [← ab, List.toFinset_append]
  let pairs := (search r (bits r edges) (subsets A) (subsets B)).2
  have spec (x y : Finset P) : (x, y) ∈ pairs ↔
      x ⊆ A.toFinset ∧ y ⊆ B.toFinset ∧
      ∀ e ∈ edges, (e ∩ (x ∪ y)).card = 1 ∨ e ⊆ x ∪ y := by
    unfold pairs
    rw [memSearch, mem, mem]
    refine and_congr_right fun hx => and_congr_right fun hy => ?_
    exact signature r hr edges (fun e h => (he e h).2) x y (d.mono hx hy)
  refine ⟨?_, ?_, ?_⟩
  · have bound := cost r (bits r edges) (subsets A) (subsets B)
    have len : A.length = points.length / 2 := by
      simp [A, n, Nat.min_eq_left (Nat.div_le_self points.length 2)]
    rw [bitsSize, size, size, len] at bound
    simpa only [enumerate, A, B, List.length_drop, n] using bound
  · change (pairs.map fun xy => xy.1 ∪ xy.2).Nodup
    apply List.Nodup.map_on _ (distinct r _ _ _ (unique A ha) (unique B hb))
    rintro ⟨x,y⟩ h ⟨u,v⟩ k eq
    obtain ⟨hx,hy,_⟩ := (spec x y).mp h
    obtain ⟨hu,hv,_⟩ := (spec u v).mp k
    change x ∪ y = u ∪ v at eq
    apply Prod.ext
    · exact (recover d hx hy).symm.trans ((congrArg (· ∩ A.toFinset) eq).trans
        (recover d hu hv))
    · rw [Finset.union_comm x y, Finset.union_comm u v] at eq
      exact (recover d.symm hy hx).symm.trans ((congrArg (· ∩ B.toFinset) eq).trans
        (recover d.symm hv hu))
  · intro H
    change H ∈ pairs.map (fun xy => xy.1 ∪ xy.2) ↔ _
    rw [List.mem_map, cover]
    constructor
    · rintro ⟨⟨x,y⟩, h, rfl⟩
      obtain ⟨hx,hy,hs⟩ := (spec x y).mp h
      exact ⟨Finset.union_subset_union hx hy, hs⟩
    · rintro ⟨hH, hs⟩
      have eq : (H ∩ A.toFinset) ∪ (H ∩ B.toFinset) = H := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hH]
      refine ⟨(H ∩ A.toFinset, H ∩ B.toFinset), (spec _ _).mpr
        ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩, eq⟩
      rw [eq]
      exact hs
