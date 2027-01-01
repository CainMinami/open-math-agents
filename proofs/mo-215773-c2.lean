import OMAStatements.S_mo_215773_c2

namespace OMA.S_mo_215773_c2

variable {n : ℕ} (d : Problem n) (g : Split n)

private theorem length_choices (L : List (Fin n)) :
    (choices d L).length = volume d L := by
  induction L with
  | nil => simp [choices, volume]
  | cons i L ih =>
    rw [choices, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const',
      List.sum_replicate_nat, ih]
    simp [volume, Nat.mul_comm]

private theorem bounds {L : List (Fin n)} {s : Pick n} (hs : s ∈ choices d L) :
    ∀ i ∈ L, s i < d.p i - 1 := by
  induction L generalizing s with
  | nil => simp
  | cons i L ih =>
    simp only [choices, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨u, hu, t, ht, rfl⟩ := hs
    intro j hj
    by_cases h : j = i
    · subst j
      simpa using ht
    · rw [Function.update_of_ne h]
      exact ih hu j ((List.mem_cons.mp hj).resolve_left h)

private theorem restrict_choice (s : Pick n) (hs : Solves d s) (L : List (Fin n)) :
    ∃ u ∈ choices d L, ∀ i ∈ L, u i = s i := by
  induction L with
  | nil => simp [choices]
  | cons i L ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨Function.update u i (s i), List.mem_flatMap.mpr
      ⟨u, hu, List.mem_map.mpr ⟨s i, List.mem_range.mpr (hs i).1, rfl⟩⟩, ?_⟩
    intro j hj
    by_cases h : j = i
    · subst j
      simp
    · rw [Function.update_of_ne h]
      exact he j ((List.mem_cons.mp hj).resolve_left h)

private theorem covers (i : Fin n) : i ∈ g.A ++ g.B ↔ i ∉ g.C := by
  have hn := g.perm.nodup_iff.mpr (List.nodup_finRange n)
  exact ⟨fun h hc => (List.nodup_append.mp hn).2.2 i h i hc rfl,
    fun hc => (List.mem_append.mp (g.perm.mem_iff.mpr (List.mem_finRange i))).resolve_right hc⟩

private theorem no_overlap (i : Fin n) (hi : i ∈ g.B) : i ∉ g.A := by
  have hn := g.perm.nodup_iff.mpr (List.nodup_finRange n)
  exact fun h => (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2 i h i hi rfl

private theorem split_sum (l c : Pick n) (i : Fin n) (t : ℕ) :
    contribution d (List.finRange n) i t (glue (g.A ++ g.B) l c) =
    contribution d (g.A ++ g.B) i t l + contribution d g.C i t c := by
  let f := fun j => cross d i t j (glue (g.A ++ g.B) l c j)
  unfold contribution
  rw [← (g.perm.map f).sum_eq, List.map_append, List.sum_append]
  congr 1
  · apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro j hj
    simp only [f, glue, if_pos hj]
  · apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro j hj
    have h : j ∉ g.A ++ g.B := fun h' => (covers g j).mp h' hj
    simp only [f, glue, if_neg h]

private def fits (l c : Pick n) (i : Fin n) : Prop :=
  let t := glue (g.A ++ g.B) l c i
  t < d.p i - 1 ∧ supply d g c i t = need d g l i t

private theorem solves_iff (l c : Pick n) :
    Solves d (glue (g.A ++ g.B) l c) ↔ ∀ i, fits d g l c i := by
  apply forall_congr'
  intro i
  unfold fits
  dsimp only
  rw [split_sum]
  apply and_congr_right'
  unfold supply need
  rw [eq_comm]
  change _ ↔ _ ≡ _ [ZMOD (d.p i : ℤ)^2]
  rw [Int.modEq_iff_dvd]
  ring_nf

private theorem grouped (key : Pick n → List ℤ) (xs : List (Pick n)) (k : List ℤ) :
    (groupByTag key xs).getD k [] = xs.filter (fun c => decide (key c = k)) := by
  induction xs with
  | nil => simp [groupByTag]
  | cons x xs ih =>
    unfold groupByTag at *
    rw [List.foldr_cons, Std.TreeMap.getD_insert]
    by_cases h : key x = k <;> simp [h, ih]

private theorem built (a : Pick n) (cs : List (Pick n)) (k : List ℤ) (b : Bucket n)
    (h : (build d g a cs)[k]? = some b) :
    b = prepare d g (cs.filter fun c => decide (tag d g a c = k)) := by
  rw [build, Std.TreeMap.getElem?_map] at h
  rw [← grouped, Std.TreeMap.getD_eq_getD_getElem?]
  cases he : (groupByTag (tag d g a) cs)[k]? <;> simp [he] at h
  exact h.symm

private theorem indexed (a : Pick n) (cs : List (Pick n)) (k : List ℤ)
    (c : Pick n) (hc : c ∈ cs) (hk : tag d g a c = k) :
    (build d g a cs)[k]? = some (prepare d g
      (cs.filter fun u => decide (tag d g a u = k))) := by
  rw [build, Std.TreeMap.getElem?_map, ← grouped, Std.TreeMap.getD_eq_getD_getElem?]
  cases he : (groupByTag (tag d g a) cs)[k]? with
  | some ys => rfl
  | none =>
    have h := grouped (tag d g a) cs k
    rw [Std.TreeMap.getD_eq_getD_getElem?, he] at h
    have hmem : c ∈ cs.filter (fun u => decide (tag d g a u = k)) :=
      List.mem_filter.mpr ⟨hc, decide_eq_true hk⟩
    rw [← h] at hmem
    simp at hmem

private theorem posted (accept : Pick n → Bool) (res : Pick n → ℤ)
    (xs : List (Pick n × ℕ)) (k : ℤ) (j : ℕ) :
    ((postings accept res xs).getD k 0).testBit j = true ↔
      ∃ z ∈ xs, z.2 = j ∧ accept z.1 = true ∧ res z.1 = k := by
  induction xs with
  | nil => simp [postings]
  | cons x xs ih =>
    unfold postings at *
    rw [List.foldr_cons]
    by_cases ha : accept x.1 = true
    · rw [if_pos ha, Std.TreeMap.getD_insert]
      by_cases he : res x.1 = k
      · simp [ha, he, Nat.testBit_two_pow, ih, or_comm]
      · simp [ha, he, ih]
    · simp [ha, ih]

private theorem posted_at (accept : Pick n → Bool) (res : Pick n → ℤ)
    (cs : List (Pick n)) (k : ℤ) (j : ℕ) (hj : j < cs.length) :
    ((postings accept res cs.zipIdx).getD k 0).testBit j = true ↔
    accept cs[j] = true ∧ res cs[j] = k := by
  rw [posted, List.exists_mem_zipIdx']
  simp [hj]

private theorem union_bit (l : Pick n) (i : Fin n)
    (tables : List (ℕ × Std.TreeMap ℤ ℕ)) (j : ℕ) :
    (tables.foldr (fun (e : ℕ × Std.TreeMap ℤ ℕ) mask =>
      if i ∈ g.C ∨ l i = e.1 then e.2.getD (need d g l i e.1) 0 ||| mask
      else mask) 0).testBit j = true ↔
    ∃ e ∈ tables, (i ∈ g.C ∨ l i = e.1) ∧
      (e.2.getD (need d g l i e.1) 0).testBit j = true := by
  induction tables with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons, List.exists_mem_cons_iff]
    by_cases h : i ∈ g.C ∨ l i = e.1
    · rw [if_pos h, Nat.testBit_or, Bool.or_eq_true, ih, and_iff_right h]
    · rw [if_neg h, ih, iff_false_intro h, false_and, false_or]

private theorem map_exists {α β : Type} (xs : List α) (f : α → β) (p : β → Prop) :
    (∃ e ∈ xs.map f, p e) ↔ ∃ x ∈ xs, p (f x) := by
  simp

private theorem row_bit (cs : List (Pick n)) (i : Fin n) (l : Pick n)
    (j : ℕ) (hj : j < cs.length) :
    (rowMask d g (rowIndex d g cs i) l).testBit j = true ↔ fits d g l cs[j] i := by
  unfold rowMask rowIndex
  rw [union_bit d g l i, map_exists]
  simp only [List.mem_range, posted_at _ _ _ _ _ hj,
    decide_eq_true_eq]
  by_cases hi : i ∈ g.C
  · have h : i ∉ g.A ++ g.B := fun h' => (covers g i).mp h' hi
    simp only [fits, glue, if_neg h]
    simp [hi]
  · have h := (covers g i).mpr hi
    simp only [fits, glue, if_pos h]
    simp [hi]

private theorem intersect_bit (rows : List (RowTable n)) (l : Pick n) (m j : ℕ) :
    (rows.foldr (fun row mask => rowMask d g row l &&& mask) m).testBit j = true ↔
    m.testBit j = true ∧ ∀ row ∈ rows, (rowMask d g row l).testBit j = true := by
  induction rows with
  | nil => simp
  | cons row rows ih => simp [ih, and_left_comm]

private theorem hit_at (cs : List (Pick n)) (l : Pick n) (j : ℕ) (hj : j < cs.length) :
    (hits d g (prepare d g cs) l).testBit j = true ↔
    ∀ i ∈ g.B ++ g.C, fits d g l cs[j] i := by
  simp only [hits, prepare, intersect_bit, List.size_toArray, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq, hj, true_and, List.forall_mem_map, row_bit d g cs _ l j hj]

private theorem width (b : Bucket n) (l : Pick n) : hits d g b l < 2 ^ b.entries.size := by
  unfold hits
  have h : 2 ^ b.entries.size - 1 < (2 : ℕ) ^ b.entries.size :=
    Nat.sub_lt (by positivity) (by decide)
  generalize b.rows = rows
  induction rows with
  | nil => exact h
  | cons row rows ih => exact Nat.and_lt_two_pow _ ih

private theorem posting_width (cs : List (Pick n)) :
    ∀ row ∈ (prepare d g cs).rows, ∀ e ∈ row.tables, ∀ r : ℤ,
      e.2.getD r 0 < 2 ^ (prepare d g cs).entries.size := by
  simp only [prepare, rowIndex, List.forall_mem_map, List.size_toArray]
  intro i _ t _ r
  generalize h : (postings _ _ _).getD _ _ = m
  by_cases hm : m = 0
  · rw [hm]
    exact Nat.two_pow_pos _
  apply (Nat.log2_lt hm).mp
  have ht := Nat.testBit_log2 hm
  rw [← h] at ht ⊢
  rw [posted, List.exists_mem_zipIdx'] at ht
  obtain ⟨j, hj, he, _⟩ := ht
  exact he ▸ hj

private theorem match_A (a b c : Pick n) (ha : a ∈ choices d g.A) :
    tag d g a c = request d g (glue g.A a b) ↔
    ∀ i ∈ g.A, fits d g (glue g.A a b) c i := by
  rw [tag, request, List.map_inj_left]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have h : i ∈ g.A ++ g.B := List.mem_append_left _ hi
  simp only [fits, glue, if_pos h, if_pos hi, bounds d ha i hi, true_and]

private theorem probe_witness (idx : Std.TreeMap (List ℤ) (Bucket n))
    (l : Pick n) (ys : List (Pick n))
    (he : idx[request d g l]? = some (prepare d g ys))
    (hn : hits d g (prepare d g ys) l ≠ 0) :
    ∃ c ∈ ys, (∀ i ∈ g.B ++ g.C, fits d g l c i) ∧
      probe d g idx l = some (glue (g.A ++ g.B) l c) := by
  let j := (hits d g (prepare d g ys) l).log2
  have hj : j < ys.length := by
    have h := (Nat.log2_lt hn).mpr (width d g (prepare d g ys) l)
    simpa only [j, prepare, List.size_toArray] using h
  refine ⟨ys[j], List.getElem_mem hj, (hit_at d g ys l j hj).mp (Nat.testBit_log2 hn), ?_⟩
  have hentry : (prepare d g ys).entries[j]? = some ys[j] := by
    simp [prepare, hj]
  unfold j at hentry
  simp [probe, he, hn, hentry, j]

private theorem probe_sound (a b : Pick n) (cs : List (Pick n))
    (ha : a ∈ choices d g.A) (s : Pick n)
    (hs : probe d g (build d g a cs) (glue g.A a b) = some s) : Solves d s := by
  let l := glue g.A a b
  change probe d g (build d g a cs) l = some s at hs
  cases he : (build d g a cs)[request d g l]? with
  | none => simp [probe, he] at hs
  | some bin =>
    let ys := cs.filter (fun c => decide (tag d g a c = request d g l))
    have hb : bin = prepare d g ys := built d g a cs _ bin he
    subst bin
    by_cases hn : hits d g (prepare d g ys) l = 0
    · simp [probe, he, hn] at hs
    obtain ⟨c, hc, hrows, hout⟩ := probe_witness d g _ _ _ he hn
    rw [hout, Option.some.injEq] at hs
    rw [← hs, solves_iff]
    have hA := (match_A d g a b c ha).mp (of_decide_eq_true (List.mem_filter.mp hc).2)
    intro i
    have hi := g.perm.mem_iff.mpr (List.mem_finRange i)
    rcases List.mem_append.mp hi with hab | hC
    · rcases List.mem_append.mp hab with h | h
      · exact hA i h
      · exact hrows i (List.mem_append_left _ h)
    · exact hrows i (List.mem_append_right _ hC)

private theorem probe_success (a b c : Pick n) (cs : List (Pick n))
    (ha : a ∈ choices d g.A) (hc : c ∈ cs)
    (hs : Solves d (glue (g.A ++ g.B) (glue g.A a b) c)) :
    probe d g (build d g a cs) (glue g.A a b) ≠ none := by
  let l := glue g.A a b
  have hall := (solves_iff d g _ _).mp hs
  have hk : tag d g a c = request d g l := (match_A d g a b c ha).mpr (fun i _ => hall i)
  let ys := cs.filter (fun u => decide (tag d g a u = request d g l))
  have he : (build d g a cs)[request d g l]? = some (prepare d g ys) :=
    indexed d g a cs _ c hc hk
  have hmem : c ∈ ys := List.mem_filter.mpr ⟨hc, decide_eq_true hk⟩
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
  have hbit := (hit_at d g ys l j hj).mpr (fun i _ => by rw [heq]; exact hall i)
  have hn : hits d g (prepare d g ys) l ≠ 0 := by
    intro h
    simp [h] at hbit
  obtain ⟨u, _, _, hu⟩ := probe_witness d g _ _ _ he hn
  change probe d g (build d g a cs) l ≠ none
  rw [hu]
  simp

private theorem scan_sound (f : Pick n → ℕ × Option (Pick n)) (xs : List (Pick n))
    (s : Pick n) (hs : (scan f xs).2 = some s) :
    ∃ x ∈ xs, (f x).2 = some s := by
  induction xs with
  | nil => simp [scan] at hs
  | cons x xs ih =>
    rw [scan] at hs
    split at hs
    · exact ⟨x, List.mem_cons_self, hs⟩
    · exact List.exists_mem_cons_of_exists (ih hs)

private theorem scan_success (f : Pick n → ℕ × Option (Pick n)) (xs : List (Pick n))
    (x : Pick n) (hx : x ∈ xs) (hs : (f x).2 ≠ none) : (scan f xs).2 ≠ none := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [scan]
    split
    · next h => exact Option.isSome_iff_ne_none.mp h
    · next h =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs.elim (by simpa using h)
      · exact ih hx

private theorem scan_bound (f : Pick n → ℕ × Option (Pick n)) (xs : List (Pick n))
    (m : ℕ) (hf : ∀ x, (f x).1 ≤ m) : (scan f xs).1 ≤ xs.length * m := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan, List.length_cons, Nat.succ_mul]
    split
    · exact (hf x).trans (Nat.le_add_left _ _)
    · exact (Nat.add_le_add (hf x) ih).trans_eq (Nat.add_comm _ _)

private theorem scan_append (f : Pick n → ℕ × Option (Pick n)) (xs ys : List (Pick n)) :
    scan f (xs ++ ys) =
    if (scan f xs).2.isSome then scan f xs
    else ((scan f xs).1 + (scan f ys).1, (scan f ys).2) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    simp only [List.cons_append, scan, ih]
    by_cases hx : (f x).2.isSome = true
    · simp only [if_pos hx]
    · simp only [if_neg hx]
      by_cases h : (scan f xs).2.isSome = true
      · simp only [if_pos h]
      · simp only [if_neg h, Nat.add_assoc]

private theorem scan_flat (f : Pick n → ℕ × Option (Pick n))
    (k : Pick n → List (Pick n)) (xs : List (Pick n)) :
    scan (fun s => scan f (k s)) xs = scan f (xs.flatMap k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, scan_append, scan, ih]

private theorem visit_eq (f : Pick n → ℕ × Option (Pick n)) (L : List (Fin n)) :
    visit d f L = scan f (choices d L) := by
  induction L generalizing f with
  | nil =>
    rw [visit, choices, scan, scan]
    generalize f (fun _ => 0) = v
    obtain ⟨k, opt⟩ := v
    cases opt <;> simp
  | cons i L ih =>
    rw [visit, ih, choices]
    exact scan_flat f _ _

private theorem solve_eq :
    solve d g =
    scan (fun a =>
      let index := build d g a (choices d g.C)
      let r := scan (fun b => (1, probe d g index (glue g.A a b))) (choices d g.B)
      ((choices d g.C).length + r.1, r.2)) (choices d g.A) := by
  simp only [solve, visit_eq]

private theorem solve_sound (s : Pick n) (hs : (solve d g).2 = some s) :
    Solves d s := by
  rw [solve_eq] at hs
  obtain ⟨a, ha, h⟩ := scan_sound _ _ _ hs
  obtain ⟨b, _, h'⟩ := scan_sound _ _ _ h
  exact probe_sound d g a b _ ha s h'

private theorem solve_success (s : Pick n) (hs : Solves d s) :
    (solve d g).2 ≠ none := by
  obtain ⟨a, ha, hA⟩ := restrict_choice d s hs g.A
  obtain ⟨b, hb, hB⟩ := restrict_choice d s hs g.B
  obtain ⟨c, hc, hC⟩ := restrict_choice d s hs g.C
  have hglue : glue (g.A ++ g.B) (glue g.A a b) c = s := by
    funext i
    by_cases h : i ∈ g.A ++ g.B
    · simp only [glue, if_pos h]
      rcases List.mem_append.mp h with hi | hi
      · rw [if_pos hi, hA i hi]
      · rw [if_neg (no_overlap g i hi), hB i hi]
    · have hi : i ∈ g.C := by_contra fun hn => h ((covers g i).mpr hn)
      simp only [glue, if_neg h, hC i hi]
  rw [solve_eq]
  apply scan_success _ _ a ha
  apply scan_success _ _ b hb
  exact probe_success d g a b c _ ha hc (hglue.symm ▸ hs)

private theorem work_bound :
    (solve d g).1 ≤ volume d g.A * (volume d g.B + volume d g.C) := by
  rw [← length_choices, ← length_choices, ← length_choices]
  rw [solve_eq]
  apply scan_bound
  intro a
  dsimp only
  rw [Nat.add_comm]
  apply Nat.add_le_add_right
  simpa only [Nat.mul_one] using
    (scan_bound (fun b => (1, probe d g (build d g a (choices d g.C)) (glue g.A a b)))
      (choices d g.B) 1 (fun _ => le_rfl))

private theorem split_volume :
    volume d (List.finRange n) = volume d g.A * (volume d g.B * volume d g.C) := by
  unfold volume
  rw [← (g.perm.map (fun i => d.p i - 1)).prod_eq]
  simp

private theorem strict_bound (hp : ∀ i, d.p i = Nat.nth Nat.Prime i.val)
    (hb : 3 ≤ volume d g.B) (hc : 3 ≤ volume d g.C) :
    (solve d g).1 < volume d (List.finRange n) := by
  have ha : 0 < volume d g.A := by
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [hp]
    exact Nat.sub_pos_of_lt (Nat.prime_nth_prime i.val).one_lt
  rw [split_volume d g]
  apply lt_of_le_of_lt (work_bound d g)
  apply Nat.mul_lt_mul_of_pos_left _ ha
  nlinarith

private theorem small_blocks (hp : ∀ i, d.p i = Nat.nth Nat.Prime i.val) (hn : 6 ≤ n) :
    volume d (blocks n 4 2).C = 48 ∧ 100 ≤ volume d (blocks n 4 2).B := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  have h5 : 11 ≤ Nat.nth Nat.Prime 5 := by
    rw [← Nat.nth_prime_four_eq_eleven]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by decide)
  simp only [volume, blocks, List.finRange_succ, List.map_cons, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, List.map_nil, List.prod_cons,
    List.prod_nil, hp, Fin.val_zero, Fin.val_succ]
  norm_num
  omega

private theorem record_bound (hp : ∀ i, d.p i = Nat.nth Nat.Prime i.val) (hn : 6 ≤ n) :
    volume d (blocks n 4 2).C = 48 ∧
      32 * (solve d (blocks n 4 2)).1 ≤ volume d (List.finRange n) := by
  let g := blocks n 4 2
  obtain ⟨hc, hb⟩ := small_blocks d hp hn
  refine ⟨hc, ?_⟩
  apply le_trans (Nat.mul_le_mul_left 32 (work_bound d g))
  rw [split_volume d g, Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  change 32 * (volume d (blocks n 4 2).B + volume d (blocks n 4 2).C) ≤
    volume d (blocks n 4 2).B * volume d (blocks n 4 2).C
  rw [hc]
  omega

end OMA.S_mo_215773_c2

open OMA.S_mo_215773_c2

theorem OMA.solution : type_of% @OMA.S_mo_215773_c2.main := by
  intro n _ d hp
  refine ⟨record_bound d hp, ?_⟩
  intro g
  refine ⟨?_, work_bound d g, strict_bound d g hp, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (solve_success d g s hs)
    exact ⟨t, ht, solve_sound d g t ht⟩
  · intro a k bucket h
    rw [built d g _ _ _ _ h]
    refine ⟨by simp [prepare], ?_, posting_width d g _, width d g _⟩
    rw [← length_choices]
    simpa only [prepare, List.size_toArray] using
      (List.length_filter_le (fun c => decide (tag d g a c = k)) (choices d g.C))
