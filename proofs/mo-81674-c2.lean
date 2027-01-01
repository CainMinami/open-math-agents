import OMAStatements.S_mo_81674_c2

namespace OMA.S_mo_81674_c2

private theorem sample {α : Type} [DecidableEq α] (xs : List α)
    (f : α → ℝ) (g : α → ℚ)
    (ord : ∀ i ∈ xs, ∀ j ∈ xs, f i < f j ↔ g i < g j) (t : ℝ) :
    ∃ b ∈ samples (xs.map g), ∀ i ∈ xs,
      (f i < t ↔ g i < b) ∧ (t < f i ↔ b < g i) := by
  classical
  by_cases e : ∃ i ∈ xs, f i = t
  · obtain ⟨i, hi, rfl⟩ := e
    exact ⟨g i, by simp [samples, List.mem_map.mpr ⟨i, hi, rfl⟩],
      fun j hj => ⟨ord j hj i hi, ord i hi j hj⟩⟩
  let L := xs.toFinset.filter fun i => f i < t
  let U := xs.toFinset.filter fun i => t < f i
  suffices ∃ b ∈ samples (xs.map g), (∀ i ∈ L, g i < b) ∧ (∀ i ∈ U, b < g i) by
    obtain ⟨b,hb,lo,up⟩ := this
    refine ⟨b,hb,fun i hi => ?_⟩
    rcases lt_or_gt_of_ne (show f i ≠ t from fun h => e ⟨i,hi,h⟩) with h|h
    · have a := lo i (by simp [L, hi, h])
      simp [h,a,h.not_gt,a.not_gt]
    · have a := up i (by simp [U, hi, h])
      simp [h,a,h.not_gt,a.not_gt]
  have lm (i) : i ∈ L ↔ i ∈ xs ∧ f i < t := by simp [L]
  have um (i) : i ∈ U ↔ i ∈ xs ∧ t < f i := by simp [U]
  by_cases a : L.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image L g a
    obtain ⟨ix, il⟩ := (lm i).mp hi
    have im : g i ∈ xs.map g := List.mem_map.mpr ⟨i,ix,rfl⟩
    by_cases b : U.Nonempty
    · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image U g b
      obtain ⟨jx,ju⟩ := (um j).mp hj
      have jm : g j ∈ xs.map g := List.mem_map.mpr ⟨j,jx,rfl⟩
      have ij := (ord i ix j jx).mp (il.trans ju)
      refine ⟨(g i + g j)/2, ?_, fun k hk => (hmax k hk).trans_lt (by linarith),
        fun k hk => lt_of_lt_of_le (by linarith) (hmin k hk)⟩
      simp only [samples, List.mem_dedup, List.mem_append, List.mem_cons]
      exact Or.inr (List.mem_map.mpr ⟨(g i,g j), List.mem_product.mpr ⟨List.mem_dedup.mpr im,List.mem_dedup.mpr jm⟩,rfl⟩)
    · refine ⟨g i + 1, ?_, fun k hk => (hmax k hk).trans_lt (by linarith),
        fun k hk => (b ⟨k,hk⟩).elim⟩
      simp only [samples,List.mem_dedup,List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨g i,List.mem_dedup.mpr im,rfl⟩))
  · by_cases b : U.Nonempty
    · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image U g b
      have jm : g j ∈ xs.map g := List.mem_map.mpr ⟨j,((um j).mp hj).1,rfl⟩
      refine ⟨g j - 1, ?_, fun k hk => (a ⟨k,hk⟩).elim,
        fun k hk => lt_of_lt_of_le (by linarith) (hmin k hk)⟩
      simp only [samples,List.mem_dedup,List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨g j,List.mem_dedup.mpr jm,rfl⟩)))
    · exact ⟨0, by simp [samples], fun k hk => (a ⟨k,hk⟩).elim,
        fun k hk => (b ⟨k,hk⟩).elim⟩

private theorem level_ord (d : Bool) (p q : Point) (m : ℝ) (r : ℚ)
    (a : (slope d p q : ℝ) < m ↔ slope d p q < r)
    (b : m < (slope d p q : ℝ) ↔ r < slope d p q) :
    level d m p < level d m q ↔ level d r p < level d r q := by
  rw [← Rat.cast_lt (K := ℝ) (p := slope d p q) (q := r)] at a
  rw [← Rat.cast_lt (K := ℝ) (p := r) (q := slope d p q)] at b
  rw [← Rat.cast_lt (K := ℝ) (p := level d r p) (q := level d r q)]
  unfold slope at a b
  unfold level
  push_cast at a b ⊢
  rcases lt_trichotomy 0 ((u d p : ℝ) - u d q) with h|h|h
  · rw [div_lt_iff₀ h, div_lt_iff₀ h] at a
    constructor
    · intro x
      have y := a.mp (by linarith)
      linarith
    · intro x
      have y := a.mpr (by linarith)
      linarith
  · rw [show (u d p : ℝ) = u d q by linarith]
    simp
  · rw [lt_div_iff_of_neg h, lt_div_iff_of_neg h] at b
    constructor
    · intro x
      have y := b.mp (by linarith)
      linarith
    · intro x
      have y := b.mpr (by linarith)
      linarith

private theorem cast_hit (n : ℕ) (l : Line ℚ) : hit n (realLine l) = hit n l := by
  ext s
  simp only [hit, Finset.mem_filter, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  simp [realLine,level]
  norm_cast

private theorem sqmem {n : ℕ} (s : Square n) : s ∈ squares n :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

private theorem compress_mem (n : ℕ) (ls : List (Line ℚ)) (l : Line ℚ) (hl : l ∈ ls) :
    ∃ k ∈ compress n ls, hit n l = k.mask := by
  induction ls with
  | nil => simp at hl
  | cons x xs ih =>
    change ∃ k ∈ (if (compress n xs).any (fun z => hit n x == z.mask)
      then compress n xs else (⟨x,hit n x,rfl⟩ : Entry n) :: compress n xs), hit n l = k.mask
    rcases List.mem_cons.mp hl with rfl|h
    · split
      · rename_i a
        simpa only [List.any_eq_true, beq_iff_eq] using a
      · exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨k,hk,e⟩ := ih h
      exact ⟨k,by split <;> simp [hk],e⟩

private theorem cover (n : ℕ) (l : Line ℝ) :
    ∃ k ∈ menu n, hit n l = hit n k := by
  obtain ⟨d,m,b⟩ := l
  let pts := vertices n
  let ss := (pts.product pts).map fun z => slope d z.1 z.2
  obtain ⟨r,hr,hs⟩ := sample ss (fun x => (x : ℝ)) id
    (by intro i _ j _; simp) m
  simp only [List.map_id] at hr
  have ord : ∀ p ∈ pts, ∀ q ∈ pts, level d m p < level d m q ↔ level d r p < level d r q := by
    intro p hp q hq
    have h := hs (slope d p q) (List.mem_map.mpr ⟨(p,q),List.mem_product.mpr ⟨hp,hq⟩,rfl⟩)
    exact level_ord d p q m r h.1 h.2
  obtain ⟨t,ht,hb⟩ := sample pts (level d m) (level d r) ord b
  have mem : (d,r,t) ∈ lines n :=
    List.mem_flatMap.mpr ⟨d,by cases d <;> simp,List.mem_flatMap.mpr
      ⟨r,hr,List.mem_map.mpr ⟨t,ht,rfl⟩⟩⟩
  obtain ⟨k,hk,e⟩ := compress_mem n _ _ mem
  refine ⟨k.line,List.mem_map.mpr ⟨k,hk,rfl⟩,Eq.trans ?_ (e.trans k.valid)⟩
  ext s
  have hv : ∀ p ∈ corners s, p ∈ pts :=
    fun p hp => List.mem_flatMap.mpr ⟨s,sqmem s,hp⟩
  simp only [hit, Finset.mem_filter, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact and_congr_right fun _ => and_congr
    (exists_congr fun p => and_congr_right fun hp => (hb p (hv p hp)).1)
    (exists_congr fun p => and_congr_right fun hp => (hb p (hv p hp)).2)

private theorem correct {n : ℕ} (k : ℕ) (r h : Board n) (size : r.card = k) :
    Forces (search (menu n) k r h).isSome r h := by
  induction k generalizing r h with
  | zero =>
    rw [Finset.card_eq_zero.mp size]
    exact Forces.allMoves (by simp)
  | succ k ih =>
    have smaller (s : Square n) (hs : s ∈ r) : (r.erase s).card = k := by
      rw [Finset.card_erase_of_mem hs, size, Nat.add_sub_cancel]
    cases e : search (menu n) (k+1) r h with
    | some z =>
      obtain ⟨s,l⟩ := z
      have re : reply r h = some (s,l) := by unfold reply; rw [size,e]
      rw [search] at e
      have a := List.find?_some e
      simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at a
      obtain ⟨⟨⟨hs,hh⟩,hl⟩,he⟩ := a
      apply Forces.move re hs hh
      · rwa [cast_hit]
      · rw [cast_hit]
        have recWin := ih _ (hit n l) (smaller s hs)
        rw [he] at recWin
        exact recWin
    | none =>
      apply Forces.allMoves
      intro s hs hh l hl
      obtain ⟨q,hq,eq⟩ := cover n l
      rw [eq] at hl ⊢
      have recWin := ih _ (hit n q) (smaller s hs)
      rw [search] at e
      have a := List.find?_eq_none.mp e (s,q) (List.mem_product.mpr ⟨sqmem s,hq⟩)
      cases z : search (menu n) k (r.erase s) (hit n q) with
      | none => simp [hs,hh,hl,z] at a
      | some w => rw [z] at recWin; exact recWin

theorem strategy (n : ℕ) (r h : Board n) : Forces (reply r h).isSome r h :=
  correct _ r h rfl

end OMA.S_mo_81674_c2

open OMA.S_mo_81674_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_81674_c2.main := by
  intro n
  unfold aliceWins
  cases e : opening n with
  | some l =>
    simp only [Option.isSome_some, if_true]
    refine ⟨l,rfl,?_⟩
    change (menu n).find? (fun l => legal Finset.univ (hit n l) && (reply Finset.univ (hit n l)).isNone) = _ at e
    have a := List.find?_some e
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at a
    rw [cast_hit]
    have win := strategy n Finset.univ (hit n l)
    rw [a.2] at win
    exact ⟨a.1,win⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    intro l hl
    obtain ⟨q,hq,eq⟩ := cover n l
    rw [eq] at hl ⊢
    have win := strategy n Finset.univ (hit n q)
    change (menu n).find? (fun l => legal Finset.univ (hit n l) && (reply Finset.univ (hit n l)).isNone) = _ at e
    have a := List.find?_eq_none.mp e q hq
    cases z : reply Finset.univ (hit n q) with
    | none => simp [hl,z] at a
    | some w => rw [z] at win; exact win
