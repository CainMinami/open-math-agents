import OMAStatements.S_mo_397881_c2

namespace OMA.S_mo_397881_c2

variable {K V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] {n : ℕ}

private def rel (b : Bool) (x y : K) : Prop := if b then x < y else x ≤ y

private lemma between (b c : Bool) (x y : K) :
    rel (b || c) x y ↔ ∃ t, rel b x t ∧ rel c t y := by
  cases b <;> cases c <;> simp only [rel, Bool.false_or, Bool.true_or,
    Bool.false_eq_true, if_false, if_true]
  · exact ⟨fun h => ⟨x, le_rfl, h⟩, fun ⟨_, h, k⟩ => h.trans k⟩
  · exact ⟨fun h => ⟨x, le_rfl, h⟩, fun ⟨_, h, k⟩ => h.trans_lt k⟩
  · exact ⟨fun h => ⟨y, h, le_rfl⟩, fun ⟨_, h, k⟩ => h.trans_le k⟩
  · exact ⟨exists_between, fun ⟨_, h, k⟩ => h.trans k⟩

omit [Field K] [IsStrictOrderedRing K] in
private lemma down {b : Bool} {x y z : K} (h : x ≤ y) (g : rel b y z) : rel b x z := by
  cases b <;> simp [rel] at *
  · exact h.trans g
  · exact h.trans_lt g

omit [Field K] [IsStrictOrderedRing K] in
private lemma up {b : Bool} {x y z : K} (g : rel b x y) (h : y ≤ z) : rel b x z := by
  cases b <;> simp [rel] at *
  · exact g.trans h
  · exact g.trans_le h

private lemma bounds {α : Type} (f : α → K) (b : α → Bool) (L U : List α) :
    (∀ i ∈ L, ∀ j ∈ U, rel (b i || b j) (f i) (f j)) ↔
    ∃ t, (∀ i ∈ L, rel (b i) (f i) t) ∧ (∀ j ∈ U, rel (b j) t (f j)) := by
  refine ⟨?_, fun ⟨t, hl, hu⟩ i hi j hj => (between ..).2 ⟨t, hl i hi, hu j hj⟩⟩
  intro h
  have one (i : α) (hi : ∀ j ∈ U, rel (b i || b j) (f i) (f j)) :
      ∃ t, rel (b i) (f i) t ∧ ∀ j ∈ U, rel (b j) t (f j) := by
    clear h
    induction U with
    | nil =>
      obtain ⟨t, ht⟩ := exists_gt (f i)
      exact ⟨t, by unfold rel; split; exacts [ht, ht.le], by simp⟩
    | cons j U ih =>
      simp only [List.forall_mem_cons] at hi ⊢
      obtain ⟨x, hx, hx'⟩ := (between ..).1 hi.1
      obtain ⟨y, hy, hy'⟩ := ih hi.2
      refine ⟨min x y, ?_, ?_, ?_⟩
      · rcases min_choice x y with e | e <;> rw [e] <;> assumption
      · exact down (min_le_left ..) hx'
      · intro k hk
        specialize hy' k hk
        exact down (min_le_right ..) hy'
  induction L with
  | nil =>
    clear h one
    induction U with
    | nil => exact ⟨0, by simp⟩
    | cons j U ih =>
      obtain ⟨y, _, hy⟩ := ih
      obtain ⟨x, hx⟩ := exists_lt (f j)
      refine ⟨min x y, by simp, ?_⟩
      rw [List.forall_mem_cons]
      constructor
      · have ht := lt_of_le_of_lt (min_le_left x y) hx
        unfold rel; split; exacts [ht, ht.le]
      · intro k hk
        specialize hy k hk
        exact down (min_le_right ..) hy
  | cons i L ih =>
    simp only [List.forall_mem_cons] at h ⊢
    obtain ⟨x, hx, hx'⟩ := one i h.1
    obtain ⟨y, hy, hy'⟩ := ih h.2
    refine ⟨max x y, ⟨?_, ?_⟩, ?_⟩
    · exact up hx (le_max_left ..)
    · intro k hk
      specialize hy k hk
      exact up hy (le_max_right ..)
    · rcases max_choice x y with e | e <;> rw [e] <;> assumption

private def sat (L : List (Row K V)) (x : V) := ∀ r ∈ L, rel r.2 0 (r.1 x)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma evalRoot (r : Row K V) (v x : V) :
    root v r x = -r.1 x / r.1 v := by
  simp [root, div_eq_mul_inv, mul_comm]

private lemma lower (r : Row K V) (v x : V) (t : K) (h : 0 < r.1 v) :
    rel r.2 0 (r.1 (t • v + x)) ↔ rel r.2 (root v r x) t := by
  rw [evalRoot, map_add, map_smul, smul_eq_mul]
  unfold rel
  split
  · rw [div_lt_iff₀ h]; constructor <;> intro <;> linarith
  · rw [div_le_iff₀ h]; constructor <;> intro <;> linarith

private lemma upper (r : Row K V) (v x : V) (t : K) (h : r.1 v < 0) :
    rel r.2 0 (r.1 (t • v + x)) ↔ rel r.2 t (root v r x) := by
  rw [evalRoot, map_add, map_smul, smul_eq_mul]
  unfold rel
  split
  · rw [lt_div_iff_of_neg h]; constructor <;> intro <;> linarith
  · rw [le_div_iff_of_neg h]; constructor <;> intro <;> linarith

private lemma project (L : List (Row K V)) (v x : V) :
    sat (elim v L) x ↔ ∃ t : K, sat L (t • v + x) := by
  have sub (b : Bool) (u w : K) : rel b 0 (w-u) ↔ rel b u w := by
    unfold rel; split <;> simp
  have hb := bounds (fun r : Row K V => root v r x) Prod.snd
    (L.filter fun r => decide (0 < r.1 v)) (L.filter fun r => decide (r.1 v < 0))
  simp only [List.mem_filter, decide_eq_true_eq, and_imp] at hb
  have flat {α β : Type} (l : List α) (f : α → List β) (p : β → Prop) :
      (∀ y ∈ l.flatMap f, p y) ↔ ∀ a ∈ l, ∀ y ∈ f a, p y := by
    simp only [List.mem_flatMap]; grind
  simp only [sat, elim, List.forall_mem_append, flat, List.forall_mem_map,
    List.mem_filter, decide_eq_true_eq, and_imp, LinearMap.sub_apply, sub]
  rw [hb]
  constructor
  · rintro ⟨hz, t, hl, hu⟩
    refine ⟨t, fun r hr => ?_⟩
    rcases lt_trichotomy (r.1 v) 0 with h | h | h
    · exact (upper r v x t h).2 (hu r hr h)
    · simpa [map_add, map_smul, h] using hz r hr h
    · exact (lower r v x t h).2 (hl r hr h)
  · rintro ⟨t, ht⟩
    exact ⟨fun r hr h => by simpa [map_add, map_smul, h] using ht r hr,
      t, fun r hr h => (lower r v x t h).1 (ht r hr),
      fun r hr h => (upper r v x t h).1 (ht r hr)⟩

private lemma solve (vs : List V) (L : List (Row K V)) :
    feasible vs L = true ↔ ∃ x ∈ Submodule.span K {v | v ∈ vs}, sat L x := by
  induction vs generalizing L with
  | nil =>
    have e : {v : V | v ∈ ([] : List V)} = ∅ := by ext; simp
    rw [e, Submodule.span_empty]
    simp [feasible, sat, rel]
  | cons v vs ih =>
    have e : {w : V | w ∈ v :: vs} = insert v {w | w ∈ vs} := by ext; simp
    rw [feasible, ih, e]
    simp only [project, Submodule.mem_span_insert]
    exact ⟨fun ⟨x, hx, t, ht⟩ => ⟨_, ⟨t, x, hx, rfl⟩, ht⟩,
      fun ⟨_, ⟨t, x, hx, rfl⟩, ht⟩ => ⟨x, hx, t, ht⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma spans (z : PairVec K n) :
    z ∈ Submodule.span K {v | v ∈ directions K n} := by
  let P := Submodule.span K {v | v ∈ directions K n}
  have hx : (∑ i : Fin n, z.1 i • ((Pi.single i 1, 0) : PairVec K n)) ∈ P :=
    P.sum_mem fun i _ => P.smul_mem _ (Submodule.subset_span
      (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hy : (∑ i : Fin n, z.2 i • ((0, Pi.single i 1) : PairVec K n)) ∈ P :=
    P.sum_mem fun i _ => P.smul_mem _ (Submodule.subset_span
      (List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  convert P.add_mem hx hy using 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

private lemma bad_iff (F : List (Rows K n)) (L : List (Row K (PairVec K n))) :
    bad F L = true ↔ ∃ z, sat L z ∧ z.1 + z.2 ∉ support F := by
  induction F generalizing L with
  | nil =>
    rw [bad, solve]
    simp [support, spans]
  | cons A F ih =>
    rw [bad, List.any_eq_true]
    have step (z : PairVec K n) : z.1 + z.2 ∉ support (A :: F) ↔
        (∃ a ∈ A, form a (z.1 + z.2) < 0) ∧ z.1 + z.2 ∉ support F := by
      simp [support, cone, not_or]
    have row (a : Vec K n) (z : PairVec K n) :
        sat ((-((form a).comp (LinearMap.fst K _ _ + LinearMap.snd K _ _)), true) :: L) z ↔
          form a (z.1 + z.2) < 0 ∧ sat L z := by
      simp only [sat, List.forall_mem_cons]
      simp [rel]
      intro _
      constructor <;> intro <;> linarith
    simp only [ih, row, step]
    exact ⟨fun ⟨a, ha, z, ⟨h, hz⟩, hn⟩ => ⟨z, hz, ⟨a, ha, h⟩, hn⟩,
      fun ⟨z, hz, ⟨a, ha, h⟩, hn⟩ => ⟨a, ha, z, ⟨h, hz⟩, hn⟩⟩

private lemma test_iff (F : List (Rows K n)) :
    test F = true ↔ ∀ x ∈ support F, ∀ y ∈ support F, x + y ∈ support F := by
  have rows (A B : Rows K n) (z : PairVec K n) :
      sat (A.map (fun a => ((form a).comp (LinearMap.fst K _ _), false)) ++
           B.map (fun b => ((form b).comp (LinearMap.snd K _ _), false))) z ↔
      z.1 ∈ cone A ∧ z.2 ∈ cone B := by
    simp only [sat, List.forall_mem_append, List.forall_mem_map]
    simp [rel, cone]
  unfold test
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  simp only [List.any_eq_true, bad_iff, rows]
  constructor
  · rintro h x ⟨A, ha, hx⟩ y ⟨B, hb, hy⟩
    by_contra hn
    exact h ⟨A, ha, B, hb, (x,y), ⟨hx,hy⟩, hn⟩
  · rintro h ⟨A, ha, B, hb, z, ⟨hx,hy⟩, hn⟩
    exact hn (h _ ⟨A, ha, hx⟩ _ ⟨B, hb, hy⟩)

private lemma scale_mem (F : List (Rows ℝ n)) {x : Vec ℝ n} (hx : x ∈ support F)
    {a : ℝ} (ha : 0 ≤ a) : a • x ∈ support F := by
  obtain ⟨A, hA, hx⟩ := hx
  refine ⟨A, hA, fun r hr => ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg ha (hx r hr)

end OMA.S_mo_397881_c2

open OMA.S_mo_397881_c2

theorem OMA.solution : type_of% @OMA.S_mo_397881_c2.main := by
  intro n F _hFan
  rw [test_iff]
  constructor
  · intro h x hx y hy a b ha hb _
    exact h _ (scale_mem F hx ha) _ (scale_mem F hy hb)
  · intro h x hx y hy
    have hm := h hx hy (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have hd := scale_mem F hm (show (0 : ℝ) ≤ 2 by norm_num)
    simpa [smul_add, smul_smul] using hd
