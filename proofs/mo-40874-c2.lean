import OMAStatements.S_mo_40874_c2

open OMA.S_mo_40874_c2

namespace SurroundProof

variable {n m b k : ℕ} {G : SimpleGraph (Fin n)} {D : Table n m}
    (R : Realization G D) {t c : List (Fin n)} {A : Split n b}

lemma trace_iff (p : Plane) (c : List (Fin n)) :
    p ∈ trace R c ↔ R.cell p ∈ wall D c := by
  simp only [trace, Set.mem_ofPred_eq, R.exactInk, wall, Finset.mem_biUnion, List.mem_toFinset]

lemma avoid_iff : Disjoint (trace R c) (trace R t) ↔ Disjoint (wall D c) (wall D t) := by
  rw [Set.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h i hi hj
    obtain ⟨p, rfl⟩ := R.onto i
    exact h ((trace_iff R p c).mpr hi) ((trace_iff R p t).mpr hj)
  · intro h p hp hq
    exact h ((trace_iff R p c).mp hp) ((trace_iff R p t).mp hq)

variable (link : Fin m → Fin m → Bool) (seed W : Finset (Fin m))

lemma step_iff (r : ℕ) (i : Fin m) :
    i ∈ flood link seed W (r+1) ↔ i ∈ flood link seed W r ∨
      (i ∉ W ∧ ∃ j ∈ flood link seed W r, link i j = true) := by
  simp only [flood, expand, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

lemma free (r : ℕ) {i : Fin m} (hi : i ∈ flood link seed W r) : i ∉ W := by
  induction r with
  | zero => exact (Finset.mem_sdiff.mp hi).2
  | succ r ih => exact ((step_iff link seed W r i).mp hi).elim ih And.left

lemma start (r : ℕ) {i : Fin m} (hi : i ∈ seed) (hw : i ∉ W) :
    i ∈ flood link seed W r := by
  induction r with
  | zero => exact Finset.mem_sdiff.mpr ⟨hi, hw⟩
  | succ r ih => exact (step_iff link seed W r i).mpr (.inl ih)

/- 每次未稳定的扩张至少增加一个单元。 -/
lemma stable : flood link seed W m = flood link seed W (m+1) := by
  have count (r : ℕ) : flood link seed W r ≠ flood link seed W (r+1) → r+1 ≤ (flood link seed W (r+1)).card := by
    induction r with
    | zero =>
      intro h
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨show flood link seed W 0 ⊆ flood link seed W 1 from fun i hi =>
          (step_iff link seed W 0 i).mpr (.inl hi), h⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
    | succ r ih =>
      intro h
      have hprev : flood link seed W r ≠ flood link seed W (r+1) :=
        fun he => h (congrArg (expand link W) he)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨show flood link seed W (r+1) ⊆ flood link seed W (r+1+1) from fun i hi =>
          (step_iff link seed W (r+1) i).mpr (.inl hi), h⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hprev) hlt)
  by_contra h
  have le := Finset.card_le_univ (flood link seed W (m+1))
  rw [Fintype.card_fin] at le
  exact (Nat.not_succ_le_self m) ((count m h).trans le)

lemma spread {i j : Fin m} (hi : i ∉ W) (hj : j ∈ flood link seed W m)
    (hij : link i j = true) : i ∈ flood link seed W m := by
  rw [stable link seed W]
  exact (step_iff link seed W m i).mpr (.inr ⟨hi, j, hj, hij⟩)


def clear (R : Realization G D) (W : Finset (Fin m)) : Set Plane :=
  {p | R.cell p ∉ W}

lemma escapes (r : ℕ) (p : Plane) (hp : R.cell p ∈ flood D.near D.far W r) :
    ¬ Bornology.IsBounded (connectedComponentIn (clear R W) p) := by
  induction r generalizing p with
  | zero =>
    obtain ⟨hf, hw⟩ := Finset.mem_sdiff.mp hp
    have hn : D.near (R.cell p) (R.cell p) = true := by
      have hh := mem_of_mem_nhds (R.localStar p)
      exact hh
    have hs := (R.joined _ _ hn).subset_connectedComponentIn
      (x := p) (F := clear R W) (Or.inl rfl)
      (by
        intro q hq
        have eq : R.cell q = R.cell p := hq.elim id id
        exact show R.cell q ∉ W from eq ▸ hw)
    intro h
    exact (R.unbounded _).mp hf (h.subset fun q hq => hs (Or.inl hq))
  | succ r ih =>
    rcases (step_iff D.near D.far W r _).mp hp with old | ⟨hw, j, hj, hn⟩
    · exact ih p old
    obtain ⟨q, rfl⟩ := R.onto j
    have hs := (R.joined _ _ hn).subset_connectedComponentIn
      (x := p) (F := clear R W) (Or.inl rfl)
      (by
        intro z hz
        change R.cell z ∉ W
        rcases hz with h | h
        · rw [h]; exact hw
        · rw [h]; exact free D.near D.far W r hj)
    rw [connectedComponentIn_eq (show q ∈ connectedComponentIn (clear R W) p from
      hs (Or.inr rfl))]
    exact ih q hj

lemma bounded_cells (S : Finset (Fin m)) (h : ∀ i ∈ S, i ∉ D.far) :
    Bornology.IsBounded {p | R.cell p ∈ S} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    have hi : Bornology.IsBounded {p | R.cell p = i} := by
      by_contra hbad
      exact h i (Finset.mem_insert_self _ _) ((R.unbounded i).mpr hbad)
    have hs := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact (hi.union hs).subset (fun p hp => Finset.mem_insert.mp hp)

/- 在补集中，已标记与未标记两侧均相对开。连通分支不能横跨两侧。 -/
lemma trapped (p : Plane) (hw : R.cell p ∉ W) (hp : R.cell p ∉ flood D.near D.far W m) :
    Bornology.IsBounded (connectedComponentIn (clear R W) p) := by
  let U := {q | R.cell q ∈ W ∨ R.cell q ∉ flood D.near D.far W m}
  let V := {q | R.cell q ∈ W ∨ R.cell q ∈ flood D.near D.far W m}
  have hu (q : Plane) (hq : q ∈ clear R W) (h : R.cell q ∉ flood D.near D.far W m) :
      q ∈ interior U := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (R.localStar q)
    intro z hz
    exact Or.inr fun he => h (spread D.near D.far W hq he hz)
  have hv (q : Plane) (h : R.cell q ∈ flood D.near D.far W m) : q ∈ interior V := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (R.localStar q)
    intro z hz
    by_cases he : R.cell z ∈ W
    · exact Or.inl he
    · exact Or.inr (spread D.near D.far W he h (R.symm _ _ hz))
  apply (bounded_cells R (Finset.univ \ D.far)
    (fun _ hi => (Finset.mem_sdiff.mp hi).2)).subset
  intro q hq
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hf => ?_⟩
  have sub := connectedComponentIn_subset (clear R W) p
  have cover : connectedComponentIn (clear R W) p ⊆ interior U ∪ interior V := by
    intro z hz
    by_cases he : R.cell z ∈ flood D.near D.far W m
    · exact Or.inr (hv z he)
    · exact Or.inl (hu z (sub hz) he)
  obtain ⟨z, hz, zu, zv⟩ := isPreconnected_connectedComponentIn _ _
    isOpen_interior isOpen_interior cover
    ⟨p, mem_connectedComponentIn hw, hu p hw hp⟩
    ⟨q, hq, hv q (start D.near D.far W m hf (sub hq))⟩
  have nz : R.cell z ∉ W := sub hz
  exact (show z ∈ U from interior_subset zu).resolve_left nz
    ((show z ∈ V from interior_subset zv).resolve_left nz)

lemma inside_iff (p : Plane) (c : List (Fin n)) :
    p ∈ inside (trace R c) ↔ R.cell p ∈ innerCells D (wall D c) := by
  have eq : (trace R c)ᶜ = clear R (wall D c) := Set.ext fun q => not_congr (trace_iff R q c)
  simp only [inside, Set.mem_ofPred_eq, trace_iff, eq, innerCells, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun he => escapes R _ m p he h⟩,
    fun ⟨hw, he⟩ => ⟨hw, trapped R _ p hw he⟩⟩

lemma subset_iff (t c : List (Fin n)) :
    inside (trace R t) ⊆ inside (trace R c) ↔ innerCells D (wall D t) ⊆ innerCells D (wall D c) := by
  constructor
  · intro h i hi
    obtain ⟨p, rfl⟩ := R.onto i
    exact (inside_iff R p c).mp (h ((inside_iff R p t).mpr hi))
  · intro h p hp
    exact (inside_iff R p c).mpr (h ((inside_iff R p t).mp hp))

lemma test_iff [DecidableRel G.Adj] (i : Fin b) (P : Pack n) :
    test G D t A i P = true ↔ Legal R t P ∧ ∀ x ∈ P.flatten, A.color x = i := by
  simp only [test, decide_eq_true_eq, Legal, Surrounds, avoid_iff R, Set.ssubset_def,
    Finset.ssubset_def, subset_iff R]
  tauto

/- 圈顶点一定在对应曲线上。几何不交因此也排除了目标圈的所有顶点。 -/
lemma tails (c : List (Fin n)) : (arcs c).map Prod.fst = c := by
  cases c with
  | nil => rfl
  | cons x xs => exact List.map_fst_zip (by simp)

lemma on_curve (hc : Cycle G c) {x : Fin n} (hx : x ∈ c) : R.pos x ∈ trace R c := by
  rw [← tails c] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  refine ⟨e, he, ?_⟩
  obtain ⟨γ, hγ⟩ := R.curve _ _ (hc.2.2 e he)
  rw [← hγ]
  exact ⟨0, γ.source⟩

variable {R}

lemma available (ht : Cycle G t) {P : Pack n} (hP : Legal R t P) :
    P.flatten.length ≤ n - t.length := by
  have hn : (P.flatten ++ t).Nodup := by
    apply hP.1.append ht.2.1
    apply List.disjoint_left.mpr
    intro x hx hxt
    obtain ⟨c, hc, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨cy, hd, _⟩ := hP.2 c hc
    exact Set.disjoint_left.mp hd (on_curve R cy hx) (on_curve R ht hxt)
  have le := Finset.card_le_univ (P.flatten ++ t).toFinset
  rw [List.toFinset_card_of_nodup hn, List.length_append, Fintype.card_fin] at le
  omega

lemma edge_info (hf : Fits G D t A k) (hc : Surrounds R t c)
    (e : Fin n × Fin n) (he : e ∈ arcs c) :
    A.color e.1 = A.color e.2 ∧
      (e.1 ∈ A.cover (A.color e.1) ∨ e.2 ∈ A.cover (A.color e.1)) := by
  apply hf.2 _ _ (hc.1.2.2 e he)
  apply Finset.disjoint_left.mpr
  intro i hi hit
  have hic : i ∈ wall D c := Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hi⟩
  exact Finset.disjoint_left.mp ((avoid_iff R).mp hc.2.1) hic hit

lemma monochrome (hf : Fits G D t A k) (hc : Surrounds R t c) :
    ∃ i, ∀ x ∈ c, A.color x = i := by
  have path (x z : Fin n) (xs : List (Fin n))
      (h : ∀ e ∈ (x :: xs).zip (xs ++ [z]), A.color e.1 = A.color e.2) :
      ∀ y ∈ x :: xs, A.color y = A.color x := by
    induction xs generalizing x with
    | nil => simp
    | cons a xs ih =>
      have link : A.color x = A.color a := h (x,a) (by simp)
      have rest := ih a (fun e he => h e (List.mem_cons_of_mem _ he))
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact (rest y hy).trans link.symm
  cases c with
  | nil => have := hc.1.1; simp at this
  | cons x xs => exact ⟨A.color x, path x x xs (fun e he => (edge_info hf hc e he).1)⟩

/- 每条有向边至少有一个端点在覆盖内。两列端点分别计数。 -/
lemma charge (f : Fin n → Bool) (es : List (Fin n × Fin n))
    (h : ∀ e ∈ es, f e.1 = true ∨ f e.2 = true) :
    es.length ≤ ((es.map Prod.fst).filter f).length + ((es.map Prod.snd).filter f).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have le := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have he := h e (by simp)
    cases ha : f e.1 <;> cases hb : f e.2 <;>
      simp [ha, hb] at he ⊢ <;> omega

lemma cycle_size (hf : Fits G D t A k) (hc : Surrounds R t c)
    (i : Fin b) (hi : ∀ x ∈ c, A.color x = i) :
    c.length ≤ 2 * (c.filter (fun x => decide (x ∈ A.cover i))).length := by
  let f := fun x => decide (x ∈ A.cover i)
  have le := charge f (arcs c) (by
    intro e he
    have hx : e.1 ∈ c := by
      rw [← tails c]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    have hh := (edge_info hf hc e he).2
    rw [hi _ hx] at hh
    simpa only [f, decide_eq_true_eq] using hh)
  have len : (arcs c).length = c.length := by
    simpa using congrArg List.length (tails c)
  have eq : (((arcs c).map Prod.snd).filter f).length = (c.filter f).length := by
    cases c with
    | nil => rfl
    | cons x xs =>
      rw [arcs, List.map_snd_zip (by simp), List.filter_append]
      cases hx : f x <;> simp [hx, Nat.add_comm]
  rw [len, tails, eq, ← two_mul] at le
  exact le

lemma size_bound (ht : Cycle G t) (hf : Fits G D t A k) (i : Fin b) (P : Pack n)
    (hP : Legal R t P) (hi : ∀ x ∈ P.flatten, A.color x = i) :
    P.flatten.length ≤ budget t A i := by
  refine le_min (available ht hP) ?_
  let f := fun x => decide (x ∈ A.cover i)
  have cnt : (P.flatten.filter f).length ≤ (A.cover i).card := by
    rw [← List.toFinset_card_of_nodup (hP.1.filter f)]
    apply Finset.card_le_card
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  apply le_trans _ (Nat.mul_le_mul_left 2 cnt)
  clear cnt
  induction P with
  | nil => simp
  | cons c P ih =>
    rw [List.flatten_cons] at hi ⊢
    have hc := cycle_size hf (hP.2 c (by simp)) i
      (fun x hx => hi x (List.mem_append_left _ hx))
    have le := ih ⟨(List.nodup_append.mp (by simpa only [List.flatten_cons] using hP.1)).2.1,
      fun a ha => hP.2 a (List.mem_cons_of_mem _ ha)⟩
      (fun x hx => hi x (List.mem_append_right _ hx))
    rw [List.filter_append, List.length_append, List.length_append]
    change c.length ≤ 2 * (c.filter f).length at hc
    omega

/- 搜索树覆盖预算内的一切非空分段方式。 -/
lemma complete (V : List (Fin n)) (r : ℕ) (P : Pack n) (hne : ∀ c ∈ P, c ≠ [])
    (hle : P.flatten.length ≤ r) (hv : ∀ x ∈ P.flatten, x ∈ V) : P ∈ search V r := by
  induction r generalizing P with
  | zero =>
    cases P with
    | nil => simp [search]
    | cons c P =>
      cases c with
      | nil => exact (hne [] (by simp) rfl).elim
      | cons x xs => simp at hle
  | succ r ih =>
    rw [search]
    cases P with
    | nil => exact List.mem_cons_self
    | cons c P =>
      apply List.mem_cons_of_mem
      cases c with
      | nil => exact (hne [] (by simp) rfl).elim
      | cons x xs =>
        have hp : ∀ a ∈ P, a ≠ [] := fun a ha => hne a (List.mem_cons_of_mem _ ha)
        have hx : x ∈ V := hv x (by simp)
        have rest : ∀ y ∈ xs ++ P.flatten, y ∈ V := fun y hy =>
          hv y (by rw [List.flatten_cons, List.cons_append]; exact List.mem_cons_of_mem _ hy)
        cases xs with
        | nil =>
          have le : P.flatten.length ≤ r := by simpa using hle
          exact List.mem_flatMap.mpr ⟨P, ih P hp le (by simpa using rest), List.mem_flatMap.mpr
            ⟨x, hx, List.mem_cons_self⟩⟩
        | cons y ys =>
          have le : ((y :: ys) :: P).flatten.length ≤ r := by simp at hle ⊢; omega
          have ne : ∀ a ∈ (y :: ys) :: P, a ≠ [] := by
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · simp
            · exact hp a ha
          exact List.mem_flatMap.mpr ⟨_, ih _ ne le (by simpa only [List.flatten_cons] using rest), List.mem_flatMap.mpr
            ⟨x, hx, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

lemma count_search (V : List (Fin n)) (r : ℕ) : (search V r).length ≤ (2*V.length+1)^r := by
  induction r with
  | zero => simp [search]
  | succ r ih =>
    have pos : 1 ≤ (2*V.length+1)^r := Nat.one_le_pow _ _ (by omega)
    have bound := Nat.mul_le_mul_right (V.length*2) ih
    rw [search, List.length_cons, pow_succ]
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    nlinarith

lemma longest_mem (L : List (Pack n)) : longest L = [] ∨ longest L ∈ L := by
  induction L with
  | nil => exact Or.inl rfl
  | cons P ps ih =>
    rw [longest]
    split
    · exact Or.inr List.mem_cons_self
    · exact ih.imp_right (List.mem_cons_of_mem _)

lemma longest_le (L : List (Pack n)) (P : Pack n) (h : P ∈ L) :
    P.length ≤ (longest L).length := by
  induction L with
  | nil => simp at h
  | cons Q qs ih =>
    rw [longest]
    rcases List.mem_cons.mp h with rfl | hm
    · split <;> omega
    · have := ih hm
      split <;> omega

variable [DecidableRel G.Adj]

lemma local_best (R : Realization G D) (t : List (Fin n)) (A : Split n b) (i : Fin b) :
    Legal R t (groupBest G D t A i) ∧
      ∀ x ∈ (groupBest G D t A i).flatten, A.color x = i := by
  unfold groupBest
  rcases longest_mem ((search (vertices A i) (budget t A i)).filter (test G D t A i)) with he | he
  · rw [he]
    simp [Legal]
  · exact (test_iff R i _).mp (List.mem_filter.mp he).2

lemma local_opt (ht : Cycle G t) (hf : Fits G D t A k) (i : Fin b) (P : Pack n)
    (hP : Legal R t P) (hi : ∀ x ∈ P.flatten, A.color x = i) :
    P.length ≤ (groupBest G D t A i).length := by
  apply longest_le
  apply List.mem_filter.mpr
  refine ⟨complete _ _ _ ?_ (size_bound ht hf i P hP hi) ?_, (test_iff R i P).mpr ⟨hP,hi⟩⟩
  · intro c hc he
    have := (hP.2 c hc).1.1
    simp [he] at this
  · intro x hx
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hi x hx)⟩

lemma combine (R : Realization G D) (t : List (Fin n)) (A : Split n b)
    (J : List (Fin b)) (hJ : J.Nodup) :
    Legal R t (J.flatMap (groupBest G D t A)) ∧
    ∀ x ∈ (J.flatMap (groupBest G D t A)).flatten, A.color x ∈ J := by
  induction J with
  | nil => simp [Legal]
  | cons i J ih =>
    obtain ⟨ni, hj⟩ := List.nodup_cons.mp hJ
    obtain ⟨hQ, cq⟩ := ih hj
    obtain ⟨hP, cp⟩ := local_best R t A i
    rw [List.flatMap_cons]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.flatten_append]
      apply hP.1.append hQ.1
      apply List.disjoint_left.mpr
      intro x hx hx'
      exact ni ((cp x hx) ▸ cq x hx')
    · intro c hc
      exact (List.mem_append.mp hc).elim (hP.2 c) (hQ.2 c)
    · intro x hx
      rw [List.flatten_append] at hx
      exact List.mem_cons.mpr ((List.mem_append.mp hx).imp (cp x) (cq x))

lemma partition_len {α : Type} (f : α → Bool) (P : List α) :
    P.length = (P.filter f).length + (P.filter fun a => !(f a)).length := by
  induction P with
  | nil => rfl
  | cons a P ih => cases h : f a <;> simp [h] <;> omega

omit [DecidableRel G.Adj] in
lemma legal_filter {P : Pack n} (hP : Legal R t P) (f : List (Fin n) → Bool) :
    Legal R t (P.filter f) :=
  ⟨hP.1.sublist List.filter_sublist.flatten,
    fun c hc => hP.2 c (List.mem_filter.mp hc).1⟩

lemma optimal (ht : Cycle G t) (hf : Fits G D t A k) (J : List (Fin b))
    (P : Pack n) (hP : Legal R t P) (hJ : ∀ x ∈ P.flatten, A.color x ∈ J) :
    P.length ≤ (J.flatMap (groupBest G D t A)).length := by
  induction J generalizing P with
  | nil =>
    cases P with
    | nil => simp
    | cons c P =>
      cases c with
      | nil => have := (hP.2 [] (by simp)).1.1; simp at this
      | cons x xs => have := hJ x (by simp); simp at this
  | cons i J ih =>
    let f := fun c : List (Fin n) => decide (∀ x ∈ c, A.color x = i)
    rw [List.flatMap_cons, List.length_append, partition_len f P]
    apply Nat.add_le_add
    · apply local_opt ht hf i _ (legal_filter hP f)
      intro x hx
      obtain ⟨c, hc, hx⟩ := List.mem_flatten.mp hx
      have hi : ∀ y ∈ c, A.color y = i := of_decide_eq_true (List.mem_filter.mp hc).2
      exact hi x hx
    · apply ih _ (legal_filter hP _)
      intro x hx
      obtain ⟨c, hc, hx⟩ := List.mem_flatten.mp hx
      obtain ⟨hc, hneg⟩ := List.mem_filter.mp hc
      rcases List.mem_cons.mp (hJ x (List.mem_flatten.mpr ⟨c,hc,hx⟩)) with he | he
      · obtain ⟨j,hj⟩ := monochrome hf (hP.2 c hc)
        have hi : ∀ y ∈ c, A.color y = i :=
          fun y hy => (hj y hy).trans ((hj x hx).symm.trans he)
        have yes : f c = true := decide_eq_true hi
        simp [yes] at hneg
      · exact he

/- 同一个扩张过程也用于剩余图的连通分量。 -/
lemma invariant (L : Fin n → Fin n → Bool) (x : Fin n) (p : Fin n → Prop)
    (base : p x) (step : ∀ u v, L u v = true → p v → p u)
    (r : ℕ) {z : Fin n} (hz : z ∈ flood L {x} ∅ r) : p z := by
  induction r generalizing z with
  | zero =>
    have he : z = x := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hz).1
    exact he.symm ▸ base
  | succ r ih =>
    rcases (step_iff L {x} ∅ r z).mp hz with old | ⟨_, v, hv, h⟩
    · exact ih old
    · exact step z v h (ih hv)

lemma component_sub (L : Fin n → Fin n → Bool) (x y : Fin n) (h : L x y = true) :
    insert x (flood L {x} ∅ n) ⊆ insert y (flood L {y} ∅ n) := by
  have hy : y ∈ flood L {y} ∅ n := start L _ _ n (by simp) (by simp)
  have hx := spread L {y} ∅ (by simp) hy h
  intro z hz
  apply Finset.mem_insert_of_mem
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hx
  · exact invariant L x (fun a => a ∈ flood L {y} ∅ n) hx
      (fun _ _ hvu hv => spread L {y} ∅ (by simp) hv hvu) n hz

lemma label_eq (L : Fin n → Fin n → Bool) (x y : Fin n)
    (h : L x y = true) (h' : L y x = true) : label L x = label L y := by
  have he := Finset.Subset.antisymm (component_sub L x y h) (component_sub L y x h')
  have same (S T : Finset (Fin n)) (eq : S = T) (hs : S.Nonempty) (ht : T.Nonempty) :
      S.min' hs = T.min' ht := by subst T; rfl
  exact same _ _ he (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _)

lemma mem_edges (L : Fin n → Fin n → Bool) (i x y : Fin n) :
    (x,y) ∈ edgesAt L i ↔ L x y = true ∧ label L x = i := by
  simp [edgesAt, List.mem_finRange]

lemma greedy_covers (es : List (Fin n × Fin n)) (e : Fin n × Fin n) (he : e ∈ es) :
    e.1 ∈ greedy es ∨ e.2 ∈ greedy es := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    obtain ⟨x,y⟩ := a
    rw [greedy]
    rcases List.mem_cons.mp he with rfl | he
    · split
      · assumption
      · simp
    · split
      · exact ih he
      · exact (ih he).imp
          (fun hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
          (fun hy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))

/- 加入一条匹配边时，任意覆盖 C 至少贡献一个尚未计数的端点。 -/
lemma greedy_bound (es : List (Fin n × Fin n)) (C : Finset (Fin n))
    (hc : ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C) :
    (greedy es).card ≤ 2 * ((greedy es) ∩ C).card := by
  induction es with
  | nil => simp [greedy]
  | cons a es ih =>
    obtain ⟨x,y⟩ := a
    have prev := ih (fun e he => hc e (List.mem_cons_of_mem _ he))
    rw [greedy]
    split
    · exact prev
    next h =>
      let S := greedy es
      have extra : S ∩ C ⊂ (insert x (insert y S)) ∩ C := by
        apply Finset.ssubset_def.mpr
        constructor
        · intro z hz
          obtain ⟨hs, hz⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs), hz⟩
        · intro hs
          rcases hc (x,y) (by simp) with hx | hy
          · have mem : x ∈ (insert x (insert y S)) ∩ C :=
              Finset.mem_inter.mpr ⟨by simp, hx⟩
            exact h (Or.inl (Finset.mem_inter.mp (hs mem)).1)
          · have mem : y ∈ (insert x (insert y S)) ∩ C :=
              Finset.mem_inter.mpr ⟨by simp, hy⟩
            exact h (Or.inr (Finset.mem_inter.mp (hs mem)).1)
      have inc := Finset.card_lt_card extra
      have up := Finset.card_insert_le x (insert y S)
      have low := Finset.card_insert_le y S
      change S.card ≤ 2 * (S ∩ C).card at prev
      change (insert x (insert y S)).card ≤ 2 * (insert x (insert y S) ∩ C).card
      omega

lemma auto_fits (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Table n m)
    (t : List (Fin n)) : Fits G D t (decompose (residual G D t)) n := by
  let L := residual G D t
  constructor
  · intro i
    simpa only [Fintype.card_fin] using Finset.card_le_univ ((decompose L).cover i)
  intro x y hxy hd
  have h : L x y = true := decide_eq_true (And.intro hxy hd)
  have hr : L y x = true := by
    apply decide_eq_true
    exact ⟨hxy.symm, by rw [Sym2.eq_swap]; exact hd⟩
  exact ⟨label_eq L x y h hr, greedy_covers (edgesAt L (label L x)) (x,y)
    ((mem_edges L _ x y).mpr ⟨h, rfl⟩)⟩

lemma compare_cover (B : Split n b) (hf : Fits G D t B k) (i : Fin n) :
    ((decompose (residual G D t)).cover i).card ≤ 2 * k := by
  let L := residual G D t
  have agree (x : Fin n) : B.color (label L x) = B.color x := by
    have hm : label L x ∈ insert x (flood L {x} ∅ n) := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]
    · apply invariant L x (fun z => B.color z = B.color x) rfl _ n he
      intro u v huv hv
      obtain ⟨ha, hd⟩ := of_decide_eq_true huv
      exact (hf.2 u v ha hd).1.trans hv
  apply (greedy_bound (edgesAt L i) (B.cover (B.color i)) ?_).trans
  · exact Nat.mul_le_mul_left 2 ((Finset.card_le_card Finset.inter_subset_right).trans (hf.1 _))
  · rintro ⟨x,y⟩ he
    obtain ⟨h, rfl⟩ := (mem_edges L i x y).mp he
    obtain ⟨ha, hd⟩ := of_decide_eq_true h
    rw [agree x]
    exact (hf.2 x y ha hd).2

end SurroundProof

open SurroundProof

theorem OMA.solution : type_of% @OMA.S_mo_40874_c2.main := by
  intro n m G inst D R t ht
  let A := decompose (residual G D t)
  refine ⟨(combine R t A _ (List.nodup_finRange n)).1, ?_, ?_⟩
  · intro P hP
    exact optimal ht (auto_fits G D t) (List.finRange n) P hP (fun _ _ => List.mem_finRange _)
  · intro b k B hf
    dsimp only
    intro i
    apply (count_search (vertices A i) (budget t A i)).trans
    apply Nat.pow_le_pow_right (by omega)
    have h : (A.cover i).card ≤ 2 * k := compare_cover B hf i
    exact (min_le_right _ (2 * (A.cover i).card)).trans (by omega)
