import OMAStatements.S_oeis_a097391_c2

open OMA.S_oeis_a097391_c2

private abbrev Bag {α : Type} (m : α → ℕ) (l : List α) (n : ℕ) :=
  {s : Multiset α // (∀ x ∈ s, x ∈ l) ∧ (s.map m).sum = n}

private noncomputable def splitBag {α : Type} [DecidableEq α] (m : α → ℕ)
    (a : α) (l : List α) (n : ℕ) (ha : a ∉ l) (hp : 0 < m a) :
    Bag m (a :: l) n ≃ Σ j : Fin (n / m a + 1), Bag m l (n - m a * j.val) := by
  have total (s : Multiset α) :
      Multiset.replicate (s.count a) a + s.filter (· ≠ a) = s := by
    rw [← Multiset.filter_eq' s a, Multiset.filter_add_not]
  have weight (k : ℕ) (s : Multiset α) :
      ((Multiset.replicate k a + s).map m).sum = m a * k + (s.map m).sum := by
    simp [Multiset.sum_replicate, mul_comm]
  refine
    { toFun := fun s => ?_
      invFun := fun p => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have he := s.property.2
    rw [← total s.val, weight] at he
    have hb : s.val.count a ≤ n / m a :=
      (Nat.le_div_iff_mul_le hp).2 (by rw [Nat.mul_comm]; omega)
    refine ⟨⟨_, Nat.lt_succ_of_le hb⟩, ⟨s.val.filter (· ≠ a), ?_, ?_⟩⟩
    · intro x hx
      obtain ⟨hs, hne⟩ := Multiset.mem_filter.mp hx
      exact (List.mem_cons.mp (s.property.1 x hs)).resolve_left hne
    · change ((s.val.filter (· ≠ a)).map m).sum = n - m a * s.val.count a
      omega
  · obtain ⟨j, s⟩ := p
    refine ⟨Multiset.replicate j.val a + s.val, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact List.mem_cons.mpr (Or.inl (Multiset.eq_of_mem_replicate hx))
      · exact List.mem_cons_of_mem _ (s.property.1 x hx)
    · rw [weight, s.property.2]
      have hb := (Nat.le_div_iff_mul_le hp).1 (Nat.lt_succ_iff.mp j.isLt)
      rw [Nat.mul_comm] at hb
      omega
  · intro s
    apply Subtype.ext
    exact total s.val
  · rintro ⟨j, s⟩
    have hs : a ∉ s.val := fun h => ha (s.property.1 a h)
    have hc : (Multiset.replicate j.val a + s.val).count a = j.val := by
      simp [Multiset.count_eq_zero.mpr hs]
    have hf : (Multiset.replicate j.val a + s.val).filter (· ≠ a) = s.val := by
      have hr : (Multiset.replicate j.val a).filter (· ≠ a) = 0 :=
        Multiset.filter_eq_nil.mpr (fun x hx hne => hne (Multiset.eq_of_mem_replicate hx))
      rw [Multiset.filter_add, hr, zero_add, Multiset.filter_eq_self.mpr]
      · intro x hx h
        subst x
        exact hs hx
    refine Sigma.ext (Fin.ext hc) ?_
    apply (Subtype.heq_iff_coe_eq (fun x => by simp [hc])).mpr
    exact hf

private noncomputable def countBag {α : Type} [DecidableEq α] (m : α → ℕ)
    (l : List α) (hl : l.Nodup) (hp : ∀ x ∈ l, 0 < m x) (n : ℕ) :
    Bag m l n ≃ Fin (coeff (l.map m) n) := by
  induction l generalizing n with
  | nil =>
    have hz (s : Bag m [] n) : s.val = 0 := by
      exact Multiset.eq_zero_of_forall_notMem (fun x hx => by simpa using s.property.1 x hx)
    by_cases hn : n = 0
    · subst n
      haveI : Unique (Bag m [] 0) :=
        ⟨⟨⟨0, by simp⟩⟩, fun s => Subtype.ext (hz s)⟩
      simpa [coeff] using (Equiv.ofUnique (Bag m [] 0) (Fin 1))
    · haveI : IsEmpty (Bag m [] n) :=
        ⟨fun s => hn (by simpa [hz s] using s.property.2.symm)⟩
      simpa [coeff, hn] using (Equiv.equivOfIsEmpty (Bag m [] n) (Fin 0))
  | cons a l ih =>
    have e := splitBag m a l n (List.nodup_cons.mp hl).1 (hp a (by simp))
    let f (j : Fin (n / m a + 1)) :=
      ih (List.nodup_cons.mp hl).2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        (n - m a * j.val)
    refine e.trans ((Equiv.sigmaCongrRight f).trans (Fintype.equivFinOfCardEq ?_))
    simp only [List.map_cons, coeff, Fintype.card_sigma, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun j => coeff (l.map m) (n - m a * j)) _

private def mass (x : ℕ × ℕ) := x.1 + x.2
private def group (i : ℕ) : List (ℕ × ℕ) :=
  (List.range (i + 1)).map (fun j => (j + 1, i - j))

private theorem mem_group (i : ℕ) (x : ℕ × ℕ) :
    x ∈ group i ↔ 0 < x.1 ∧ mass x = i + 1 := by
  rcases x with ⟨a, b⟩
  simp only [group, List.mem_map, List.mem_range, Prod.mk.injEq, mass]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    omega
  · rintro ⟨ha, hm⟩
    exact ⟨a - 1, by omega, by omega, by omega⟩

private def colors (n : ℕ) := (List.range n).flatMap group
private def plain (n : ℕ) := (List.range n).map (fun i => (i + 1, (0 : ℕ)))

private theorem mem_colors (n : ℕ) (x : ℕ × ℕ) :
    x ∈ colors n ↔ 0 < x.1 ∧ mass x ≤ n := by
  simp only [colors, List.mem_flatMap, List.mem_range, mem_group]
  constructor
  · rintro ⟨i, hi, hp, hm⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hm⟩
    have : 0 < mass x := by unfold mass; omega
    exact ⟨mass x - 1, by omega, hp, by omega⟩

private theorem bound_mass {n : ℕ} {s : Multiset (ℕ × ℕ)}
    (hs : (s.map mass).sum = n) {x : ℕ × ℕ} (hx : x ∈ s) : mass x ≤ n :=
  hs ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem mass hx)

theorem OMA.solution : type_of% @OMA.S_oeis_a097391_c2.main := by
  intro n hn
  have nc : (colors n).Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_, List.nodup_range.imp ?_⟩
    · intro i hi
      exact List.nodup_range.map (fun j k h => by have := congrArg Prod.fst h; simpa using this)
    · intro i j h
      exact List.disjoint_left.mpr fun x hi hj => h (by
        have h₁ := (mem_group i x).mp hi
        have h₂ := (mem_group j x).mp hj
        omega)
  have np : (plain n).Nodup :=
    List.nodup_range.map (fun j k h => by have := congrArg Prod.fst h; simpa using this)
  have mc : (colors n).map mass =
      ((List.range n).map (· + 1)).flatMap (fun w => List.replicate w w) := by
    rw [colors, List.map_flatMap, List.flatMap_map]
    congr 1
    funext i
    apply List.ext_getElem
    · simp [group]
    · intro k hk hk'
      simp only [group, List.getElem_map, List.getElem_range, List.getElem_replicate, mass]
      have : k < i + 1 := by simpa using hk'
      omega
  have mp : (plain n).map mass = (List.range n).map (· + 1) := by
    simp [plain, List.map_map, Function.comp_def, mass]
  classical
  let A := Bag mass (colors n) n
  let B := Bag mass (plain n) n
  let P := {s : Multiset (ℕ × ℕ) // admissible n s}
  let good (s : A) := ∃ x ∈ s.val, 0 < x.2
  have support (s : A) (x : ℕ × ℕ) (hx : x ∈ s.val) :=
    (mem_colors n x).mp (s.property.1 x hx)
  let eP : {s : A // good s} ≃ P :=
    { toFun := fun s => ⟨s.val.val, fun x hx => (support s.val x hx).1, s.property, s.val.property.2⟩
      invFun := fun s => ⟨⟨s.val, fun x hx => (mem_colors n x).mpr
        ⟨s.property.1 x hx, bound_mass s.property.2.2 hx⟩, s.property.2.2⟩, s.property.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have plain_mem (x : ℕ × ℕ) : x ∈ plain n ↔ x ∈ colors n ∧ x.2 = 0 := by
    rcases x with ⟨a, b⟩
    simp only [plain, List.mem_map, List.mem_range, Prod.mk.injEq, mem_colors, mass]
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩
      omega
    · rintro ⟨⟨ha, hm⟩, rfl⟩
      exact ⟨a - 1, by omega, by omega, rfl⟩
  let eB : {s : A // ¬ good s} ≃ B :=
    { toFun := fun s => ⟨s.val.val, fun x hx => (plain_mem x).mpr
        ⟨s.val.property.1 x hx, by
          exact Nat.eq_zero_of_not_pos (fun h => s.property ⟨x, hx, h⟩)⟩, s.val.property.2⟩
      invFun := fun s => ⟨⟨s.val, fun x hx => ((plain_mem x).mp (s.property.1 x hx)).1,
        s.property.2⟩, fun ⟨x, hx, h⟩ => (Nat.ne_of_gt h) ((plain_mem x).mp (s.property.1 x hx)).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ca := countBag mass (colors n) nc (fun x hx => by
    have := (mem_colors n x).mp hx
    unfold mass
    omega) n
  let cb := countBag mass (plain n) np (fun x hx => by
    have := (mem_colors n x).mp ((plain_mem x).mp hx).1
    unfold mass
    omega) n
  let es : P ⊕ B ≃ A := (Equiv.sumCongr eP.symm eB.symm).trans (Equiv.sumCompl good)
  letI : Fintype A := Fintype.ofEquiv _ ca.symm
  letI : Fintype B := Fintype.ofEquiv _ cb.symm
  letI : Fintype P := Fintype.ofInjective (fun p => es (Sum.inl p))
    (fun _ _ h => Sum.inl.inj (es.injective h))
  have ha : Fintype.card A = coeff ((colors n).map mass) n :=
    (Fintype.card_congr ca).trans (Fintype.card_fin _)
  have hb : Fintype.card B = coeff ((plain n).map mass) n :=
    (Fintype.card_congr cb).trans (Fintype.card_fin _)
  have he : Fintype.card P + Fintype.card B = Fintype.card A := by
    simpa only [Fintype.card_sum] using Fintype.card_congr es
  have goal : Fintype.card P = solidCount (n + 2) / 3 := by
    simp only [solidCount, Nat.add_sub_cancel]
    rw [← mc, ← mp, ← ha, ← hb]
    omega
  exact ⟨(Fintype.equivFinOfCardEq goal).symm⟩
