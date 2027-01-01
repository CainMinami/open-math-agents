import OMAStatements.S_mo_475391_c2

namespace OMA.S_mo_475391_c2

variable {m n : ℕ}

def Fits : Blocks n → List (Fin n) → Prop
  | [], C => C = []
  | c :: B, C => ∃ x y, List.Perm x c ∧ Fits B y ∧ C = x ++ y

lemma putFits (c : List (Fin n)) (B : Blocks n) (C : List (Fin n)) :
    Fits (put c B) C ↔ ∃ x y, List.Perm x c ∧ Fits B y ∧ C = x ++ y := by
  cases c with
  | nil => simp [put]
  | cons => simp [put, Fits]

lemma flatPut (c : List (Fin n)) (B : Blocks n) :
    (put c B).flatten = c ++ B.flatten := by cases c <;> simp [put]

lemma flatFits (B : Blocks n) : Fits B B.flatten := by
  induction B with
  | nil => rfl
  | cons c B ih => exact ⟨c, B.flatten, .refl _, ih, rfl⟩

lemma flatPerm (f : (Fin n) → Bool) (B : Blocks n) :
    (refineCols f B).flatten.Perm B.flatten := by
  induction B with
  | nil => exact .refl _
  | cons c B ih =>
    rw [refineCols, flatPut, flatPut, ← List.append_assoc, List.flatten_cons]
    exact (List.filter_append_perm f c).append ih

lemma uniformMap (f : (Fin n) → Bool) (v : Bool) {x c : List (Fin n)} (h : x.Perm c)
    (hc : ∀ j ∈ c, f j = v) : x.map f = c.map f := by
  have aux (z : List (Fin n)) (hz : z.Perm c) : z.map f = List.replicate c.length v := by
    rw [← hz.length_eq]
    have e : z.map f = z.map (fun _ => v) :=
      List.map_congr_left fun j hj => hc j (hz.mem_iff.mp hj)
    rw [e, List.map_const']
  exact (aux x h).trans (aux c (.refl _)).symm

lemma splitMap (f : (Fin n) → Bool) {x c : List (Fin n)} (h : x.Perm c) :
    (x.filter f).map f = (c.filter f).map f ∧
    (x.filter fun j => !f j).map f = (c.filter fun j => !f j).map f := by
  constructor
  · exact uniformMap f true (h.filter f) fun _ hj => (List.mem_filter.mp hj).2
  · apply uniformMap f false (h.filter _)
    intro j hj
    simpa using (List.mem_filter.mp hj).2

lemma undo (f : (Fin n) → Bool) (B : Blocks n) (C : List (Fin n))
    (h : Fits (refineCols f B) C) : Fits B C ∧ C.map f = score B f := by
  induction B generalizing C with
  | nil =>
    simp [refineCols, Fits] at h
    subst C
    exact ⟨rfl, rfl⟩
  | cons c B ih =>
    rw [refineCols, putFits] at h
    obtain ⟨x, _, hx, h, rfl⟩ := h
    rw [putFits] at h
    obtain ⟨y, z, hy, hz, rfl⟩ := h
    obtain ⟨hz', he⟩ := ih z hz
    refine ⟨⟨x ++ y, z, (hx.append hy).trans (List.filter_append_perm f c), hz',
      (List.append_assoc ..).symm⟩, ?_⟩
    have ex := uniformMap f true hx (fun _ hj => (List.mem_filter.mp hj).2)
    have ey := uniformMap f false hy (by
      intro j hj
      simpa using (List.mem_filter.mp hj).2)
    simp only [List.map_append, ex, ey, he, score, refineCols, flatPut]

lemma prefixLt (p : List Bool) {u v : List Bool} (h : u < v) : p ++ u < p ++ v := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.cons_lt_cons_self.mpr ih

lemma partitionStep (f : (Fin n) → Bool) (x : List (Fin n)) (t : List Bool) :
    x.map f ++ t < (x.filter f).map f ++ ((x.filter fun j => !f j).map f ++ t) ∨
    x = x.filter f ++ x.filter (fun j => !f j) := by
  induction x with
  | nil => exact .inr rfl
  | cons a x ih =>
    cases ha : f a with
    | true =>
      simp only [List.map_cons, ha, List.filter_cons, Bool.not_true, if_true,
        Bool.false_eq_true, if_false, List.cons_append]
      rcases ih with h | h
      · exact .inl (List.cons_lt_cons_self.mpr h)
      · exact .inr (congrArg (List.cons a) h)
    | false =>
      cases hx : x.filter f with
      | nil =>
        right
        have e : x.filter (fun j => !f j) = x := by
          apply List.filter_eq_self.mpr
          intro j hj
          simpa using (List.filter_eq_nil_iff.mp hx j hj)
        simp [ha, hx, e]
      | cons b y =>
        left
        have hb : f b = true := (List.mem_filter.mp
          (show b ∈ x.filter f by rw [hx]; simp)).2
        simp only [List.map_cons, ha, List.filter_cons, Bool.false_eq_true, if_false,
          hx, hb, List.cons_append]
        exact List.Lex.rel (by decide : false < true)

lemma improve (f : (Fin n) → Bool) (B : Blocks n) (C : List (Fin n)) (h : Fits B C) :
    C.map f < score B f ∨ Fits (refineCols f B) C := by
  induction B generalizing C with
  | nil => exact .inr h
  | cons c B ih =>
    obtain ⟨x, y, hx, hy, rfl⟩ := h
    obtain ⟨e₁, e₂⟩ := splitMap f hx
    have e : score (c :: B) f = (x.filter f).map f ++
        ((x.filter fun j => !f j).map f ++ score B f) := by
      simp only [score, refineCols, flatPut, List.map_append, e₁, e₂]
    rw [List.map_append, e]
    have le : y.map f ≤ score B f := by
      rcases ih y hy with h' | h'
      · exact h'.le
      · exact (undo f B y h').2.le
    rcases partitionStep f x (y.map f) with h' | h'
    · left
      apply lt_of_lt_of_le h'
      rcases le.eq_or_lt with he | hl
      · rw [he]
      · exact (prefixLt _ (prefixLt _ hl)).le
    rcases ih y hy with h'' | h''
    · left
      conv => lhs; rw [h', List.map_append, List.append_assoc]
      exact prefixLt _ (prefixLt _ h'')
    · right
      rw [refineCols, putFits]
      exact ⟨_, _, hx.filter f, (putFits ..).mpr ⟨_, y, hx.filter _, h'', rfl⟩,
        by rw [← List.append_assoc, ← h']⟩

lemma bestSpec {α : Type} [LinearOrder α] {L : List (List α)} (h : L ≠ []) :
    best L ∈ L ∧ ∀ x ∈ L, x ≤ best L := by
  unfold best
  cases he : L.max? with
  | none => exact (h (List.max?_eq_none_iff.mp he)).elim
  | some a => exact List.max?_eq_some_iff.mp he

lemma filterBound {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ i, p i = true → q i = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    specialize h i
    cases hp : p i <;> cases hq : q i <;> simp [hp, hq] at h ⊢ <;> omega

def ties (A : Incidence m n) (R : List (Fin m)) (B : Blocks n) (top : List Bool) : List (Fin m) :=
  R.filter fun i => score B (A i) == top

lemma rankSpec (A : Incidence m n) (R : List (Fin m)) (B : Blocks n) :
    rankRows A R B = let top := best (R.map fun i => score B (A i))
                     (top, ties A R B top) := by
  have aux (top : List Bool) :
      (((R.map fun i => (i, score B (A i))).filter fun e => e.2 == top).map Prod.fst)
        = ties A R B top := by
    induction R with
    | nil => rfl
    | cons a R ih =>
      unfold ties at *
      by_cases h : score B (A a) = top <;> simp [h, ih]
  unfold rankRows
  simp only [List.map_map, Function.comp_def, aux]

lemma tiesBound (A : Incidence m n) (R : List (Fin m)) (B : Blocks n)
    (top : List Bool) (b : ℕ) (hl : limited A R B.flatten b) :
    (ties A R B top).length ≤ min b R.length := by
  apply le_min
  · apply le_trans _ (hl (top.count true))
    unfold ties
    apply filterBound
    intro i hi
    have e : score B (A i) = top := eq_of_beq hi
    apply beq_iff_eq.mpr
    rw [← e]
    exact ((flatPerm (A i) B).map (A i)).symm.count_eq true
  · exact List.filter_sublist.length_le

lemma nextLimit (A : Incidence m n) (R : List (Fin m)) (B : Blocks n)
    (b : ℕ) (hl : limited A R B.flatten b) (i : Fin m) :
    limited A (R.erase i) (refineCols (A i) B).flatten b := by
  intro w
  apply le_trans _ (hl w)
  have he (j : Fin m) := ((flatPerm (A i) B).map (A j)).count_eq true
  simp only [he]
  exact (List.erase_sublist.filter _).length_le

def Correct (A : Incidence m n) (R : List (Fin m)) (B : Blocks n)
    (w : Word) : Prop :=
  (∃ (r : List (Fin m)) (c : List (Fin n)), r.Perm R ∧ Fits B c ∧ w = matrixWord A r c) ∧
  ∀ (r : List (Fin m)) (c : List (Fin n)), r.Perm R → Fits B c → matrixWord A r c ≤ w

lemma solve (A : Incidence m n) (b : ℕ) (k : ℕ) (R : List (Fin m)) (B : Blocks n)
    (hr : R.length = k) (hl : limited A R B.flatten b) :
    Correct A R B (search A k R B).1 ∧
    (search A k R B).2 ≤ budget b k ∧ budget 1 k ≤ (search A k R B).2 := by
  induction k generalizing R B with
  | zero =>
    have hR : R = [] := List.length_eq_zero_iff.mp hr
    subst R
    refine ⟨⟨⟨[], B.flatten, .refl _, flatFits B, rfl⟩, ?_⟩, le_rfl, le_rfl⟩
    intro r c hp _
    rw [hp.eq_nil]
    exact le_rfl
  | succ k ih =>
    let key := fun i => score B (A i)
    let top := best (R.map key)
    let T := ties A R B top
    let child := fun i => search A k (R.erase i) (refineCols (A i) B)
    let tails := (T.map child).map Prod.fst
    have ht : top ∈ R.map key ∧ ∀ x ∈ R.map key, x ≤ top :=
      bestSpec (by simp; intro h; simp [h] at hr)
    have memT (i : Fin m) : i ∈ T ↔ i ∈ R ∧ key i = top := by
      simp [T, ties, key]
    have hn : tails ≠ [] := by
      obtain ⟨i, hi, he⟩ := List.mem_map.mp ht.1
      have hm := (memT i).mpr ⟨hi, he⟩
      simp only [tails, ne_eq, List.map_eq_nil_iff]
      exact List.ne_nil_of_mem hm
    obtain ⟨htail, hub⟩ := bestSpec hn
    have recSpec (i : Fin m) (hi : i ∈ T) :
        Correct A (R.erase i) (refineCols (A i) B) (child i).1 ∧
        (child i).2 ≤ budget b k ∧ budget 1 k ≤ (child i).2 := by
      apply ih _ _ _ (nextLimit A R B b hl i)
      rw [List.length_erase_of_mem ((memT i).mp hi).1, hr]
      rfl
    rw [search, rankSpec, budget, budget]
    let costs := (T.map child).map Prod.snd
    change Correct A R B (top :: best tails) ∧
      R.length + costs.sum ≤ k+1 + min b (k+1) * budget b k ∧
      k+1 + min 1 (k+1) * budget 1 k ≤ R.length + costs.sum
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨v, hv, he⟩ := List.mem_map.mp htail
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      obtain ⟨r, c, hp, hf, hw⟩ := (recSpec i hi).1.1
      obtain ⟨hir, heq⟩ := (memT i).mp hi
      obtain ⟨hc, hs⟩ := undo (A i) B c hf
      refine ⟨i :: r, c, (hp.cons i).trans (List.perm_cons_erase hir).symm, hc, ?_⟩
      change top :: best tails = c.map (A i) :: matrixWord A r c
      rw [hs, ← hw, he, ← heq]
    · intro r c hp hf
      cases r with
      | nil => exact le_of_lt List.Lex.nil
      | cons i r =>
        have hi : i ∈ R := hp.mem_iff.mp (by simp)
        have hle := ht.2 (key i) (List.mem_map_of_mem hi)
        change c.map (A i) :: matrixWord A r c ≤ top :: best tails
        rcases improve (A i) B c hf with hlt | hfit
        · exact le_of_lt (List.Lex.rel (lt_of_lt_of_le hlt hle))
        rw [(undo (A i) B c hfit).2]
        rcases hle.eq_or_lt with he | hlt
        · have hit := (memT i).mpr ⟨hi, he⟩
          have hp' := (hp.trans (List.perm_cons_erase hi)).cons_inv
          change key i :: _ ≤ _
          rw [he]
          apply List.cons_le_cons
          exact le_trans ((recSpec i hit).1.2 r c hp' hfit)
            (hub _ (List.mem_map_of_mem (List.mem_map_of_mem hit)))
        · exact le_of_lt (List.Lex.rel hlt)
    · have htlen : T.length ≤ min b (k+1) := hr ▸ tiesBound A R B top b hl
      rw [hr]
      apply Nat.add_le_add_left
      apply le_trans (List.sum_le_card_nsmul _ (budget b k) ?_)
      · simp only [costs, List.length_map, smul_eq_mul]
        exact Nat.mul_le_mul_right _ htlen
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        exact (recSpec i hi).2.1
    · rw [hr, min_eq_left (by omega : 1 ≤ k+1), one_mul]
      apply Nat.add_le_add_left
      obtain ⟨i, hi, he⟩ := List.mem_map.mp ht.1
      have hit := (memT i).mpr ⟨hi, he⟩
      apply le_trans (recSpec i hit).2.2
      have hm : (child i).2 ∈ costs := List.mem_map_of_mem (List.mem_map_of_mem hit)
      have eq := (List.perm_cons_erase hm).sum_eq
      rw [eq, List.sum_cons]
      exact Nat.le_add_right _ _

lemma triangle (m : ℕ) : 2 * budget 1 m = m * (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [budget, min_eq_left (by omega : 1 ≤ m+1), one_mul, mul_add, ih]
    ring

end OMA.S_mo_475391_c2

open OMA.S_mo_475391_c2

theorem OMA.solution : type_of% @OMA.S_mo_475391_c2.main := by
  intro m n A b hl
  have h := solve A b m (List.finRange m) [List.finRange n] (by simp) (by simpa using hl)
  have hf (c : List (Fin n)) : Fits [List.finRange n] c ↔ c.Perm (List.finRange n) := by
    simp [Fits]
  refine ⟨?_, ?_, h.2.1, ?_⟩
  · obtain ⟨r, c, hr, hc, hw⟩ := h.1.1
    exact ⟨r, c, hr, (hf c).mp hc, hw⟩
  · exact fun r c hr hc => h.1.2 r c hr ((hf c).mpr hc)
  · intro hb
    subst b
    rw [le_antisymm h.2.1 h.2.2, triangle]
