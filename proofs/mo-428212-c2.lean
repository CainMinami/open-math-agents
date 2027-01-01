import OMAStatements.S_mo_428212_c2

open OMA.S_mo_428212_c2

namespace Coloring

variable {n m d a b : ℕ} {s : Finset (Edge n m)} {c : Edge n m → ℕ}
  {x : Fin n} {y : Fin m} {r : Finset (Fin n)}

def Touch (e f : Edge n m) : Prop := e.1 = f.1 ∨ e.2 = f.2

def Proper (s : Finset (Edge n m)) (d : ℕ) (c : Edge n m → ℕ) : Prop :=
  (∀ e ∈ s, c e < d) ∧
  ∀ e ∈ s, ∀ f ∈ s, Touch e f → c e = c f → e = f

lemma free_color {α : Type} [DecidableEq α] (p : Edge n m → α) (e : Edge n m)
    (he : e ∉ s) (hd : (fiber (insert e s) p (p e)).card ≤ d) (c : Edge n m → ℕ) :
    (missing s c d p (p e)).val < d ∧
    ∀ f ∈ s, p f = p e → c f ≠ (missing s c d p (p e)).val := by
  have lt : (fiber s p (p e)).card < d := by
    apply lt_of_lt_of_le _ hd
    apply Finset.card_lt_card
    have sub : fiber s p (p e) ⊆ fiber (insert e s) p (p e) :=
      Finset.filter_subset_filter _ (Finset.subset_insert _ _)
    exact (Finset.ssubset_iff_of_subset sub).mpr ⟨e, by simp [fiber], by simp [fiber, he]⟩
  let u := (fiber s p (p e)).image c
  have small : u.card < (Finset.range d).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le lt
  obtain ⟨k, hk, hku⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  let t := insert d (Finset.range d \ u)
  have ht : t.Nonempty := Finset.insert_nonempty _ _
  have eq : (missing s c d p (p e)).val = t.min' ht := by
    have hh : (Finset.univ.filter fun f => f ∈ s ∧ p f = p e) = fiber s p (p e) := by
      ext f
      simp [fiber]
    simp only [missing, seqWork, gather, Finset.empty_union, hh]
    rfl
  rw [eq]
  have hlt : t.min' ht < d :=
    lt_of_le_of_lt (Finset.min'_le t k (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hk,hku⟩)))
      (Finset.mem_range.mp hk)
  refine ⟨hlt, ?_⟩
  have hn := (Finset.mem_sdiff.mp ((Finset.mem_insert.mp (t.min'_mem ht)).resolve_left
    (ne_of_lt hlt))).2
  intro f hf hpf hc
  exact hn (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf,hpf⟩,hc⟩)

lemma expand_iff (z : Fin n) :
    z ∈ (expand s c a b r).val ↔ z ∈ r ∨
    ∃ i j, i ∈ r ∧ (i,j) ∈ s ∧ c (i,j) = b ∧ (z,j) ∈ s ∧ c (z,j) = a := by
  simp [expand, gather]

lemma grows : r ⊆ (expand s c a b r).val :=
  fun z hz => (expand_iff z).mpr (.inl hz)

lemma start_mem (k : ℕ) : x ∈ (reach s c a b x k).val := by
  induction k with
  | zero => exact Finset.mem_singleton_self x
  | succ k ih => exact grows ih

lemma stable_or_big (k : ℕ) :
    (expand s c a b (reach s c a b x k).val).val = (reach s c a b x k).val ∨
    k < (reach s c a b x k).val.card := by
  induction k with
  | zero => exact .inr (Finset.card_pos.mpr ⟨x, start_mem 0⟩)
  | succ k ih =>
    let r := (reach s c a b x k).val
    let t := (expand s c a b r).val
    change (expand s c a b t).val = t ∨ k + 1 < t.card
    by_cases h : t = r
    · left
      rw [h]
      exact h
    · have hsmall : k < r.card := ih.resolve_left h
      have hlt : r.card < t.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows, Ne.symm h⟩)
      right
      omega

lemma stable :
    (expand s c a b (reach s c a b x n).val).val = (reach s c a b x n).val := by
  apply (stable_or_big n).resolve_right
  exact not_lt_of_ge (by simpa using Finset.card_le_univ (reach s c a b x n).val)

/- Every a-edge leaving a reached row has a b-edge in the same column
   from another reached row. The initial row has no a-edge. -/
lemma predecessor (h : Proper s d c) (ha : ∀ f ∈ s, f.1 = x → c f ≠ a)
    (k : ℕ) (e : Edge n m) (he : e ∈ s) (hc : c e = a)
    (hr : e.1 ∈ (reach s c a b x k).val) :
    ∃ f ∈ s, f.1 ∈ (reach s c a b x k).val ∧ f.2 = e.2 ∧ c f = b := by
  induction k with
  | zero => exact (ha e he (Finset.mem_singleton.mp hr) hc).elim
  | succ k ih =>
    change e.1 ∈ (expand s c a b (reach s c a b x k).val).val at hr
    rcases (expand_iff _).mp hr with old | ⟨i,j,hi,hij,hb,hej,haj⟩
    · obtain ⟨f,hf,hfr,hfe,cf⟩ := ih old
      exact ⟨f,hf,grows hfr,hfe,cf⟩
    · have eq := h.2 (e.1,j) hej e he (.inl rfl) (haj.trans hc.symm)
      have hj := congrArg Prod.snd eq
      exact ⟨(i,j), hij, grows hi, hj, hb⟩

lemma cross (h : Proper s d c) (ha : ∀ f ∈ s, f.1 = x → c f ≠ a)
    {e f : Edge n m} (he : e ∈ s) (hf : f ∈ s) (ht : Touch e f)
    (hin : e.1 ∈ (reach s c a b x n).val) (hout : f.1 ∉ (reach s c a b x n).val)
    (eq : Equiv.swap a b (c e) = c f) : False := by
  have hj : e.2 = f.2 := ht.resolve_left fun hi => hout (hi ▸ hin)
  by_cases ea : c e = a
  · rw [ea, Equiv.swap_apply_left] at eq
    obtain ⟨g,hg,hgr,hgj,cg⟩ := predecessor h ha n e he ea hin
    have gf := h.2 g hg f hf (.inr (hgj.trans hj)) (cg.trans eq)
    exact hout (gf ▸ hgr)
  by_cases eb : c e = b
  · rw [eb, Equiv.swap_apply_right] at eq
    apply hout
    rw [← stable]
    apply (expand_iff _).mpr
    right
    refine ⟨e.1,e.2,hin,he,eb,?_,?_⟩
    · simpa only [hj, Prod.mk.eta] using hf
    · simpa only [hj, Prod.mk.eta] using eq.symm
  rw [Equiv.swap_apply_of_ne_of_ne ea eb] at eq
  exact hout ((h.2 e he f hf ht eq) ▸ hin)

lemma recolor_proper (h : Proper s d c) (ha : ∀ f ∈ s, f.1 = x → c f ≠ a)
    (la : a < d) (lb : b < d) :
    Proper s d (recolor c a b (reach s c a b x n).val) := by
  constructor
  · intro e he
    unfold recolor
    split
    · by_cases ea : c e = a
      · rwa [ea, Equiv.swap_apply_left]
      by_cases eb : c e = b
      · rwa [eb, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne ea eb]
      exact h.1 e he
    · exact h.1 e he
  · intro e he f hf ht eq
    unfold recolor at eq
    split at eq <;> rename_i hin
    · split at eq <;> rename_i hfin
      · exact h.2 e he f hf ht ((Equiv.swap a b).injective eq)
      · exact (cross h ha he hf ht hin hfin eq).elim
    · split at eq <;> rename_i hfin
      · exact (cross h ha hf he (ht.imp Eq.symm Eq.symm) hfin hin eq.symm).elim
      · exact h.2 e he f hf ht eq

lemma fresh (h : Proper s d c) (ha : ∀ f ∈ s, f.1 = x → c f ≠ a)
    (hb : ∀ f ∈ s, f.2 = y → c f ≠ b)
    (e : Edge n m) (he : e ∈ s) (ht : Touch e (x,y)) :
    recolor c a b (reach s c a b x n).val e ≠ b := by
  intro eq
  unfold recolor at eq
  split at eq <;> rename_i hr
  · have ea : c e = a := (Equiv.swap a b).injective (eq.trans (Equiv.swap_apply_left a b).symm)
    rcases ht with hi | hj
    · exact ha e he hi ea
    obtain ⟨f,hf,_,hfe,cf⟩ := predecessor h ha n e he ea hr
    exact hb f hf (hfe.trans hj) cf
  · rcases ht with hi | hj
    · exact hr (by rw [hi]; exact start_mem _)
    · exact hb e he hj eq

lemma extend (h : Proper s d c) (e : Edge n m) (he : e ∉ s) (lb : b < d)
    (freshB : ∀ f ∈ s, Touch f e → c f ≠ b) :
    Proper (insert e s) d (fun f => if f = e then b else c f) := by
  constructor
  · intro f hf
    dsimp only
    split
    · exact lb
    · exact h.1 f ((Finset.mem_insert.mp hf).resolve_left (by assumption))
  · intro f hf g hg ht eq
    dsimp only at eq
    rcases Finset.mem_insert.mp hf with rfl | hfs
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · rfl
      · rw [if_pos rfl, if_neg (ne_of_mem_of_not_mem hg he)] at eq
        exact (freshB g hg (ht.imp Eq.symm Eq.symm) eq.symm).elim
    · rw [if_neg (ne_of_mem_of_not_mem hfs he)] at eq
      rcases Finset.mem_insert.mp hg with rfl | hg
      · rw [if_pos rfl] at eq
        exact (freshB f hfs ht eq).elim
      · rw [if_neg (ne_of_mem_of_not_mem hg he)] at eq
        exact h.2 f hfs g hg ht eq

lemma add_proper (h : Proper s d c) (e : Edge n m) (he : e ∉ s)
    (hl : (fiber (insert e s) Prod.fst e.1).card ≤ d)
    (hr : (fiber (insert e s) Prod.snd e.2).card ≤ d) :
    Proper (insert e s) d (addEdge d e (s,c)).val.2 := by
  obtain ⟨la,ha⟩ := free_color Prod.fst e he hl c
  obtain ⟨lb,hb⟩ := free_color Prod.snd e he hr c
  exact extend (recolor_proper h ha la lb) e he lb (fresh h ha hb)

lemma solve_correct (h : Regular s d) (es : List (Edge n m)) (hn : es.Nodup)
    (hs : es.toFinset ⊆ s) :
    (solve d es).val.1 = es.toFinset ∧ Proper es.toFinset d (solve d es).val.2 := by
  induction es with
  | nil =>
    constructor
    · rfl
    · simp [Proper]
  | cons e es ih =>
    rw [List.toFinset_cons] at hs ⊢
    obtain ⟨he,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨eq,hp⟩ := ih hn' ((Finset.subset_insert e _).trans hs)
    have hl : (fiber (insert e es.toFinset) Prod.fst e.1).card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans_eq (h.1 e.1)
    have hr : (fiber (insert e es.toFinset) Prod.snd e.2).card ≤ d :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans_eq (h.2 e.2)
    change (addEdge d e ((solve d es).val.1, (solve d es).val.2)).val.1 = _ ∧
      Proper _ d (addEdge d e ((solve d es).val.1, (solve d es).val.2)).val.2
    rw [eq]
    exact ⟨rfl, add_proper hp e (by simpa using he) hl hr⟩

lemma unique_at {α : Type} [DecidableEq α] (p : Edge n m → α)
    (ht : ∀ e f, p e = p f → Touch e f) (h : Proper s d c)
    (k : ℕ) (hk : k < d) (i : α) (hi : (fiber s p i).card = d) :
    ∃! e, e ∈ s ∧ p e = i ∧ c e = k := by
  have inj : Set.InjOn c (fiber s p i : Set (Edge n m)) := by
    intro e he f hf eq
    obtain ⟨hes,hei⟩ := Finset.mem_filter.mp he
    obtain ⟨hfs,hfi⟩ := Finset.mem_filter.mp hf
    exact h.2 e hes f hfs (ht e f (hei.trans hfi.symm)) eq
  have full : (fiber s p i).image c = Finset.range d := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (h.1 e (Finset.mem_filter.mp he).1)
    · rw [Finset.card_range, Finset.card_image_iff.mpr inj, hi]
  obtain ⟨e,he,ce⟩ := Finset.mem_image.mp (full.symm ▸ Finset.mem_range.mpr hk :
    k ∈ (fiber s p i).image c)
  obtain ⟨hes,hei⟩ := Finset.mem_filter.mp he
  refine ⟨e, ⟨hes,hei,ce⟩, ?_⟩
  rintro f ⟨hf,hfi,cf⟩
  exact h.2 f hf e hes (ht f e (hfi.trans hei.symm)) (cf.trans ce.symm)

lemma decomp (es : List (Edge n m)) (hn : es.Nodup) (h : Regular es.toFinset d) :
    Decomposition es.toFinset d (solve d es).val.2 := by
  have hp := (solve_correct h es hn (Finset.Subset.refl _)).2
  refine ⟨hp.1, fun k hk => ⟨?_,?_⟩⟩
  · exact fun i => unique_at Prod.fst (fun _ _ => Or.inl) hp k hk i (h.1 i)
  · exact fun j => unique_at Prod.snd (fun _ _ => Or.inr) hp k hk j (h.2 j)

lemma work_reach (k : ℕ) : (reach s c a b x k).work = n + 1 + k * (n * (m*n) + 1) := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    simp only [reach, seqWork, ih, expand, gather, Fintype.card_prod, Fintype.card_fin]
    ring

def stepWork (n m d : ℕ) : ℕ :=
  2 * (n*m + 1 + 2 * (d + 1)) + (n + 1 + n * (n * (m*n) + 1)) + (n*m + 1) + 1

lemma work_add (e : Edge n m) (st : State n m) :
    (addEdge d e st).work = stepWork n m d := by
  simp only [addEdge, seqWork, missing, gap, gather, work_reach, tabulate,
    Edge, Fintype.card_prod, Fintype.card_fin, stepWork]
  ring

lemma work_solve (es : List (Edge n m)) :
    (solve d es).work = (n*m + 1 + 1) + es.length * stepWork n m d := by
  induction es with
  | nil => simp [solve, seqWork, tabulate, Edge]
  | cons e es ih =>
    simp only [solve, seqWork, ih, work_add, List.length_cons]
    ring

lemma row_card (i : Fin n) : (fiber (Finset.univ : Finset (Edge n m)) Prod.fst i).card = m := by
  have he : fiber (Finset.univ : Finset (Edge n m)) Prod.fst i =
      ({i} : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin m)) := by
    ext e
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, Finset.mem_product, Finset.mem_singleton, true_and, and_true]
  rw [he]
  simp

lemma col_card (j : Fin m) : (fiber (Finset.univ : Finset (Edge n m)) Prod.snd j).card = n := by
  have he : fiber (Finset.univ : Finset (Edge n m)) Prod.snd j =
      (Finset.univ : Finset (Fin n)) ×ˢ ({j} : Finset (Fin m)) := by
    ext e
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, Finset.mem_product, Finset.mem_singleton, true_and]
  rw [he]
  simp

lemma work_le (es : List (Edge n m)) (hn : es.Nodup) (h : Regular es.toFinset d)
    (D : ℕ) (hD : m ≤ D) :
    (solve d es).work ≤ (n*m + 1 + 1) + n*m * stepWork n m D := by
  rw [work_solve]
  have hlen : es.length ≤ n*m := by
    rw [← List.toFinset_card_of_nodup hn]
    simpa [Edge] using Finset.card_le_univ es.toFinset
  cases es with
  | nil => simp
  | cons e es =>
    have hd : d ≤ D := by
      rw [← h.1 e.1]
      apply le_trans _ hD
      apply le_trans _ (row_card (m := m) e.1).le
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    unfold stepWork
    gcongr

lemma transitive_complete (n : ℕ) :
    TransitiveGraph (Finset.univ : Finset (Edge n n)) := by
  have adj (u v : Bool × Fin n) : adjacent Finset.univ u v ↔ u.1 ≠ v.1 := by
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    cases i <;> cases j <;> simp [adjacent]
  intro u v
  refine ⟨Equiv.prodCongr (Equiv.swap u.1 v.1) (Equiv.swap u.2 v.2), ?_, ?_⟩
  · exact Prod.ext (Equiv.swap_apply_left u.1 v.1) (Equiv.swap_apply_left u.2 v.2)
  · intro p q
    rw [adj, adj]
    exact not_congr (Equiv.swap u.1 v.1).injective.eq_iff

lemma worst (n : ℕ) : ∃ xs : List (Edge n n), xs.Nodup ∧ Regular xs.toFinset n ∧
      TransitiveGraph xs.toFinset ∧
      ∀ (d : ℕ) (ys : List (Edge n n)), ys.Nodup → Regular ys.toFinset d →
        (solve d ys).work ≤ (solve n xs).work := by
  let xs := (Finset.univ : Finset (Edge n n)).toList
  have hu : xs.toFinset = Finset.univ := by simp [xs]
  have hn : xs.Nodup := Finset.nodup_toList _
  refine ⟨xs, hn, ?_, ?_, ?_⟩
  · rw [hu]
    exact ⟨row_card, col_card⟩
  · rw [hu]
    exact transitive_complete n
  · intro d ys hy hr
    have hl : xs.length = n*n := by
      rw [← List.toFinset_card_of_nodup hn, hu]
      simp [Edge]
    rw [work_solve (d := n) xs, hl]
    exact work_le ys hy hr n le_rfl

end Coloring

theorem OMA.solution : type_of% @OMA.S_mo_428212_c2.main := by
  refine ⟨?_, Coloring.worst⟩
  intro n m d es hn h
  exact ⟨Coloring.decomp es hn h, Coloring.work_le es hn h (n+m) (Nat.le_add_left _ _)⟩
