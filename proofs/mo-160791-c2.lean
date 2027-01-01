import OMAStatements.S_mo_160791_c2

namespace OMA.S_mo_160791_c2

private abbrev Ordered (l : List Cell) := l.Pairwise fun x y ↦ ¬ y ≤ x

private lemma nodupOfOrder {l : List Cell} (h : Ordered l) : l.Nodup :=
  h.imp fun _ e ↦ by subst_vars; exact ‹¬ _ ≤ _› le_rfl

private lemma tab {s : Finset Cell} {l : List Cell} :
    l ∈ tableaux s ↔ (∀ x, x ∈ l ↔ x ∈ s) ∧ Ordered l := by
  simp only [tableaux, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, ho⟩
    exact ⟨fun x ↦ hp.mem_iff.trans Finset.mem_toList, ho⟩
  · rintro ⟨hm, ho⟩
    exact ⟨(List.perm_ext_iff_of_nodup (nodupOfOrder ho) s.nodup_toList).2
      (fun x ↦ (hm x).trans Finset.mem_toList.symm), ho⟩

private lemma tabLength {s : Finset Cell} {l : List Cell} (h : l ∈ tableaux s) :
    l.length = s.card := by
  simp only [tableaux, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at h
  exact h.1.length_eq.trans (Finset.length_toList _)

private lemma splitAtEntry {l : List Cell} {i : ℕ} {c : Cell} (h : l[i]? = some c) :
    ∃ a b : List Cell, a.length = i ∧ l = a ++ c :: b := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero =>
      simp at h
      exact ⟨[], l, rfl, by simp [h]⟩
    | succ i =>
      obtain ⟨a, b, ha, rfl⟩ := ih (i := i) (by simpa using h)
      exact ⟨x :: a, b, by simp [ha], rfl⟩

private lemma parts {s μ : Finset Cell} {k : ℕ} {c : Cell} {a b : List Cell}
    (hm : μ ∈ cuts s c k) (ha : a ∈ tableaux (μ.erase c))
    (hb : b ∈ tableaux (s \ μ)) :
    a.length = k - 1 ∧ (∀ x, x ∈ μ ↔ x = c ∨ x ∈ a) ∧
    (∀ x, x ∈ b ↔ x ∈ s ∧ x ∉ μ) := by
  simp only [cuts, Finset.mem_filter, Finset.mem_powersetCard] at hm
  refine ⟨by rw [tabLength ha, Finset.card_erase_of_mem hm.2.1, hm.1.2], ?_, ?_⟩
  · intro x
    rw [(tab.mp ha).1, Finset.mem_erase]
    by_cases e : x = c
    · simp [e, hm.2.1]
    · simp [e]
  · intro x
    rw [(tab.mp hb).1, Finset.mem_sdiff]

private lemma joinTab {s μ : Finset Cell} {k : ℕ} {c : Cell} {a b : List Cell}
    (corner : ∀ x ∈ s, c ≤ x → x = c)
    (hm : μ ∈ cuts s c k) (ha : a ∈ tableaux (μ.erase c))
    (hb : b ∈ tableaux (s \ μ)) :
    a ++ c :: b ∈ tableaux s ∧ (a ++ c :: b)[k - 1]? = some c := by
  obtain ⟨len, cover, rest⟩ := parts hm ha hb
  simp only [cuts, Finset.mem_filter, Finset.mem_powersetCard] at hm
  have cross : ∀ x ∈ μ, ∀ y ∈ b, ¬ y ≤ x :=
    fun x hx y hy h ↦ ((rest y).mp hy).2 (hm.2.2 x hx y ((rest y).mp hy).1 h)
  refine ⟨tab.mpr ⟨?_, ?_⟩, ?_⟩
  · intro x
    have sub : x ∈ μ → x ∈ s := fun h ↦ hm.1.1 h
    rw [cover] at sub
    rw [List.mem_append, List.mem_cons, rest, cover]
    tauto
  · refine List.pairwise_append.mpr ⟨(tab.mp ha).2,
      List.pairwise_cons.mpr ⟨cross c hm.2.1, (tab.mp hb).2⟩, ?_⟩
    intro x hx y hy
    have xm := (cover x).mpr (.inr hx)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact fun h ↦ (Finset.mem_erase.mp (((tab.mp ha).1 x).mp hx)).1
        (corner x (hm.1.1 xm) h)
    · exact cross x xm y hy
  · rw [← len, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

private lemma cutTab {s : Finset Cell} {c : Cell} {a b : List Cell}
    (ht : a ++ c :: b ∈ tableaux s) :
    let μ := insert c a.toFinset
    μ ∈ cuts s c (a.length + 1) ∧ a ∈ tableaux (μ.erase c) ∧ b ∈ tableaux (s \ μ) := by
  obtain ⟨mem, ord⟩ := tab.mp ht
  simp only [List.mem_append, List.mem_cons] at mem
  obtain ⟨oa, oc, cross⟩ := List.pairwise_append.mp ord
  obtain ⟨cb, ob⟩ := List.pairwise_cons.mp oc
  have ca : c ∉ a := fun h ↦ cross c h c (by simp) le_rfl
  have sep : ∀ x, x = c ∨ x ∈ a → ∀ y ∈ b, ¬ y ≤ x := by
    rintro x (rfl | hx) y hy
    · exact cb y hy
    · exact cross x hx y (List.mem_cons_of_mem _ hy)
  simp only [cuts, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
    List.mem_toFinset, true_or, true_and, tab, Finset.mem_erase, Finset.mem_sdiff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, oa⟩, ⟨?_, ob⟩⟩
  · intro x hx
    simp only [Finset.mem_insert, List.mem_toFinset] at hx
    rw [← mem]
    tauto
  · rw [Finset.card_insert_of_notMem (by simpa using ca),
      List.toFinset_card_of_nodup (nodupOfOrder oa)]
  · intro x hx y hy le
    rw [← mem] at hy
    exact hy.elim Or.inr (fun h ↦ h.elim Or.inl (fun hb ↦ (sep x hx y hb le).elim))
  · intro x
    by_cases e : x = c
    · simp [e, ca]
    · simp [e]
  · intro x
    have dis : x = c ∨ x ∈ a → x ∉ b := fun h hb ↦ sep x h x hb le_rfl
    rw [← mem]
    tauto

end OMA.S_mo_160791_c2

open OMA.S_mo_160791_c2

theorem OMA.solution : type_of% @OMA.S_mo_160791_c2.main := by
  intro shape c _ corner k hk _
  let s := shape.cells
  let pairs := fun μ : Finset Cell ↦ tableaux (μ.erase c) ×ˢ tableaux (s \ μ)
  have count : ((cuts s c k).sigma pairs).card =
      ∑ μ ∈ cuts s c k, (tableaux (μ.erase c)).card * (tableaux (s \ μ)).card := by
    simp only [Finset.card_sigma, pairs, Finset.card_product]
  rw [← count]
  symm
  apply Finset.card_bij (fun p _ ↦ p.2.1 ++ c :: p.2.2)
  · rintro ⟨μ, a, b⟩ h
    simp only [Finset.mem_sigma, pairs, Finset.mem_product] at h
    obtain ⟨hm, ha, hb⟩ := h
    exact Finset.mem_filter.mpr (joinTab corner hm ha hb)
  · rintro ⟨μ, a, b⟩ h ⟨ν, d, e⟩ g eq
    simp only [Finset.mem_sigma, pairs, Finset.mem_product] at h g
    obtain ⟨la, ma, _⟩ := parts h.1 h.2.1 h.2.2
    obtain ⟨ld, md, _⟩ := parts g.1 g.2.1 g.2.2
    change a ++ c :: b = d ++ c :: e at eq
    have ad : a = d := by
      have t := congrArg (List.take (k - 1)) eq
      exact (show (a ++ c :: b).take (k - 1) = a by rw [← la, List.take_left]).symm.trans
        (t.trans (by rw [← ld, List.take_left]))
    subst d
    have mn : μ = ν := Finset.ext fun x ↦ (ma x).trans (md x).symm
    subst ν
    have be : b = e := by simpa using eq
    subst e
    rfl
  · intro t ht
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
    obtain ⟨a, b, len, rfl⟩ := splitAtEntry he
    have h := cutTab ht
    dsimp only at h
    rw [show a.length + 1 = k by omega] at h
    exact ⟨⟨insert c a.toFinset, a, b⟩,
      Finset.mem_sigma.mpr ⟨h.1, Finset.mem_product.mpr h.2⟩, rfl⟩
