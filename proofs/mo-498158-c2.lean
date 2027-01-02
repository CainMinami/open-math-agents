import OMAStatements.S_mo_498158_c2

open OMA.S_mo_498158_c2 Finset

namespace FacetClassification

variable {n : ℕ} {X : Tri n}

/- Two three-element subsets of a tetrahedron meet. Thus along a dual
path every facet after the first still meets the first, and locality
forces adjacency unless the path has returned to its start. -/
private theorem meet (h : SimpleGluing X) {a b : Finset (Fin n)}
    (ha : a ∈ X) (hb : b ∈ X) : 3 ≤ (a ∩ b).card := by
  have path := h.connected a ha b hb
  clear hb
  induction path with
  | refl => simp [h.size a ha]
  | @tail b c _ step ih =>
    obtain ⟨hb, hc, hbc⟩ := step
    by_cases eq : a = c
    · subst c
      simp [h.size a ha]
    by_contra! lt
    have d := h.distant a ha c hc eq (fun adj => by
      have := adj.2.2
      omega)
    have sub : (a ∩ b) ∪ (b ∩ c) ⊆ b :=
      union_subset inter_subset_right inter_subset_left
    have dis : Disjoint (a ∩ b) (b ∩ c) :=
      d.mono inter_subset_left inter_subset_right
    have bound := card_le_card sub
    rw [card_union_of_disjoint dis, h.size b hb] at bound
    omega

private theorem outside (h : SimpleGluing X) {a : Finset (Fin n)}
    (ha : a ∈ X) : aᶜ.card ≤ 1 := by
  have unique (b : Finset (Fin n)) (hb : b ∈ X) : (b \ a).card ≤ 1 := by
    rw [card_sdiff, h.size b hb]
    have := meet h ha hb
    omega
  refine card_le_one.mpr ?_
  intro x hx y hy
  replace hx := mem_compl.mp hx
  replace hy := mem_compl.mp hy
  obtain ⟨b, hb, xb⟩ := h.used x
  obtain ⟨c, hc, yc⟩ := h.used y
  by_contra ne
  have sub : b ∩ c ⊆ a := by
    intro z hz
    obtain ⟨zb, zc⟩ := mem_inter.mp hz
    by_contra za
    exact ne ((card_le_one_iff.mp (unique b hb) (mem_sdiff.mpr ⟨xb, hx⟩)
      (mem_sdiff.mpr ⟨zb, za⟩)).trans (card_le_one_iff.mp (unique c hc)
        (mem_sdiff.mpr ⟨zc, za⟩) (mem_sdiff.mpr ⟨yc, hy⟩)))
  have ab : a ≠ b := fun e => hx (e.symm ▸ xb)
  have ac : a ≠ c := fun e => hy (e.symm ▸ yc)
  have bc : b ≠ c := fun e => hx (sub (mem_inter.mpr ⟨xb, e ▸ xb⟩))
  have adj : adjacent X b c := by
    by_contra no
    have := meet h hb hc
    rw [disjoint_iff_inter_eq_empty.mp (h.distant b hb c hc bc no), card_empty] at this
    omega
  exact (h.unbranched _ adj.2.2 a ha b hb c hc sub inter_subset_left
    inter_subset_right).elim ab (fun r => r.elim ac bc)

private theorem count (h : SimpleGluing X) : n = if X.card = 1 then 4 else 5 := by
  obtain ⟨a, ha⟩ := h.nonempty
  have lo := card_le_univ a
  rw [Fintype.card_fin, h.size a ha] at lo
  have hi := outside h ha
  rw [card_compl, Fintype.card_fin, h.size a ha] at hi
  split
  next one =>
    have all : a = univ := eq_univ_of_forall fun v => by
      obtain ⟨b, hb, vb⟩ := h.used v
      rwa [card_le_one_iff.mp (show X.card ≤ 1 by omega) ha hb]
    have := h.size a ha
    simpa [all] using this
  next many =>
    by_contra bad
    have four : n = 4 := by omega
    have full (s) (hs : s ∈ X) : s = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [h.size s hs, four])
    have small : X.card ≤ 1 := card_le_one.mpr fun s hs t ht => (full s hs).trans (full t ht).symm
    have := card_pos.mpr h.nonempty
    omega

private def missing (v : Fin n) : Finset (Fin n) := ({v} : Finset (Fin n))ᶜ

private def labels (X : Tri n) := univ.filter (fun v => missing v ∈ X)

private theorem label_card (h : SimpleGluing X) (five : n = 5) :
    (labels X).card = X.card := by
  have inj : Function.Injective (@missing n) := by
    intro x y eq
    have e := congrArg (fun s : Finset (Fin n) => sᶜ) eq
    simpa [missing] using e
  have img : (labels X).image missing = X := by
    ext s
    constructor
    · rintro hs
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
      exact (mem_filter.mp hv).2
    · intro hs
      have one : sᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, h.size s hs, five]
      obtain ⟨v, hv⟩ := card_eq_one.mp one
      have eq : missing v = s := by simp [missing, ← hv]
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hs⟩, eq⟩
  exact (card_image_of_injective (labels X) inj).symm.trans (congrArg card img)

/- With five vertices a facet is determined by the vertex it omits.
Match the labels to a subset of the other labels, then extend to a permutation. -/
private theorem transport {Y : Tri n} (h : SimpleGluing X) (g : SimpleGluing Y)
    (le : X.card ≤ Y.card) :
    ∃ e : Equiv.Perm (Fin n), ∀ s ∈ X, s.map e.toEmbedding ∈ Y := by
    by_cases one : X.card = 1
    · have four : n = 4 := by simpa [one] using count h
      obtain ⟨b, hb⟩ := g.nonempty
      refine ⟨Equiv.refl _, fun a ha => ?_⟩
      have full : a.map (Equiv.refl _).toEmbedding = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by simp [four, h.size a ha])
      have full' : b = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by simp [four, g.size b hb])
      rwa [full, ← full']
    have five : n = 5 := by simpa [one] using count h
    have bound : (labels X).card ≤ (labels Y).card := by
      rw [label_card h five, label_card g five]
      exact le
    obtain ⟨z, hz⟩ := powersetCard_nonempty.mpr bound
    obtain ⟨sub, ce⟩ := mem_powersetCard.mp hz
    let f : ↥(labels X) ≃ ↥z := equivOfCardEq ce.symm
    let e : Equiv.Perm (Fin n) := Equiv.extendSubtype f
    refine ⟨e, fun s hs => ?_⟩
    have single : sᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, h.size s hs, five]
    obtain ⟨v, hv⟩ := card_eq_one.mp single
    have eq : missing v = s := by simp [missing, ← hv]
    have vx : v ∈ labels X := mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hs⟩
    have vy : e v ∈ labels Y := by
      dsimp [e]
      rw [Equiv.extendSubtype_apply_of_mem f v vx]
      exact sub (f ⟨v, vx⟩).property
    have mapped : s.map e.toEmbedding = missing (e v) := by
      rw [← eq]
      ext w
      simp [mem_map_equiv, missing, Equiv.symm_apply_eq]
    rw [mapped]
    exact (mem_filter.mp vy).2

private theorem iso {Y : Tri n} (h : SimpleGluing X) (g : SimpleGluing Y)
    (same : X.card = Y.card) : Isomorphic X Y := by
  obtain ⟨e, he⟩ := transport h g same.le
  have inj := map_injective e.toEmbedding
  have sub : X.image (map e.toEmbedding) ⊆ Y := image_subset_iff.mpr he
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj, same])
  refine ⟨e, fun s => ⟨he s, fun hs => ?_⟩⟩
  rw [← eq] at hs
  obtain ⟨t, ht, et⟩ := mem_image.mp hs
  exact inj et ▸ ht

theorem rigid {m : ℕ} {Y : Tri m} (h : SimpleGluing X) (g : SimpleGluing Y)
    (same : X.card = Y.card) : Isomorphic X Y := by
  have eq : n = m := (count h).trans (by rw [same]; exact (count g).symm)
  subst m
  exact iso h g same

noncomputable local instance (A : Tri n) (k : ℕ) : Fintype (Face A k) :=
  Fintype.ofFinite _

private theorem degree (h : SimpleGluing X) :
    (fullCharpoly X).natDegree = (∑ k ∈ range 3, Fintype.card (Face X k)) + X.card := by
  classical
  let e : Face X 3 ≃ ↥X :=
    { toFun := fun s => ⟨s.val, by
        obtain ⟨t, ht, sub⟩ := s.property.1
        have eq := eq_of_subset_of_card_le sub (by rw [h.size t ht, s.property.2])
        exact eq.symm ▸ ht⟩
      invFun := fun t => ⟨t.val, ⟨t.val, t.property, Subset.rfl⟩, h.size t.val t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold fullCharpoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Matrix.charpoly_monic _)]
  simp only [Matrix.charpoly_natDegree_eq_dim]
  rw [sum_range_succ, Fintype.card_congr e, Fintype.card_coe]
private theorem monotoneFaces {m : ℕ} {Y : Tri m} (h : SimpleGluing X)
    (g : SimpleGluing Y) (le : X.card ≤ Y.card) (k : ℕ) :
    Fintype.card (Face X k) ≤ Fintype.card (Face Y k) := by
  have emb : ∃ f : Fin n ↪ Fin m, ∀ s, simplex X s → simplex Y (s.map f) := by
    by_cases one : X.card = 1
    · have four : n = 4 := by simpa [one] using count h
      obtain ⟨b, hb⟩ := g.nonempty
      let e : Fin n ≃ ↥b := Fintype.equivOfCardEq (by simp [four, g.size b hb])
      let f : Fin n ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
      refine ⟨f, fun s _ => ⟨b, hb, ?_⟩⟩
      intro v hv
      obtain ⟨x, _, rfl⟩ := mem_map.mp hv
      exact (e x).property
    have pos := card_pos.mpr h.nonempty
    have many : Y.card ≠ 1 := by omega
    have eq : n = m := (count h).trans (by simpa [one, many] using (count g).symm)
    subst m
    obtain ⟨e, he⟩ := transport h g le
    refine ⟨e.toEmbedding, fun s hs => ?_⟩
    obtain ⟨t, ht, st⟩ := hs
    exact ⟨_, he t ht, map_subset_map.mpr st⟩
  obtain ⟨f, hf⟩ := emb
  let mapFace : Face X k → Face Y k := fun s =>
    ⟨s.val.map f, hf _ s.property.1, by rw [card_map, s.property.2]⟩
  exact Fintype.card_le_of_injective mapFace fun _ _ eq =>
    Subtype.ext (map_injective f (congrArg Subtype.val eq))

private theorem strict {m : ℕ} {Y : Tri m} (h : SimpleGluing X)
    (g : SimpleGluing Y) (lt : X.card < Y.card) :
    (fullCharpoly X).natDegree < (fullCharpoly Y).natDegree := by
  rw [degree h, degree g]
  exact Nat.add_lt_add_of_le_of_lt (sum_le_sum fun k _ => monotoneFaces h g lt.le k) lt

end FacetClassification

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498158_c2.main) := by
  rintro ⟨_, _, X, Y, h, g, noniso, spec⟩
  rcases lt_trichotomy X.card Y.card with lt | eq | gt
  · exact (FacetClassification.strict h g lt).ne (congrArg Polynomial.natDegree spec)
  · exact noniso (FacetClassification.rigid h g eq)
  · exact (FacetClassification.strict g h gt).ne (congrArg Polynomial.natDegree spec.symm)
