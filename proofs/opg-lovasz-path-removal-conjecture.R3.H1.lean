import OMAReductions.R_opg_lovasz_path_removal_conjecture_R3

-- Credit: @Qwert-ly

open OMA.S_opg_lovasz_path_removal_conjecture

-- Count both orientations of each edge, keeping the endpoints in the ambient type.
private def maderArcs {V : Type} (G : SimpleGraph V) (W : Set V) : Set (V × V) :=
  {p | p.1 ∈ W ∧ p.2 ∈ W ∧ G.Adj p.1 p.2}

-- Choose d different outgoing arcs at each vertex.
private lemma mader_lower {V : Type} [Fintype V] {G : SimpleGraph V} {U : Set V} {d : ℕ}
    (h : ∀ v ∈ U, d ≤ (G.neighborSet v ∩ U).ncard) :
    d * U.ncard ≤ (maderArcs G U).ncard := by
  classical
  have hex : ∀ v : U, Nonempty (Fin d ↪ ↥(G.neighborSet v.val ∩ U)) := by
    intro v
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact h v.val v.property
  let e := fun v : U => Classical.choice (hex v)
  let f : Fin d × U → ↥(maderArcs G U) := fun p =>
    ⟨(p.2.val, (e p.2 p.1).val), p.2.property, (e p.2 p.1).property.2,
      (e p.2 p.1).property.1⟩
  have hf : Function.Injective f := by
    rintro ⟨i, v⟩ ⟨j, w⟩ he
    have hv : v = w := Subtype.ext (congrArg (fun p : maderArcs G U => p.val.1) he)
    subst w
    have hij : i = j :=
      (e v).injective (Subtype.ext (congrArg (fun p : maderArcs G U => p.val.2) he))
    rw [hij]
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hc
  exact hc

-- The lost arcs lie in the row and column indexed by v.
private lemma mader_delete {V : Type} [Finite V] (G : SimpleGraph V) (W : Set V) (v : V) :
    (maderArcs G W).ncard ≤ (maderArcs G (W \ {v})).ncard +
      ((G.neighborSet v ∩ W).ncard + (G.neighborSet v ∩ W).ncard) := by
  let N := G.neighborSet v ∩ W
  let R := ({v} : Set V) ×ˢ N
  let C := N ×ˢ ({v} : Set V)
  have hsub : maderArcs G W ⊆ maderArcs G (W \ {v}) ∪ (R ∪ C) := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    change G.Adj x y at hxy
    by_cases h : x = v
    · subst x
      exact Or.inr (Or.inl ⟨rfl, hxy, hy⟩)
    by_cases h' : y = v
    · subst y
      exact Or.inr (Or.inr ⟨⟨hxy.symm, hx⟩, rfl⟩)
    exact Or.inl ⟨⟨hx, h⟩, ⟨hy, h'⟩, hxy⟩
  have hrc : (R ∪ C).ncard ≤ N.ncard + N.ncard := by
    refine (Set.ncard_union_le R C).trans_eq ?_
    simp only [R, C, Set.ncard_prod, Set.ncard_singleton, one_mul, mul_one]
  exact (Set.ncard_le_ncard hsub).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hrc _))

-- Pull the deleted vertices and the reachable component back to subsets of W.
private lemma mader_connected {V : Type} [Finite V] {G : SimpleGraph V} {W : Set V} {k : ℕ}
    (hsize : k < W.ncard)
    (hcut : ∀ A B : Set V, A ⊂ W → B ⊂ W → (A ∩ B).ncard < k →
      maderArcs G W ⊆ maderArcs G A ∪ maderArcs G B → False) :
    IsKConnected (G.induce W) k := by
  refine ⟨hsize, ?_⟩
  intro S hs
  let D := (fun z : W => z.val) '' (S : Set W)
  have hd : D.ncard < k := by
    have hle : D.ncard ≤ (S : Set W).ncard :=
      Set.ncard_image_le (f := fun z : W => z.val) S.finite_toSet
    rw [Set.ncard_coe_finset] at hle
    exact lt_of_le_of_lt hle hs
  let T : Set W := (S : Set W)ᶜ
  let H := (G.induce W).induce T
  obtain ⟨x, hx, hxd⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (hd.trans hsize)
  let a : T := ⟨⟨x, hx⟩, fun h => hxd ⟨⟨x, hx⟩, h, rfl⟩⟩
  change H.Connected
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨a, ?_⟩
  intro b
  by_contra hab
  let P : Set V := {v | ∃ z : T, z.val.val = v ∧ H.Reachable a z}
  have hpa : x ∈ P := ⟨a, rfl, SimpleGraph.Reachable.refl a⟩
  have hpb : b.val.val ∉ P ∪ D := by
    rintro (⟨z, hz, hr⟩ | ⟨z, hz, he⟩)
    · have he : z = b := Subtype.ext (Subtype.ext hz)
      exact hab (he ▸ hr)
    · have he' : z = b.val := Subtype.ext he
      exact b.property (he' ▸ hz)
  have step : ∀ u v : V, u ∈ P → v ∈ W → G.Adj u v → v ∈ P ∪ D := by
    rintro u v ⟨z, rfl, hr⟩ hv huv
    by_cases h : v ∈ D
    · exact Or.inr h
    let w : T := ⟨⟨v, hv⟩, fun hs' => h ⟨⟨v, hv⟩, hs', rfl⟩⟩
    have hzw : H.Adj z w := huv
    exact Or.inl ⟨w, rfl, hr.trans hzw.reachable⟩
  apply hcut (P ∪ D) (W \ P)
  · refine ⟨?_, fun h => hpb (h b.val.property)⟩
    rintro v (⟨z, rfl, _⟩ | ⟨z, _, rfl⟩)
    · exact z.val.property
    · exact z.property
  · exact ⟨fun _ h => h.1, fun h => (h hx).2 hpa⟩
  · have hsub : (P ∪ D) ∩ (W \ P) ⊆ D := fun _ h => Or.resolve_left h.1 h.2.2
    exact lt_of_le_of_lt (Set.ncard_le_ncard hsub) hd
  · rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    change G.Adj u v at huv
    by_cases hp : u ∈ P
    · exact Or.inl ⟨Or.inl hp, step u v hp hv huv, huv⟩
    by_cases hq : v ∈ P
    · exact Or.inl ⟨step v u hq hu huv.symm, Or.inl hq, huv⟩
    exact Or.inr ⟨⟨hu, hp⟩, ⟨hv, hq⟩, huv⟩

theorem OMA.solution : OMA.R_opg_lovasz_path_removal_conjecture_R3.H1 := by
  intro k hk V _ G U hU hdeg
  obtain ⟨v, hv⟩ := hU
  have hu : 4 * k ≤ U.ncard :=
    (hdeg v hv).trans (Set.ncard_le_ncard Set.inter_subset_right)
  let F : Set (Set V) := {W | W ⊆ U ∧ 2 * k ≤ W.ncard ∧
    4 * k * (W.ncard - k) < (maderArcs G W).ncard}
  have hF : F.Nonempty := by
    refine ⟨U, Set.Subset.rfl, by omega, ?_⟩
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show U.ncard - k < U.ncard by omega)
      (show 0 < 4 * k by omega)) (mader_lower hdeg)
  obtain ⟨W, hW, hmin⟩ := Set.exists_min_image F Set.ncard F.toFinite hF
  obtain ⟨hsub, hn, hdense⟩ := hW
  have bound : ∀ X : Set V, X ⊂ W → 2 * k ≤ X.ncard →
      (maderArcs G X).ncard ≤ 4 * k * (X.ncard - k) := by
    intro X hX hlarge
    exact le_of_not_gt fun h =>
      (Set.ncard_lt_ncard hX).not_ge (hmin X ⟨Set.Subset.trans hX.1 hsub, hlarge, h⟩)
  -- At equality even the full square of W is too small.
  have hlarge : 2 * k < W.ncard := by
    refine lt_of_le_of_ne hn ?_
    intro he
    have hs : maderArcs G W ⊆ W ×ˢ W := fun _ h => ⟨h.1, h.2.1⟩
    have hle := Set.ncard_le_ncard hs
    rw [Set.ncard_prod] at hle
    apply hdense.not_ge
    refine hle.trans_eq ?_
    rw [← he, show 2 * k - k = k by omega]
    ring
  have high : ∀ u ∈ W, 2 * k < (G.neighborSet u ∩ W).ncard := by
    intro u hmem
    by_contra! hlow
    have hcard := Set.ncard_sdiff_singleton_add_one hmem
    have hproper : W \ {u} ⊂ W := ⟨fun _ h => h.1, fun h => (h hmem).2 rfl⟩
    have hle := bound _ hproper (by omega)
    have he : W.ncard - k = (W \ {u}).ncard - k + 1 := by omega
    apply hdense.not_ge
    rw [he, Nat.mul_add, Nat.mul_one]
    exact (mader_delete G W u).trans (Nat.add_le_add hle (by omega))
  refine ⟨W, hsub, mader_connected (by omega) ?_⟩
  intro A B hA hB hsmall hcover
  -- A vertex outside the opposite side has all its neighbors on this side.
  have side : ∀ X Y : Set V, Y ⊂ W →
      maderArcs G W ⊆ maderArcs G X ∪ maderArcs G Y → 2 * k ≤ X.ncard := by
    intro X Y hY hc
    obtain ⟨u, huw, huy⟩ := Set.exists_of_ssubset hY
    have hs : G.neighborSet u ∩ W ⊆ X := by
      intro w hw
      have hp : (u, w) ∈ maderArcs G W := ⟨huw, hw.2, hw.1⟩
      rcases hc hp with hx | hy
      · exact hx.2.1
      · exact (huy hy.1).elim
    exact (high u huw).le.trans (Set.ncard_le_ncard hs)
  have ha := side A B hB hcover
  have hb := side B A hA (by rw [Set.union_comm]; exact hcover)
  have hsum := Set.ncard_union_add_ncard_inter A B
  have hunion := Set.ncard_le_ncard (Set.union_subset hA.1 hB.1)
  apply hdense.not_ge
  calc
    (maderArcs G W).ncard ≤ (maderArcs G A).ncard + (maderArcs G B).ncard :=
      (Set.ncard_le_ncard hcover).trans (Set.ncard_union_le _ _)
    _ ≤ 4 * k * (A.ncard - k) + 4 * k * (B.ncard - k) :=
      Nat.add_le_add (bound A hA ha) (bound B hB hb)
    _ ≤ 4 * k * (W.ncard - k) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
