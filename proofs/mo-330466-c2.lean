import OMAStatements.S_mo_330466_c2

open OMA.S_mo_330466_c2

private theorem block_iff {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    (Nat.card S = k ∧ G.IsClique S) ↔ Nonempty ((⊤ : SimpleGraph (Fin k)) ≃g G.induce S) := by
  constructor
  · rintro ⟨hc, h⟩
    let := Fintype.ofFinite S
    let e : Fin k ≃ S := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hc.symm)
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro a b
    change G.Adj (e a).val (e b).val ↔ a ≠ b
    constructor
    · exact fun hab he => hab.ne (by rw [he])
    · exact fun hab => h (e a).property (e b).property
        (fun he => hab (e.injective (Subtype.ext he)))
  · rintro ⟨e⟩
    refine ⟨by simpa using Nat.card_congr e.toEquiv.symm, ?_⟩
    intro u hu v hv huv
    let a : S := ⟨u, hu⟩
    let b : S := ⟨v, hv⟩
    change (G.induce S).Adj a b
    apply e.symm.map_rel_iff.mp
    change e.symm a ≠ e.symm b
    exact fun he => huv (congrArg Subtype.val (e.symm.injective he))

theorem OMA.solution : type_of% @OMA.S_mo_330466_c2.main := by
  intro V _ G k _ m C
  unfold DistanceTwoFactor InducedHMatching
  simp only [block_iff, lt_iff_not_ge, SimpleGraph.edist_le_one_iff_adj_or_eq]
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨h, fun i j hij => Set.disjoint_left.mpr fun u hu hv =>
      hd i j hij u hu u hv (.inr rfl),
      fun i j hij u hu v hv ha => hd i j hij u hu v hv (.inl ha)⟩
  · rintro ⟨h, hd, hn⟩
    refine ⟨h, ?_⟩
    intro i j hij u hu v hv hor
    rcases hor with ha | rfl
    · exact hn i j hij u hu v hv ha
    · exact Set.disjoint_left.mp (hd i j hij) hu hv
