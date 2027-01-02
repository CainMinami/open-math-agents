import OMAStatements.S_mo_61531_c2
import Mathlib

namespace CubicPair
open SimpleGraph OMA.S_mo_61531_c2

lemma hf_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : HamiltonianFactor G) : HamiltonianFactor H := by
  obtain ⟨F, hF, hc, hr⟩ := h
  refine ⟨F.comap e.symm, ?_, ?_, ?_⟩
  · intro a b hab
    have : G.Adj (e.symm a) (e.symm b) := hF hab
    exact e.symm.map_adj_iff.mp this
  · exact (Iso.comap e.symm.toEquiv F).connected_iff.mpr hc
  · intro x
    have hs : (F.comap e.symm).neighborSet x = e '' F.neighborSet (e.symm x) := by
      ext y
      simp only [mem_neighborSet, comap_adj, Set.mem_image]
      constructor
      · intro hy; exact ⟨e.symm y, hy, by simp⟩
      · rintro ⟨z, hz, rfl⟩; simpa using hz
    rw [hs, Set.ncard_image_of_injective _ e.injective]
    exact hr _

lemma side {V : Type} {G : SimpleGraph V} {S : Set (V ⊕ V)}
    (h : HamiltonianFactor ((G ⊕g G).induce S)) :
    (S.Nonempty ∧ S ⊆ Set.range Sum.inl) ∨ (S.Nonempty ∧ S ⊆ Set.range Sum.inr) := by
  obtain ⟨F, hF, hc, -⟩ := h
  have r : ∀ a b : S, (G ⊕g G).Reachable a.1 b.1 := by
    intro a b
    exact ((hc.preconnected a b).mono hF).map (Embedding.induce S).toHom
  obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
  cases x with
  | inl v =>
    refine Or.inl ⟨⟨_, hx⟩, ?_⟩
    rintro (w | w) hw
    · exact ⟨w, rfl⟩
    · exact absurd (r ⟨_, hx⟩ ⟨_, hw⟩) (not_reachable_sum_inl_inr v w)
  | inr v =>
    refine Or.inr ⟨⟨_, hx⟩, ?_⟩
    rintro (w | w) hw
    · exact absurd (r ⟨_, hw⟩ ⟨_, hx⟩) (not_reachable_sum_inl_inr w v)
    · exact ⟨w, rfl⟩

noncomputable def isoL {V : Type} (G : SimpleGraph V) :
    G ≃g (G ⊕g G).induce (Set.range (Sum.inl : V → V ⊕ V)) where
  toEquiv := Equiv.ofInjective _ Sum.inl_injective
  map_rel_iff' := by intro a b; simp

noncomputable def isoR {V : Type} (G : SimpleGraph V) :
    G ≃g (G ⊕g G).induce (Set.range (Sum.inr : V → V ⊕ V)) where
  toEquiv := Equiv.ofInjective _ Sum.inr_injective
  map_rel_iff' := by intro a b; simp

lemma full {V : Type} {S T : Set (V ⊕ V)} (hu : S ∪ T = Set.univ)
    (hS : S ⊆ Set.range Sum.inl) (hT : T ⊆ Set.range Sum.inr) : S = Set.range Sum.inl := by
  refine Set.Subset.antisymm hS ?_
  rintro _ ⟨v, rfl⟩
  have : (Sum.inl v : V ⊕ V) ∈ S ∪ T := hu ▸ Set.mem_univ _
  rcases this with h | h
  · exact h
  · obtain ⟨w, hw⟩ := hT h; cases hw

/-- The opposite sides must be used: two parts on one side cannot cover. -/
lemma not_same {V : Type} {S T : Set (V ⊕ V)} (hu : S ∪ T = Set.univ) (v : V)
    (f : V → V ⊕ V) (x : V ⊕ V) (hx : x ∉ Set.range f)
    (hS : S ⊆ Set.range f) (hT : T ⊆ Set.range f) : False := by
  have : x ∈ S ∪ T := hu ▸ Set.mem_univ _
  exact hx (this.elim (fun h => hS h) (fun h => hT h))

lemma back {V : Type} {G : SimpleGraph V} (h : EqualCyclePair (G ⊕g G)) :
    HamiltonianFactor G := by
  obtain ⟨S, T, -, hu, -, h1, h2⟩ := h
  rcases side h1 with ⟨⟨x, hx⟩, a⟩ | ⟨⟨x, hx⟩, a⟩
  · obtain ⟨v, rfl⟩ := a hx
    rcases side h2 with ⟨-, b⟩ | ⟨-, b⟩
    · exact (not_same hu v Sum.inl (Sum.inr v) (by simp) a b).elim
    · have e := full hu a b
      subst e
      exact hf_iso (isoL G).symm h1
  · obtain ⟨v, rfl⟩ := a hx
    rcases side h2 with ⟨-, b⟩ | ⟨-, b⟩
    · have e := full (by rwa [Set.union_comm] at hu) b a
      subst e
      exact hf_iso (isoL G).symm h2
    · exact (not_same hu v Sum.inr (Sum.inl v) (by simp) a b).elim

lemma forth {V : Type} {G : SimpleGraph V} (h : HamiltonianFactor G) :
    EqualCyclePair (G ⊕g G) := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, ?_, Set.range_inl_union_range_inr, ?_,
    hf_iso (isoL G) h, hf_iso (isoR G) h⟩
  · exact Set.isCompl_range_inl_range_inr.disjoint
  · rw [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]

end CubicPair

open CubicPair SimpleGraph OMA.S_mo_61531_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_61531_c2.main := by
  intro V _ G
  refine ⟨by rw [Nat.card_sum]; ring, ?_, fun h => colorable_sum.mpr ⟨h, h⟩, forth, back⟩
  rintro h (v | v)
  · rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]; exact h v
  · rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]; exact h v
