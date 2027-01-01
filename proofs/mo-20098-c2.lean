import OMAStatements.S_mo_20098_c2

open OMA.S_mo_20098_c2
open Finset

namespace Subdivision
variable {n : ℕ}

def model (F : Set (Hypergraph n)) : PreAbstractSimplicialComplex (Hypergraph n) where
  faces := {C | OMA.S_mo_20098_c2.Flag C ∧ ∀ G ∈ C, G ∈ F}
  isRelLowerSet_faces := by
    intro C h
    rcases h with ⟨⟨hne, hv, hc⟩, hf⟩
    exact ⟨hne, fun _ hs ht => ⟨⟨ht, fun G hg => hv G (hs hg),
      fun G hg H hh => hc G (hs hg) H (hs hh)⟩, fun G hg => hf G (hs hg)⟩⟩

lemma memLevel (w : Edge n → ℕ) (k : ℕ) (e : Edge n) :
    e ∈ level w k ↔ k ≤ w e := by simp [level]

lemma nested (w : Edge n → ℕ) {i j : ℕ} (h : i ≤ j) : level w j ⊆ level w i :=
  fun _ he => (memLevel ..).2 (h.trans ((memLevel ..).1 he))

-- Larger members of the chain enter at smaller thresholds.
def rankWeight (G : Hypergraph n) := (univ : Hypergraph n).card + 1 - G.card

def weights (C : Finset (Hypergraph n)) (e : Edge n) : ℕ :=
  (C.filter fun G => e ∈ G).sup rankWeight

lemma threshold (C : Finset (Hypergraph n)) (e : Edge n) {k : ℕ} (hk : 0 < k) :
    e ∈ level (weights C) k ↔ ∃ G ∈ C, e ∈ G ∧ k ≤ rankWeight G := by
  rw [memLevel]
  constructor
  · intro h
    by_contra hn
    have hb : weights C e ≤ k - 1 := by
      apply Finset.sup_le
      intro G hg
      obtain ⟨hG, he⟩ := mem_filter.mp hg
      have : ¬ k ≤ rankWeight G := fun t => hn ⟨G, hG, he, t⟩
      omega
    omega
  · rintro ⟨G, hG, he, ht⟩
    exact ht.trans (Finset.le_sup (f := rankWeight) (mem_filter.mpr ⟨hG, he⟩))

lemma recover {C : Finset (Hypergraph n)} (hc : OMA.S_mo_20098_c2.Flag C) (G : Hypergraph n) :
    G ∈ C ↔ G.Nonempty ∧ ∃ k : ℕ, 0 < k ∧ level (weights C) k = G := by
  constructor
  · intro hg
    have hp : 0 < rankWeight G := by
      have := card_le_univ G
      unfold rankWeight
      simp only [card_univ]
      omega
    refine ⟨hc.2.1 G hg, rankWeight G, hp, ?_⟩
    ext e
    rw [threshold C e hp]
    refine ⟨?_, fun he => ⟨G, hg, he, le_rfl⟩⟩
    rintro ⟨H, hh, he, hle⟩
    rcases hc.2.2 H hh G hg with h | h
    · exact h he
    · by_contra hn
      have hlt := card_lt_card ((ssubset_iff_of_subset h).2 ⟨e, he, hn⟩)
      unfold rankWeight at hp hle
      omega
  · rintro ⟨hne, k, hk, rfl⟩
    obtain ⟨e, he⟩ := hne
    obtain ⟨G, hg, _, ht⟩ := (threshold C e hk).1 he
    obtain ⟨M, hm, hmax⟩ := Finset.exists_maximal
      (s := C.filter fun H => k ≤ rankWeight H) ⟨G, mem_filter.mpr ⟨hg, ht⟩⟩
    obtain ⟨hM, hwt⟩ := mem_filter.mp hm
    have eq : level (weights C) k = M := by
      ext f
      rw [threshold C f hk]
      refine ⟨?_, fun hf => ⟨M, hM, hf, hwt⟩⟩
      rintro ⟨H, hh, hf, hw⟩
      rcases hc.2.2 H hh M hM with h | h
      · exact h hf
      · exact (show H ⊆ M from hmax (mem_filter.mpr ⟨hh, hw⟩) h) hf
    exact eq.symm ▸ hM

lemma facetClutter (D : Hypergraph n) : Clutter (facets D) := by
  intro e he f hf h
  exact Subset.antisymm h ((mem_filter.mp he).2 f (mem_filter.mp hf).1 h)

lemma genMem {G : Hypergraph n} {e : Edge n} :
    e ∈ generated G ↔ ∃ f ∈ G, e ⊆ f := by simp [generated]

lemma genDown (G : Hypergraph n) : Downward (generated G) := by
  intro e he f h
  obtain ⟨g, hg, he'⟩ := genMem.mp he
  exact genMem.mpr ⟨g, hg, h.trans he'⟩

lemma clutterEq (G : Hypergraph n) : Clutter G ↔ facets (generated G) = G := by
  constructor
  · intro hc
    ext e
    constructor
    · intro he
      obtain ⟨h, hm⟩ := mem_filter.mp he
      obtain ⟨f, hf, hs⟩ := genMem.mp h
      have eq := Subset.antisymm hs (hm f (genMem.mpr ⟨f, hf, Subset.rfl⟩) hs)
      exact eq.symm ▸ hf
    · intro he
      refine mem_filter.mpr ⟨genMem.mpr ⟨e, he, Subset.rfl⟩, ?_⟩
      intro f hf hs
      obtain ⟨g, hg, hfg⟩ := genMem.mp hf
      exact (hc e he g hg (hs.trans hfg)).symm ▸ hfg
  · intro h
    rw [← h]
    exact facetClutter _

lemma downEq (D : Hypergraph n) : Downward D ↔ generated (facets D) = D := by
  constructor
  · intro hd
    ext e
    rw [genMem]
    constructor
    · rintro ⟨f, hf, hs⟩
      exact hd f (mem_filter.mp hf).1 e hs
    · intro he
      obtain ⟨f, hs, hf, hm⟩ := D.exists_le_maximal he
      exact ⟨f, mem_filter.mpr ⟨hf, fun _ h h' => hm h h'⟩, hs⟩
  · intro h
    rw [← h]
    exact genDown _


lemma partitions (G : Hypergraph n) (h : Matching G) :
    Clutter G ∧ (Maximal Matching G ↔ ∀ v : Fin n, ∃! e, e ∈ G ∧ v ∈ e) := by
  constructor
  · intro e he f hf hs
    obtain ⟨v, hv⟩ := h.1 e he
    by_contra hn
    exact disjoint_left.mp (h.2 e he f hf hn) hv (hs hv)
  constructor
  · intro hm v
    have covered : ∃ e ∈ G, v ∈ e := by
      by_contra hn
      have fresh : ∀ e ∈ G, Disjoint ({v} : Edge n) e := by
        intro e he
        apply disjoint_left.mpr
        intro u hu hue
        exact hn ⟨e, he, (mem_singleton.mp hu) ▸ hue⟩
      have hi : Matching (insert {v} G) := by
        constructor
        · intro e he
          rcases mem_insert.mp he with rfl | he
          · exact singleton_nonempty _
          · exact h.1 e he
        · intro e he f hf hne
          rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
          · exact (hne rfl).elim
          · exact fresh f hf
          · exact (fresh e he).symm
          · exact h.2 e he f hf hne
      have hs : insert {v} G ⊆ G := hm.2 hi (subset_insert _ _)
      exact hn ⟨{v}, hs (mem_insert_self ..), mem_singleton_self _⟩
    obtain ⟨e, he, hv⟩ := covered
    refine ⟨e, ⟨he, hv⟩, ?_⟩
    rintro f ⟨hf, hvf⟩
    by_contra hne
    exact disjoint_left.mp (h.2 f hf e he hne) hvf hv
  · intro hp
    refine ⟨h, ?_⟩
    intro H hh hs
    change H ⊆ G
    intro e he
    obtain ⟨v, hv⟩ := hh.1 e he
    obtain ⟨f, ⟨hf, hvf⟩, _⟩ := hp v
    by_cases eq : e = f
    · exact eq.symm ▸ hf
    · exact (disjoint_left.mp (hh.2 e he f (hs hf) eq) hv hvf).elim

end Subdivision
open Subdivision


theorem OMA.solution : type_of% @OMA.S_mo_20098_c2.main := by
  intro n
  refine ⟨model, ?_, clutterEq, downEq, partitions⟩
  intro F hd
  refine ⟨fun _ => Iff.rfl, ?_, ?_, ?_⟩
  · intro C
    constructor
    · rintro ⟨hc, hf⟩
      obtain ⟨G, hg⟩ := hc.1
      obtain ⟨hne, k, hk, heq⟩ := (recover hc G).mp hg
      have hs : G ⊆ level (weights C) 1 := heq ▸ nested (weights C) hk
      have hn := hne.mono hs
      exact ⟨weights C, hn, hf _ ((recover hc _).2 ⟨hn, 1, by decide, rfl⟩), recover hc⟩
    · rintro ⟨w, hn, hf, heq⟩
      refine ⟨⟨⟨_, (heq _).2 ⟨hn, 1, by decide, rfl⟩⟩,
        fun G hg => ((heq G).1 hg).1, ?_⟩, ?_⟩
      · intro G hg H hh
        obtain ⟨_, i, _, rfl⟩ := (heq G).1 hg
        obtain ⟨_, j, _, rfl⟩ := (heq H).1 hh
        exact (le_total j i).imp (nested w) (nested w)
      · intro G hg
        obtain ⟨_, i, hi, rfl⟩ := (heq G).1 hg
        exact hd _ hf _ (nested w hi)
  · intro G hg C hs
    exact ⟨fun h => h.1, fun hc => ⟨hc, fun H hh => hd G hg H (hs H hh)⟩⟩
  · intro C
    constructor
    · rintro ⟨hc, hf⟩
      have inv : ∀ G ∈ C, facets (generated G) = G :=
        fun G hg => (clutterEq G).1 (hf G hg).2
      refine ⟨C.image generated, image_nonempty.mpr hc.1, ?_, ?_, ?_⟩
      · ext G
        constructor
        · intro hg
          exact mem_image.mpr ⟨_, mem_image_of_mem generated hg, inv G hg⟩
        · intro hg
          obtain ⟨D, hd', rfl⟩ := mem_image.mp hg
          obtain ⟨H, hh, rfl⟩ := mem_image.mp hd'
          rwa [inv H hh]
      · intro D hD
        obtain ⟨G, hg, rfl⟩ := mem_image.mp hD
        rw [inv G hg]
        exact ⟨genDown G, hc.2.1 G hg, (hf G hg).1⟩
      · intro D hD E hE
        obtain ⟨G, hg, rfl⟩ := mem_image.mp hD
        obtain ⟨H, hh, rfl⟩ := mem_image.mp hE
        rw [inv G hg, inv H hh]
        exact hc.2.2 G hg H hh
    · rintro ⟨B, hb, rfl, hv, hchain⟩
      refine ⟨⟨image_nonempty.mpr hb, ?_, ?_⟩, ?_⟩
      · intro G hg
        obtain ⟨D, hD, rfl⟩ := mem_image.mp hg
        exact (hv D hD).2.1
      · intro G hg H hh
        obtain ⟨D, hD, rfl⟩ := mem_image.mp hg
        obtain ⟨E, hE, rfl⟩ := mem_image.mp hh
        exact hchain D hD E hE
      · intro G hg
        obtain ⟨D, hD, rfl⟩ := mem_image.mp hg
        exact ⟨(hv D hD).2.2, facetClutter D⟩
