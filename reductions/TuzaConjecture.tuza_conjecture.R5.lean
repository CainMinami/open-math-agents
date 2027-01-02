import FormalConjectures.Wikipedia.TuzaConjecture
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-
Tuza's conjecture: minimal-counterexample reduction to `Fin n` with `δ(G) ≥ 4`,
every edge in a triangle, and `ν(G) ≥ 2`, splitting off small orders (`n ≤ 6`),
complete graphs (`G = ⊤`), and the open non-complete core (`7 ≤ n`).

Unconditionally proved inside this reduction:
1. Monotonicity and isomorphism invariance of `triangleCoverNumber` (`τ`) and
   `trianglePackingNumber` (`ν`), transporting `{V : Type} [Fintype V]` onto `Fin n`.
2. Triangle-edge pruning: edges not lying in any triangle can be deleted without
   changing `τ` or `ν`.
3. Non-isolated vertex restriction: isolated vertices can be removed without
   changing `τ` or `ν`.
4. Triangle-deletion reduction (`tuza_of_triangle_cover_le_two`): if a triangle `T`
   has at most `2` edges covering every triangle sharing an edge with `T`, then
   deleting `E(T)` reduces `ν` by at least `1` and `τ` by at most `2`.
5. Unconditional discharge of all vertices of degree at most `3` (`δ(G) ≥ 4` in any
   minimal counterexample, which in particular settles all 3-degenerate graphs and
   all graphs on at most `4` vertices).
6. Unconditional proof of Tuza (1981) for `ν(G) ≤ 1` (`τ(G) ≤ 2`).

Hypotheses:
* `H1`: `5 ≤ n ≤ 6` with `δ(G) ≥ 4` and `2 ≤ ν(G)` (proved immediately in `R5.H1`).
* `H2`: Complete graphs `K_n` for all `7 ≤ n` (proved immediately in `R5.H2`).
* `H3`: The open core: `7 ≤ n`, `δ(G) ≥ 4`, every edge in a triangle, `2 ≤ ν(G)`,
  and `G` non-complete.
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R5

open SimpleGraph Finset TuzaConjecture

lemma bddAbove_packing_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} := by
  refine ⟨Fintype.card (Finset V), ?_⟩
  rintro n ⟨T, -, rfl⟩
  calc T.ncard ≤ (Set.univ : Set (Finset V)).ncard := Set.ncard_le_ncard (Set.subset_univ T)
    _ = Fintype.card (Finset V) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

lemma le_trianglePackingNumber_of_packing {V : Type} [Fintype V] (G : SimpleGraph V)
    {T : Set (Finset V)} (hT : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (bddAbove_packing_card G) ⟨T, hT, rfl⟩

lemma exists_max_trianglePacking {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G := by
  have hne : {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}.Nonempty :=
    ⟨0, ∅, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, Set.ncard_empty _⟩
  exact Nat.sSup_mem hne (bddAbove_packing_card G)

lemma triangleCoverNumber_le_of_cover {V : Type} (G : SimpleGraph V)
    {C : Set (Sym2 V)} (hC : IsTriangleCover G C) :
    triangleCoverNumber G ≤ C.ncard :=
  Nat.sInf_le ⟨C, hC, rfl⟩

lemma exists_min_triangleCover {V : Type} (G : SimpleGraph V) :
    ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = triangleCoverNumber G := by
  classical
  have hall : IsTriangleCover G G.edgeSet := by
    refine ⟨Set.Subset.rfl, fun t ht => ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have hadj : G.Adj a b := ht.1 (by simp) (by simp) hab
    refine ⟨s(a, b), hadj, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  have hne : {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}.Nonempty :=
    ⟨G.edgeSet.ncard, G.edgeSet, hall, rfl⟩
  exact Nat.sInf_mem hne

lemma isNClique_three_iff {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : Finset V} :
    G.IsNClique 3 t ↔
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ t = {a, b, c} := by
  constructor
  · intro ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    refine ⟨a, b, c, hab, hac, hbc,
      ht.1 (by simp) (by simp) hab,
      ht.1 (by simp) (by simp) hac,
      ht.1 (by simp) (by simp) hbc, rfl⟩
  · rintro ⟨a, b, c, hab, hac, hbc, hab', hac', hbc', rfl⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab'
      · exact hac'
      · exact hab'.symm
      · exact (hxy rfl).elim
      · exact hbc'
      · exact hac'.symm
      · exact hbc'.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

lemma triangleCoverNumber_le_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    triangleCoverNumber H ≤ triangleCoverNumber G := by
  classical
  obtain ⟨C, hC, hCcard⟩ := exists_min_triangleCover G
  let C' : Set (Sym2 W) := Sym2.map e '' C
  have hC' : IsTriangleCover H C' := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      induction s using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := hC.1 hs
        exact e.map_adj_iff.mpr huv
    · intro t ht
      let t₀ : Finset V := t.image e.symm
      have ht₀ : G.IsNClique 3 t₀ := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          have hxy' : x' ≠ y' := fun h => hxy (congrArg e.symm h)
          exact e.symm.map_adj_iff.mpr (ht.1 hx' hy' hxy')
        · rw [Finset.card_image_of_injective t e.symm.injective, ht.card_eq]
      obtain ⟨s, hsC, hst₀⟩ := hC.2 t₀ ht₀
      refine ⟨Sym2.map e s, ⟨s, hsC, rfl⟩, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have hy' : y ∈ t₀ := hst₀ y hy
      obtain ⟨z, hz, hyz⟩ := Finset.mem_image.mp hy'
      rw [← hyz, e.apply_symm_apply]
      exact hz
  calc triangleCoverNumber H ≤ C'.ncard := triangleCoverNumber_le_of_cover H hC'
    _ ≤ C.ncard := Set.ncard_image_le (Set.toFinite C)
    _ = triangleCoverNumber G := hCcard

lemma trianglePackingNumber_le_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    trianglePackingNumber G ≤ trianglePackingNumber H := by
  classical
  obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking G
  let f : Finset V → Finset W := fun t => t.image e
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    ext x
    constructor <;> intro hx
    · have : e x ∈ f t₂ := h ▸ Finset.mem_image_of_mem e hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      exact e.injective hyx ▸ hy
    · have : e x ∈ f t₁ := h.symm ▸ Finset.mem_image_of_mem e hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      exact e.injective hyx ▸ hy
  have hT' : IsTrianglePacking H (f '' T) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        have hxy' : x' ≠ y' := fun h => hxy (congrArg e h)
        exact e.map_adj_iff.mpr ((hT.1 t ht).1 hx' hy' hxy')
      · rw [Finset.card_image_of_injective t e.injective, (hT.1 t ht).card_eq]
    · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
      have hne' : t₁ ≠ t₂ := fun h => hne (congrArg f h)
      have hinter : ((f t₁ : Set W) ∩ (f t₂ : Set W)) = e '' ((t₁ : Set V) ∩ (t₂ : Set V)) := by
        ext w
        constructor
        · rintro ⟨hw₁, hw₂⟩
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₁)
          obtain ⟨x₂, hx₂, hx₂₁⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₂)
          have hxx : x₂ = x₁ := e.injective hx₂₁
          exact ⟨x₁, ⟨hx₁, hxx ▸ hx₂⟩, rfl⟩
        · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
          exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem e hx₁),
            Finset.mem_coe.mpr (Finset.mem_image_of_mem e hx₂)⟩
      rw [hinter, Set.ncard_image_of_injective _ e.injective]
      exact hT.2 t₁ ht₁ t₂ ht₂ hne'
  calc trianglePackingNumber G = T.ncard := hTcard.symm
    _ = (f '' T).ncard := (Set.ncard_image_of_injective T hf_inj).symm
    _ ≤ trianglePackingNumber H := le_trianglePackingNumber_of_packing H hT'

lemma trianglePackingNumber_mono {V : Type} [Fintype V] {G G' : SimpleGraph V} (hle : G ≤ G') :
    trianglePackingNumber G ≤ trianglePackingNumber G' := by
  obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking G
  have hT' : IsTrianglePacking G' T := by
    refine ⟨fun t ht => ⟨?_, (hT.1 t ht).card_eq⟩, hT.2⟩
    intro x hx y hy hxy
    exact hle ((hT.1 t ht).1 hx hy hxy)
  exact hTcard ▸ le_trianglePackingNumber_of_packing G' hT'

lemma tuza_of_nu_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hν : trianglePackingNumber G ≤ 1) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  classical
  by_cases hcf : G.CliqueFree 3
  · rw [triangleCoverNumber_eq_zero G hcf]
    exact Nat.zero_le _
  · simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hcf
    obtain ⟨t₀, ht₀⟩ := hcf
    have h1le : 1 ≤ trianglePackingNumber G := by
      have hpack1 : IsTrianglePacking G {t₀} :=
        ⟨fun t ht => by rw [Set.mem_singleton_iff.mp ht]; exact ht₀,
         fun t₁ ht₁ t₂ ht₂ hne => (hne ((Set.mem_singleton_iff.mp ht₁).trans
           (Set.mem_singleton_iff.mp ht₂).symm)).elim⟩
      simpa using le_trianglePackingNumber_of_packing G hpack1
    have hν1 : trianglePackingNumber G = 1 := le_antisymm hν h1le
    have hshare : ∀ t₁ t₂ : Finset (Fin n), G.IsNClique 3 t₁ → G.IsNClique 3 t₂ →
        t₁ ≠ t₂ → 2 ≤ ((t₁ : Set (Fin n)) ∩ (t₂ : Set (Fin n))).ncard := by
      intro t₁ t₂ ht₁ ht₂ hne
      by_contra hlt
      have hle1 : ((t₁ : Set (Fin n)) ∩ (t₂ : Set (Fin n))).ncard ≤ 1 := by omega
      have hpack2 : IsTrianglePacking G {t₁, t₂} := by
        refine ⟨?_, ?_⟩
        · intro t ht
          rcases ht with rfl | rfl
          · exact ht₁
          · exact ht₂
        · intro s₁ hs₁ s₂ hs₂ hsne
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
          · exact (hsne rfl).elim
          · exact hle1
          · rw [Set.inter_comm]; exact hle1
          · exact (hsne rfl).elim
      have h2le := le_trianglePackingNumber_of_packing G hpack2
      rw [Set.ncard_pair hne, hν1] at h2le
      omega
    obtain ⟨a, b, c, hab, hac, hbc, hab', hac', hbc', rfl⟩ := isNClique_three_iff.mp ht₀
    by_cases hcov1 : IsTriangleCover G {s(a, b), s(a, c)}
    · have hle2 : triangleCoverNumber G ≤ ({s(a, b), s(a, c)} : Set (Sym2 (Fin n))).ncard :=
        triangleCoverNumber_le_of_cover G hcov1
      have hcard2 : ({s(a, b), s(a, c)} : Set (Sym2 (Fin n))).ncard ≤ 2 := by
        calc ({s(a, b), s(a, c)} : Set (Sym2 (Fin n))).ncard
            ≤ ({s(a, b)} : Set (Sym2 (Fin n))).ncard + ({s(a, c)} : Set (Sym2 (Fin n))).ncard :=
              Set.ncard_union_le _ _
          _ = 2 := by simp
      omega
    · have hsub1 : ({s(a, b), s(a, c)} : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
        intro e he
        rcases he with rfl | rfl
        · exact hab'
        · exact hac'
      have hex : ∃ t : Finset (Fin n), G.IsNClique 3 t ∧ ¬ (a ∈ t ∧ b ∈ t) ∧ ¬ (a ∈ t ∧ c ∈ t) := by
        by_contra hall
        push Not at hall
        apply hcov1
        refine ⟨hsub1, fun t ht => ?_⟩
        by_cases h1 : a ∈ t ∧ b ∈ t
        · refine ⟨s(a, b), Or.inl rfl, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact h1.1
          · exact h1.2
        · have h2 := hall t ht (fun ha hb => h1 ⟨ha, hb⟩)
          refine ⟨s(a, c), Or.inr rfl, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact h2.1
          · exact h2.2
      obtain ⟨t₁, ht₁, hnab, hnac⟩ := hex
      have ht₁_ne : t₁ ≠ {a, b, c} := by
        intro h
        subst h
        exact hnab ⟨by simp, by simp⟩
      have hge2 := hshare {a, b, c} t₁ ht₀ ht₁ ht₁_ne.symm
      have hbc_t₁ : b ∈ t₁ ∧ c ∈ t₁ := by
        have hsub : ((({a, b, c} : Finset (Fin n)) : Set (Fin n)) ∩ (t₁ : Set (Fin n))) =
            ((({a, b, c} ∩ t₁ : Finset (Fin n)) : Set (Fin n))) := by simp
        rw [hsub, Set.ncard_coe_finset] at hge2
        by_cases ha : a ∈ t₁
        · have hb : b ∉ t₁ := fun hb => hnab ⟨ha, hb⟩
          have hc : c ∉ t₁ := fun hc => hnac ⟨ha, hc⟩
          have hle : ({a, b, c} ∩ t₁).card ≤ ({a} : Finset (Fin n)).card := by
            refine Finset.card_le_card fun x hx => ?_
            have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
            rcases hx1 with rfl | rfl | rfl
            · rfl
            · exact (hb hx2).elim
            · exact (hc hx2).elim
          simp at hle
          omega
        · have hsub' : ({a, b, c} ∩ t₁) ⊆ {b, c} := by
            intro x hx
            have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
            rcases hx1 with rfl | rfl | rfl
            · exact (ha hx2).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          have heq : ({a, b, c} ∩ t₁) = {b, c} := by
            refine Finset.eq_of_subset_of_card_le hsub' ?_
            rw [Finset.card_pair hbc]
            exact hge2
          have hb : b ∈ {a, b, c} ∩ t₁ := heq.symm ▸ by simp
          have hc : c ∈ {a, b, c} ∩ t₁ := heq.symm ▸ by simp
          exact ⟨(Finset.mem_inter.mp hb).2, (Finset.mem_inter.mp hc).2⟩
      have hd_ex : ∃ d ∈ t₁, d ≠ b ∧ d ≠ c := by
        have hlt : ({b, c} : Finset (Fin n)).card < t₁.card := by
          rw [Finset.card_pair hbc, ht₁.card_eq]
          omega
        obtain ⟨d, hd₁, hd₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd₂
        exact ⟨d, hd₁, hd₂.1, hd₂.2⟩
      obtain ⟨d, hdt₁, hdb, hdc⟩ := hd_ex
      have hda : d ≠ a := by
        intro rfl
        exact hnab ⟨hdt₁, hbc_t₁.1⟩
      have ht₁_eq : t₁ = {b, c, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hbc_t₁.1
          · exact hbc_t₁.2
          · exact hdt₁
        · rw [ht₁.card_eq, Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]),
            Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
      let C : Set (Sym2 (Fin n)) := ({s(b, c), s(a, d)} : Set (Sym2 (Fin n))) ∩ G.edgeSet
      have hC_cov : IsTriangleCover G C := by
        refine ⟨Set.inter_subset_right, fun t ht => ?_⟩
        by_cases hbc_t : b ∈ t ∧ c ∈ t
        · refine ⟨s(b, c), ⟨Or.inl rfl, hbc'⟩, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hbc_t.1
          · exact hbc_t.2
        · have ht_ne0 : t ≠ {a, b, c} := fun h => hbc_t (h ▸ ⟨by simp, by simp⟩)
          have ht_ne1 : t ≠ t₁ := fun h => hbc_t (h ▸ hbc_t₁)
          have h0 := hshare {a, b, c} t ht₀ ht ht_ne0.symm
          have h1 := hshare t₁ t ht₁ ht ht_ne1.symm
          have ha_t : a ∈ t := by
            by_contra ha
            have hsub0 : ({a, b, c} ∩ t : Finset (Fin n)) ⊆ {b, c} := by
              intro x hx
              have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
              rcases hx1 with rfl | rfl | rfl
              · exact (ha hx2).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hsub_eq : ((({a, b, c} : Finset (Fin n)) : Set (Fin n)) ∩ (t : Set (Fin n))) =
                ((({a, b, c} ∩ t : Finset (Fin n)) : Set (Fin n))) := by simp
            rw [hsub_eq, Set.ncard_coe_finset] at h0
            have heq : {a, b, c} ∩ t = {b, c} :=
              Finset.eq_of_subset_of_card_le hsub0 (by rw [Finset.card_pair hbc]; exact h0)
            have hb_mem : b ∈ ({a, b, c} ∩ t : Finset (Fin n)) := heq.symm ▸ by simp
            have hc_mem : c ∈ ({a, b, c} ∩ t : Finset (Fin n)) := heq.symm ▸ by simp
            exact hbc_t ⟨(Finset.mem_inter.mp hb_mem).2, (Finset.mem_inter.mp hc_mem).2⟩
          have hd_t : d ∈ t := by
            by_contra hd
            rw [ht₁_eq] at h1
            have hsub1' : ({b, c, d} ∩ t : Finset (Fin n)) ⊆ {b, c} := by
              intro x hx
              have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 ⊢
              rcases hx1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hd hx2).elim
            have hsub_eq : ((({b, c, d} : Finset (Fin n)) : Set (Fin n)) ∩ (t : Set (Fin n))) =
                ((({b, c, d} ∩ t : Finset (Fin n)) : Set (Fin n))) := by simp
            rw [hsub_eq, Set.ncard_coe_finset] at h1
            have heq : {b, c, d} ∩ t = {b, c} :=
              Finset.eq_of_subset_of_card_le hsub1' (by rw [Finset.card_pair hbc]; exact h1)
            have hb_mem : b ∈ ({b, c, d} ∩ t : Finset (Fin n)) := heq.symm ▸ by simp
            have hc_mem : c ∈ ({b, c, d} ∩ t : Finset (Fin n)) := heq.symm ▸ by simp
            exact hbc_t ⟨(Finset.mem_inter.mp hb_mem).2, (Finset.mem_inter.mp hc_mem).2⟩
          have had' : G.Adj a d := ht.1 ha_t hd_t hda.symm
          refine ⟨s(a, d), ⟨Or.inr rfl, had'⟩, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact ha_t
          · exact hd_t
      have hC_card : C.ncard ≤ 2 := by
        calc C.ncard ≤ ({s(b, c), s(a, d)} : Set (Sym2 (Fin n))).ncard :=
              Set.ncard_le_ncard Set.inter_subset_left
          _ ≤ ({s(b, c)} : Set (Sym2 (Fin n))).ncard + ({s(a, d)} : Set (Sym2 (Fin n))).ncard :=
              Set.ncard_union_le _ _
          _ = 2 := by simp
      have hτ := triangleCoverNumber_le_of_cover G hC_cov
      omega

lemma tuza_of_triangle_cover_le_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (hT : G.IsNClique 3 T)
    (E₀ : Set (Sym2 (Fin n))) (hE₀_sub : E₀ ⊆ G.edgeSet) (hE₀_card : E₀.ncard ≤ 2)
    (hE₀_hit : ∀ t : Finset (Fin n), G.IsNClique 3 t →
      2 ≤ ((t : Set (Fin n)) ∩ (T : Set (Fin n))).ncard →
      ∃ e ∈ E₀, ∀ x ∈ e, x ∈ t)
    (hih : ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card →
      triangleCoverNumber G' ≤ 2 * trianglePackingNumber G') :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  classical
  let delSet : Set (Sym2 (Fin n)) := {e | ∀ x ∈ e, x ∈ T}
  let G' : SimpleGraph (Fin n) := G.deleteEdges delSet
  have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hlt : G'.edgeFinset.card < G.edgeFinset.card := by
    obtain ⟨a, b, c, hab, _, _, hab', _, _, rfl⟩ := isNClique_three_iff.mp hT
    refine Finset.card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hG'_le he
    · have hab_in : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab'
      have hab_in' := hsub hab_in
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hab_in'
      apply hab_in'.2
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  have hih' := hih G' hlt
  have hν_le : trianglePackingNumber G' + 1 ≤ trianglePackingNumber G := by
    obtain ⟨P', hP', hP'card⟩ := exists_max_trianglePacking G'
    have hT_not : T ∉ P' := by
      intro hmem
      obtain ⟨a, b, c, hab, _, _, _, _, _, rfl⟩ := isNClique_three_iff.mp hT
      have hadj' : G'.Adj a b := (hP'.1 _ hmem).1 (by simp) (by simp) hab
      rw [SimpleGraph.deleteEdges_adj] at hadj'
      apply hadj'.2
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    have hdisj : ∀ t ∈ P', ((t : Set (Fin n)) ∩ (T : Set (Fin n))).ncard ≤ 1 := by
      intro t ht
      by_contra hgt
      have hge2 : 1 < (t ∩ T : Finset (Fin n)).card := by
        have hEq : ((t : Set (Fin n)) ∩ (T : Set (Fin n))) = ((t ∩ T : Finset (Fin n)) : Set (Fin n)) := by
          simp
        rw [hEq, Set.ncard_coe_finset] at hgt
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hge2
      have ⟨hxt, hxT⟩ := Finset.mem_inter.mp hx
      have ⟨hyt, hyT⟩ := Finset.mem_inter.mp hy
      have hadj' : G'.Adj x y := (hP'.1 t ht).1 hxt hyt hxy
      rw [SimpleGraph.deleteEdges_adj] at hadj'
      apply hadj'.2
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hxT
      · exact hyT
    have hpack : IsTrianglePacking G (insert T P') := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases ht with rfl | ht'
        · exact hT
        · exact ⟨fun x hx y hy hxy => hG'_le ((hP'.1 t ht').1 hx hy hxy), (hP'.1 t ht').card_eq⟩
      · intro t₁ ht₁ t₂ ht₂ hne
        rcases ht₁ with rfl | ht₁' <;> rcases ht₂ with rfl | ht₂'
        · exact (hne rfl).elim
        · rw [Set.inter_comm]; exact hdisj t₂ ht₂'
        · exact hdisj t₁ ht₁'
        · exact hP'.2 t₁ ht₁' t₂ ht₂' hne
    have hle := le_trianglePackingNumber_of_packing G hpack
    rw [Set.ncard_insert_of_notMem hT_not (Set.toFinite P'), hP'card] at hle
    exact hle
  have hτ_le : triangleCoverNumber G ≤ triangleCoverNumber G' + 2 := by
    obtain ⟨C', hC', hC'card⟩ := exists_min_triangleCover G'
    have hcov : IsTriangleCover G (C' ∪ E₀) := by
      refine ⟨Set.union_subset (hC'.1.trans (SimpleGraph.edgeSet_mono hG'_le)) hE₀_sub, ?_⟩
      intro t ht
      by_cases h2 : 2 ≤ ((t : Set (Fin n)) ∩ (T : Set (Fin n))).ncard
      · obtain ⟨e, he, het⟩ := hE₀_hit t ht h2
        exact ⟨e, Or.inr he, het⟩
      · have ht' : G'.IsNClique 3 t := by
          refine ⟨?_, ht.card_eq⟩
          intro x hx y hy hxy
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨ht.1 hx hy hxy, fun hdel => ?_⟩
          have hxT : x ∈ T := hdel x (Sym2.mem_mk_left x y)
          have hyT : y ∈ T := hdel y (Sym2.mem_mk_right x y)
          have hpair : ({x, y} : Finset (Fin n)) ⊆ t ∩ T := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hx, hxT⟩
            · exact Finset.mem_inter.mpr ⟨hy, hyT⟩
          have hcard2 : 2 ≤ ((t : Set (Fin n)) ∩ (T : Set (Fin n))).ncard := by
            have hEq : ((t : Set (Fin n)) ∩ (T : Set (Fin n))) =
                ((t ∩ T : Finset (Fin n)) : Set (Fin n)) := by simp
            rw [hEq, Set.ncard_coe_finset]
            calc 2 = ({x, y} : Finset (Fin n)).card := (Finset.card_pair hxy).symm
              _ ≤ (t ∩ T).card := Finset.card_le_card hpair
          exact h2 hcard2
        obtain ⟨e, he, het⟩ := hC'.2 t ht'
        exact ⟨e, Or.inl he, het⟩
    calc triangleCoverNumber G ≤ (C' ∪ E₀).ncard := triangleCoverNumber_le_of_cover G hcov
      _ ≤ C'.ncard + E₀.ncard := Set.ncard_union_le C' E₀
      _ ≤ triangleCoverNumber G' + 2 := by omega
  omega

/-- Hypothesis 1: Tuza's conjecture for `5 ≤ n ≤ 6` with minimum degree at least `4`
and `2 ≤ ν(G)`. Proved immediately in `R5.H1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    5 ≤ n → n ≤ 6 →
    (∀ v : Fin n, 4 ≤ G.degree v) →
    2 ≤ trianglePackingNumber G →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Hypothesis 2: Tuza's conjecture for complete graphs `K_n` with `7 ≤ n`.
Proved immediately in `R5.H2`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    7 ≤ n →
    (∀ u v : Fin n, u ≠ v → G.Adj u v) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- Hypothesis 3 (open core): Tuza's conjecture for non-complete graphs on `Fin n` with
`7 ≤ n`, minimum degree at least `4`, every edge lying in a triangle, and `2 ≤ ν(G)`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    7 ≤ n →
    (∀ v : Fin n, 4 ≤ G.degree v) →
    (∀ u v : Fin n, G.Adj u v → ∃ w : Fin n, G.Adj u w ∧ G.Adj v w) →
    2 ≤ trianglePackingNumber G →
    (∃ u v : Fin n, u ≠ v ∧ ¬ G.Adj u v) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → H3 → type_of% @TuzaConjecture.tuza_conjecture := by
  intro h1 h2 h3
  have hfin : ∀ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card + n = k →
      triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n G _ hk
      classical
      by_cases hν1 : trianglePackingNumber G ≤ 1
      · exact tuza_of_nu_le_one G hν1
      have hν2 : 2 ≤ trianglePackingNumber G := by omega
      -- Step 1: eliminate isolated vertices
      by_cases hiso : ∃ v : Fin n, G.degree v = 0
      · obtain ⟨v₀, hv₀⟩ := hiso
        let S : Set (Fin n) := {v | v ≠ v₀}
        let m := Fintype.card S
        let eS : S ≃ Fin m := Fintype.equivFin S
        let G' : SimpleGraph (Fin m) := G.comap (fun i => (eS.symm i).1)
        have hlt_m : m < n := by
          have : Fintype.card S < Fintype.card (Fin n) :=
            Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
              (fun hsurj => by obtain ⟨⟨x, hx⟩, hxeq⟩ := hsurj v₀; exact hx hxeq)
          simpa [m] using this
        have hedge_le : G'.edgeFinset.card ≤ G.edgeFinset.card := by
          let f : Sym2 (Fin m) → Sym2 (Fin n) := Sym2.map fun i => (eS.symm i).1
          have hf_inj : Function.Injective f :=
            Sym2.map.injective (Subtype.val_injective.comp eS.symm.injective)
          calc G'.edgeFinset.card = (G'.edgeFinset.image f).card :=
                (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ G.edgeFinset.card := by
                refine Finset.card_le_card fun e he => ?_
                obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
                induction e' using Sym2.ind with
                | _ i j =>
                  rw [SimpleGraph.mem_edgeFinset] at he' ⊢
                  exact he'
        have hih' := ih (G'.edgeFinset.card + m) (by omega) m G' rfl
        have hτ_le : triangleCoverNumber G ≤ triangleCoverNumber G' := by
          obtain ⟨C', hC', hC'card⟩ := exists_min_triangleCover G'
          let f : Sym2 (Fin m) → Sym2 (Fin n) := Sym2.map fun i => (eS.symm i).1
          have hcov : IsTriangleCover G (f '' C') := by
            refine ⟨?_, ?_⟩
            · rintro _ ⟨s, hs, rfl⟩
              induction s using Sym2.ind with
              | _ i j => exact hC'.1 hs
            · intro t ht
              have hv₀_not : v₀ ∉ t := by
                intro hmem
                obtain ⟨a, b, c, hab, hac, hbc, hab', hac', hbc', ht_eq⟩ :=
                  isNClique_three_iff.mp ht
                rw [ht_eq] at hmem
                have hpos : 0 < G.degree v₀ := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with rfl | rfl | rfl
                  · exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset v₀ b).mpr hab'⟩
                  · exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset v₀ a).mpr hab'.symm⟩
                  · exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset v₀ a).mpr hac'.symm⟩
                omega
              let t' : Finset (Fin m) :=
                t.attach.image fun x => eS ⟨x.1, fun h => hv₀_not (h ▸ x.2)⟩
              have ht' : G'.IsNClique 3 t' := by
                refine ⟨?_, ?_⟩
                · intro i hi j hj hij
                  obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
                  obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
                  have hxy : x ≠ y := fun h => hij (by congr 1; exact Subtype.ext h)
                  change G.Adj (((eS.symm (eS ⟨x, _⟩)).1)) (((eS.symm (eS ⟨y, _⟩)).1))
                  simpa using ht.1 hx hy hxy
                · rw [Finset.card_image_of_injective, Finset.card_attach, ht.card_eq]
                  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
                  have h1 := congrArg (fun i => (eS.symm i).1) hxy
                  simp only [Equiv.symm_apply_apply] at h1
                  exact Subtype.ext h1
              obtain ⟨s, hsC', hst'⟩ := hC'.2 t' ht'
              refine ⟨f s, ⟨s, hsC', rfl⟩, fun x hx => ?_⟩
              obtain ⟨i, hi, rfl⟩ := Sym2.mem_map.mp hx
              obtain ⟨⟨y, hy⟩, _, hyi⟩ := Finset.mem_image.mp (hst' i hi)
              have : ((eS.symm i).1) = y := by rw [← hyi]; simp
              exact this ▸ hy
          calc triangleCoverNumber G ≤ (f '' C').ncard := triangleCoverNumber_le_of_cover G hcov
            _ ≤ C'.ncard := Set.ncard_image_le (Set.toFinite C')
            _ = triangleCoverNumber G' := hC'card
        have hν_le : trianglePackingNumber G' ≤ trianglePackingNumber G := by
          obtain ⟨P', hP', hP'card⟩ := exists_max_trianglePacking G'
          let emb : Fin m ↪ Fin n :=
            ⟨fun i => (eS.symm i).1, Subtype.val_injective.comp eS.symm.injective⟩
          let g : Finset (Fin m) → Finset (Fin n) := fun t => t.image emb
          have hg_inj : Function.Injective g := by
            intro t₁ t₂ h
            ext i
            constructor <;> intro hi
            · have : emb i ∈ g t₂ := h ▸ Finset.mem_image_of_mem emb hi
              obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this
              exact emb.injective hji ▸ hj
            · have : emb i ∈ g t₁ := h.symm ▸ Finset.mem_image_of_mem emb hi
              obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this
              exact emb.injective hji ▸ hj
          have hpack : IsTrianglePacking G (g '' P') := by
            refine ⟨?_, ?_⟩
            · rintro _ ⟨t, ht, rfl⟩
              refine ⟨?_, ?_⟩
              · intro x hx y hy hxy
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
                have hij : i ≠ j := fun h => hxy (congrArg emb h)
                exact (hP'.1 t ht).1 hi hj hij
              · rw [Finset.card_image_of_injective t emb.injective, (hP'.1 t ht).card_eq]
            · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
              have hne' : t₁ ≠ t₂ := fun h => hne (congrArg g h)
              have hinter : ((g t₁ : Set (Fin n)) ∩ (g t₂ : Set (Fin n))) =
                  emb '' ((t₁ : Set (Fin m)) ∩ (t₂ : Set (Fin m))) := by
                ext x
                constructor
                · rintro ⟨hx₁, hx₂⟩
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₁)
                  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₂)
                  exact ⟨i, ⟨hi, emb.injective hji ▸ hj⟩, rfl⟩
                · rintro ⟨i, ⟨hi₁, hi₂⟩, rfl⟩
                  exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem emb hi₁),
                    Finset.mem_coe.mpr (Finset.mem_image_of_mem emb hi₂)⟩
              rw [hinter, Set.ncard_image_of_injective _ emb.injective]
              exact hP'.2 t₁ ht₁ t₂ ht₂ hne'
          calc trianglePackingNumber G' = P'.ncard := hP'card.symm
            _ = (g '' P').ncard := (Set.ncard_image_of_injective P' hg_inj).symm
            _ ≤ trianglePackingNumber G := le_trianglePackingNumber_of_packing G hpack
        omega
      -- Step 2: prune edges not belonging to any triangle
      by_cases htri : ∀ u v : Fin n, G.Adj u v → ∃ w : Fin n, G.Adj u w ∧ G.Adj v w
      · -- Step 3: eliminate any vertex of degree ≤ 3
        by_cases hdeg4 : ∀ v : Fin n, 4 ≤ G.degree v
        · -- Now n ≥ 5 automatically (since ν ≥ 2 implies n > 0 and deg ≥ 4 implies n ≥ 5)
          have hn5 : 5 ≤ n := by
            have hne : Nonempty (Fin n) := by
              by_contra h
              rw [not_nonempty_iff] at h
              have h0 : G.CliqueFree 3 := fun t ht => by
                obtain ⟨a, _, _, _, _, _, _, _, _, _⟩ := isNClique_three_iff.mp ht
                exact (IsEmpty.false a).elim
              have : trianglePackingNumber G = 0 := by
                obtain ⟨T, hT, hTcard⟩ := exists_max_trianglePacking G
                have hTe : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht => h0 t (hT.1 t ht)
                rw [← hTcard, hTe, Set.ncard_empty]
              omega
            obtain ⟨v₀⟩ := hne
            have h4 := hdeg4 v₀
            have hlt := G.degree_lt_card_verts v₀
            rw [Fintype.card_fin] at hlt
            omega
          by_cases hn6 : n ≤ 6
          · exact h1 n G hn5 hn6 hdeg4 hν2
          · have hn7 : 7 ≤ n := by omega
            by_cases hcomp : ∀ u v : Fin n, u ≠ v → G.Adj u v
            · exact h2 n G hn7 hcomp
            · push Not at hcomp
              exact h3 n G hn7 hdeg4 htri hν2 hcomp
        · push Not at hdeg4
          obtain ⟨v, hv_lt⟩ := hdeg4
          have hv_pos : 0 < G.degree v := by
            by_contra h0
            exact hiso ⟨v, by omega⟩
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hv_pos
          have hva : G.Adj v a := (G.mem_neighborFinset v a).mp ha
          obtain ⟨b, hvb, hab⟩ := htri v a hva
          let T : Finset (Fin n) := {v, a, b}
          have hT : G.IsNClique 3 T :=
            isNClique_three_iff.mpr ⟨v, a, b, hva.ne, hvb.ne, hab.ne, hva, hvb, hab, rfl⟩
          by_cases hex3 : ∃ c : Fin n, G.Adj v c ∧ c ≠ a ∧ c ≠ b
          · obtain ⟨c, hvc, hca, hcb⟩ := hex3
            have hnbr_eq : G.neighborFinset v = {a, b, c} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact (G.mem_neighborFinset v x).mpr hva
                · exact (G.mem_neighborFinset v x).mpr hvb
                · exact (G.mem_neighborFinset v x).mpr hvc
              · rw [show (G.neighborFinset v).card = G.degree v from rfl,
                  Finset.card_insert_of_notMem (by simp [hab.ne, hca.symm]),
                  Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
                omega
            refine tuza_of_triangle_cover_le_two G T hT {s(a, b), s(v, c)} ?_ ?_ ?_
              (fun G' _ hlt' => ih (G'.edgeFinset.card + n) (by omega) n G' rfl)
            · intro e he
              rcases he with rfl | rfl
              · exact hab
              · exact hvc
            · calc ({s(a, b), s(v, c)} : Set (Sym2 (Fin n))).ncard
                  ≤ ({s(a, b)} : Set (Sym2 (Fin n))).ncard +
                      ({s(v, c)} : Set (Sym2 (Fin n))).ncard := Set.ncard_union_le _ _
                _ = 2 := by simp
            · intro t ht h2
              by_cases hab_t : a ∈ t ∧ b ∈ t
              · refine ⟨s(a, b), Or.inl rfl, fun x hx => ?_⟩
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact hab_t.1
                · exact hab_t.2
              · have hv_t : v ∈ t := by
                  by_contra hv_not
                  have hsub : (t ∩ T : Finset (Fin n)) ⊆ {a, b} := by
                    intro x hx
                    have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
                    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
                    rcases hx2 with rfl | rfl | rfl
                    · exact (hv_not hx1).elim
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  have hEq : ((t : Set (Fin n)) ∩ (T : Set (Fin n))) =
                      ((t ∩ T : Finset (Fin n)) : Set (Fin n)) := by simp
                  rw [hEq, Set.ncard_coe_finset] at h2
                  have heq : t ∩ T = {a, b} :=
                    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab.ne]; exact h2)
                  have ha_mem : a ∈ (t ∩ T : Finset (Fin n)) := heq.symm ▸ by simp
                  have hb_mem : b ∈ (t ∩ T : Finset (Fin n)) := heq.symm ▸ by simp
                  exact hab_t ⟨(Finset.mem_inter.mp ha_mem).1, (Finset.mem_inter.mp hb_mem).1⟩
                have hne_sub : ∃ x ∈ t, x ≠ v ∧ x ≠ a ∧ x ≠ b := by
                  by_contra hall
                  push Not at hall
                  have hsub : t ⊆ {v, a, b} := fun x hx => by
                    by_cases h1 : x = v
                    · simp [h1]
                    · by_cases h2' : x = a
                      · simp [h2']
                      · have h3' : x = b := hall x hx h1 h2'
                        simp [h3']
                  have heq : t = {v, a, b} :=
                    Finset.eq_of_subset_of_card_le hsub (by rw [ht.card_eq, ← hT.card_eq])
                  exact hab_t (heq ▸ ⟨by simp, by simp⟩)
                obtain ⟨x, hxt, hxv, hxa, hxb⟩ := hne_sub
                have hx_adj : G.Adj v x := ht.1 hv_t hxt hxv.symm
                have hx_in : x ∈ ({a, b, c} : Finset (Fin n)) := by
                  rw [← hnbr_eq]
                  exact (G.mem_neighborFinset v x).mpr hx_adj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
                have hxc : x = c := by
                  rcases hx_in with rfl | rfl | rfl
                  · exact (hxa rfl).elim
                  · exact (hxb rfl).elim
                  · rfl
                refine ⟨s(v, c), Or.inr rfl, fun y hy => ?_⟩
                rcases Sym2.mem_iff.mp hy with rfl | rfl
                · exact hv_t
                · exact hxc ▸ hxt
          · push Not at hex3
            refine tuza_of_triangle_cover_le_two G T hT {s(a, b)} ?_ ?_ ?_
              (fun G' _ hlt' => ih (G'.edgeFinset.card + n) (by omega) n G' rfl)
            · intro e he
              rw [Set.mem_singleton_iff.mp he]
              exact hab
            · simp
            · intro t ht h2
              by_cases hab_t : a ∈ t ∧ b ∈ t
              · refine ⟨s(a, b), Set.mem_singleton _, fun x hx => ?_⟩
                rcases Sym2.mem_iff.mp hx with rfl | rfl
                · exact hab_t.1
                · exact hab_t.2
              · exfalso
                have hv_t : v ∈ t := by
                  by_contra hv_not
                  have hsub : (t ∩ T : Finset (Fin n)) ⊆ {a, b} := by
                    intro x hx
                    have ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
                    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx2 ⊢
                    rcases hx2 with rfl | rfl | rfl
                    · exact (hv_not hx1).elim
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  have hEq : ((t : Set (Fin n)) ∩ (T : Set (Fin n))) =
                      ((t ∩ T : Finset (Fin n)) : Set (Fin n)) := by simp
                  rw [hEq, Set.ncard_coe_finset] at h2
                  have heq : t ∩ T = {a, b} :=
                    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab.ne]; exact h2)
                  have ha_mem : a ∈ (t ∩ T : Finset (Fin n)) := heq.symm ▸ by simp
                  have hb_mem : b ∈ (t ∩ T : Finset (Fin n)) := heq.symm ▸ by simp
                  exact hab_t ⟨(Finset.mem_inter.mp ha_mem).1, (Finset.mem_inter.mp hb_mem).1⟩
                have hsub : t ⊆ {v, a, b} := fun x hx => by
                  by_cases hxv : x = v
                  · simp [hxv]
                  · have hvx : G.Adj v x := ht.1 hv_t hx (Ne.symm hxv)
                    by_cases hxa : x = a
                    · simp [hxa]
                    · have hxb : x = b := hex3 x hvx hxa
                      simp [hxb]
                have heq : t = {v, a, b} :=
                  Finset.eq_of_subset_of_card_le hsub (by rw [ht.card_eq, ← hT.card_eq])
                exact hab_t (heq ▸ ⟨by simp, by simp⟩)
      · push Not at htri
        obtain ⟨u, v, huv, hnotri⟩ := htri
        let G' : SimpleGraph (Fin n) := G.deleteEdges {s(u, v)}
        have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
        have hlt : G'.edgeFinset.card < G.edgeFinset.card := by
          refine Finset.card_lt_card ⟨fun e he => ?_, fun hsub => ?_⟩
          · rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono hG'_le he
          · have hmem := hsub (SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ G.edgeSet from huv))
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
            exact hmem.2 rfl
        have hih' := ih (G'.edgeFinset.card + n) (by omega) n G' rfl
        have hτ_le : triangleCoverNumber G ≤ triangleCoverNumber G' := by
          obtain ⟨C', hC', hC'card⟩ := exists_min_triangleCover G'
          have hcov : IsTriangleCover G C' := by
            refine ⟨hC'.1.trans (SimpleGraph.edgeSet_mono hG'_le), fun t ht => ?_⟩
            have ht' : G'.IsNClique 3 t := by
              refine ⟨?_, ht.card_eq⟩
              intro x hx y hy hxy
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨ht.1 hx hy hxy, fun heq => ?_⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
              have huv_t : u ∈ t ∧ v ∈ t := by
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hx, hy⟩
                · exact ⟨hy, hx⟩
              have hlt2 : ({u, v} : Finset (Fin n)).card < t.card := by
                rw [Finset.card_pair huv.ne, ht.card_eq]; omega
              obtain ⟨w, hwt, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
              exact hnotri w (ht.1 huv_t.1 hwt (Ne.symm hwnot.1))
                (ht.1 huv_t.2 hwt (Ne.symm hwnot.2))
            exact hC'.2 t ht'
          exact (triangleCoverNumber_le_of_cover G hcov).trans hC'card.le
        have hν_le : trianglePackingNumber G' ≤ trianglePackingNumber G :=
          trianglePackingNumber_mono hG'_le
        omega
  intro V _ G
  classical
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  calc triangleCoverNumber G ≤ triangleCoverNumber G' := triangleCoverNumber_le_of_iso iso.symm
    _ ≤ 2 * trianglePackingNumber G' := hfin (G'.edgeFinset.card + n) n G' rfl
    _ ≤ 2 * trianglePackingNumber G := Nat.mul_le_mul_left 2 (trianglePackingNumber_le_of_iso iso.symm)

end OMA.R_TuzaConjecture_tuza_conjecture_R5
