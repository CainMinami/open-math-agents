import OMAStatements.S_mo_407752_c2
import Mathlib

namespace OMA.P407752
open SimpleGraph OMA.S_mo_407752_c2

lemma edist_hom_le {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (u v : V) :
    H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases h : G.Reachable u v
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
    rw [← hp, ← p.length_map f]
    exact SimpleGraph.edist_le _
  · rw [edist_eq_top_of_not_reachable h]; exact le_top

lemma edist_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u v : V) :
    H.edist (f u) (f v) = G.edist u v := by
  apply le_antisymm (edist_hom_le f.toHom u v)
  have h := edist_hom_le f.symm.toHom (f u) (f v)
  simpa using h

lemma eccent_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u : V) :
    H.eccent (f u) = G.eccent u := by
  show (⨆ w, H.edist (f u) w) = ⨆ v, G.edist u v
  exact (f.toEquiv.iSup_congr (fun v => edist_iso f u v)).symm

lemma eccent_iso' {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (w : W) :
    H.eccent w = G.eccent (f.symm w) := by
  have := eccent_iso f (f.symm w)
  rwa [RelIso.apply_symm_apply] at this

lemma ediam_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    H.ediam = G.ediam := by
  show (⨆ w, H.eccent w) = ⨆ v, G.eccent v
  exact (f.toEquiv.iSup_congr (fun v => eccent_iso f v)).symm

lemma card_nbr_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (u : V) :
    Nat.card (H.neighborSet (f u)) = Nat.card (G.neighborSet u) :=
  (Nat.card_congr (f.mapNeighborSet u)).symm

lemma inClass_iso {k : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (h : InClass k G) : InClass k H := by
  refine ⟨fun w => ?_, fun u v => ?_⟩
  · obtain ⟨v, rfl⟩ := f.surjective w
    rw [card_nbr_iso]
    exact h.1 v
  · obtain ⟨g, hg⟩ := h.2 (f.symm u) (f.symm v)
    refine ⟨(f.symm.trans g).trans f, ?_⟩
    simp [hg]

section orbit
variable {n k : ℕ} (o : Fin n) (s : Fin k → Equiv.Perm (Fin n))

lemma og_adj_map (p : Equiv.Perm (Fin n)) (hp : p ∈ Subgroup.closure (Set.range s)) (x y : Fin n)
    (h : (orbitGraph o s).Adj x y) : (orbitGraph o s).Adj (p x) (p y) := by
  simp only [orbitGraph, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, h⟩ := h
  refine ⟨fun e => hne (p.injective e), ?_⟩
  rcases h with ⟨q, hq, i, h1, h2⟩ | ⟨q, hq, i, h1, h2⟩
  · exact Or.inl ⟨p * q, mul_mem hp hq, i, by simp [Equiv.Perm.mul_apply, h1],
      by simp [Equiv.Perm.mul_apply, h2]⟩
  · exact Or.inr ⟨p * q, mul_mem hp hq, i, by simp [Equiv.Perm.mul_apply, h1],
      by simp [Equiv.Perm.mul_apply, h2]⟩

def ogAut (p : Equiv.Perm (Fin n)) (hp : p ∈ Subgroup.closure (Set.range s)) :
    orbitGraph o s ≃g orbitGraph o s :=
  { toEquiv := p
    map_rel_iff' := by
      intro a b
      constructor
      · intro h
        have := og_adj_map o s p⁻¹ (inv_mem hp) _ _ h
        simpa using this
      · exact og_adj_map o s p hp a b }

lemma og_mem_orbit_of_adj (x y : Fin n) (h : (orbitGraph o s).Adj x y) :
    ∃ p ∈ Subgroup.closure (Set.range s), p o = x := by
  simp only [orbitGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨q, hq, i, h1, h2⟩ | ⟨q, hq, i, h1, h2⟩
  · exact ⟨q, hq, h1⟩
  · exact ⟨q * s i, mul_mem hq (Subgroup.subset_closure ⟨i, rfl⟩),
      by simp [Equiv.Perm.mul_apply, h2]⟩

lemma og_mem_orbit_of_reach (v : Fin n) (h : (orbitGraph o s).Reachable o v) :
    ∃ p ∈ Subgroup.closure (Set.range s), p o = v := by
  by_cases hov : o = v
  · exact ⟨1, one_mem _, by simp [hov]⟩
  · obtain ⟨w⟩ := h.symm
    cases w with
    | nil => exact absurd rfl hov
    | cons ha _ => exact og_mem_orbit_of_adj o s _ _ ha

lemma og_props (D : ℕ) (hC : Candidate D o s) :
    InClass k (orbitGraph o s) ∧ (orbitGraph o s).Connected ∧
      (orbitGraph o s).ediam = (orbitGraph o s).eccent o := by
  have : Nonempty (Fin n) := ⟨o⟩
  have hr : ∀ v, (orbitGraph o s).Reachable o v := by
    intro v
    apply SimpleGraph.reachable_of_edist_ne_top
    have := (edist_le_eccent (G := orbitGraph o s) (u := o) (v := v)).trans hC.2
    exact ne_top_of_le_ne_top (by simp) this
  have horb : ∀ v, ∃ p ∈ Subgroup.closure (Set.range s), p o = v :=
    fun v => og_mem_orbit_of_reach o s v (hr v)
  have hecc : ∀ v, (orbitGraph o s).eccent v = (orbitGraph o s).eccent o := by
    intro v
    obtain ⟨p, hp, rfl⟩ := horb v
    exact eccent_iso (ogAut o s p hp) o
  refine ⟨⟨fun v => ?_, fun u v => ?_⟩, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := horb v
    have := card_nbr_iso (ogAut o s p hp) o
    rw [show p o = ogAut o s p hp o from rfl, this]
    exact hC.1
  · obtain ⟨p, hp, rfl⟩ := horb u
    obtain ⟨q, hq, rfl⟩ := horb v
    refine ⟨ogAut o s (q * p⁻¹) (mul_mem hq (inv_mem hp)), ?_⟩
    show (q * p⁻¹) (p o) = q o
    simp [Equiv.Perm.mul_apply]
  · exact (connected_iff_exists_forall_reachable _).mpr ⟨o, hr⟩
  · show (⨆ v, (orbitGraph o s).eccent v) = _
    simp only [hecc]
    exact iSup_const

lemma orbit_eq (G' : SimpleGraph (Fin n)) (hc : G'.Connected)
    (hs : ∀ i x y, G'.Adj (s i x) (s i y) ↔ G'.Adj x y)
    (hN : ∀ y, G'.Adj o y ↔ ∃ i, s i o = y) : orbitGraph o s = G' := by
  have hΓ : ∀ p ∈ Subgroup.closure (Set.range s), ∀ x y, G'.Adj (p x) (p y) ↔ G'.Adj x y := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hs i
    | one => intro x y; simp
    | mul x y _ _ hx hy => intro a b; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hy]
    | inv x _ hx => intro a b; rw [← hx (x⁻¹ a) (x⁻¹ b)]; simp
  have key : ∀ (u w : Fin n) (q : G'.Walk u w),
      (∃ p ∈ Subgroup.closure (Set.range s), p o = w) →
        ∃ p ∈ Subgroup.closure (Set.range s), p o = u := by
    intro u w q
    induction q with
    | nil => exact id
    | @cons u v w ha q ih =>
      intro h
      obtain ⟨p, hp, hpo⟩ := ih h
      have h1 : G'.Adj (p⁻¹ u) o := by
        have := (hΓ p⁻¹ (inv_mem hp) u v).mpr ha
        rw [← hpo] at this
        simpa using this
      obtain ⟨i, hi⟩ := (hN _).mp h1.symm
      exact ⟨p * s i, mul_mem hp (Subgroup.subset_closure ⟨i, rfl⟩),
        by simp [Equiv.Perm.mul_apply, hi]⟩
  have horb : ∀ v, ∃ p ∈ Subgroup.closure (Set.range s), p o = v := by
    intro v
    obtain ⟨w⟩ := hc.preconnected v o
    exact key v o w ⟨1, one_mem _, by simp⟩
  ext x y
  simp only [orbitGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨p, hp, i, rfl, rfl⟩ | ⟨p, hp, i, rfl, rfl⟩⟩
    · exact (hΓ p hp _ _).mpr ((hN _).mpr ⟨i, rfl⟩)
    · exact ((hΓ p hp _ _).mpr ((hN _).mpr ⟨i, rfl⟩)).symm
  · intro h
    refine ⟨h.ne, Or.inl ?_⟩
    obtain ⟨p, hp, rfl⟩ := horb x
    have h2 : G'.Adj o (p⁻¹ y) := by
      have := (hΓ p⁻¹ (inv_mem hp) _ _).mpr h
      simpa using this
    obtain ⟨i, hi⟩ := (hN _).mp h2
    exact ⟨p, hp, i, rfl, by rw [hi]; simp⟩

end orbit

lemma represent {k : ℕ} {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hG : InClass k G) (hc : G.Connected) :
    ∃ (o : Fin (Nat.card V)) (s : Fin k → Equiv.Perm (Fin (Nat.card V))),
      Nonempty (G ≃g orbitGraph o s) := by
  classical
  obtain ⟨e⟩ : Nonempty (V ≃ Fin (Nat.card V)) := ⟨Finite.equivFin V⟩
  obtain ⟨o₀⟩ := ‹Nonempty V›
  obtain ⟨w⟩ : Nonempty (Fin k ≃ G.neighborSet o₀) :=
    ⟨(Finite.equivFinOfCardEq (hG.1 o₀)).symm⟩
  choose F hF using hG.2
  let s : Fin k → Equiv.Perm (Fin (Nat.card V)) :=
    fun i => (e.symm.trans (F o₀ (w i)).toEquiv).trans e
  let G' : SimpleGraph (Fin (Nat.card V)) := G.comap e.symm
  let φ : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
  have hEq : orbitGraph (e o₀) s = G' := by
    apply orbit_eq
    · exact φ.connected_iff.mp hc
    · intro i x y
      simp only [G', s, SimpleGraph.comap_adj, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact (F o₀ (w i)).map_adj_iff
    · intro y
      simp only [G', SimpleGraph.comap_adj, Equiv.symm_apply_apply]
      constructor
      · intro h
        refine ⟨w.symm ⟨e.symm y, h⟩, ?_⟩
        simp [s, hF]
      · rintro ⟨i, rfl⟩
        simp [s, hF]
        exact (w i).2
  refine ⟨e o₀, s, ?_⟩
  rw [hEq]
  exact ⟨φ⟩

lemma moore_num (k : ℕ) (a : ℕ → ℕ) (h1 : a 1 ≤ k)
    (hs : ∀ j, 1 ≤ j → a (j + 1) ≤ (k - 1) * a j) :
    ∀ d, ∑ j ∈ Finset.range (d + 1), a (j + 1) ≤ k * branch k d := by
  intro d
  induction d with
  | zero => simpa [branch] using h1
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have h2 : ∑ j ∈ Finset.range (d + 1), a (j + 1 + 1) ≤
        (k - 1) * ∑ j ∈ Finset.range (d + 1), a (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hs (j + 1) (by omega)
    have h3 : (k - 1) * ∑ j ∈ Finset.range (d + 1), a (j + 1) ≤ (k - 1) * (k * branch k d) :=
      Nat.mul_le_mul_left _ ih
    have h5 : a (0 + 1) ≤ k := h1
    calc _ ≤ (k - 1) * (k * branch k d) + k := add_le_add (h2.trans h3) h5
      _ = k * branch k (d + 1) := by simp only [branch]; ring

lemma pred_exists {W : Type} {H : SimpleGraph W} (hc : H.Connected) (o v : W) (j : ℕ)
    (hv : H.dist o v = j + 1) : ∃ u, H.Adj u v ∧ H.dist o u = j := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v o
  rw [SimpleGraph.dist_comm] at hp
  cases p with
  | nil => simp at hv
  | @cons _ u _ ha q =>
    refine ⟨u, ha.symm, ?_⟩
    have h1 : H.dist o u ≤ q.length := by rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q
    have h2 := hc.dist_triangle (u := o) (v := u) (w := v)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha.symm] at h2
    simp at hp
    omega

lemma moore_bound {k : ℕ} {W : Type} [Finite W] [Nonempty W] (H : SimpleGraph W)
    (hk : ∀ v, Nat.card (H.neighborSet v) = k) (D : ℕ) (hD : H.ediam ≤ D) :
    Nat.card W ≤ moore k D := by
  classical
  haveI := Fintype.ofFinite W
  have hc : H.Connected := H.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hD)
  obtain ⟨o⟩ := ‹Nonempty W›
  let S : ℕ → Finset W := fun j => Finset.univ.filter (fun v => H.dist o v = j)
  let nb : W → Finset W := fun v => Finset.univ.filter (fun w => H.Adj v w)
  have hnb : ∀ v, (nb v).card = k := by
    intro v
    rw [← hk v, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun w => by simp [nb]))
  have hdist : ∀ v, H.dist o v ≤ D := by
    intro v
    have := (edist_le_ediam (G := H) (u := o) (v := v)).trans hD
    rw [← (hc.preconnected o v).coe_dist_eq_edist] at this
    exact_mod_cast this
  have hcard : Nat.card W = ∑ j ∈ Finset.range (D + 1), (S j).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise
      (fun v _ => Finset.mem_range.mpr (by have := hdist v; omega))
  have h0 : (S 0).card ≤ 1 := by
    have : S 0 ⊆ {o} := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [hc.dist_eq_zero_iff] at hv
      simp [hv]
    simpa using Finset.card_le_card this
  have h1 : (S 1).card ≤ k := by
    have : S 1 ⊆ nb o := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact SimpleGraph.dist_eq_one_iff_adj.mp hv
    rw [← hnb o]; exact Finset.card_le_card this
  have hlayer : ∀ j, 1 ≤ j → (S (j + 1)).card ≤ (k - 1) * (S j).card := by
    intro j hj
    have hsub : S (j + 1) ⊆ (S j).biUnion
        (fun u => (nb u).filter (fun v => H.dist o v = j + 1)) := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨u, hu, hdu⟩ := pred_exists hc o v j hv
      simp only [Finset.mem_biUnion, S, nb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, hdu, hu, hv⟩
    have hle : ∀ u ∈ S j, ((nb u).filter (fun v => H.dist o v = j + 1)).card ≤ k - 1 := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨u', hu', hdu'⟩ := pred_exists hc o u (j - 1) (by omega)
      have hsub2 : (nb u).filter (fun v => H.dist o v = j + 1) ⊆ (nb u).erase u' := by
        intro x hx
        simp only [Finset.mem_filter, nb, Finset.mem_univ, true_and, Finset.mem_erase] at hx ⊢
        refine ⟨?_, hx.1⟩
        rintro rfl
        omega
      have hmu : u' ∈ nb u := by
        simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hu'.symm
      calc _ ≤ ((nb u).erase u').card := Finset.card_le_card hsub2
        _ = k - 1 := by rw [Finset.card_erase_of_mem hmu, hnb]
    calc (S (j + 1)).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ S j, ((nb u).filter (fun v => H.dist o v = j + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ S j, (k - 1) := Finset.sum_le_sum hle
      _ = (k - 1) * (S j).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcard]
  cases D with
  | zero => rw [Finset.sum_range_one]; exact h0
  | succ d =>
    have := moore_num k (fun j => (S j).card) h1 hlayer d
    beta_reduce at this
    rw [Finset.sum_range_succ']
    simp only [moore]
    rw [add_comm]
    exact Nat.add_le_add h0 this

lemma ext_conn {k : ℕ} {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hE : GDExtremal k G) : G.Connected := by
  by_contra hnc
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨C, hC⟩ : ∃ C : G.ConnectedComponent, v ∈ C.supp := ⟨_, rfl⟩
  haveI : Nonempty C.supp := ⟨⟨v, hC⟩⟩
  have hHc : (G.induce C.supp).Connected := (ConnectedComponent.maximal_connected_induce_supp C).1
  have hmem : ∀ a b, a ∈ C.supp → (b ∈ C.supp ↔ G.Reachable a b) := by
    intro a b ha
    simp only [ConnectedComponent.mem_supp_iff] at ha ⊢
    rw [← ha, ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hIn : InClass k (G.induce C.supp) := by
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · rw [← hE.1.1 x.1]
      exact Nat.card_congr
        { toFun := fun w => ⟨w.1.1, w.2⟩
          invFun := fun w => ⟨⟨w.1, (hmem x.1 w.1 x.2).mpr (SimpleGraph.Adj.reachable w.2)⟩,
            w.2⟩
          left_inv := fun w => rfl
          right_inv := fun w => rfl }
    · obtain ⟨f, hf⟩ := hE.1.2 x.1 y.1
      have hfm : ∀ z, z ∈ C.supp ↔ f z ∈ C.supp := by
        intro z
        rw [hmem x.1 z x.2, hmem y.1 (f z) y.2, ← hf]
        exact Iso.reachable_iff.symm
      let g : C.supp ≃ C.supp := f.toEquiv.subtypeEquiv hfm
      refine ⟨{ toEquiv := g, map_rel_iff' := ?_ }, ?_⟩
      · intro a b
        simp only [g, SimpleGraph.induce_adj, Equiv.subtypeEquiv_apply]
        exact f.map_adj_iff
      · apply Subtype.ext
        simp [g, hf]
  have hgirth : G.egirth ≤ (G.induce C.supp).egirth :=
    (Embedding.induce C.supp).isContained.egirth_le
  have hGt : G.ediam = ⊤ := ediam_eq_top_of_not_connected hnc
  have hHt : (G.induce C.supp).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hHc
  rcases hE.2 C.supp (G.induce C.supp) hIn with h | h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hgirth)
  · rw [hGt] at h; exact absurd h not_top_lt
  · exact hHt (h.trans hGt)

theorem main' : ∀ (k : ℕ) (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
    (GDExtremal k G → G.Connected) ∧
    ∀ D : ℕ, (GDExtremal k G ∧ G.ediam ≤ D) ↔
      (∃ n ≤ moore k D, ∃ (o : Fin n) (s : Fin k → Equiv.Perm (Fin n)),
        Candidate D o s ∧ Nonempty (G ≃g orbitGraph o s)) ∧
      (∀ n ≤ moore k D, ∀ (o : Fin n) (s : Fin k → Equiv.Perm (Fin n)),
        Candidate D o s →
          (orbitGraph o s).egirth < G.egirth ∨ G.ediam < (orbitGraph o s).eccent o ∨
          ((orbitGraph o s).egirth = G.egirth ∧ (orbitGraph o s).eccent o = G.ediam)) := by
  intro k V _ _ G
  refine ⟨ext_conn G, fun D => ⟨?_, ?_⟩⟩
  · rintro ⟨hE, hD⟩
    have hc := ext_conn G hE
    refine ⟨?_, ?_⟩
    · obtain ⟨o, s, ⟨φ⟩⟩ := represent G hE.1 hc
      refine ⟨Nat.card V, moore_bound G hE.1.1 D hD, o, s, ⟨?_, ?_⟩, ⟨φ⟩⟩
      · exact (inClass_iso φ hE.1).1 o
      · rw [eccent_iso' φ]
        exact eccent_le_ediam.trans hD
    · intro n _ o s hC
      obtain ⟨hI, _, hed⟩ := og_props o s D hC
      haveI : Nonempty (Fin n) := ⟨o⟩
      have := hE.2 (Fin n) (orbitGraph o s) hI
      rw [hed] at this
      exact this
  · rintro ⟨⟨n, _, o, s, hC, ⟨φ⟩⟩, hall⟩
    obtain ⟨hI, _, hed⟩ := og_props o s D hC
    have hGd : G.ediam = (orbitGraph o s).eccent o := by rw [← hed, ediam_iso φ]
    have hGD : G.ediam ≤ D := by rw [hGd]; exact hC.2
    refine ⟨⟨inClass_iso φ.symm hI, ?_⟩, hGD⟩
    intro W _ _ H hH
    by_cases hHD : H.ediam ≤ D
    · have hHc : H.Connected := H.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hHD)
      obtain ⟨o', s', ⟨ψ⟩⟩ := represent H hH hHc
      have hC' : Candidate D o' s' := by
        refine ⟨(inClass_iso ψ hH).1 o', ?_⟩
        rw [eccent_iso' ψ]
        exact eccent_le_ediam.trans hHD
      have h := hall (Nat.card W) (moore_bound H hH.1 D hHD) o' s' hC'
      obtain ⟨_, _, hed'⟩ := og_props o' s' D hC'
      rw [← hed', ediam_iso ψ, ← ψ.egirth_eq] at h
      exact h
    · right; left
      exact lt_of_le_of_lt hGD (not_le.mp hHD)

end OMA.P407752

theorem OMA.solution : type_of% @OMA.S_mo_407752_c2.main := by
  exact OMA.P407752.main'
