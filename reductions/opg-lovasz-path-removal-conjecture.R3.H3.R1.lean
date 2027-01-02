import OMAReductions.R_opg_lovasz_path_removal_conjecture_R3

-- Credit: @Qwert-ly

/-!
# Lovász path removal via a small cut off the path

A larger second core or a k-connected path complement gives the enlargement
with the original walk. Otherwise choose a component B after a small deletion
off the path, away from the surviving vertices of C. Each side of the cut has
at least t k minus the order of the cut distinct neighbors on the path.

Even if the original second core stays with C, every vertex of B loses at most
the order of the cut from its residual degree. Thus H1, the minimum degree
lemma from the parent reduction, supplies a core entirely inside B. Only the
separated configuration remains in the open enlargement step H2.
-/

namespace OMA.R_opg_lovasz_path_removal_conjecture_R3_H3_R1

open OMA.S_opg_lovasz_path_removal_conjecture

def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Set V),
    U.Nonempty → (∀ v ∈ U, 4 * k ≤ (G.neighborSet v ∩ U).ncard) →
    ∃ C : Set V, C ⊆ U ∧ IsKConnected (G.induce C) k

def H2 : Prop :=
  ∃ t : ℕ → ℕ, ∀ k, 3 ≤ k → 6 * k + 3 ≤ t k ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G (t k) →
    ∀ x y : V, x ≠ y → ∀ C : Set V, IsKConnected (G.induce C) k →
    ∀ p : G.Walk x y, C ⊆ {v | v ∉ p.support} → IsInducedPath p →
    (∀ q : G.Walk x y, C ⊆ {v | v ∉ q.support} → p.length ≤ q.length) →
    let R : Set V := {v | v ∉ C ∧ v ∉ p.support}
    let P : Set V := {v | v ∈ p.support}
    (∀ v ∈ R, (G.neighborSet v ∩ C).ncard < k ∧
      (G.neighborSet v ∩ P).ncard ≤ 3 ∧
      t k - k - 2 ≤ (G.neighborSet v ∩ R).ncard) →
    ¬ IsKConnected (G.induce Pᶜ) k → 2 ≤ p.length →
    t k - k + 1 ≤ p.support.toFinset.card →
    ∀ S A B : Set V, S ⊆ Pᶜ → S.ncard < k →
    A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = Pᶜ \ S →
    (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → C \ S ⊆ A → B ⊆ R →
    (G.induce B).Connected →
    t k ≤ S.ncard + (P ∩ {w | ∃ a ∈ A, G.Adj a w}).ncard →
    t k ≤ S.ncard + (P ∩ {w | ∃ b ∈ B, G.Adj b w}).ncard →
    (∀ v ∈ B, t k - k - 2 - S.ncard ≤ (G.neighborSet v ∩ B).ncard) →
    ∀ D : Set V, D ⊆ B → IsKConnected (G.induce D) k → D.ncard ≤ C.ncard →
    ∃ E : Set V, C.ncard < E.ncard ∧ IsKConnected (G.induce E) k ∧
      ∃ q : G.Walk x y, E ⊆ {v | v ∉ q.support}

section Helpers

private lemma after_deletion {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : IsKConnected G t) (S : Set V) (hs : S.ncard < t) :
    (G.induce Sᶜ).Connected := by
  rw [Set.ncard_eq_toFinset_card S] at hs
  have hc := h.2 _ hs
  rw [Set.Finite.coe_toFinset] at hc
  exact hc

-- Flatten the finite cut in the subtype U to a set of original vertices.
private lemma small_cut {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {U : Set V} (hu : k < U.ncard) (hbad : ¬ IsKConnected (G.induce U) k) :
    ∃ S : Set V, S ⊆ U ∧ S.ncard < k ∧ ¬ (G.induce (U \ S)).Connected := by
  by_contra hnone
  apply hbad
  refine ⟨hu, ?_⟩
  intro T ht
  let S : Set V := (fun z : U => z.val) '' (T : Set U)
  have hsu : S ⊆ U := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hs : S.ncard < k := by
    have hle : S.ncard ≤ (T : Set U).ncard :=
      Set.ncard_image_le (f := fun z : U => z.val) T.finite_toSet
    rw [Set.ncard_coe_finset] at hle
    exact lt_of_le_of_lt hle ht
  have hconn : (G.induce (U \ S)).Connected := by
    by_contra h
    exact hnone ⟨S, hsu, hs, h⟩
  let f : SimpleGraph.Hom (G.induce (U \ S)) ((G.induce U).induce (T : Set U)ᶜ) := {
    toFun := fun z =>
      let u : U := ⟨z.val, z.property.1⟩
      ⟨u, fun h => z.property.2 ⟨u, h, rfl⟩⟩
    map_rel' := by
      intro a b hab
      exact hab
  }
  have lift : ∀ z : ↥((T : Set U)ᶜ), z.val.val ∈ U \ S := by
    intro z
    refine ⟨z.val.property, ?_⟩
    rintro ⟨u, huT, he⟩
    have hue : u = z.val := Subtype.ext he
    exact z.property (hue ▸ huT)
  rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn ⊢
  obtain ⟨u, hu'⟩ := hconn
  exact ⟨f u, fun z => (hu' ⟨z.val.val, lift z⟩).map f⟩

-- Follow a walk inside an adjacency-closed part of an induced graph.
private lemma stay {V : Type} {G : SimpleGraph V} {U B : Set V}
    (step : ∀ a b : U, (G.induce U).Adj a b → a.val ∈ B → b.val ∈ B)
    {x y : U} (p : (G.induce U).Walk x y) :
    ∀ hx : x.val ∈ B, ∃ hy : y.val ∈ B,
      (G.induce B).Reachable ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  induction p with
  | nil => exact fun hx => ⟨hx, ⟨.nil⟩⟩
  | @cons u v _ huv _ ih =>
    intro hu
    have hv := step u v huv hu
    obtain ⟨hw, hr⟩ := ih hv
    have he : (G.induce B).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := huv
    exact ⟨hw, he.reachable.trans hr⟩

private lemma split_cut {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {C U S : Set V} (hc : IsKConnected (G.induce C) k) (hcu : C ⊆ U)
    (hs : S.ncard < k) (hdisc : ¬ (G.induce (U \ S)).Connected) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = U \ S ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧ C \ S ⊆ A ∧ (G.induce B).Connected := by
  let W := U \ S
  let T : Set C := {z | z.val ∈ S}
  have ht : T.ncard < k := by
    refine lt_of_le_of_lt ?_ hs
    exact Set.ncard_le_ncard_of_injOn (s := T) (t := S) (fun z : C => z.val)
      (fun _ h => h) Subtype.val_injective.injOn
  have hbase := after_deletion hc T ht
  let f : SimpleGraph.Hom ((G.induce C).induce Tᶜ) (G.induce W) := {
    toFun := fun z => ⟨z.val.val, hcu z.val.property, z.property⟩
    map_rel' := by
      intro a b hab
      exact hab
  }
  have hsize : k < C.ncard := hc.1
  obtain ⟨c, hC, hcS⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (hs.trans hsize)
  let root : ↥(Tᶜ) := ⟨⟨c, hC⟩, hcS⟩
  have hmiss : ∃ b : W, ¬ (G.induce W).Reachable (f root) b := by
    by_contra! h
    apply hdisc
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨f root, h⟩
  obtain ⟨b, hb⟩ := hmiss
  let B : Set V := {v | ∃ hv : v ∈ W, (G.induce W).Reachable b ⟨v, hv⟩}
  let A := W \ B
  have hbB : b.val ∈ B := ⟨b.property, ⟨.nil⟩⟩
  have hca : C \ S ⊆ A := by
    intro v hv
    refine ⟨⟨hcu hv.1, hv.2⟩, ?_⟩
    rintro ⟨_, hr⟩
    let z : ↥(Tᶜ) := ⟨⟨v, hv.1⟩, hv.2⟩
    exact hb (((hbase root z).map f).trans hr.symm)
  have step : ∀ u v : W, (G.induce W).Adj u v → u.val ∈ B → v.val ∈ B := by
    rintro u v huv ⟨_, hr⟩
    exact ⟨v.property, hr.trans huv.reachable⟩
  refine ⟨A, B, ⟨c, hca ⟨hC, hcS⟩⟩, ⟨b.val, hbB⟩,
    Set.disjoint_left.mpr (fun _ ha h => ha.2 h), ?_, ?_, hca, ?_⟩
  · apply Set.Subset.antisymm
    · rintro v (ha | ⟨hw, _⟩)
      · exact ha.1
      · exact hw
    · intro v hv
      by_cases h : v ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨hv, h⟩
  · intro u hu v hv huv
    obtain ⟨hw, hr⟩ := hv
    exact hu.2 (step ⟨v, hw⟩ ⟨u, hu.1⟩ huv.symm ⟨hw, hr⟩)
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨b.val, hbB⟩, ?_⟩
    intro v
    obtain ⟨_, ⟨p⟩⟩ := v.property
    obtain ⟨_, hr⟩ := stay step p hbB
    exact hr

private lemma boundary {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    {P S A B : Set V} (hg : IsKConnected G t) (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hu : A ∪ B = Pᶜ \ S)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    t ≤ S.ncard + (P ∩ {w | ∃ a ∈ A, G.Adj a w}).ncard := by
  let N := P ∩ {w | ∃ a ∈ A, G.Adj a w}
  let W := (S ∪ N)ᶜ
  have hsurv : A ∪ B ⊆ W := by
    rw [hu]
    intro v hv
    rintro (hs | hn)
    · exact hv.2 hs
    · exact hv.1 hn.1
  have step : ∀ u v : W, (G.induce W).Adj u v → u.val ∈ A → v.val ∈ A := by
    intro u v huv h
    have hmem : v.val ∈ A ∪ B := by
      rw [hu]
      exact ⟨fun hp => v.property (Or.inr ⟨hp, u.val, h, huv⟩),
        fun hs => v.property (Or.inl hs)⟩
    rcases hmem with ha' | hb'
    · exact ha'
    · exact (hsep _ h _ hb' huv).elim
  by_contra! hlt
  have hc := after_deletion hg (S ∪ N) (lt_of_le_of_lt (Set.ncard_union_le S N) hlt)
  obtain ⟨a, ha'⟩ := ha
  obtain ⟨b, hb'⟩ := hb
  obtain ⟨p⟩ := hc ⟨a, hsurv (Or.inl ha')⟩ ⟨b, hsurv (Or.inr hb')⟩
  obtain ⟨hba, _⟩ := stay step p ha'
  exact Set.disjoint_left.mp hd hba hb'

private lemma component_degree {V : Type} [Finite V] {G : SimpleGraph V}
    {R S A B : Set V} (hcover : R \ S ⊆ A ∪ B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) {v : V} (hv : v ∈ B) :
    (G.neighborSet v ∩ R).ncard ≤ (G.neighborSet v ∩ B).ncard + S.ncard := by
  have hsub : G.neighborSet v ∩ R ⊆ (G.neighborSet v ∩ B) ∪ S := by
    intro w hw
    by_cases hs : w ∈ S
    · exact Or.inr hs
    have hadj : G.Adj v w := hw.1
    rcases hcover ⟨hw.2, hs⟩ with ha | hb
    · exact (hsep w ha v hv hadj.symm).elim
    · exact Or.inl ⟨hw.1, hb⟩
  exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)

end Helpers

theorem main : H1 → H2 → OMA.R_opg_lovasz_path_removal_conjecture_R3.H3 := by
  classical
  rintro mader ⟨t, reroute⟩
  refine ⟨t, ?_⟩
  intro k hk
  obtain ⟨ht, grow⟩ := reroute k hk
  refine ⟨ht, ?_⟩
  intro V _ G hg x y hxy C hc p hp hind hmin
  intro R hdeg hcore
  let P : Set V := {v | v ∈ p.support}
  obtain ⟨D, hdR, hd⟩ := hcore
  by_cases hlarge : C.ncard < D.ncard
  · exact ⟨D, hlarge, hd, p, fun _ hv => (hdR hv).2⟩
  have hdc : D.ncard ≤ C.ncard := le_of_not_gt hlarge
  have hsize : k < D.ncard := hd.1
  obtain ⟨d, hd', _⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (∅ : Set V).ncard < D.ncard by
      rw [Set.ncard_empty]
      exact lt_of_le_of_lt (Nat.zero_le k) hsize)
  have hstrict : C.ncard < (Pᶜ).ncard := by
    have hsub : insert d C ⊆ Pᶜ := Set.insert_subset_iff.mpr ⟨(hdR hd').2, hp⟩
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_insert_of_notMem (hdR hd').1] at hle
    exact Nat.lt_of_succ_le hle
  by_cases hfull : IsKConnected (G.induce Pᶜ) k
  · exact ⟨Pᶜ, hstrict, hfull, p, fun _ hv => hv⟩
  have hu : k < (Pᶜ).ncard := (lt_of_lt_of_le hsize hdc).trans hstrict
  obtain ⟨S, hsP, hs, hdisc⟩ := small_cut hu hfull
  obtain ⟨A, B, ha, hb, hab, hun, hsep, hca, hconn⟩ :=
    split_cut (U := Pᶜ) hc hp hs hdisc
  have hbr : B ⊆ R := by
    intro v hv
    have hw : v ∈ Pᶜ \ S := by
      rw [← hun]
      exact Or.inr hv
    exact ⟨fun h => Set.disjoint_left.mp hab (hca ⟨h, hw.2⟩) hv, hw.1⟩
  have hA := boundary hg ha hb hab hun hsep
  have hB := boundary hg hb ha hab.symm ((Set.union_comm B A).trans hun)
    (fun b h a h' he => hsep a h' b h he.symm)
  have hpath : t k - k + 1 ≤ p.support.toFinset.card := by
    have hsub : P ∩ {w | ∃ a ∈ A, G.Adj a w} ⊆ (p.support.toFinset : Set V) := by
      intro w hw
      exact List.mem_toFinset.mpr hw.1
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset] at hle
    omega
  have hlen : 2 ≤ p.length := by
    have hle : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
    have hsupp : ∀ {a b : V} (q : G.Walk a b), q.support.length = q.length + 1 := by
      intro a b q
      induction q with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ ih
    rw [hsupp] at hle
    omega
  have hcover : R \ S ⊆ A ∪ B := by
    rw [hun]
    exact fun _ hv => ⟨hv.1.2, hv.2⟩
  have hdegB : ∀ v ∈ B, t k - k - 2 - S.ncard ≤ (G.neighborSet v ∩ B).ncard := by
    intro v hv
    have hlo : t k - k - 2 ≤ (G.neighborSet v ∩ R).ncard := (hdeg v (hbr hv)).2.2
    have hhi := component_degree hcover hsep hv
    omega
  -- A fresh core in B works even if the original core met the separator.
  obtain ⟨F, hfB, hf⟩ := mader k hk V G B hb (by
    intro v hv
    exact le_trans (by omega : 4 * k ≤ t k - k - 2 - S.ncard) (hdegB v hv))
  by_cases hbig : C.ncard < F.ncard
  · exact ⟨F, hbig, hf, p, fun _ hv => (hbr (hfB hv)).2⟩
  exact grow V G hg x y hxy C hc p hp hind hmin hdeg hfull hlen hpath
    S A B hsP hs ha hb hab hun hsep hca hbr hconn hA hB hdegB F hfB hf (le_of_not_gt hbig)

end OMA.R_opg_lovasz_path_removal_conjecture_R3_H3_R1
