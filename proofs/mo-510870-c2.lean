import OMAStatements.S_mo_510870_c2
import Mathlib

open OMA.S_mo_510870_c2

namespace PredAux

lemma ord_iff (a : ZFSet.{0}) : IsOrd setApp a ↔ a.IsOrdinal := by
  constructor
  · rintro ⟨h1, h2⟩
    have ht : a.IsTransitive := fun b hb x hx => (h1 b hb).1 x hx
    rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    refine ⟨ht, fun b hb c hc => ?_⟩
    have hca : c ∈ a := ht b hb hc
    obtain ⟨m, hm, hmin⟩ := h2 {b, c} (fun x hx => by
      rcases ZFSet.mem_pair.1 hx with rfl | rfl
      · exact hb
      · exact hca) ⟨b, ZFSet.mem_pair.2 (Or.inl rfl)⟩
    rcases ZFSet.mem_pair.1 hm with rfl | rfl
    · exact absurd (hmin c (ZFSet.mem_pair.2 (Or.inr rfl)) c hc) (ZFSet.mem_irrefl c)
    · exact fun x hx => hmin b (ZFSet.mem_pair.2 (Or.inl rfl)) x hx
  · intro h
    refine ⟨fun b hb => ⟨fun x hx => h.subset_of_mem hb hx,
      fun hs => ZFSet.mem_irrefl b (hs b hb)⟩, fun x hx ⟨b, hb⟩ => ?_⟩
    obtain ⟨c, hc, hmin⟩ := WellFounded.has_min (InvImage.wf ZFSet.rank Ordinal.lt_wf)
      {y | y ∈ x} ⟨b, hb⟩
    exact ⟨c, hc, fun y hy => (ZFSet.IsOrdinal.rank_le_iff_subset (h.mem (hx c hc))
      (h.mem (hx y hy))).1 (not_lt.1 (hmin y hy))⟩

lemma lt_iff (a b : Ordinal.{0}) : Lt setApp a.toZFSet b.toZFSet ↔ a < b := by
  unfold Lt
  rw [ord_iff, ord_iff]
  constructor
  · rintro ⟨-, -, h⟩
    exact Ordinal.toZFSet_mem_toZFSet_iff.1 h
  · exact fun h => ⟨ZFSet.isOrdinal_toZFSet a, ZFSet.isOrdinal_toZFSet b,
      Ordinal.toZFSet_mem_toZFSet_iff.2 h⟩

lemma le_iff (a b : Ordinal.{0}) :
    (Lt setApp a.toZFSet b.toZFSet ∨ a.toZFSet = b.toZFSet) ↔ a ≤ b := by
  rw [lt_iff, Ordinal.toZFSet_injective.eq_iff, le_iff_lt_or_eq]

lemma exists_ord {a : ZFSet.{0}} (h : IsOrd setApp a) : ∃ o : Ordinal.{0}, o.toZFSet = a :=
  ⟨a.rank, ((ord_iff a).1 h).toZFSet_rank_eq⟩

lemma model : Axioms setApp (fun p => p.rank.toZFSet) where
  ordinals p := (ord_iff _).2 (ZFSet.isOrdinal_toZFSet _)
  ordering p := by
    refine ⟨fun q hq => (lt_iff _ _).2 (ZFSet.rank_lt_of_mem hq), fun a ha h => ?_⟩
    obtain ⟨o, rfl⟩ := exists_ord ha
    exact (le_iff _ _).2 (ZFSet.rank_le_iff.2 fun y hy => (lt_iff _ _).1 (h y hy))
  comprehension a ha ψ := by
    obtain ⟨o, rfl⟩ := exists_ord ha
    refine ⟨ZFSet.sep ψ (ZFSet.vonNeumann (Order.succ o)), fun q => ?_⟩
    rw [le_iff]
    unfold setApp
    rw [ZFSet.mem_sep, ZFSet.mem_vonNeumann, Order.lt_succ_iff]
  infinity := by
    refine ⟨(Ordinal.omega0).toZFSet, (ord_iff _).2 (ZFSet.isOrdinal_toZFSet _),
      ⟨(0 : Ordinal).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 Ordinal.omega0_pos⟩, fun a ha => ?_⟩
    obtain ⟨o, rfl⟩ := exists_ord ha.1
    have ho := (lt_iff _ _).1 ha
    exact ⟨(Order.succ o).toZFSet, (lt_iff _ _).2 (Order.lt_succ o),
      (lt_iff _ _).2 (Ordinal.isSuccLimit_omega0.succ_lt ho)⟩
  bounding P Q R := by
    rintro ⟨a, ha, hP⟩ h1 h2
    obtain ⟨o, rfl⟩ := exists_ord ha
    classical
    let v := ZFSet.vonNeumann (Order.succ o)
    let F : ZFSet → ZFSet := fun x => if h : P x then (h1 x h).choose else ∅
    have hb : BddAbove (Set.range fun x : {x // x ∈ v} => (F x).rank) :=
      Ordinal.bddAbove_of_small
    obtain ⟨u, hu⟩ := hb
    refine ⟨u.toZFSet, (ord_iff _).2 (ZFSet.isOrdinal_toZFSet _), fun y hy => (le_iff _ _).2 ?_⟩
    obtain ⟨x, ⟨hx, hxy⟩, -⟩ := h2 y hy
    have hxv : x ∈ v := by
      rw [ZFSet.mem_vonNeumann, Order.lt_succ_iff]
      exact (le_iff _ _).1 (hP x hx)
    have hF : F x = y := by
      simp only [F, dif_pos hx]
      exact ((h1 x hx).choose_spec.2 y ⟨hy, hxy⟩).symm
    rw [← hF]
    exact hu ⟨⟨x, hxv⟩, rfl⟩
  extensionality p q h := ZFSet.ext h

lemma no_two {D : Type 1} {app : D → D → Prop} {a b : D} (h1 : Lt app a b) (h2 : Lt app b a) :
    False := (h1.2.1.1 a h1.2.2).2 (h2.2.1.1 b h2.2.2).1

lemma step {D : Type 1} {app : D → D → Prop} {ξ ξ' : D → D} (h : Axioms app ξ)
    (h' : Axioms app ξ') (p : D) (hp : ∀ q, app p q → ξ q = ξ' q) : ξ p = ξ' p := by
  have h1 := (h.ordering p).2 (ξ' p) (h'.ordinals p) fun q hq => by
    rw [hp q hq]; exact (h'.ordering p).1 q hq
  have h2 := (h'.ordering p).2 (ξ p) (h.ordinals p) fun q hq => by
    rw [← hp q hq]; exact (h.ordering p).1 q hq
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact (no_two h1 h2).elim
    · exact h2.symm
  · exact h1

lemma unique {D : Type 1} {app : D → D → Prop} {ξ ξ' : D → D} (h : Axioms app ξ)
    (h' : Axioms app ξ') : ξ = ξ' := by
  funext p
  refine step h h' p fun q hq => ?_
  by_contra hbad
  -- the orders, inside the order of `p`, of the objects where the two functions differ
  obtain ⟨x, hx⟩ := h.comprehension (ξ (ξ p)) (h.ordinals _)
    fun b => app (ξ p) b ∧ ∃ r, ξ r ≠ ξ' r ∧ ξ r = b
  have hx' : ∀ b, app x b ↔ app (ξ p) b ∧ ∃ r, ξ r ≠ ξ' r ∧ ξ r = b := fun b =>
    ⟨fun hb => ((hx b).1 hb).2, fun hb => (hx b).2 ⟨Or.inl ((h.ordering _).1 b hb.1), hb⟩⟩
  obtain ⟨c, hc, hmin⟩ := (h.ordinals p).2 x (fun b hb => ((hx' b).1 hb).1)
    ⟨ξ q, (hx' _).2 ⟨((h.ordering p).1 q hq).2.2, q, hbad, rfl⟩⟩
  obtain ⟨hcp, r, hr, rfl⟩ := (hx' c).1 hc
  refine hr (step h h' r fun s hs => ?_)
  by_contra hs'
  have h1 := (h.ordering r).1 s hs
  have h2 : app x (ξ s) :=
    (hx' _).2 ⟨((h.ordinals p).1 _ hcp).1 _ h1.2.2, s, hs', rfl⟩
  exact (h1.2.1.1 _ h1.2.2).2 (hmin _ h2)

end PredAux

theorem OMA.solution : type_of% @OMA.S_mo_510870_c2.main :=
  ⟨PredAux.model, PredAux.ord_iff, fun _ _ _ _ h h' => PredAux.unique h h'⟩
