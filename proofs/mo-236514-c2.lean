import OMAStatements.S_mo_236514_c2

namespace OMA.S_mo_236514_c2
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private theorem overlap {a b : Cliques G k} (hne : a ≠ b)
    {t : Finset V} (ht : t.card = k - 1) (ha : t ⊆ a.val) (hb : t ⊆ b.val) :
    (H G k).Adj a b := by
  have hl := Finset.card_le_card (Finset.subset_inter ha hb)
  have hu : (a.val ∩ b.val).card < k := by
    refine lt_of_lt_of_eq ?_ a.property.1
    apply Finset.card_lt_card
    refine ⟨Finset.inter_subset_left, fun h => hne (Subtype.ext ?_)⟩
    exact Finset.eq_of_subset_of_card_le (h.trans Finset.inter_subset_right)
      (by rw [a.property.1, b.property.1])
  exact ⟨hne, by omega⟩

private theorem forward (e : G ≃g H G k) : BlockCriterion G k := by
  let A : V → Set V := fun i => {x | i ∈ (e x).val}
  refine ⟨A, fun x => ⟨(e x).val, (e x).property.1, fun _ => Iff.rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij hn
    exact Set.disjoint_left.mpr fun {x} hi hj => hn ((e x).property.2 hi hj hij)
  · intro s hs hc
    obtain ⟨x, hx⟩ := e.surjective (⟨s, hs, hc⟩ : Cliques G k)
    refine ⟨x, ?_, ?_⟩
    · intro i hi
      change i ∈ (e x).val
      rw [hx]
      exact hi
    · intro y hy
      apply e.injective
      rw [hx]
      exact Subtype.ext (Finset.eq_of_subset_of_card_le
        (show s ⊆ (e y).val from fun {i} hi => hy i hi)
        (by rw [(e y).property.1, hs])).symm
  · intro t ht x hx y hy hne
    exact e.map_rel_iff.mp (overlap (e.injective.ne hne) ht
      (fun {i} hi => hx i hi) (fun {i} hi => hy i hi))
  · intro x y h
    have he : (H G k).Adj (e x) (e y) := e.map_rel_iff.mpr h
    exact ⟨_, he.2, fun i hi => (Finset.mem_inter.mp hi).1,
      fun i hi => (Finset.mem_inter.mp hi).2⟩

private theorem backward (h : BlockCriterion G k) : Nonempty (G ≃g H G k) := by
  obtain ⟨A, hsize, hd, hu, hc, he⟩ := h
  choose s hs hm using hsize
  have cl (x : V) : G.IsClique (s x : Set V) := by
    intro i hi j hj hij
    by_contra hn
    exact Set.disjoint_left.mp (hd i j hij hn) ((hm x i).mp hi) ((hm x j).mp hj)
  let f : V → Cliques G k := fun x => ⟨s x, hs x, cl x⟩
  have mem (x : V) : x ∈ meet A (s x) := fun i hi => (hm x i).mp hi
  have inj : Function.Injective f := by
    intro x y hxy
    have eq : s x = s y := congrArg Subtype.val hxy
    exact (hu _ (hs x) (cl x)).unique (mem x) (eq.symm ▸ mem y : y ∈ meet A (s x))
  have surj : Function.Surjective f := by
    rintro ⟨t, ht, ct⟩
    obtain ⟨x, hx, _⟩ := hu t ht ct
    exact ⟨x, Subtype.ext (Finset.eq_of_subset_of_card_le
      (show t ⊆ s x from fun {i} hi => (hm x i).mpr (hx i hi))
      (by rw [hs, ht])).symm⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨inj, surj⟩, map_rel_iff' := ?_ }⟩
  intro x y
  change (H G k).Adj (f x) (f y) ↔ G.Adj x y
  constructor
  · intro hxy
    exact hc (s x ∩ s y) hxy.2
      (show x ∈ meet A _ from fun i hi => (hm x i).mp (Finset.mem_inter.mp hi).1)
      (show y ∈ meet A _ from fun i hi => (hm y i).mp (Finset.mem_inter.mp hi).2)
      (fun eq => hxy.1 (congrArg f eq))
  · intro hxy
    obtain ⟨t, ht, hx, hy⟩ := he x y hxy
    exact overlap (inj.ne hxy.ne) ht (fun {i} hi => (hm x i).mpr (hx i hi))
      (fun {i} hi => (hm y i).mpr (hy i hi))

end OMA.S_mo_236514_c2

open OMA.S_mo_236514_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_236514_c2.main := by
  intro V G k
  exact ⟨fun ⟨e⟩ => forward e, backward⟩
