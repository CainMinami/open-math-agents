import OMAStatements.S_mo_428067_c2

open Finset Subgroup OMA.S_mo_428067_c2

namespace PowerCount

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
private lemma comparable_iff (a b : G) :
    b ∈ powerNeighbors a ↔ zpowers b ≤ zpowers a ∨ zpowers a ≤ zpowers b := by
  simp only [zpowers_le]
  rfl

-- In a cyclic group the orderOf y solutions already supplied by ⟨y⟩
-- exhaust the roots of X ^ (orderOf y) = 1.
private lemma cyclic_mem [IsCyclic G] (x y : G) :
    x ∈ zpowers y ↔ orderOf x ∣ orderOf y := by
  classical
  let _ := Fintype.ofFinite G
  let s := (zpowers y : Set G).toFinset
  let t := univ.filter fun z : G => z ^ orderOf y = 1
  have hs : s.card = orderOf y := by
    unfold s
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_zpowers y
  have he : s = t := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      have hz' : z ∈ zpowers y := by simpa [s] using hz
      exact mem_filter.mpr ⟨mem_univ _, orderOf_dvd_iff_pow_eq_one.mp
        (orderOf_dvd_of_mem_zpowers hz')⟩
    · rw [hs]
      exact IsCyclic.card_pow_eq_one_le (orderOf_pos y)
  have hi : x ∈ s ↔ x ∈ t := by rw [he]
  simpa [s, t, orderOf_dvd_iff_pow_eq_one] using hi

private lemma count_generators (a : G) (s : Finset G)
    (hs : ∀ b, b ∈ s ↔ b ∈ powerNeighbors a)
    (H : Subgroup G) (hc : IsCyclic H) (hle : H ≤ zpowers a ∨ zpowers a ≤ H)
    [DecidableEq (Subgroup G)] :
    #{b ∈ s | zpowers b = H} = Nat.totient (Nat.card H) := by
  classical
  let _ := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, ← IsCyclic.card_orderOf_eq_totient (α := H) dvd_rfl]
  symm
  apply card_bij (fun (x : H) _ => (x : G))
  · intro x hx
    have ho := (mem_filter.mp hx).2
    have he : zpowers (x : G) = H := by
      apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr x.property)
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, ho, Nat.card_eq_fintype_card]
    exact mem_filter.mpr ⟨(hs _).mpr ((comparable_iff _ _).mpr (by rw [he]; exact hle)), he⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro b hb
    have he := (mem_filter.mp hb).2
    have hm : b ∈ H := zpowers_le.mp he.le
    refine ⟨⟨b, hm⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    rw [Subgroup.orderOf_mk, ← Nat.card_zpowers b, he, Nat.card_eq_fintype_card]

end PowerCount

open PowerCount

theorem OMA.solution : type_of% @OMA.S_mo_428067_c2.main := by
  classical
  intro G _ _ a
  let _ := Fintype.ofFinite G
  let s := (powerNeighbors a).toFinite.toFinset
  have hs (b : G) : b ∈ s ↔ b ∈ powerNeighbors a := by simp [s]
  have he : (powerNeighbors a).ncard = s.card := by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun b => (hs b).symm)
  rw [he]
  constructor
  · have hm : Set.MapsTo zpowers (↑s : Set G) (↑(comparableCyclic a) : Set (Subgroup G)) := by
      intro b hb
      simp only [SetLike.mem_coe, comparableCyclic,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨inferInstance, (comparable_iff _ _).mp ((hs b).mp hb)⟩
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro H hH
    simp only [comparableCyclic, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hH
    exact count_generators a s hs H hH.1 hH.2
  · intro hcyc
    let D := (Nat.card G).divisors.filter fun d => d ∣ orderOf a ∨ orderOf a ∣ d
    have hmem (b : G) : b ∈ s ↔ orderOf b ∈ D := by
      rw [hs]
      simp only [powerNeighbors, Set.mem_ofPred_eq, cyclic_mem, D, mem_filter,
        Nat.mem_divisors, _root_.orderOf_dvd_natCard, true_and]
      exact (and_iff_right (Nat.card_pos (α := G)).ne').symm
    have hm : Set.MapsTo orderOf (↑s : Set G) (↑D : Set ℕ) :=
      fun b hb => (hmem b).mp hb
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    rw [Nat.card_eq_fintype_card] at hdvd
    rw [← IsCyclic.card_orderOf_eq_totient (α := G) hdvd]
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and, hmem]
    exact and_iff_right_of_imp fun h => h.symm ▸ hd
