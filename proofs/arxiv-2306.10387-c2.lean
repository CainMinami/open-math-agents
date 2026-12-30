import OMAStatements.S_arxiv_2306_10387_c2

-- Upstream: lefttosolve statements/arxiv-2306.10387-c2.lean (declaration OMA.S_arxiv_2306_10387_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof. Lower bound: if |F| < k - 1, adding any set X of the tested face {A ∪ S : S ⊆ Base} gives a
-- family of fewer than k sets, so saturation forces the whole face, of 2^n sets (A is disjoint from
-- Base), into F; then |F| ≥ 2^n ≥ k - 1. Upper bound: in Fin (n + k) take k - 1 distinct subsets T_i
-- of Base, private points p_i = n + i and a = n + k - 1; F = {T_i ∪ {p_i}} with A = {a} is an
-- antichain of size k - 1 with distinct traces, and every X with a ∈ X ⊆ {a} ∪ Base is incomparable
-- to all members of F.

namespace OMA.S_arxiv_2306_10387_c2.Pf

lemma card_base (n N : ℕ) (h : n ≤ N) : (Base n N).card = n := by
  refine (?_ : _ = (Finset.range n).card).trans (Finset.card_range n)
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Base, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_range.2 hx
  · intro x _ y _ hxy
    exact Fin.ext hxy
  · intro b hb
    refine ⟨⟨b, by have := Finset.mem_range.1 hb; omega⟩, ?_, rfl⟩
    simp only [Base, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_range.1 hb

lemma lower (n k N : ℕ) (hN : n ≤ N) (hk : k - 1 ≤ 2 ^ n) (F : Finset (Finset (Fin N)))
    (hF : External n k F) : k - 1 ≤ F.card := by
  obtain ⟨A, hA, -, hsat, -⟩ := hF
  by_contra hlt
  have hlt := not_le.1 hlt
  have hface : ∀ S ∈ (Base n N).powerset, A ∪ S ∈ F := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    by_contra hX
    obtain ⟨H, hH, hcard, -⟩ := hsat (A ∪ S) Finset.subset_union_left
      (Finset.union_subset_union (le_refl A) hS) hX
    have h1 := Finset.card_le_card hH
    have h2 := Finset.card_insert_le (A ∪ S) F
    omega
  have hinj : Set.InjOn (fun S => A ∪ S) ((Base n N).powerset : Set (Finset (Fin N))) := by
    intro S hS S' hS' he
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hS hS'
    have e1 : (A ∪ S) ∩ Base n N = S := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hA,
        Finset.empty_union, Finset.inter_eq_left.2 hS]
    have e2 : (A ∪ S') ∩ Base n N = S' := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hA,
        Finset.empty_union, Finset.inter_eq_left.2 hS']
    rw [← e1, ← e2]
    exact congrArg (· ∩ Base n N) he
  have hsub : (Base n N).powerset.image (fun S => A ∪ S) ⊆ F := by
    intro X hX
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hX
    exact hface S hS
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, card_base n N hN] at hc
  omega

lemma upper (n k : ℕ) (hk2 : 2 ≤ k) (hk : k - 1 ≤ 2 ^ n) :
    ∃ F : Finset (Finset (Fin (n + k))), External n k F ∧ F.card = k - 1 := by
  set N := n + k
  set B := Base n N with hB
  have hPc : (B.powerset).card = 2 ^ n := by
    rw [Finset.card_powerset, card_base n N (by omega)]
  let e : {x // x ∈ B.powerset} ≃ Fin (B.powerset).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let T : Fin (k - 1) → Finset (Fin N) := fun i =>
    (e.symm (Fin.castLE (by omega) i)).1
  have hT : ∀ i, T i ⊆ B := fun i => Finset.mem_powerset.1 (e.symm _).2
  have hTinj : Function.Injective T := by
    intro i j h
    have := e.symm.injective (Subtype.ext h)
    exact Fin.castLE_injective _ this
  let p : Fin (k - 1) → Fin N := fun i => ⟨n + i.val, by omega⟩
  let a : Fin N := ⟨n + (k - 1), by omega⟩
  have hpB : ∀ i, p i ∉ B := by
    intro i h
    simp only [hB, Base, Finset.mem_filter, Finset.mem_univ, true_and, p] at h
    omega
  have haB : a ∉ B := by
    intro h
    simp only [hB, Base, Finset.mem_filter, Finset.mem_univ, true_and, a] at h
    omega
  have hpa : ∀ i, p i ≠ a := by
    intro i h
    have := congrArg Fin.val h
    simp only [p, a] at this
    omega
  have hpinj : ∀ i j, p i = p j → i = j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [p] at this
    exact Fin.ext (by omega)
  let G : Fin (k - 1) → Finset (Fin N) := fun i => insert (p i) (T i)
  have hGtr : ∀ i, G i ∩ B = T i := by
    intro i
    rw [Finset.insert_inter_of_notMem (hpB i), Finset.inter_eq_left.2 (hT i)]
  have hGinj : Function.Injective G := by
    intro i j h
    apply hTinj
    rw [← hGtr i, ← hGtr j, h]
  let F : Finset (Finset (Fin N)) := Finset.univ.image G
  have hFc : F.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hGinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨F, ⟨{a}, ?_, ?_, ?_, ?_⟩, hFc⟩
  · exact Finset.disjoint_singleton_left.2 haB
  · rintro ⟨H, hH, hcard, -⟩
    have := Finset.card_le_card hH
    omega
  · intro X haX hXB hXF
    refine ⟨insert X F, le_refl _, by rw [Finset.card_insert_of_notMem hXF, hFc]; omega, ?_⟩
    have haX' : a ∈ X := haX (Finset.mem_singleton_self a)
    have haG : ∀ j, a ∉ G j := by
      intro j h
      rcases Finset.mem_insert.1 h with h | h
      · exact hpa j h.symm
      · exact haB (hT j h)
    have hpX : ∀ i, p i ∉ X := by
      intro i h
      rcases Finset.mem_union.1 (hXB h) with h | h
      · exact hpa i (Finset.mem_singleton.1 h)
      · exact hpB i h
    intro U hU V hV hUV hsub
    rcases Finset.mem_insert.1 hU with hU1 | hU1 <;>
      rcases Finset.mem_insert.1 hV with hV1 | hV1
    · exact hUV (hU1.trans hV1.symm)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hV1
      rw [hU1] at hsub
      exact haG j (hsub haX')
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU1
      rw [hV1] at hsub
      exact hpX i (hsub (Finset.mem_insert_self _ _))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hU1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hV1
      have hij : i ≠ j := fun h => hUV (by rw [h])
      have hm := hsub (Finset.mem_insert_self (p i) (T i))
      rcases Finset.mem_insert.1 hm with h | h
      · exact hij (hpinj i j h)
      · exact hpB i (hT j h)
  · intro X hX Y hY hXY
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hY
    rw [hGtr, hGtr] at hXY
    rw [hTinj hXY]

end OMA.S_arxiv_2306_10387_c2.Pf

open OMA.S_arxiv_2306_10387_c2.Pf in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_10387_c2.main := by
  intro n k hk2 hk
  exact ⟨⟨n + k, by omega, upper n k hk2 hk⟩, fun N hN F hF => lower n k N hN hk F hF⟩
