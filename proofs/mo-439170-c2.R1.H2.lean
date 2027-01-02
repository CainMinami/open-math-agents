import OMAReductions.R_mo_439170_c2_R1

-- Proof of mo-439170-c2.R1.H2: existence of a nontrivial automorphism of the prime-support simplex complex.
-- Swaps two distinct infinite proper subsets of odd primes, which can only appear in simplices of cardinality <= 2.
-- Credit: @tanaeem-moosa

namespace OMA.R_mo_439170_c2_R1_H2

open OMA.S_mo_439170_c2

private lemma P_eq_univ_of_infinite {x : ℤ} (h : (P x).Infinite) : P x = Set.univ := by
  by_contra hne
  have hx : x ≠ 0 := by
    intro hx0; apply hne; subst hx0; ext p; simp [P]
  have hsub : P x ⊆ {p : OddPrime | p.val ≤ x.natAbs} := by
    intro p hp
    have hd : p.val ∣ x.natAbs := by
      have : (p.val : ℤ) ∣ x := hp
      exact_mod_cast Int.dvd_natAbs.mpr this
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd
  have hfin : ({p : OddPrime | p.val ≤ x.natAbs}).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    exact (Set.finite_Iic x.natAbs).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp)
  exact h (hfin.subset hsub)

private lemma ncard_le_two_of_mem_simplex {S : Set Vertex} {U : Vertex}
    (hS : Simplex S) (hU : U ∈ S) (hinf : U.Infinite) (hne : U ≠ Set.univ) : S.ncard ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hfin := hS.1
  have h1 : (S \ {U}).ncard + 1 = S.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hU]
    have hpos : 1 ≤ S.ncard := by omega
    omega
  obtain ⟨B, hB⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {U}).ncard ≠ 0)
  have h2 : ((S \ {U}) \ {B}).ncard + 1 = (S \ {U}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hB]
    have hpos : 1 ≤ (S \ {U}).ncard := by omega
    omega
  obtain ⟨C, hC⟩ := Set.nonempty_of_ncard_ne_zero (by omega : ((S \ {U}) \ {B}).ncard ≠ 0)
  have hBU : B ≠ U := hB.2
  have hCU : C ≠ U := hC.1.2
  have hCB : C ≠ B := hC.2
  obtain ⟨x, _, hx, _, _⟩ := hS.2 U hU B hB.1 C hC.1.1 hBU.symm hCU.symm hCB.symm
  exact hne (hx.symm.trans (P_eq_univ_of_infinite (hx ▸ hinf)))

private lemma exists_two_inf_proper :
    ∃ U W : Vertex, U ≠ W ∧ U.Infinite ∧ U ≠ Set.univ ∧ W.Infinite ∧ W ≠ Set.univ := by
  have hinf : Infinite OddPrime := by
    have : Set.Infinite {p : ℕ | p.Prime ∧ 2 < p} :=
      (Nat.infinite_setOfPred_prime.sdiff (Set.finite_Iic 2)).mono fun p hp =>
        ⟨hp.1, by exact lt_of_not_ge (fun h => hp.2 h)⟩
    exact Set.infinite_coe_iff.mpr this
  let emb : ℕ ↪ OddPrime := Infinite.natEmbedding OddPrime
  let U : Vertex := Set.range (fun k : ℕ => emb (2 * k))
  let W : Vertex := Set.range (fun k : ℕ => emb (2 * k + 1))
  have hUinf : U.Infinite := Set.infinite_range_of_injective fun a b hab => by
    have := emb.injective hab; omega
  have hWinf : W.Infinite := Set.infinite_range_of_injective fun a b hab => by
    have := emb.injective hab; omega
  have h1notU : emb 1 ∉ U := by
    rintro ⟨k, hk⟩; have := emb.injective hk; omega
  have h0notW : emb 0 ∉ W := by
    rintro ⟨k, hk⟩; have := emb.injective hk; omega
  have hUne : U ≠ Set.univ := fun h => h1notU (by rw [h]; trivial)
  have hWne : W ≠ Set.univ := fun h => h0notW (by rw [h]; trivial)
  have hUW : U ≠ W := fun h => h1notU (by rw [h]; exact ⟨0, rfl⟩)
  exact ⟨U, W, hUW, hUinf, hUne, hWinf, hWne⟩

private lemma simplex_of_ncard_le_two {S : Set Vertex} (hfin : S.Finite) (hle : S.ncard ≤ 2) :
    Simplex S := by
  refine ⟨hfin, fun A hA B hB C hC hAB hAC hBC => ?_⟩
  exfalso
  have hsub : ({A, B, C} : Set Vertex) ⊆ S := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({A, B, C} : Set Vertex).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hAB, hAC]),
        Set.ncard_insert_of_notMem (by simp [hBC]),
        Set.ncard_singleton]
  have := Set.ncard_le_ncard hsub hfin
  omega

private lemma swap_preserves_simplex {U W : Vertex}
    (hUinf : U.Infinite) (hUne : U ≠ Set.univ) (hWinf : W.Infinite) (hWne : W ≠ Set.univ)
    {S : Set Vertex} (hS : Simplex S) : Simplex (Equiv.swap U W '' S) := by
  let e := Equiv.swap U W
  have hfin : (e '' S).Finite := hS.1.image e
  by_cases hU : U ∈ S
  · have hle := ncard_le_two_of_mem_simplex hS hU hUinf hUne
    exact simplex_of_ncard_le_two hfin (by rwa [Set.ncard_image_of_injective _ e.injective])
  · by_cases hW : W ∈ S
    · have hle := ncard_le_two_of_mem_simplex hS hW hWinf hWne
      exact simplex_of_ncard_le_two hfin (by rwa [Set.ncard_image_of_injective _ e.injective])
    · have himg : e '' S = S := by
        ext X; simp only [Set.mem_image]
        constructor
        · rintro ⟨Y, hY, rfl⟩
          have hYU : Y ≠ U := fun h => hU (h ▸ hY)
          have hYW : Y ≠ W := fun h => hW (h ▸ hY)
          simpa [e, Equiv.swap_apply_of_ne_of_ne hYU hYW] using hY
        · intro hX
          have hXU : X ≠ U := fun h => hU (h ▸ hX)
          have hXW : X ≠ W := fun h => hW (h ▸ hX)
          exact ⟨X, hX, Equiv.swap_apply_of_ne_of_ne hXU hXW⟩
      rw [himg]; exact hS

end OMA.R_mo_439170_c2_R1_H2

theorem OMA.solution : OMA.R_mo_439170_c2_R1.H2 := by
  obtain ⟨U, W, hUW, hUinf, hUne, hWinf, hWne⟩ := OMA.R_mo_439170_c2_R1_H2.exists_two_inf_proper
  let e := Equiv.swap U W
  refine ⟨e, fun S => ⟨?_, ?_⟩, ?_⟩
  · exact OMA.R_mo_439170_c2_R1_H2.swap_preserves_simplex hUinf hUne hWinf hWne
  · intro h
    have hinv : e '' (e '' S) = S := by
      ext X; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩; simpa [e, Equiv.swap_apply_self] using hZ
      · intro hX; exact ⟨e X, ⟨X, hX, rfl⟩, Equiv.swap_apply_self U W X⟩
    rw [← hinv]
    exact OMA.R_mo_439170_c2_R1_H2.swap_preserves_simplex hUinf hUne hWinf hWne h
  · intro h1
    have : e U = U := by rw [h1]; rfl
    exact hUW (Equiv.swap_apply_left U W ▸ this).symm
