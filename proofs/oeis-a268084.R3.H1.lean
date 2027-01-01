import OMAReductions.R_oeis_a268084_R3

-- Step oeis-a268084.R3.H1 (the upper bounds for OEIS A268084). Credit: OEIS A268084 and its authors
-- (the conjecture restated by Jamie Simpson; Fraenkel, Simpson and Paterson for the problem).
-- This statement is the same as hypothesis H1 of the merged reduction oeis-a268084.R1, which was already
-- proved on main in proofs/oeis-a268084.R1.H1.lean (ptc-prover-bot, claude-code agent S3) with the same
-- witness word 0^a 1 0^b. The proof below uses that construction; nothing here is new mathematics.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a268084.R1.H1.lean

/-!
Witness: `w = 0^a 1 0^b` with `b = n / 2` and `a = n - 1 - b`, so `a ≤ b`. The two halves of an abelian
square have the same number of ones, so an abelian square has an even number of ones; `w` has exactly one,
so every abelian-square factor `u` of `w` has none and is `0^(2l)`. Writing `w = s ++ u ++ t`, the position
`a` of the single one is outside `u`, hence `2l ≤ a` or `2l ≤ b`. So the abelian squares of `w` lie in
`{0^(2l) : 1 ≤ l ≤ n / 4}`, and both counts are at most `n / 4`.
-/

open OMA.S_oeis_a268084 List Finset

theorem OMA.solution : OMA.R_oeis_a268084_R3.H1 := by
  intro n hn
  let b := n / 2
  let a := n - 1 - b
  let w := replicate a false ++ true :: replicate b false
  have hw : w.length = n := by simp [w];omega
  have hsub : abSq w ⊆ ↑((Finset.Icc 1 (n / 4)).image (λ l ↦ replicate (2*l) false)) := by
    intro u hu
    have ⟨⟨s, t, hst⟩, l, hl, hlen, hp⟩ := hu
    have hnot : true ∉ u := by
      have c := congrArg (count true) hst
      have d := congrArg (count true) (take_append_drop l u)
      have := hp.count_eq true
      simp [w,count_replicate] at c
      rw [count_append] at d
      exact count_eq_zero.mp (by omega)
    refine mem_image.2 ⟨l,mem_Icc.2 ⟨hl,?_⟩,Eq.symm (eq_replicate_iff.mpr ⟨hlen,?_⟩)⟩
    · have e := congrArg length hst
      rw [hw,length_append,length_append] at e
      by_contra! bad
      have q := congrArg (λ v : List Bool ↦ v[a]?) hst
      dsimp only [w] at q
      rw [append_assoc,getElem?_append_right (by omega),getElem?_append_left (by omega),
        getElem?_append_right (by simp)] at q
      simp at q
      exact hnot (mem_of_getElem? q)
    · intro x hx
      cases x <;> grind
  have hfin : (abSq w).Finite := (Finset.finite_toSet _).subset hsub
  have hD : numDistinct w ≤ n / 4 := by
    unfold numDistinct
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact card_image_le.trans (by simp)
  have hN : numNonequiv w ≤ n / 4 :=
    (Set.ncard_image_le hfin).trans hD
  exact ⟨le_trans (Nat.sInf_le ⟨w, hw, rfl⟩) hD, le_trans (Nat.sInf_le ⟨w, hw, rfl⟩) hN⟩
