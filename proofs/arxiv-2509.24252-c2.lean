import OMAStatements.S_arxiv_2509_24252_c2

open OMA.S_arxiv_2509_24252_c2
open MvPolynomial

namespace OMA.P_arxiv_2509_24252_c2

private theorem memShape (i j : ℕ) :
    (i, j) ∈ lam4411 ↔ (i < 2 ∧ j < 4) ∨ (2 ≤ i ∧ i < 4 ∧ j = 0) := by
  rw [lam4411, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    have hi' : i < 4 := hi
    interval_cases i <;> simp_all
  · intro h
    have hi : i < 4 := by omega
    refine ⟨hi, ?_⟩
    interval_cases i <;> simp_all

private def filling (i j : ℕ) : ℕ :=
  ([[1, 1, 2, 4], [2, 3, 4, 5], [3], [5]].getD i []).getD j 0

private def S : SemistandardYoungTableau lam4411 where
  entry := filling
  row_weak' := by
    intro i j k hj hk
    have h := (memShape i k).mp hk
    have hi : i < 4 := by omega
    have hk' : k < 4 := by omega
    interval_cases i <;> interval_cases k <;> interval_cases j <;> first | omega | decide
  col_strict' := by
    intro i k j hi hk
    have h := (memShape k j).mp hk
    have hk' : k < 4 := by omega
    have hj : j < 4 := by omega
    interval_cases k <;> interval_cases i <;> interval_cases j <;> first | omega | decide
  zeros' := by
    intro i j h
    have hn := mt (memShape i j).2 h
    cases i with
    | zero =>
      have hj : 4 ≤ j := by omega
      simp [filling, List.getD_eq_default, hj]
    | succ i =>
      cases i with
      | zero =>
        have hj : 4 ≤ j := by omega
        simp [filling, List.getD_eq_default, hj]
      | succ i =>
        cases i with
        | zero =>
          have hj : 1 ≤ j := by omega
          exact List.getD_eq_default [3] 0 hj
        | succ i =>
          cases i with
          | zero =>
            have hj : 1 ≤ j := by omega
            exact List.getD_eq_default [5] 0 hj
          | succ i =>
            simp [filling, List.getD_eq_default]

private theorem entryBounds {c : ℕ × ℕ} (hc : c ∈ lam4411.cells) :
    1 ≤ S c.1 c.2 ∧ S c.1 c.2 ≤ 5 := by
  obtain ⟨i, j⟩ := c
  have h := (memShape i j).mp ((YoungDiagram.mem_cells _).mp hc)
  have hi : i < 4 := by omega
  have hj : j < 4 := by omega
  interval_cases i <;> interval_cases j <;> first | omega | decide

private theorem content : HasContent S mu22222 := by
  refine ⟨fun c hc => (entryBounds hc).1, ?_⟩
  intro i
  by_cases hi : i < 5
  · have hr := YoungDiagram.rowLen_ofRowLens (w := [2, 2, 2, 2, 2])
      (hw := by decide) ⟨i, hi⟩
    change mu22222.rowLen i = [2, 2, 2, 2, 2][i] at hr
    have hr' : mu22222.rowLen i = 2 := hr.trans (by interval_cases i <;> rfl)
    rw [hr']
    interval_cases i <;> decide
  · have hr : mu22222.rowLen i = 0 := by
      by_contra hn
      have hc : (i, 0) ∈ mu22222 := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
      obtain ⟨hh, _⟩ := YoungDiagram.mem_ofRowLens.mp hc
      exact hi hh
    rw [hr, Finset.card_eq_zero]
    exact Finset.filter_false_of_mem fun c hc he => by have := (entryBounds hc).2; omega

private theorem reading :
    readingCells lam4411 = [(3, 0), (2, 0), (1, 0), (1, 1), (1, 2), (1, 3),
      (0, 0), (0, 1), (0, 2), (0, 3)] := by
  have h (i : ℕ) : i < lam4411.colLen 0 ↔ i < 4 := by
    rw [← YoungDiagram.mem_iff_lt_colLen, memShape]
    omega
  have hl : lam4411.colLen 0 = 4 := by have := h 3; have := h 4; omega
  unfold readingCells
  rw [hl]
  rw [show (List.range 4).reverse = [3, 2, 1, 0] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil]
  have hr (i : Fin 4) : lam4411.rowLen i = [4, 4, 1, 1][i.val] :=
    YoungDiagram.rowLen_ofRowLens (w := [4, 4, 1, 1]) i
  rw [show lam4411.rowLen 3 = 1 from hr 3, show lam4411.rowLen 2 = 1 from hr 2,
    show lam4411.rowLen 1 = 4 from hr 1, show lam4411.rowLen 0 = 4 from hr 0]
  decide

private theorem equalLabels : cochargeLabel S (2, 0) = cochargeLabel S (3, 0) := by
  unfold cochargeLabel readingWord
  rw [reading]
  decide

private abbrev Cell := {c : ℕ × ℕ // c ∈ lam4411.cells}

private theorem cellBounds (c : Cell) :
    (c.val.1 < 2 ∧ c.val.2 < 4) ∨ (2 ≤ c.val.1 ∧ c.val.1 < 4 ∧ c.val.2 = 0) :=
  (memShape _ _).mp ((YoungDiagram.mem_cells _).mp c.property)

private def cellRank (c : Cell) : Fin mu22222.card :=
  ⟨if c.val.1 < 2 then 4 * c.val.1 + c.val.2 else c.val.1 + 6, by
    change _ < 10
    have := cellBounds c
    split <;> omega⟩

private noncomputable def standard : StandardTableau mu22222.card lam4411 where
  toEquiv := Equiv.ofBijective cellRank (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_coe, Fintype.card_fin]; decide⟩
    intro c d h
    have hc := cellBounds c
    have hd := cellBounds d
    have he := congrArg Fin.val h
    simp only [cellRank] at he
    apply Subtype.ext
    apply Prod.ext <;> split at he <;> split at he <;> omega)
  row_lt := by
    intro c d hr hc
    have h := cellBounds c
    have h' := cellBounds d
    change (cellRank c).val < (cellRank d).val
    simp only [cellRank]
    split <;> split <;> omega
  col_lt := by
    intro c d hc hr
    have h := cellBounds c
    have h' := cellBounds d
    change (cellRank c).val < (cellRank d).val
    simp only [cellRank]
    split <;> split <;> omega

private theorem vanishes (T : StandardTableau mu22222.card lam4411) : higherSpecht S T = 0 := by
  classical
  let u : Cell := ⟨(2, 0), by decide⟩
  let v : Cell := ⟨(3, 0), by decide⟩
  let x := T.toEquiv u
  let y := T.toEquiv v
  let z := Equiv.swap x y
  have hxy : x ≠ y := fun h => (by decide : u ≠ v) (T.toEquiv.injective h)
  have hcol (i) : (T.toEquiv.symm (z i)).val.2 = (T.toEquiv.symm i).val.2 := by
    by_cases hx : i = x
    · subst i
      simp [z, x, y, u, v]
    by_cases hy : i = y
    · subst i
      simp [z, x, y, u, v]
    simp [z, Equiv.swap_apply_def, hx, hy]
  rw [higherSpecht, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  have rowFixed (c : Cell) (hc : c.val.1 = 2 ∨ c.val.1 = 3) : a (T.toEquiv c) = T.toEquiv c := by
    have h := (Finset.mem_filter.mp ha).2 (T.toEquiv c)
    rw [Equiv.symm_apply_apply] at h
    have hb := cellBounds (T.toEquiv.symm (a (T.toEquiv c)))
    have hd := cellBounds c
    have he : T.toEquiv.symm (a (T.toEquiv c)) = c := by
      apply Subtype.ext
      exact Prod.ext h (by omega)
    simpa using congrArg T.toEquiv he
  have hx : a x = x := rowFixed u (Or.inl rfl)
  have hy : a y = y := rowFixed v (Or.inr rfl)
  let f (b : Equiv.Perm (Fin mu22222.card)) : MvPolynomial (Fin mu22222.card) ℚ :=
    ((Equiv.Perm.sign b : ℤ) : ℚ) • rename (b * a) (monomialTS S T)
  change ∑ b ∈ colGroup T, f b = 0
  apply CharZero.eq_neg_self_iff.mp
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.mulRight z) ?_ ?_
  · intro b
    simp only [Equiv.coe_mulRight, colGroup, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.mul_apply]
    constructor
    · intro h i
      exact (h (z i)).trans (hcol i)
    · intro h i
      have hz : z (z i) = i := by simpa [z] using z.left_inv i
      simpa only [hz, hcol] using h (z i)
  · intro b _
    have hm : rename (b * a) (monomialTS S T) =
        rename ((b * z) * a) (monomialTS S T) := by
      simp only [monomialTS, map_prod, map_pow, rename_X]
      refine Fintype.prod_equiv (Equiv.swap u v) _ _ ?_
      intro c
      by_cases hu : c = u
      · subst c
        rw [Equiv.swap_apply_left]
        change X (b (a x)) ^ cochargeLabel S (2, 0) =
          X (b (z (a y))) ^ cochargeLabel S (3, 0)
        simp [hx, hy, z, equalLabels]
      by_cases hv : c = v
      · subst c
        rw [Equiv.swap_apply_right]
        change X (b (a y)) ^ cochargeLabel S (3, 0) =
          X (b (z (a x))) ^ cochargeLabel S (2, 0)
        simp [hx, hy, z, equalLabels]
      have hax : a (T.toEquiv c) ≠ x := fun h =>
        hu (T.toEquiv.injective (a.injective (h.trans hx.symm)))
      have hay : a (T.toEquiv c) ≠ y := fun h =>
        hv (T.toEquiv.injective (a.injective (h.trans hy.symm)))
      simp [Equiv.Perm.mul_apply, z, Equiv.swap_apply_def, hu, hv, hax, hay]
    change f b = -f (b * z)
    unfold f
    rw [← hm]
    simp [z, map_mul, Equiv.Perm.sign_swap hxy]

end OMA.P_arxiv_2509_24252_c2

open OMA.P_arxiv_2509_24252_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24252_c2.main := by
  have hb : ¬ DescendsToBasis mu22222 := by
    intro h
    have hm : (0 : MvPolynomial (Fin mu22222.card) ℚ) ∈ gillespieRhoadesSet mu22222 :=
      ⟨lam4411, S, standard, content, (vanishes standard).symm⟩
    have hz : 0 ∈ Ideal.Quotient.mk (tanisakiIdeal mu22222) '' gillespieRhoadesSet mu22222 :=
      ⟨0, hm, map_zero _⟩
    exact h.1.ne_zero hz rfl
  exact ⟨fun h => hb (h _), hb, S, content, vanishes⟩
