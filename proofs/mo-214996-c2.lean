import OMAStatements.S_mo_214996_c2
open Matrix Polynomial MeasureTheory OMA.S_mo_214996_c2

private lemma positiveProduct {ι : Type} [DecidableEq ι] (s : Finset ι)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (k : ℕ) :
    0 ≤ (∏ i ∈ s, (X + C (b i))).coeff k := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [coeff_one]; split <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, coeff_mul]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ (ih _)
    rw [coeff_add, coeff_X, coeff_C]
    split_ifs <;> linarith [hb i]


private lemma criterion {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    largest v ≤ t ↔ passes v t := by
  unfold largest passes
  dsimp only
  rw [Finset.sup'_le_iff]
  have h : (path v).IsHermitian := by
    unfold Matrix.IsHermitian path
    simp [add_comm]
  let b := fun i => t - h.eigenvalues i
  let q : ℝ[X] := ∏ i, (X + C (b i))
  have eq : (path v).charpoly.comp (X + C t) = q := by
    rw [h.charpoly_eq, Polynomial.prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    simp [b, sub_comp, ← add_sub_assoc]
  rw [eq]
  constructor
  · intro hl k _
    exact positiveProduct _ b (fun i => sub_nonneg.mpr (hl i (Finset.mem_univ _))) k
  · intro hc i _
    by_contra! hi
    let x := h.eigenvalues i - t
    have hx : 0 < x := sub_pos.mpr hi
    have hz : q.eval x = 0 := by
      unfold q
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [x, b]
    have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (monic_X_add_C (b j)).ne_zero
    have hp : 0 < q.eval x := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      apply Finset.sum_pos
      · intro k hk
        exact mul_pos (lt_of_le_of_ne (hc k hk) (Ne.symm (mem_support_iff.mp hk))) (pow_pos hx k)
      · exact ⟨_, natDegree_mem_support_of_nonzero hq⟩
    exact (ne_of_gt hp) hz

theorem OMA.solution : type_of% @OMA.S_mo_214996_c2.main := by
  classical
  intro n m a p _ _ _ Ω _ μ _ W hm hw t
  let s := Finset.univ.filter (fun w : Fin n → Fin m => passes (a ∘ w) t)
  let f := fun w => {ω | W ω = w}
  have he : {ω | largest (a ∘ W ω) ≤ t} = ⋃ w ∈ s, f w := by
    ext ω
    simp [s, f, criterion]
  have hd : (↑s : Set (Fin n → Fin m)).PairwiseDisjoint f := by
    intro u _ v _ huv
    exact Set.disjoint_left.mpr fun ω hu hv => huv ((show W ω = u from hu).symm.trans hv)
  rw [he, measureReal_biUnion_finset hd (fun w _ => hm w)]
  exact Finset.sum_congr rfl fun w _ => hw w
