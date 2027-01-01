import OMAStatements.S_mo_61782_c2

open Matrix Module Metric MeasureTheory
open scoped ENNReal Function

namespace Gap61782

-- Volume comparison as in Mathlib's Besicovitch.card_le_of_separated.
private lemma packing {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (f : I → E) {δ : ℝ} (hp : 0 < δ)
    (hb : ∀ i, δ + ‖f i‖ ≤ 2)
    (hs : ∀ i j, i ≠ j → δ + δ ≤ ‖f i - f j‖) :
    (Fintype.card I : ℝ) ≤ (2 / δ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have D : Set.Pairwise (↑(Finset.univ : Finset I) : Set I)
      (Disjoint on fun i => ball (f i) δ) := by
    intro i _ j _ h
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    exact hs i j h
  have sub : (⋃ i ∈ (Finset.univ : Finset I), ball (f i) δ) ⊆ ball (0 : E) 2 := by
    refine Set.iUnion₂_subset fun i _ => ball_subset_ball' ?_
    simpa using hb i
  have H := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset D (fun _ _ => measurableSet_ball)] at H
  have ht : (0 : ℝ) < 2 := by norm_num
  simp only [μ.addHaar_ball_of_pos _ hp, μ.addHaar_ball_of_pos _ ht, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at H
  have J := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne'
    measure_ball_lt_top.ne).1 H
  rw [div_pow, le_div_iff₀ (pow_pos hp _)]
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hp.le _)] using
    ENNReal.toReal_le_of_le_ofReal (pow_nonneg ht.le _) J

private lemma upper {ε : ℝ} (he : 0 < ε) (hl : ε < 1)
    {X Y : Type} [Fintype X] [Fintype Y] (M A : Matrix X Y ℝ)
    (hm : ∀ i j, M i j = 1 ∨ M i j = -1) (ha : ∀ i j, |A i j - M i j| ≤ ε) :
    (M.rank : ℝ) ≤ (2 / (1 - ε)) ^ A.rank := by
  classical
  let V := Submodule.span ℝ (Set.range A.col)
  let r : Set.range M.col → Y := fun x => x.property.choose
  have hr (x : Set.range M.col) : M.col (r x) = x.val := x.property.choose_spec
  let f : Set.range M.col → V := fun x =>
    ⟨A.col (r x), Submodule.subset_span ⟨r x, rfl⟩⟩
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  have hcard : finrank ℝ (Submodule.span ℝ (Set.range M.col)) ≤
      Fintype.card (Set.range M.col) := by
    simpa only [Set.toFinset_card] using finrank_span_le_card (R := ℝ) (Set.range M.col)
  refine le_trans (Nat.cast_le.mpr hcard) (packing f (sub_pos.mpr hl) ?_ ?_)
  · intro x
    suffices ‖A.col (r x)‖ ≤ 1 + ε by
      change 1 - ε + ‖A.col (r x)‖ ≤ 2
      linarith
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 1 + ε)).2
    intro i
    change ‖A i (r x)‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    have h := abs_le.mp (ha i (r x))
    rcases hm i (r x) with h' | h' <;> constructor <;> linarith
  · intro x y hxy
    have hn : M.col (r x) ≠ M.col (r y) := by
      rw [hr, hr]
      exact fun h => hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    change M i (r x) ≠ M i (r y) at hi
    refine le_trans ?_ (norm_le_pi_norm (A.col (r x) - A.col (r y)) i)
    change _ ≤ ‖A i (r x) - A i (r y)‖
    rw [Real.norm_eq_abs, le_abs]
    have hx := abs_le.mp (ha i (r x))
    have hy := abs_le.mp (ha i (r y))
    rcases hm i (r x) with h | h <;> rcases hm i (r y) with g | g
    · exact (hi (h.trans g.symm)).elim
    · left; linarith
    · right; linarith
    · exact (hi (h.trans g.symm)).elim

open Finset

private def agree {L q : ℕ} (x y : Fin L → Fin q) : ℕ :=
  (univ.filter fun i => x i = y i).card

private lemma weight {L q : ℕ} (x : Fin L → Fin q) :
    ∑ y : Fin L → Fin q, q ^ agree x y ≤ (2*q)^L := by
  let w := fun (i : Fin L) (j : Fin q) => if x i = j then q else 1
  have hw (i : Fin L) : ∑ j, w i j ≤ 2*q := by
    calc
      _ ≤ ∑ j : Fin q, ((if x i = j then q else 0) + 1) := by
        apply sum_le_sum
        intro j _
        dsimp [w]
        split <;> omega
      _ = 2*q := by simp [sum_add_distrib, two_mul]
  calc
    _ = ∑ y : Fin L → Fin q, ∏ i, w i (y i) := by
      apply sum_congr rfl
      intro y _
      simp [w, agree, ← prod_filter]
    _ = ∏ i, ∑ j, w i j := (Fintype.prod_sum w).symm
    _ ≤ ∏ _i : Fin L, 2*q := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hw i)
    _ = _ := by simp

-- A maximal code covers all words by agreement neighborhoods.
private lemma code (d t : ℕ) (hd : 1 ≤ d) (q : ℕ) (hq : q = 2 * 2^d) :
    ∃ c : Fin (2^t) → Fin (d*t) → Fin q, ∀ i j, i ≠ j → agree (c i) (c j) < t := by
  classical
  let W := Fin (d*t) → Fin q
  let good := fun s : Finset W => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → agree x y < t
  let S := univ.filter good
  have hn : S.Nonempty := ⟨∅, by simp [S, good]⟩
  obtain ⟨s, hs, hmax⟩ := exists_max_image S Finset.card hn
  have hg := (mem_filter.mp hs).2
  have cover (y : W) : ∃ x ∈ s, t ≤ agree x y := by
    by_contra! h
    have hy : y ∉ s := by
      intro hy
      have := h y hy
      simp [agree] at this
      exact this.not_ge (Nat.le_mul_of_pos_left t hd)
    have hi : insert y s ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha₁ <;> rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · simpa [agree, eq_comm] using h b hb
      · exact h a ha₁
      · exact hg a ha₁ b hb hab
    have := hmax _ hi
    rw [card_insert_of_notMem hy] at this
    omega
  have hp : 0 < q := by rw [hq]; positivity
  have bound : q^(d*t) * q^t ≤ s.card * (2*q)^(d*t) := by
    calc
      _ = ∑ _y : W, q^t := by simp [W]
      _ ≤ ∑ y : W, ∑ x ∈ s, q ^ agree x y := by
        apply sum_le_sum
        intro y _
        obtain ⟨x, hx, hxy⟩ := cover y
        exact (Nat.pow_le_pow_right hp hxy).trans
          (single_le_sum (f := fun z => q ^ agree z y) (fun _ _ => Nat.zero_le _) hx)
      _ = ∑ x ∈ s, ∑ y : W, q ^ agree x y := sum_comm
      _ ≤ ∑ _x ∈ s, (2*q)^(d*t) := sum_le_sum fun x _ => weight x
      _ = _ := by simp
  have hc : 2^t ≤ s.card := by
    apply le_of_mul_le_mul_right _ (show 0 < (2*q)^(d*t) by positivity)
    refine le_trans (le_of_eq ?_) bound
    have he : q^t = 2^t * 2^(d*t) := by rw [hq, mul_pow, pow_mul]
    rw [he, mul_pow]
    ring
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^t)) ≤ Fintype.card s by simpa using hc)
  exact ⟨fun i => (e i).val, fun i j hij =>
    hg _ (e i).property _ (e j).property (fun h => hij (e.injective (Subtype.ext h)))⟩


private def signEq (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 1 else -1

private lemma full (n : ℕ) (hn : 2 < n) : (signEq n).rank = n := by
  classical
  suffices IsUnit (signEq n) by rw [rank_of_isUnit _ this, Fintype.card_fin]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have eval (v : Fin n → ℝ) (i : Fin n) :
      (signEq n).mulVec v i = 2 * v i - ∑ j, v j := by
    change (∑ j, signEq n i j * v j) = _
    calc
      _ = ∑ j, ((if i = j then 2 * v j else 0) - v j) := by
        apply sum_congr rfl
        intro j _
        simp only [signEq, Matrix.of_apply]
        split <;> ring
      _ = _ := by simp [sum_sub_distrib]
  intro u v h
  have he (i : Fin n) : 2 * (u i - v i) = (∑ j, u j) - ∑ j, v j := by
    have H := congrFun h i
    rw [eval, eval] at H
    linarith
  have H := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at H
  have hz := sub_eq_zero.mpr H
  rw [← sub_mul] at hz
  have hne : (2 : ℝ) < n := by exact_mod_cast hn
  have hh := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne.ne)
  funext i
  linarith [he i]

-- Factor the approximation through position-symbol pairs.
private lemma approx {n L q : ℕ} (c : Fin n → Fin L → Fin q) (hL : 0 < L)
    {ε : ℝ} (he : 0 < ε)
    (hc : ∀ i j, i ≠ j → 2 * (agree (c i) (c j) : ℝ) ≤ ε * L) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |A i j - signEq n i j| ≤ ε) ∧ A.rank ≤ L*q := by
  let B : Matrix (Fin n) (Fin L × Fin q) ℝ := Matrix.of fun i p =>
    (if c i p.1 = p.2 then 1 else -1) / (L : ℝ)
  let D : Matrix (Fin L × Fin q) (Fin n) ℝ := Matrix.of fun p j =>
    if c j p.1 = p.2 then 1 else 0
  refine ⟨B * D, ?_, (rank_mul_le_left B D).trans ?_⟩
  · intro i j
    have hp : (0 : ℝ) < L := by exact_mod_cast hL
    have ev : (B * D) i j = (2 * (agree (c i) (c j) : ℝ) - L) / L := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      calc
        _ = ∑ a : Fin L, (2 * (if c i a = c j a then (1 : ℝ) else 0) - 1) / L := by
          apply sum_congr rfl
          intro a _
          simp only [B, D, Matrix.of_apply, mul_ite, mul_one, mul_zero, sum_ite_eq,
            mem_univ, if_true]
          split <;> ring
        _ = _ := by
          rw [← Finset.sum_div, sum_sub_distrib, ← Finset.mul_sum, sum_boole]
          simp [agree]
    rw [ev]
    by_cases h : i = j
    · subst j
      simp [signEq, agree, two_mul, hp.ne', he.le]
    · simp only [signEq, Matrix.of_apply, if_neg h]
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hp]
        nlinarith [Nat.cast_nonneg (α := ℝ) (agree (c i) (c j))]
      · rw [sub_le_iff_le_add, div_le_iff₀ hp]
        linarith [hc i j h]
  · simpa using B.rank_le_card_width


end Gap61782

open Gap61782

theorem OMA.solution : type_of% @OMA.S_mo_61782_c2.main := by
  intro ε he hl
  refine ⟨fun _ _ _ _ M A => upper he hl M A, ?_⟩
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / ε)
  have hd' : 0 < d := by
    exact_mod_cast (show (0 : ℝ) < d from lt_trans (by positivity) hd)
  let q := 2 * 2^d
  refine ⟨d*q, fun k => ?_⟩
  obtain ⟨c, hc⟩ := code d (k+2) hd' q rfl
  have H (i j : Fin (2^(k+2))) (h : i ≠ j) :
      2 * (agree (c i) (c j) : ℝ) ≤ ε * ↑(d*(k+2)) := by
    have ht : (agree (c i) (c j) : ℝ) ≤ ↑(k+2 : ℕ) := by
      exact_mod_cast (hc i j h).le
    rw [Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul (by linarith [(div_lt_iff₀ he).mp hd]) ht (by positivity) (by positivity)
  obtain ⟨A, ha, hr⟩ := approx c (by positivity) he H
  refine ⟨signEq _, A, ?_, ha, full _ ?_, ?_⟩
  · intro i j
    simp only [signEq, Matrix.of_apply]
    split <;> simp
  · exact lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  · exact hr.trans (le_of_eq (by ring))

