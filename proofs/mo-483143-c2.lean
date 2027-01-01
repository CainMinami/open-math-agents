import OMAStatements.S_mo_483143_c2

open Finset OMA.S_mo_483143_c2
namespace ChainCount
variable {n : ℕ} (F : Finset (Finset (Fin n)))
noncomputable def count (d : ℕ) (A : Finset (Fin n)) (b : Bool) : ℝ :=
  Nat.card (Labels F d A b)

lemma step (d : ℕ) (A : Finset (Fin n)) (b : Bool) :
    count F (d+1) A b =
      (if b then ((below F A).card : ℝ) ^ (below F A).card else 1) *
      ∏ B ∈ (below F A).erase A, count F d B (!b) := by
  unfold count
  rw [Labels, Nat.card_prod, Nat.card_pi, Nat.cast_mul, Nat.cast_prod]
  congr 1
  · cases b <;> simp [Nat.card_eq_fintype_card]
  · exact prod_attach ((below F A).erase A) (fun B => count F d B (!b))

lemma positiveCount (d : ℕ) (A : Finset (Fin n)) (b : Bool) :
    0 < count F d A b := by
  induction d generalizing A b with
  | zero => simp [count, Labels]
  | succ d ih =>
    rw [step]
    apply mul_pos _ (prod_pos fun B _ => ih B _)
    split
    · by_cases h : (below F A).card = 0
      · simp [h]
      · exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) _
    · exact one_pos

noncomputable def score (d : ℕ) (A : Finset (Fin n)) :=
  Real.logb 2 (count F d A true) - Real.logb 2 (count F d A false)

lemma recurrence (d : ℕ) (A : Finset (Fin n)) (ha : A ∈ F) :
    score F (d+1) A = (below F A).card * Real.logb 2 (below F A).card -
      ∑ B ∈ (below F A).erase A, score F d B := by
  have hw : 0 < ((below F A).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨A, mem_filter.mpr ⟨ha, Subset.rfl⟩⟩)
  unfold score
  rw [step, step]
  simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, one_mul]
  rw [Real.logb_mul (pow_pos hw _).ne'
    (prod_pos fun B _ => positiveCount F d B false).ne', Real.logb_pow,
    Real.logb_prod _ _ (fun B _ => (positiveCount F d B false).ne'),
    Real.logb_prod _ _ (fun B _ => (positiveCount F d B true).ne'), sum_sub_distrib]
  ring

lemma stable (A : Finset (Fin n)) (ha : A ∈ F) (d e : ℕ)
    (hd : A.card < d) (he : A.card < e) : score F d A = score F e A := by
  induction A using Finset.strongInductionOn generalizing d e with
  | _ A ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases e with
      | zero => omega
      | succ e =>
        rw [recurrence F d A ha, recurrence F e A ha]
        congr 1
        apply sum_congr rfl
        intro B hb
        obtain ⟨hne, hb⟩ := mem_erase.mp hb
        obtain ⟨hf, hsub⟩ := mem_filter.mp hb
        have ht := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have := card_lt_card ht
        exact ih B ht hf d e (by omega) (by omega)

lemma cumulative (hu : ∀ B ∈ F, ∀ C ∈ F, B ∪ C ∈ F) (S : Finset (Fin n)) :
    (below F S).card * Real.logb 2 (below F S).card =
      ∑ B ∈ below F S, score F (B.card+1) B := by
  by_cases h : (below F S).Nonempty
  · obtain ⟨M, hm, hmax⟩ := exists_max_image _ Finset.card h
    obtain ⟨hf, hs⟩ := mem_filter.mp hm
    have heq : below F S = below F M := by
      ext B
      simp only [below, mem_filter]
      constructor
      · rintro ⟨hb, hbs⟩
        have hle := hmax (M ∪ B) (mem_filter.mpr ⟨hu M hf B hb, union_subset hs hbs⟩)
        have he : M = M ∪ B := eq_of_subset_of_card_le subset_union_left hle
        exact ⟨hb, he.symm ▸ (show B ⊆ M ∪ B from subset_union_right)⟩
      · exact fun ⟨hb, ht⟩ => ⟨hb, ht.trans hs⟩
    rw [heq, ← sum_erase_add _ _ (show M ∈ below F M from mem_filter.mpr ⟨hf, Subset.rfl⟩),
      recurrence F M.card M hf]
    have eqsum : (∑ B ∈ (below F M).erase M, score F (B.card+1) B) =
        ∑ B ∈ (below F M).erase M, score F M.card B := by
      apply sum_congr rfl
      intro B hb
      obtain ⟨hne, hb⟩ := mem_erase.mp hb
      obtain ⟨hb, hbm⟩ := mem_filter.mp hb
      exact stable F B hb _ _ (by omega) (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hbm, hne⟩))
    rw [eqsum]
    ring
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma cancel (A B : Finset (Fin n)) (hne : B ≠ A) :
    (∑ S ∈ A.powerset with B ⊆ S, (-1 : ℝ) ^ (A.card - S.card)) = 0 := by
  by_cases h : B ⊆ A
  · have hn : (A \ B).Nonempty := nonempty_iff_ne_empty.mpr fun he =>
      hne (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp he))
    have hz : (∑ T ∈ (A \ B).powerset, (-1 : ℝ) ^ T.card) = 0 := by
      exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty hn
    refine Eq.trans ?_ hz
    refine sum_bij' (fun S _ => A \ S) (fun T _ => A \ T) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      obtain ⟨_, hbs⟩ := mem_filter.mp hs
      exact mem_powerset.mpr fun i hi =>
        mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, fun hb => (mem_sdiff.mp hi).2 (hbs hb)⟩
    · intro T ht
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩
      intro i hi
      exact mem_sdiff.mpr ⟨h hi, fun hit => (mem_sdiff.mp (mem_powerset.mp ht hit)).2 hi⟩
    · exact fun S hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hs).1)
    · exact fun T ht => Finset.sdiff_sdiff_eq_self ((mem_powerset.mp ht).trans sdiff_subset)
    · intro S hs
      rw [card_sdiff_of_subset (mem_powerset.mp (mem_filter.mp hs).1)]
  · have he : (A.powerset.filter fun S => B ⊆ S) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      obtain ⟨hs, hbs⟩ := mem_filter.mp hs
      exact h (hbs.trans (mem_powerset.mp hs))
    rw [he, sum_empty]

lemma invert (hu : ∀ B ∈ F, ∀ C ∈ F, B ∪ C ∈ F) (A : Finset (Fin n)) (ha : A ∈ F) :
    q F A = score F (A.card+1) A := by
  unfold q
  simp_rw [cumulative F hu, below, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, sum_eq_single A]
  · rw [← sum_filter]
    have he : (A.powerset.filter fun S => A ⊆ S) = {A} := by
      ext S
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun ⟨h,k⟩ => Subset.antisymm h k, by rintro rfl; exact ⟨Subset.rfl, Subset.rfl⟩⟩
    rw [he, sum_singleton]
    simp
  · intro B _ hne
    rw [← sum_filter, ← sum_mul, cancel A B hne, zero_mul]
  · exact fun h => (h ha).elim

end ChainCount

open ChainCount

theorem OMA.solution : type_of% @OMA.S_mo_483143_c2.main := by
  intro n F hu A ha
  change (2 : ℝ) ^ q F A = count F (A.card+1) A true / count F (A.card+1) A false
  have hp := positiveCount F (A.card+1) A true
  have hn := positiveCount F (A.card+1) A false
  rw [invert F hu A ha, score, ← Real.logb_div hp.ne' hn.ne']
  exact Real.rpow_logb (by norm_num) (by norm_num) (div_pos hp hn)
