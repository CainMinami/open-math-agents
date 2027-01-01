import OMAStatements.S_mo_257043_c2

open OMA.S_mo_257043_c2 Finset Filter Topology

namespace BatchVerification

variable {m n q k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : Fin m → ℝ} {x : Fin n → ℝ}

/- A feasible infinitesimal displacement can be taken at positive scale,
since there are only finitely many strictly positive coordinates. -/
private theorem directions (hx : ∀ i, 0 ≤ x i) (hy : A.mulVec x = y) :
    UniqueNN A y x ↔ ∀ v : Fin n → ℝ, A.mulVec v = 0 →
      (∀ i, x i = 0 → 0 ≤ v i) → v = 0 := by
  constructor
  · intro h v hv hs
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ x i + t * v i := by
      apply eventually_all.mpr
      intro i
      rcases (hx i).eq_or_lt with hi | hi
      · exact ht.mono fun t hpos => add_nonneg (hx i) (mul_nonneg hpos.le (hs i hi.symm))
      · have hc : Continuous (fun t : ℝ => x i + t * v i) := by fun_prop
        have hlim : Tendsto (fun t : ℝ => x i + t * v i) (𝓝[>] 0) (𝓝 (x i)) := by
          simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
        exact (hlim.eventually (lt_mem_nhds hi)).mono fun _ h' => le_of_lt h'
    obtain ⟨t, ht', he'⟩ := (ht.and he).exists
    have hz : x + t • v = x := h _ he' (by rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      hv, smul_zero, add_zero, hy])
    exact (smul_eq_zero.mp (add_eq_left.mp hz)).resolve_left ht'.ne'
  · intro h z hz hzy
    apply sub_eq_zero.mp
    apply h (z - x) (by rw [Matrix.mulVec_sub, hzy, hy, sub_self])
    intro i hi
    simpa [hi] using hz i

private theorem check_spec (hx : ∀ i, 0 ≤ x i) (hy : A.mulVec x = y) :
    check A y x = true ↔ UniqueNN A y x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hr, hl⟩ z hz hzy
    have hs := hl z hz hzy
    have he := (sum_eq_zero_iff_of_nonneg (fun i _ => hz i)).mp
      (le_antisymm hs (sum_nonneg fun i _ => hz i))
    apply sub_eq_zero.mp
    apply hr (z - x) (by rw [Matrix.mulVec_sub, hzy, hy, sub_self])
    intro i hi
    simp [hi, he i (by simp [hi])]
  · intro h
    constructor
    · intro v hv hs
      exact (directions hx hy).mp h v hv fun i hi => (hs i hi).ge
    · intro z hz hzy
      rw [h z hz hzy]
      exact (sum_eq_zero fun i hi => (mem_filter.mp hi).2).le

private theorem propagate {w : Fin n → ℝ} {b : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : A.mulVec x = y)
    (hw : ∀ i, 0 ≤ w i) (hb : A.mulVec w = b)
    (hsub : supp x ⊆ supp w) (hu : UniqueNN A b w) : UniqueNN A y x := by
  rw [directions hx hy]
  intro v hv hs
  apply (directions hw hb).mp hu v hv
  intro i hi
  apply hs
  by_contra h
  exact (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _, h⟩))).2 hi

variable (X : Fin q → Fin n → ℝ) (test : Fin q → Bool)

/- The two sampled tables can be described by membership, without
recomputing any test outside the first round. -/
private theorem output (s : Coins q k)
    (hmono : ∀ i j, supp (X i) ⊆ supp (X j) → test j = true → test i = true)
    (i : Fin q) : i ∈ (run (supp ∘ X) test s).1 ↔ test i = true := by
  simp only [run, Function.comp_apply, mem_union, mem_filter, mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro (⟨j, ⟨_, hj⟩, hsub⟩ | ⟨_, hi⟩)
    · exact hmono i j hsub hj
    · exact hi
  · intro hi
    by_cases h : ∃ j, (j ∈ sampleSet s ∧ test j = true) ∧ supp (X i) ⊆ supp (X j)
    · exact Or.inl h
    · refine Or.inr ⟨?_, hi⟩
      rintro (h' | ⟨j, ⟨hj, hn⟩, hsub⟩)
      · exact h h'
      · exact hn ⟨hj, hmono j i hsub hi⟩

private noncomputable def missed (s : Coins q k) : Finset (Fin q) :=
  univ.filter fun i => ∀ j ∈ D X test i, s j ≠ 0

private theorem cost (s : Coins q k) :
    (run (supp ∘ X) test s).2 = (sampleSet s).card + (missed X test s).card := by
  simp only [run, Function.comp_apply]
  apply congrArg ((sampleSet s).card + ·)
  apply congrArg Finset.card
  ext i
  simp only [missed, D, sampleSet, mem_filter, Finset.mem_sdiff, mem_univ, true_and, mem_union]
  constructor
  · intro h j hj hs
    apply h
    rcases hj with ⟨ht, hsub⟩ | ⟨ht, hsub⟩
    · exact Or.inl ⟨j, ⟨hs, ht⟩, hsub⟩
    · exact Or.inr ⟨j, ⟨hs, by simp [ht]⟩, hsub⟩
  · rintro h (⟨j, ⟨hs, ht⟩, hsub⟩ | ⟨j, ⟨hs, ht⟩, hsub⟩)
    · exact h j (Or.inl ⟨ht, hsub⟩) hs
    · exact h j (Or.inr ⟨Bool.eq_false_iff.mpr (fun e => ht ⟨hs, e⟩), hsub⟩) hs

private theorem self_mem (i : Fin q) : i ∈ D X test i := by
  cases h : test i <;> simp [D, h]

private theorem cap (s : Coins q k) : (run (supp ∘ X) test s).2 ≤ q := by
  have hd : Disjoint (sampleSet s) (missed X test s) := by
    apply disjoint_left.mpr
    intro i hi hm
    exact (mem_filter.mp hm).2 i (self_mem X test i) (mem_filter.mp hi).2
  rw [cost, ← card_union_of_disjoint hd]
  simpa using card_le_univ (sampleSet s ∪ missed X test s)

/- Count independent uniform draws satisfying a coordinate restriction. -/
private theorem prob (S : Finset (Fin q)) (B : Finset (Fin (k + 2))) :
    (∑ s : Coins q k, if ∀ j ∈ S, s j ∈ B then (1 : ℚ) else 0) /
        Fintype.card (Coins q k) = ((B.card : ℚ) / (k + 2 : ℚ)) ^ S.card := by
  let T : Fin q → Finset (Fin (k + 2)) := fun j => if j ∈ S then B else univ
  have h : (univ.filter fun s : Coins q k => ∀ j ∈ S, s j ∈ B) =
      Fintype.piFinset T := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hs j
      by_cases hj : j ∈ S
      · simpa [T, hj] using hs j hj
      · simp [T, hj]
    · intro hs j hj
      simpa [T, hj] using hs j
  rw [sum_boole, h, Fintype.card_piFinset]
  have hc : (Fintype.card (Coins q k) : ℚ) = ∏ _ : Fin q, (k + 2 : ℚ) := by
    simp [Coins]
  rw [hc, Nat.cast_prod, ← prod_div_distrib]
  calc
    _ = ∏ j : Fin q, if j ∈ S then (B.card : ℚ) / (k + 2 : ℚ) else 1 := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j ∈ S
      · simp [T, hj]
      · simp [T, hj, div_self (show (k + 2 : ℚ) ≠ 0 by positivity)]
    _ = _ := by rw [prod_ite_mem]; simp [div_pow]

private theorem firstRound (q k : ℕ) :
    (∑ s : Coins q k, ((sampleSet s).card : ℚ)) / Fintype.card (Coins q k) =
      (q : ℚ) / (k + 2 : ℚ) := by
  simp only [sampleSet, ← sum_boole]
  rw [sum_comm, Finset.sum_div]
  have e (i : Fin q) :
      (∑ s : Coins q k, if s i = 0 then (1 : ℚ) else 0) / Fintype.card (Coins q k) =
        1 / (k + 2 : ℚ) := by
    simpa using prob (k := k) ({i} : Finset (Fin q)) {0}
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem expectation (k : ℕ) :
    meanCalls X test k = (q : ℚ) / (k + 2 : ℚ) +
      ∑ i, (((k : ℚ) + 1) / (k + 2 : ℚ)) ^ (D X test i).card := by
  simp only [meanCalls, cost, Nat.cast_add, sum_add_distrib, add_div, firstRound]
  congr 1
  simp only [missed, ← sum_boole]
  rw [sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  have hb : ((univ : Finset (Fin (k + 2))).erase 0).card = k + 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  simpa [hb, add_div] using prob (k := k) (D X test i) (univ.erase 0)

private theorem discount (k : ℕ) :
    meanCalls X test k + (reusable X test : ℚ) / (2 * (k + 2 : ℚ)) ≤ q := by
  let p := ((k : ℚ) + 1) / (k + 2 : ℚ)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    unfold p
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hhalf : (1 : ℚ) / 2 ≤ p := by
    unfold p
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [(Nat.cast_nonneg (α := ℚ) k)]
  have hs : (∑ a, p ^ (D X test a).card) +
      (reusable X test : ℚ) / (2 * (k + 2 : ℚ)) ≤ ∑ _ : Fin q, p := by
    unfold reusable
    rw [← sum_boole, Finset.sum_div, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split_ifs with h
    · have he : 1 / (2 * (k + 2 : ℚ)) = (1 / 2 : ℚ) * (1 - p) := by
        unfold p
        field_simp
        ring
      rw [he]
      have hpow : p ^ (D X test i).card ≤ p ^ 2 := pow_le_pow_of_le_one hp.le hp' h
      nlinarith [mul_le_mul_of_nonneg_right hhalf (sub_nonneg.mpr hp')]
    · rw [zero_div, add_zero]
      have hpos := card_pos.mpr ⟨i, self_mem X test i⟩
      rw [show (D X test i).card = 1 by omega, pow_one]
  rw [expectation, add_assoc]
  refine le_trans (add_le_add_right hs _) (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, p]
  field_simp
  ring

private theorem saving (k : ℕ) (h : ∃ i j, j ≠ i ∧ j ∈ D X test i) :
    meanCalls X test k < q := by
  obtain ⟨i, j, hji, hj⟩ := h
  have hr : 0 < reusable X test := by
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,
      Finset.one_lt_card.mpr ⟨j, hj, i, self_mem X test i, hji⟩⟩⟩
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (discount X test k)

private theorem netSaving (k : ℕ) (C : ℚ) (hc : 0 < C)
    (h : 2 * (q : ℚ)^2 < C * reusable X test) :
    meanWork X test k C < C * q := by
  have hw : meanWork X test k C =
      C * meanCalls X test k + (q : ℚ) * ((q : ℚ) / (k + 2 : ℚ)) := by
    unfold meanWork meanCalls
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_div, mul_div_assoc,
      mul_div_assoc (q : ℚ), firstRound]
  have he : (q : ℚ) * ((q : ℚ) / (k + 2 : ℚ)) <
      C * ((reusable X test : ℚ) / (2 * (k + 2 : ℚ))) := by
    field_simp
    nlinarith
  rw [hw]
  linarith [mul_le_mul_of_nonneg_left (discount X test k) hc.le]

end BatchVerification

open BatchVerification

theorem OMA.solution : type_of% @OMA.S_mo_257043_c2.main := by
  intro m n q k A Y X _ _ _ hx hy
  let test := fun j => check A (Y j) (X j)
  have spec (j : Fin q) : test j = true ↔ UniqueNN A (Y j) (X j) :=
    check_spec (hx j) (hy j)
  have hm : ∀ i j, supp (X i) ⊆ supp (X j) → test j = true → test i = true := by
    intro i j hij hj
    exact (spec i).mpr (propagate (hx i) (hy i) (hx j) (hy j) hij ((spec j).mp hj))
  exact ⟨fun s => ⟨fun i => (output X test s hm i).trans (spec i), cap X test s⟩,
    expectation X test k, saving X test k, netSaving X test k⟩
