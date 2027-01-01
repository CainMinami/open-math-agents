import OMAStatements.S_arxiv_2307_06733_c2

/-!
# Proof for `arxiv-2307.06733-c2`

Self-contained proof of all 12 conjuncts of `OMA.S_arxiv_2307_06733_c2.main`, including:
- weak duality, Fourier–Motzkin Farkas lemma, and strong LP duality,
- the `2^m` sign-vector vertex formula `thmOvrTypaOnumf`,
- Neumann-series matrix perturbation bounds for `lmmRohnAdap`, `lmmRohn`, `lmmRohnWorst`, and
  `propNondeg`,
- the regular degenerate upper bound `propDwUpperBound` via primal-dual identity, support/tightness
  strong induction, and Steinitz basis extension (avoiding the singular-basis gap in the paper),
- the explicit all-integer `3 × 5` regular counterexample `(ceA, ceB, ceC, ceRA, ceRb, ceRc)`
  refuting Proposition `propDwAttain` with exact right derivative `37 / 2`,
- normalized derivative `d_r`, scaling invariance, unit-perturbation corollary, `propDwNP`
  algebraic reduction, Remark `R_A = R_b = 0`, and inequality-form results with the `-f` sign fix.
-/

namespace OMA.P_arxiv_2307_06733_c2

open OMA.S_arxiv_2307_06733_c2 Finset BigOperators Matrix Filter Topology

/-! ## Section 1: Basic LP facts, parent statement (0), and inequality form (8) -/

lemma dotProduct_mulVec_eq_vecMul_dotProduct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    dotProduct y (A.mulVec x) = dotProduct (A.vecMul y) x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma vecMul_apply_eq_dotProduct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (j : Fin n) :
    A.vecMul y j = dotProduct (fun i => A i j) y := by
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma weak_duality {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x : Fin n → ℝ} {y : Fin m → ℝ} (hx : x ∈ feasible A b) (hy : y ∈ dualFeasible A c) :
    dotProduct b y ≤ dotProduct c x := by
  calc dotProduct b y
      = dotProduct (A.mulVec x) y := by rw [hx.1]
    _ = dotProduct y (A.mulVec x) := dotProduct_comm _ _
    _ = dotProduct (A.vecMul y) x := dotProduct_mulVec_eq_vecMul_dotProduct A x y
    _ = ∑ j, A.vecMul y j * x j := rfl
    _ ≤ ∑ j, c j * x j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : A.vecMul y j ≤ c j := by rw [vecMul_apply_eq_dotProduct]; exact hy j
        exact mul_le_mul_of_nonneg_right h1 (hx.2 j)
    _ = dotProduct c x := rfl

lemma optimalValue_eq_of_primal_dual {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : x ∈ feasible A b) (hy : y ∈ dualFeasible A c)
    (heq : dotProduct c x = dotProduct b y) :
    optimalValue A b c = ((dotProduct c x : ℝ) : EReal) := by
  unfold optimalValue
  apply le_antisymm
  · exact sInf_le ⟨x, hx, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨x', hx', rfl⟩
    dsimp only
    exact_mod_cast (heq.symm ▸ weak_duality hx' hy)

lemma optimalValue_eq_of_min {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ feasible A b) (hmin : ∀ x' ∈ feasible A b, dotProduct c x ≤ dotProduct c x') :
    optimalValue A b c = ((dotProduct c x : ℝ) : EReal) := by
  unfold optimalValue
  apply le_antisymm
  · exact sInf_le ⟨x, hx, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨x', hx', rfl⟩
    dsimp only
    exact_mod_cast hmin x' hx'

lemma optimalValue_eq_of_isOptBasis {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {B : Finset (Fin n)} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hB : IsOptBasis A b c B x y) :
    dotProduct c x = dotProduct b y ∧ optimalValue A b c = ((dotProduct c x : ℝ) : EReal) := by
  rcases hB with ⟨_, _, hx, hxz, hy, hyB⟩
  have heq : dotProduct c x = dotProduct b y := by
    calc dotProduct c x
        = ∑ j, c j * x j := rfl
      _ = ∑ j, A.vecMul y j * x j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ B
          · rw [vecMul_apply_eq_dotProduct, hyB j hj]
          · rw [hxz j hj, mul_zero, mul_zero]
      _ = dotProduct (A.vecMul y) x := rfl
      _ = dotProduct y (A.mulVec x) := (dotProduct_mulVec_eq_vecMul_dotProduct A x y).symm
      _ = dotProduct y b := by rw [hx.1]
      _ = dotProduct b y := dotProduct_comm _ _
  exact ⟨heq, optimalValue_eq_of_primal_dual hx hy heq⟩

lemma isOptBasis_unique {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {c : Fin n → ℝ} {B : Finset (Fin n)}
    {x1 x2 : Fin n → ℝ} {y1 y2 : Fin m → ℝ}
    (h1 : IsOptBasis A b c B x1 y1) (h2 : IsOptBasis A b c B x2 y2) :
    x1 = x2 ∧ y1 = y2 := by
  rcases h1 with ⟨hcard, hli, hx1, hxz1, _, hyB1⟩
  rcases h2 with ⟨_, _, hx2, hxz2, _, hyB2⟩
  have hxeq : x1 = x2 := by
    have hsum : ∑ j : B, (x1 j.1 - x2 j.1) • (fun i : Fin m => A i j.1) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsub : ∑ j : Fin n, A i j * (x1 j - x2 j) = 0 := by
        have := congrFun (hx1.1.trans hx2.1.symm) i
        simp only [Matrix.mulVec, dotProduct] at this
        have : ∑ j : Fin n, A i j * x1 j - ∑ j : Fin n, A i j * x2 j = 0 := sub_eq_zero.mpr this
        simpa [Finset.sum_sub_distrib, mul_sub] using this
      rw [← hsub, ← Finset.sum_subset (Finset.subset_univ B)]
      · rw [← Finset.sum_coe_sort B]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      · intro j _ hj; simp [hxz1 j hj, hxz2 j hj]
    have hzero := Fintype.linearIndependent_iff.mp hli (fun j => x1 j.1 - x2 j.1) hsum
    ext j
    by_cases hj : j ∈ B
    · exact sub_eq_zero.mp (hzero ⟨j, hj⟩)
    · rw [hxz1 j hj, hxz2 j hj]
  have hyeq : y1 = y2 := by
    by_cases hm : m = 0
    · subst hm; ext i; exact Fin.elim0 i
    · haveI : Nonempty B := (Finset.card_pos.mp (show 0 < B.card by rw [hcard]; exact Nat.pos_of_ne_zero hm)).to_subtype
      have hfin : Fintype.card B = Module.finrank ℝ (Fin m → ℝ) := by
        rw [Module.finrank_fin_fun]; simp [hcard]
      have hspan : Submodule.span ℝ (Set.range (fun j : B => fun i : Fin m => A i j.1)) = ⊤ :=
        hli.span_eq_top_of_card_eq_finrank hfin
      have hmem : ∀ v ∈ Submodule.span ℝ (Set.range (fun j : B => fun i : Fin m => A i j.1)),
          dotProduct v (y1 - y2) = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨j, rfl⟩
          have := sub_eq_zero.mpr ((hyB1 j.1 j.2).trans (hyB2 j.1 j.2).symm)
          simpa [dotProduct_sub] using this
        · simp
        · intro u w _ _ hu hw; rw [add_dotProduct, hu, hw, add_zero]
        · intro r u _ hu; rw [smul_dotProduct, hu, smul_zero]
      ext i
      have := hmem (Pi.single i 1) (by rw [hspan]; trivial)
      simpa [dotProduct, Pi.single_apply, sub_eq_zero] using this
  exact ⟨hxeq, hyeq⟩

lemma pert_inBox {m n : ℕ} {A RA : Matrix (Fin m) (Fin n) ℝ} {b Rb : Fin m → ℝ}
    {c Rc : Fin n → ℝ} (hR : NonnegRadii RA Rb Rc) {α : ℝ} (hα : 0 ≤ α) (s : Fin m → Bool) :
    InBox A b c RA Rb Rc α (pertA A RA s α) (pertB b Rb s α) (pertC c Rc α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h1 := mul_nonneg hα (hR.1 i j)
    cases hs : s i <;> simp [pertA, signVec, hs] <;> linarith
  · intro i
    have h1 := mul_nonneg hα (hR.2.1 i)
    cases hs : s i <;> simp [pertB, signVec, hs] <;> linarith
  · intro j
    have h1 := mul_nonneg hα (hR.2.2 j)
    simp [pertC]; linarith

lemma firstOrder_le_dwVal {m n : ℕ} {A A' RA : Matrix (Fin m) (Fin n) ℝ}
    {b b' Rb : Fin m → ℝ} {c c' Rc : Fin n → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ} {α : ℝ}
    (hx : ∀ j, 0 ≤ x j) (hbox : InBox A b c RA Rb Rc α A' b' c') :
    firstOrder A A' b b' c c' x y ≤ α * dwVal x y RA Rb Rc := by
  unfold firstOrder dwVal
  have h1 : dotProduct y ((A - A').mulVec x) ≤ α * ∑ i, ∑ j, |y i| * RA i j * x j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hbij := hbox.1 i j
    have hdiff : |A i j - A' i j| ≤ α * RA i j := abs_le.mpr ⟨by linarith, by linarith⟩
    calc y i * ((A i j - A' i j) * x j)
        ≤ |y i * ((A i j - A' i j) * x j)| := le_abs_self _
      _ = |y i| * (|A i j - A' i j| * x j) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hx j)]
      _ ≤ |y i| * (α * RA i j * x j) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (hx j)) (abs_nonneg _)
      _ = α * (|y i| * RA i j * x j) := by ring
  have h2 : dotProduct y (b' - b) ≤ α * ∑ i, |y i| * Rb i := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hbi := hbox.2.1 i
    have hdiff : |b' i - b i| ≤ α * Rb i := abs_le.mpr ⟨by linarith, by linarith⟩
    calc y i * (b' i - b i)
        ≤ |y i * (b' i - b i)| := le_abs_self _
      _ = |y i| * |b' i - b i| := abs_mul _ _
      _ ≤ |y i| * (α * Rb i) := by gcongr
      _ = α * (|y i| * Rb i) := by ring
  have h3 : dotProduct x (c' - c) ≤ α * ∑ j, x j * Rc j := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcj := hbox.2.2 j
    have hdiff : c' j - c j ≤ α * Rc j := by linarith
    have := mul_le_mul_of_nonneg_left hdiff (hx j)
    linarith
  linarith

lemma firstOrder_pert_eq_dwVal {m n : ℕ} (A RA : Matrix (Fin m) (Fin n) ℝ)
    (b Rb : Fin m → ℝ) (c Rc : Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) (α : ℝ) :
    let s : Fin m → Bool := fun i => decide (0 ≤ y i)
    firstOrder A (pertA A RA s α) b (pertB b Rb s α) c (pertC c Rc α) x y =
      α * dwVal x y RA Rb Rc := by
  intro s
  have hsy : ∀ i, y i * signVec s i = |y i| := by
    intro i
    by_cases h : 0 ≤ y i
    · simp [s, signVec, h, abs_of_nonneg h]
    · push_neg at h; simp [s, signVec, not_le.mpr h, abs_of_neg h]
  unfold firstOrder dwVal
  have h1 : dotProduct y ((A - pertA A RA s α).mulVec x) =
      α * ∑ i, ∑ j, |y i| * RA i j * x j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, pertA, sub_sub_cancel,
      mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := hsy i
    calc y i * (α * signVec s i * RA i j * x j)
        = α * ((y i * signVec s i) * RA i j * x j) := by ring
      _ = α * (|y i| * RA i j * x j) := by rw [this]
  have h2 : dotProduct y (pertB b Rb s α - b) = α * ∑ i, |y i| * Rb i := by
    simp only [dotProduct, Pi.sub_apply, pertB, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hsy i
    calc y i * (α * signVec s i * Rb i)
        = α * ((y i * signVec s i) * Rb i) := by ring
      _ = α * (|y i| * Rb i) := by rw [this]
  have h3 : dotProduct x (pertC c Rc α - c) = α * ∑ j, x j * Rc j := by
    simp only [dotProduct, Pi.sub_apply, pertC, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]; ring

lemma parent_part0 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
      (c x : Fin n → ℝ), (∀ i, 0 ≤ c i) → x ∈ feasible A b →
      (∀ y ∈ feasible A b, dotProduct c x ≤ dotProduct c y) →
      (∀ α ≥ 0, worstValue A b c α = optimalValue A b ((1 + α) • c) ∧
        worstValue A b c α = (((1 + α) * dotProduct c x : ℝ) : EReal)) ∧
      HasDerivWithinAt (fun α => (worstValue A b c α).toReal) (dotProduct c x)
        (Set.Ici 0) 0 := by
  intro m n A b c x hc hx hmin
  have hval : ∀ α ≥ 0, worstValue A b c α = optimalValue A b ((1 + α) • c) ∧
      worstValue A b c α = (((1 + α) * dotProduct c x : ℝ) : EReal) := by
    intro α hα
    have hopt : optimalValue A b ((1 + α) • c) = (((1 + α) * dotProduct c x : ℝ) : EReal) := by
      rw [show (1 + α) * dotProduct c x = dotProduct ((1 + α) • c) x by
        simp [smul_dotProduct]]
      refine optimalValue_eq_of_min hx fun y hy => ?_
      simp only [smul_dotProduct, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hmin y hy) (by linarith)
    have hmem : ((1 + α) • c) ∈ {d : Fin n → ℝ | ∀ i, c i - α * c i ≤ d i ∧ d i ≤ c i + α * c i} := by
      intro i
      have hci := mul_nonneg hα (hc i)
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor <;> linarith
    have hw : worstValue A b c α = optimalValue A b ((1 + α) • c) := by
      unfold worstValue
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨d, hd, rfl⟩
        rw [hopt]
        refine le_trans (sInf_le ⟨x, hx, rfl⟩) ?_
        rw [EReal.coe_le_coe_iff]
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hdj : d j ≤ (1 + α) * c j := by linarith [(hd j).2]
        have := mul_le_mul_of_nonneg_right hdj (hx.2 j); linarith
      · exact le_sSup ⟨(1 + α) • c, hmem, rfl⟩
    exact ⟨hw, hw.trans hopt⟩
  refine ⟨hval, ?_⟩
  have hlin : HasDerivWithinAt (fun α : ℝ => (1 + α) * dotProduct c x) (dotProduct c x)
      (Set.Ici 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const (dotProduct c x)
    simpa using this.hasDerivWithinAt (s := Set.Ici 0)
  refine hlin.congr (fun α hα => ?_) ?_
  · rw [(hval α hα).2, EReal.toReal_coe]
  · rw [(hval 0 le_rfl).2, EReal.toReal_coe]

lemma ineq_part8a :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ) (α : ℝ),
      NonnegRadii RA Rb Rc → 0 ≤ α →
      ineqWorst A b c RA Rb Rc α = ineqOptVal (A + α • RA) (b - α • Rb) (c + α • Rc) := by
  intro m n A b c RA Rb Rc α hR hα
  unfold ineqWorst
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨A', b', c', hbox, rfl⟩
    unfold ineqOptVal
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ ineqFeasible A' b' := by
      refine ⟨fun i => ?_, hx.2⟩
      calc A'.mulVec x i
          = ∑ j, A' i j * x j := rfl
        _ ≤ ∑ j, (A i j + α * RA i j) * x j := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hbox.1 i j).2 (hx.2 j)
        _ = (A + α • RA).mulVec x i := by simp [Matrix.mulVec, dotProduct]
        _ ≤ b i - α * Rb i := hx.1 i
        _ ≤ b' i := (hbox.2.1 i).1
    refine le_trans (sInf_le ⟨x, hx', rfl⟩) ?_
    norm_cast
    dsimp only; rw [EReal.coe_le_coe_iff]; simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hbox.2.2 j).2 (hx.2 j)
  · refine le_sSup ⟨A + α • RA, b - α • Rb, c + α • Rc, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro i j
      have h1 := mul_nonneg hα (hR.1 i j)
      simp; linarith
    · intro i
      have h1 := mul_nonneg hα (hR.2.1 i)
      simp; linarith
    · intro j
      have h1 := mul_nonneg hα (hR.2.2 j)
      simp; linarith

lemma ineq_part8b :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (v : ℝ),
      (∀ i, 0 ≤ b i) → ineqOptVal A b c = ((v : ℝ) : EReal) →
      (∀ α, 0 ≤ α → α < 1 → ineqWorst A b c 0 b 0 α = (((1 - α) * v : ℝ) : EReal)) ∧
      HasDerivWithinAt (fun α => (ineqWorst A b c 0 b 0 α).toReal) (-v) (Set.Ici 0) 0 := by
  intro m n A b c v hb hv
  have hval : ∀ α, 0 ≤ α → α < 1 →
      ineqWorst A b c 0 b 0 α = (((1 - α) * v : ℝ) : EReal) := by
    intro α hα0 hα1
    have hR : NonnegRadii (0 : Matrix (Fin m) (Fin n) ℝ) b (0 : Fin n → ℝ) :=
      ⟨fun _ _ => le_rfl, hb, fun _ => le_rfl⟩
    rw [ineq_part8a m n A b c 0 b 0 α hR hα0]
    simp only [smul_zero, add_zero]
    have hpos : 0 < 1 - α := sub_pos.mpr hα1
    have hbm : b - α • b = (1 - α) • b := by ext i; simp; ring
    rw [hbm]
    have hset : (fun x => ((dotProduct c x : ℝ) : EReal)) '' ineqFeasible A ((1 - α) • b) =
        (fun z : EReal => (((1 - α) : ℝ) : EReal) * z) ''
          ((fun x => ((dotProduct c x : ℝ) : EReal)) '' ineqFeasible A b) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨((dotProduct c ((1 - α)⁻¹ • x) : ℝ) : EReal), ⟨(1 - α)⁻¹ • x, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · intro i
          have := hx.1 i
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
          rw [inv_mul_le_iff₀ hpos]; exact this
        · intro j; simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hpos.le) (hx.2 j)
        · dsimp only; rw [← EReal.coe_mul]; congr 1
          simp [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne']
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨(1 - α) • y, ⟨?_, ?_⟩, ?_⟩
        · intro i
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hy.1 i) hpos.le
        · intro j; simp only [Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg hpos.le (hy.2 j)
        · change ((dotProduct c ((1 - α) • y) : ℝ) : EReal) =
            (((1 - α) : ℝ) : EReal) * ((dotProduct c y : ℝ) : EReal)
          rw [← EReal.coe_mul]; congr 1; simp [dotProduct_smul]
    unfold ineqOptVal at hv ⊢
    rw [hset]
    apply le_antisymm
    · change sInf _ ≤ (((1 - α) * v : ℝ) : EReal)
      by_contra hlt
      push_neg at hlt
      obtain ⟨w, hw1, hw2⟩ := EReal.exists_between_coe_real hlt
      have hw : (((1 - α) * v : ℝ) : EReal) < (w : EReal) ∧
          (w : EReal) < sInf ((fun z : EReal => (((1 - α) : ℝ) : EReal) * z) ''
            ((fun x => ((dotProduct c x : ℝ) : EReal)) '' ineqFeasible A b)) := ⟨hw1, hw2⟩
      have hle : (v : EReal) < ((w / (1 - α) : ℝ) : EReal) := by
        have : (1 - α) * v < w := by exact_mod_cast hw.1
        exact_mod_cast (lt_div_iff₀' hpos).mpr this
      rw [← hv] at hle
      obtain ⟨z, hz, hzw⟩ := sInf_lt_iff.mp hle
      rcases hz with ⟨y, hy, rfl⟩
      have hmem : sInf ((fun z : EReal => (((1 - α) : ℝ) : EReal) * z) ''
          ((fun x => ((dotProduct c x : ℝ) : EReal)) '' ineqFeasible A b)) ≤
          (((1 - α) : ℝ) : EReal) * ((dotProduct c y : ℝ) : EReal) :=
        sInf_le ⟨((dotProduct c y : ℝ) : EReal), ⟨y, hy, rfl⟩, rfl⟩
      have : (((1 - α) : ℝ) : EReal) * ((dotProduct c y : ℝ) : EReal) < (w : EReal) := by
        rw [← EReal.coe_mul]
        have : dotProduct c y < w / (1 - α) := EReal.coe_lt_coe_iff.mp hzw
        have : (1 - α) * dotProduct c y < w := (lt_div_iff₀' hpos).mp this
        exact_mod_cast this
      exact not_lt_of_ge (le_trans hw.2.le hmem) this
    · refine le_sInf ?_
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hvy : (v : EReal) ≤ ((dotProduct c y : ℝ) : EReal) := hv ▸ sInf_le ⟨y, hy, rfl⟩
      have hvy' : v ≤ dotProduct c y := by exact_mod_cast hvy
      dsimp only; rw [← EReal.coe_mul]
      exact_mod_cast mul_le_mul_of_nonneg_left hvy' hpos.le
  refine ⟨hval, ?_⟩
  have hlin : HasDerivWithinAt (fun α : ℝ => (1 - α) * v) (-v) (Set.Ici 0) 0 := by
    have := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const v
    simpa using this.hasDerivWithinAt (s := Set.Ici 0)
  have hev : (fun α => (ineqWorst A b c 0 b 0 α).toReal) =ᶠ[nhdsWithin 0 (Set.Ici 0)]
      (fun α => (1 - α) * v) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin] with α hα1 hα0
    simp only [hval α hα0 hα1, EReal.toReal_coe]
  refine hlin.congr_of_eventuallyEq hev ?_
  rw [hval 0 le_rfl (by norm_num)]; simp

/-! ## Section 2: Fourier–Motzkin Farkas lemma, strong LP duality, (1) and (7a) -/

lemma farkas_ineq : ∀ (m n : ℕ) (u : Fin n → Fin m → ℝ) (v : Fin n → ℝ),
    (¬ ∃ y : Fin m → ℝ, ∀ j, dotProduct (u j) y ≤ v j) →
    ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ i, ∑ j, w j * u j i = 0) ∧ ∑ j, w j * v j < 0
  | 0, n, u, v, hnot => by
      push_neg at hnot
      obtain ⟨j0, hj0⟩ := hnot Fin.elim0
      have hj0' : v j0 < 0 := by simpa [dotProduct] using hj0
      refine ⟨Pi.single j0 1, ?_, fun i => Fin.elim0 i, ?_⟩
      · intro j; by_cases h : j = j0 <;> simp [Pi.single_apply, h]
      · simp [Pi.single_apply, hj0']
  | m + 1, n, u, v, hnot => by
      classical
      let P : Finset (Fin n) := Finset.univ.filter fun j => 0 < u j 0
      let N : Finset (Fin n) := Finset.univ.filter fun j => u j 0 < 0
      let Z : Finset (Fin n) := Finset.univ.filter fun j => u j 0 = 0
      let idx := (Z ⊕ (P × N))
      let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
      let tail (j : Fin n) : Fin m → ℝ := fun i => u j i.succ
      let uNew (k : Fin (Fintype.card idx)) (i : Fin m) : ℝ :=
        match e k with
        | Sum.inl z => u z.1 i.succ
        | Sum.inr (p, q) => (-u q.1 0) * u p.1 i.succ + u p.1 0 * u q.1 i.succ
      let vNew (k : Fin (Fintype.card idx)) : ℝ :=
        match e k with
        | Sum.inl z => v z.1
        | Sum.inr (p, q) => (-u q.1 0) * v p.1 + u p.1 0 * v q.1
      have hnotNew : ¬ ∃ y' : Fin m → ℝ, ∀ k, dotProduct (uNew k) y' ≤ vNew k := by
        rintro ⟨y', hy'⟩
        have hZ : ∀ z : Z, dotProduct (tail z.1) y' ≤ v z.1 := by
          intro z
          simpa [uNew, vNew, tail] using hy' (e.symm (Sum.inl z))
        have hPN : ∀ (p : P) (q : N),
            (dotProduct (tail q.1) y' - v q.1) / (-u q.1 0) ≤
              (v p.1 - dotProduct (tail p.1) y') / u p.1 0 := by
          intro p q
          have hp : 0 < u p.1 0 := (Finset.mem_filter.mp p.2).2
          have hq : 0 < -u q.1 0 := neg_pos.mpr (Finset.mem_filter.mp q.2).2
          have h := hy' (e.symm (Sum.inr (p, q)))
          simp only [Equiv.apply_symm_apply, uNew, vNew, dotProduct] at h
          have hdp : (-u q.1 0) * ∑ i : Fin m, u p.1 i.succ * y' i +
              u p.1 0 * ∑ i : Fin m, u q.1 i.succ * y' i ≤
              (-u q.1 0) * v p.1 + u p.1 0 * v q.1 := by
            have : ∑ i : Fin m, ((-u q.1 0) * u p.1 i.succ + u p.1 0 * u q.1 i.succ) * y' i =
                (-u q.1 0) * ∑ i : Fin m, u p.1 i.succ * y' i +
                  u p.1 0 * ∑ i : Fin m, u q.1 i.succ * y' i := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            linarith
          rw [div_le_div_iff₀ hq hp]
          simp only [tail, dotProduct]; linarith
        obtain ⟨y0, hy0P, hy0N⟩ : ∃ y0 : ℝ,
            (∀ p : P, y0 ≤ (v p.1 - dotProduct (tail p.1) y') / u p.1 0) ∧
            (∀ q : N, (dotProduct (tail q.1) y' - v q.1) / (-u q.1 0) ≤ y0) := by
          by_cases hPe : P.Nonempty
          · let U : Finset ℝ := P.attach.image fun p => (v p.1 - dotProduct (tail p.1) y') / u p.1 0
            have hUne : U.Nonempty := hPe.attach.image _
            refine ⟨U.min' hUne, ?_, ?_⟩
            · intro p
              exact Finset.min'_le U _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ p))
            · intro q
              refine Finset.le_min' U _ _ fun y hy => ?_
              obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
              exact hPN p q
          · by_cases hNe : N.Nonempty
            · let L : Finset ℝ := N.attach.image fun q => (dotProduct (tail q.1) y' - v q.1) / (-u q.1 0)
              have hLne : L.Nonempty := hNe.attach.image _
              refine ⟨L.max' hLne, ?_, ?_⟩
              · intro p; exact absurd ⟨p.1, p.2⟩ hPe
              · intro q
                exact Finset.le_max' L _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ q))
            · refine ⟨0, ?_, ?_⟩
              · intro p; exact absurd ⟨p.1, p.2⟩ hPe
              · intro q; exact absurd ⟨q.1, q.2⟩ hNe
        apply hnot
        refine ⟨Fin.cons y0 y', fun j => ?_⟩
        rw [dotProduct, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        change u j 0 * y0 + dotProduct (tail j) y' ≤ v j
        rcases lt_trichotomy (u j 0) 0 with hlt | heq | hgt
        · have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          have h := hy0N ⟨j, hjN⟩
          have hq : 0 < -u j 0 := neg_pos.mpr hlt
          rw [div_le_iff₀ hq] at h; linarith
        · have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          have h := hZ ⟨j, hjZ⟩
          rw [heq, zero_mul, zero_add]; exact h
        · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
          have h := hy0P ⟨j, hjP⟩
          rw [le_div_iff₀ hgt] at h; linarith
      obtain ⟨wNew, hwNew_nn, hwNew_u, hwNew_v⟩ := farkas_ineq m (Fintype.card idx) uNew vNew hnotNew
      let w : Fin n → ℝ := fun j =>
        (if hz : j ∈ Z then wNew (e.symm (Sum.inl ⟨j, hz⟩)) else 0) +
        (if hp : j ∈ P then ∑ q : N, wNew (e.symm (Sum.inr (⟨j, hp⟩, q))) * (-u q.1 0) else 0) +
        (if hq : j ∈ N then ∑ p : P, wNew (e.symm (Sum.inr (p, ⟨j, hq⟩))) * u p.1 0 else 0)
      have hsum_split : ∀ f : Fin n → ℝ,
          ∑ j : Fin n, w j * f j =
            ∑ k : Fin (Fintype.card idx), wNew k *
              (match e k with
              | Sum.inl z => f z.1
              | Sum.inr (p, q) => (-u q.1 0) * f p.1 + u p.1 0 * f q.1) := by
        intro f
        have h1 : ∑ j : Fin n, w j * f j =
            (∑ j : Fin n, (if hz : j ∈ Z then wNew (e.symm (Sum.inl ⟨j, hz⟩)) else 0) * f j) +
            (∑ j : Fin n, (if hp : j ∈ P then ∑ q : N, wNew (e.symm (Sum.inr (⟨j, hp⟩, q))) * (-u q.1 0) else 0) * f j) +
            (∑ j : Fin n, (if hq : j ∈ N then ∑ p : P, wNew (e.symm (Sum.inr (p, ⟨j, hq⟩))) * u p.1 0 else 0) * f j) := by
          simp only [w, add_mul, Finset.sum_add_distrib]
        have hZsum : ∑ j : Fin n, (if hz : j ∈ Z then wNew (e.symm (Sum.inl ⟨j, hz⟩)) else 0) * f j =
            ∑ z : Z, wNew (e.symm (Sum.inl z)) * f z.1 := by
          rw [← Finset.sum_subset (Finset.subset_univ Z)]
          · rw [← Finset.sum_coe_sort Z (fun j => (if hz : j ∈ Z then wNew (e.symm (Sum.inl ⟨j, hz⟩)) else 0) * f j)]
            exact Finset.sum_congr rfl fun z _ => by simp [z.2]
          · intro j _ hj; simp [hj]
        have hPsum : ∑ j : Fin n, (if hp : j ∈ P then ∑ q : N, wNew (e.symm (Sum.inr (⟨j, hp⟩, q))) * (-u q.1 0) else 0) * f j =
            ∑ p : P, ∑ q : N, wNew (e.symm (Sum.inr (p, q))) * ((-u q.1 0) * f p.1) := by
          rw [← Finset.sum_subset (Finset.subset_univ P)]
          · rw [← Finset.sum_coe_sort P (fun j => (if hp : j ∈ P then ∑ q : N, wNew (e.symm (Sum.inr (⟨j, hp⟩, q))) * (-u q.1 0) else 0) * f j)]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [p.2, ↓reduceDIte, Finset.sum_mul]
            exact Finset.sum_congr rfl fun q _ => by ring
          · intro j _ hj; simp [hj]
        have hNsum : ∑ j : Fin n, (if hq : j ∈ N then ∑ p : P, wNew (e.symm (Sum.inr (p, ⟨j, hq⟩))) * u p.1 0 else 0) * f j =
            ∑ p : P, ∑ q : N, wNew (e.symm (Sum.inr (p, q))) * (u p.1 0 * f q.1) := by
          rw [← Finset.sum_subset (Finset.subset_univ N)]
          · rw [← Finset.sum_coe_sort N (fun j => (if hq : j ∈ N then ∑ p : P, wNew (e.symm (Sum.inr (p, ⟨j, hq⟩))) * u p.1 0 else 0) * f j)]
            have hstep : (∑ q : N, (if hq : q.1 ∈ N then ∑ p : P, wNew (e.symm (Sum.inr (p, ⟨q.1, hq⟩))) * u p.1 0 else 0) * f q.1) =
                ∑ q : N, ∑ p : P, wNew (e.symm (Sum.inr (p, q))) * (u p.1 0 * f q.1) :=
              Finset.sum_congr rfl fun q _ => by
                simp only [q.2, ↓reduceDIte, Finset.sum_mul]
                exact Finset.sum_congr rfl fun p _ => by ring
            rw [hstep]; exact Finset.sum_comm
          · intro j _ hj; simp [hj]
        have hNsum' : ∑ j : Fin n, (if hq : j ∈ N then ∑ p : P, wNew (e.symm (Sum.inr (p, ⟨j, hq⟩))) * u p.1 0 else 0) * f j =
            ∑ p : P, ∑ q : N, wNew (e.symm (Sum.inr (p, q))) * (u p.1 0 * f q.1) := hNsum
        rw [h1, hZsum, hPsum, hNsum', add_assoc, ← Finset.sum_add_distrib]
        have hrhs : ∑ k : Fin (Fintype.card idx), wNew k *
            (match e k with | Sum.inl z => f z.1 | Sum.inr (p, q) => (-u q.1 0) * f p.1 + u p.1 0 * f q.1) =
            (∑ z : Z, wNew (e.symm (Sum.inl z)) * f z.1) +
            ∑ p : P, ∑ q : N, wNew (e.symm (Sum.inr (p, q))) * ((-u q.1 0) * f p.1 + u p.1 0 * f q.1) := by
          rw [← Equiv.sum_comp e.symm]
          simp only [Equiv.apply_symm_apply]
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        rw [hrhs]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by ring
      refine ⟨w, ?_, ?_, ?_⟩
      · intro j
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · split_ifs
          · exact hwNew_nn _
          · exact le_rfl
        · split_ifs
          · exact Finset.sum_nonneg fun q _ => mul_nonneg (hwNew_nn _)
              (neg_nonneg.mpr (Finset.mem_filter.mp q.2).2.le)
          · exact le_rfl
        · split_ifs
          · exact Finset.sum_nonneg fun p _ => mul_nonneg (hwNew_nn _)
              (Finset.mem_filter.mp p.2).2.le
          · exact le_rfl
      · intro i
        rw [hsum_split (fun j => u j i)]
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Finset.sum_eq_zero fun k _ => ?_
          cases he : e k with
          | inl z => simp [(Finset.mem_filter.mp z.2).2]
          | inr pq => ring
        · convert hwNew_u i' using 2 with k
      · rw [hsum_split v]
        convert hwNew_v using 2 with k

/-- Strong LP duality: primal and dual feasibility imply simultaneous primal and dual attainment
with equal objective values. -/
lemma strong_duality {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    (hp : (feasible A b).Nonempty) (hd : (dualFeasible A c).Nonempty) :
    ∃ x y, x ∈ feasible A b ∧ y ∈ dualFeasible A c ∧ dotProduct c x = dotProduct b y := by
  obtain ⟨x0, hx0⟩ := hp
  obtain ⟨y0, hy0⟩ := hd
  have hbdd : BddBelow ((fun x => ((dotProduct c x : ℝ) : EReal)) '' feasible A b) :=
    ⟨((dotProduct b y0 : ℝ) : EReal), by rintro _ ⟨x, hx, rfl⟩; dsimp only; exact_mod_cast weak_duality hx hy0⟩
  set s := sInf ((fun x => ((dotProduct c x : ℝ) : EReal)) '' feasible A b)
  have hs_le : s ≤ ((dotProduct c x0 : ℝ) : EReal) := sInf_le ⟨x0, hx0, rfl⟩
  have hs_ge : ((dotProduct b y0 : ℝ) : EReal) ≤ s :=
    le_sInf (by rintro _ ⟨x, hx, rfl⟩; dsimp only; exact_mod_cast weak_duality hx hy0)
  have hs_ne_top : s ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hs_le
  have hs_ne_bot : s ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hs_ge
  set val : ℝ := s.toReal
  have hval_eq : s = (val : EReal) := (EReal.coe_toReal hs_ne_top hs_ne_bot).symm
  -- Dual attainment: ∃ y, Aᵀ y ≤ c ∧ -bᵀ y ≤ -val
  have hdual_att : ∃ y ∈ dualFeasible A c, val ≤ dotProduct b y := by
    by_contra hnot
    push_neg at hnot
    let u : Fin (n + 1) → Fin m → ℝ := fun k =>
      Fin.lastCases (-b) (fun j i => A i j) k
    let v : Fin (n + 1) → ℝ := Fin.lastCases (-val) c
    have hnot' : ¬ ∃ y : Fin m → ℝ, ∀ k, dotProduct (u k) y ≤ v k := by
      rintro ⟨y, hy⟩
      have hyf : y ∈ dualFeasible A c := fun j => by
        simpa [u, v] using hy j.castSucc
      have hyl := hy (Fin.last n)
      simp only [u, v, Fin.lastCases_last, neg_dotProduct] at hyl
      linarith [hnot y hyf]
    obtain ⟨w, hwnn, hwu, hwv⟩ := farkas_ineq m (n + 1) u v hnot'
    set t : ℝ := w (Fin.last n)
    set z : Fin n → ℝ := fun j => w j.castSucc
    have ht : 0 ≤ t := hwnn (Fin.last n)
    have hz : ∀ j, 0 ≤ z j := fun j => hwnn j.castSucc
    have hAz : A.mulVec z = t • b := by
      ext i
      have hi := hwu i
      rw [Fin.sum_univ_castSucc] at hi
      simp only [u, Fin.lastCases_castSucc, Fin.lastCases_last, Pi.neg_apply, mul_neg] at hi
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have : ∑ j : Fin n, z j * A i j = t * b i := by linarith
      simpa only [mul_comm] using this
    have hcz : dotProduct c z < t * val := by
      rw [Fin.sum_univ_castSucc] at hwv
      simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, mul_neg] at hwv
      simp only [dotProduct]
      have : ∑ j : Fin n, z j * c j < t * val := by linarith
      simpa only [mul_comm] using this
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul] at hcz
      rw [ht0, zero_smul] at hAz
      have : 0 ≤ dotProduct c z := by
        calc (0 : ℝ) = dotProduct (A.mulVec z) y0 := by rw [hAz, zero_dotProduct]
          _ = dotProduct y0 (A.mulVec z) := dotProduct_comm _ _
          _ = dotProduct (A.vecMul y0) z := dotProduct_mulVec_eq_vecMul_dotProduct A z y0
          _ ≤ dotProduct c z := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (by rw [vecMul_apply_eq_dotProduct]; exact hy0 j) (hz j)
      linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hx_feas : (t⁻¹ • z) ∈ feasible A b := by
        refine ⟨?_, fun j => mul_nonneg (inv_nonneg.mpr htpos.le) (hz j)⟩
        rw [Matrix.mulVec_smul, hAz, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
      have hge : (val : EReal) ≤ ((dotProduct c (t⁻¹ • z) : ℝ) : EReal) :=
        hval_eq ▸ sInf_le ⟨t⁻¹ • z, hx_feas, rfl⟩
      have hge' : val ≤ t⁻¹ * dotProduct c z := by
        have : val ≤ dotProduct c (t⁻¹ • z) := by exact_mod_cast hge
        simpa [dotProduct_smul] using this
      have : t * val ≤ dotProduct c z := by
        have := mul_le_mul_of_nonneg_left hge' htpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul] at this
      linarith
  -- Primal attainment: ∃ x ≥ 0, Ax = b ∧ cᵀ x ≤ val
  have hprimal_att : ∃ x ∈ feasible A b, dotProduct c x ≤ val := by
    by_contra hnot
    push_neg at hnot
    let idx := ((Fin n ⊕ (Fin m ⊕ Fin m)) ⊕ Unit)
    let e : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
    let u (k : Fin (Fintype.card idx)) (j : Fin n) : ℝ :=
      match e k with
      | Sum.inl (Sum.inl j0) => if j = j0 then -1 else 0
      | Sum.inl (Sum.inr (Sum.inl i)) => A i j
      | Sum.inl (Sum.inr (Sum.inr i)) => -A i j
      | Sum.inr () => c j
    let v (k : Fin (Fintype.card idx)) : ℝ :=
      match e k with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr (Sum.inl i)) => b i
      | Sum.inl (Sum.inr (Sum.inr i)) => -b i
      | Sum.inr () => val
    have hnot' : ¬ ∃ x : Fin n → ℝ, ∀ k, dotProduct (u k) x ≤ v k := by
      rintro ⟨x, hx⟩
      have hxnn : ∀ j, 0 ≤ x j := fun j => by
        have h := hx (e.symm (Sum.inl (Sum.inl j)))
        simp only [Equiv.apply_symm_apply, u, v, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        linarith
      have hAx : A.mulVec x = b := by
        ext i
        have h1 := hx (e.symm (Sum.inl (Sum.inr (Sum.inl i))))
        have h2 := hx (e.symm (Sum.inl (Sum.inr (Sum.inr i))))
        simp only [Equiv.apply_symm_apply, u, v, dotProduct, neg_mul, Finset.sum_neg_distrib] at h1 h2
        simp only [Matrix.mulVec, dotProduct]
        linarith
      have hcx : dotProduct c x ≤ val := by
        simpa [u, v] using hx (e.symm (Sum.inr ()))
      linarith [hnot x ⟨hAx, hxnn⟩]
    obtain ⟨w, hwnn, hwu, hwv⟩ := farkas_ineq n (Fintype.card idx) u v hnot'
    set wp : Fin m → ℝ := fun i => w (e.symm (Sum.inl (Sum.inr (Sum.inl i))))
    set wm : Fin m → ℝ := fun i => w (e.symm (Sum.inl (Sum.inr (Sum.inr i))))
    set wx : Fin n → ℝ := fun j => w (e.symm (Sum.inl (Sum.inl j)))
    set t : ℝ := w (e.symm (Sum.inr ()))
    set y : Fin m → ℝ := fun i => wm i - wp i
    have hsum_idx : ∀ g : idx → ℝ,
        ∑ k : Fin (Fintype.card idx), w k * g (e k) =
          (∑ j, wx j * g (Sum.inl (Sum.inl j))) +
          (∑ i, wp i * g (Sum.inl (Sum.inr (Sum.inl i)))) +
          (∑ i, wm i * g (Sum.inl (Sum.inr (Sum.inr i)))) +
          t * g (Sum.inr ()) := by
      intro g
      rw [← Equiv.sum_comp e.symm]
      simp only [Equiv.apply_symm_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hu : ∑ u : Unit, w (e.symm (Sum.inr u)) * g (Sum.inr u) = t * g (Sum.inr ()) := by
        rw [Finset.univ_unique, Finset.sum_singleton]
      rw [hu]
      simp only [wx, wp, wm]
      ring
    have hAy : ∀ j, A.vecMul y j ≤ t * c j := by
      intro j
      have hj := hwu j
      have h := hsum_idx (fun s => match s with
        | Sum.inl (Sum.inl j0) => if j = j0 then -1 else 0
        | Sum.inl (Sum.inr (Sum.inl i)) => A i j
        | Sum.inl (Sum.inr (Sum.inr i)) => -A i j
        | Sum.inr () => c j)
      have hlhs : ∑ k, w k * u k j =
          (∑ j0, wx j0 * (if j = j0 then (-1 : ℝ) else 0)) +
          (∑ i, wp i * A i j) + (∑ i, wm i * (-A i j)) + t * c j := h
      rw [hj] at hlhs
      simp only [mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Finset.sum_neg_distrib] at hlhs
      have hwx : 0 ≤ wx j := hwnn _
      have hyj : A.vecMul y j = ∑ i, wm i * A i j - ∑ i, wp i * A i j := by
        simp [Matrix.vecMul, dotProduct, y, sub_mul, Finset.sum_sub_distrib]
      linarith
    have hby : t * val < dotProduct b y := by
      have h := hsum_idx (fun s => match s with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr (Sum.inl i)) => b i
        | Sum.inl (Sum.inr (Sum.inr i)) => -b i
        | Sum.inr () => val)
      have hlhs : ∑ k, w k * v k =
          0 + (∑ i, wp i * b i) + (∑ i, wm i * (-b i)) + t * val := by
        simpa [v] using h
      rw [hlhs] at hwv
      simp only [mul_neg, Finset.sum_neg_distrib, zero_add] at hwv
      have hby_eq : dotProduct b y = ∑ i, wm i * b i - ∑ i, wp i * b i := by
        simp [dotProduct, y, mul_sub, Finset.sum_sub_distrib, mul_comm]
      linarith
    have ht : 0 ≤ t := hwnn _
    by_cases ht0 : t = 0
    · rw [ht0, zero_mul] at hby
      simp only [ht0, zero_mul] at hAy
      have : dotProduct b y ≤ 0 := by
        calc dotProduct b y
            = dotProduct y (A.mulVec x0) := by rw [hx0.1, dotProduct_comm]
          _ = dotProduct (A.vecMul y) x0 := dotProduct_mulVec_eq_vecMul_dotProduct A x0 y
          _ ≤ 0 := Finset.sum_nonpos fun j _ =>
              mul_nonpos_of_nonpos_of_nonneg (hAy j) (hx0.2 j)
      linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hy_feas : (t⁻¹ • y) ∈ dualFeasible A c := by
        intro j
        rw [← vecMul_apply_eq_dotProduct, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
        exact (inv_mul_le_iff₀ htpos).mpr (hAy j)
      have hle : dotProduct b (t⁻¹ • y) ≤ val := by
        have : ((dotProduct b (t⁻¹ • y) : ℝ) : EReal) ≤ s :=
          le_sInf (by rintro _ ⟨x, hx, rfl⟩; dsimp only; exact_mod_cast weak_duality hx hy_feas)
        rw [hval_eq] at this; exact_mod_cast this
      rw [dotProduct_smul, smul_eq_mul] at hle
      have := mul_le_mul_of_nonneg_left hle htpos.le
      rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul] at this
      linarith
  obtain ⟨x, hx, hcx⟩ := hprimal_att
  obtain ⟨y, hy, hby⟩ := hdual_att
  exact ⟨x, y, hx, hy, le_antisymm (hcx.trans hby) (weak_duality hx hy)⟩

/-- Theorem `thmOvrTypaOnumf` (eq. (2)): `boxWorst` is attained at a sign-vector vertex. -/
lemma thmOvrTypaOnumf_part1 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ) (α : ℝ),
      NonnegRadii RA Rb Rc → 0 ≤ α →
      (∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
        (feasible A' b').Nonempty ∧ (dualFeasible A' c').Nonempty) →
      ∃ s : Fin m → Bool,
        boxWorst A b c RA Rb Rc α =
          optimalValue (pertA A RA s α) (pertB b Rb s α) (pertC c Rc α) ∧
        ∀ s' : Fin m → Bool,
          optimalValue (pertA A RA s' α) (pertB b Rb s' α) (pertC c Rc α) ≤
            optimalValue (pertA A RA s α) (pertB b Rb s α) (pertC c Rc α) := by
  intro m n A b c RA Rb Rc α hR hα hfeas
  let f : (Fin m → Bool) → EReal :=
    fun s => optimalValue (pertA A RA s α) (pertB b Rb s α) (pertC c Rc α)
  have hne : (Finset.univ : Finset (Fin m → Bool)).Nonempty :=
    ⟨fun _ => true, Finset.mem_univ _⟩
  obtain ⟨s0, _, hs0⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨s0, ?_, fun s' => hs0 s' (Finset.mem_univ _)⟩
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨A', b', c', hbox, rfl⟩
    obtain ⟨hp, hd⟩ := hfeas A' b' c' hbox
    obtain ⟨x', y', hx', hy', heq'⟩ := strong_duality hp hd
    let s : Fin m → Bool := fun i => decide (0 ≤ y' i)
    have hsy : ∀ i, y' i * signVec s i = |y' i| := by
      intro i
      by_cases h : 0 ≤ y' i
      · simp [s, signVec, h, abs_of_nonneg h]
      · push_neg at h; simp [s, signVec, not_le.mpr h, abs_of_neg h]
    have hys_feas : y' ∈ dualFeasible (pertA A RA s α) (pertC c Rc α) := by
      intro j
      calc dotProduct (fun i => pertA A RA s α i j) y'
          = ∑ i, (A i j - α * signVec s i * RA i j) * y' i := rfl
        _ ≤ ∑ i, A' i j * y' i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := hbox.1 i j
            have hsyi := hsy i
            by_cases hy : 0 ≤ y' i
            · simp only [s, signVec, hy, decide_true, ↓reduceIte, mul_one]
              exact mul_le_mul_of_nonneg_right h.1 hy
            · push_neg at hy
              simp only [s, signVec, not_le.mpr hy, decide_false, Bool.false_eq_true, ↓reduceIte,
                mul_neg, mul_one, sub_neg_eq_add]
              exact mul_le_mul_of_nonpos_right (by linarith [h.2]) hy.le
        _ = dotProduct (fun i => A' i j) y' := rfl
        _ ≤ c' j := hy' j
        _ ≤ pertC c Rc α j := (hbox.2.2 j).2
    have hby_le : dotProduct b' y' ≤ dotProduct (pertB b Rb s α) y' := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hbox.2.1 i
      by_cases hy : 0 ≤ y' i
      · simp only [pertB, s, signVec, hy, decide_true, ↓reduceIte, mul_one]
        exact mul_le_mul_of_nonneg_right h.2 hy
      · push_neg at hy
        simp only [pertB, s, signVec, not_le.mpr hy, decide_false, Bool.false_eq_true, ↓reduceIte,
          mul_neg, mul_one]
        exact mul_le_mul_of_nonpos_right (by linarith [h.1]) hy.le
    obtain ⟨hps, hds⟩ := hfeas _ _ _ (pert_inBox hR hα s)
    obtain ⟨xs, ys, hxs, hys, heqs⟩ := strong_duality hps hds
    have hle_s : optimalValue A' b' c' ≤ f s := by
      rw [optimalValue_eq_of_primal_dual hx' hy' heq',
          show f s = ((dotProduct (pertC c Rc α) xs : ℝ) : EReal) from
            optimalValue_eq_of_primal_dual hxs hys heqs]
      exact_mod_cast (show dotProduct c' x' ≤ dotProduct (pertC c Rc α) xs by
        linarith [weak_duality hxs hys_feas])
    exact le_trans hle_s (hs0 s (Finset.mem_univ _))
  · exact le_sSup ⟨_, _, _, pert_inBox hR hα s0, rfl⟩

/-- Algebraic reduction in Section 2.2 (`propDwNP`). -/
lemma propDwNP_part7a :
    ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℝ), IsUnit M.det →
      let A := blockPosNeg M
      let e : Fin (m + m) → ℝ := fun _ => 1
      let em : Fin m → ℝ := fun _ => 1
      optimalValue A 0 e = ((0 : ℝ) : EReal) ∧
      ∀ α ≥ 0, boxWorst A 0 e 0 em 0 α =
        sSup {v : EReal | ∃ y : Fin m → ℝ,
          (∀ i, -1 ≤ M.vecMul y i ∧ M.vecMul y i ≤ 1) ∧
          v = ((α * ∑ i, |y i| : ℝ) : EReal)} := by
  intro m M hdet A e em
  have hopt0 : optimalValue A 0 e = ((0 : ℝ) : EReal) := by
    have h := optimalValue_eq_of_primal_dual (A := A) (b := 0) (c := e) (x := 0) (y := 0)
      ⟨by simp, fun _ => le_rfl⟩ (fun _ => by simp [e]) (by simp)
    simpa using h
  refine ⟨hopt0, fun α hα => ?_⟩
  have hfeas : ∀ A' b' c', InBox A 0 e 0 em 0 α A' b' c' →
      (feasible A' b').Nonempty ∧ (dualFeasible A' c').Nonempty := by
    intro A' b' c' hbox
    have hA' : A' = A := by ext i j; have := hbox.1 i j; simp at this; linarith
    have hc' : c' = e := by ext j; have := hbox.2.2 j; simp at this; linarith
    rw [hA', hc']
    refine ⟨?_, ⟨0, fun _ => by simp [e]⟩⟩
    let z : Fin m → ℝ := M⁻¹.mulVec b'
    let x : Fin (m + m) → ℝ := fun j => match finSumFinEquiv.symm j with
      | Sum.inl k => max (z k) 0
      | Sum.inr k => max (-z k) 0
    refine ⟨x, ?_, fun j => ?_⟩
    · ext i
      have hMz : M.mulVec z i = b' i := by
        simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet]
      rw [← hMz]
      simp only [Matrix.mulVec, dotProduct, A, blockPosNeg]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [Equiv.symm_apply_apply, x, neg_mul, Finset.sum_neg_distrib]
      change ∑ k, M i k * max (z k) 0 + -∑ k, M i k * max (-z k) 0 = ∑ k, M i k * z k
      rw [← sub_eq_add_neg]; symm
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : max (z k) 0 - max (-z k) 0 = z k := by
        by_cases h : 0 ≤ z k
        · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        · push_neg at h; simp [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le)]
      rw [← mul_sub, this]
    · dsimp only [x]; cases finSumFinEquiv.symm j <;> exact le_max_right _ _
  have hdual_iff : ∀ y : Fin m → ℝ,
      y ∈ dualFeasible A e ↔ ∀ i, -1 ≤ M.vecMul y i ∧ M.vecMul y i ≤ 1 := by
    intro y
    constructor
    · intro hy k
      have h1 := hy (finSumFinEquiv (Sum.inl k))
      have h2 := hy (finSumFinEquiv (Sum.inr k))
      rw [← vecMul_apply_eq_dotProduct] at h1 h2
      have h1' : M.vecMul y k ≤ 1 := by simpa [A, blockPosNeg, Matrix.vecMul, dotProduct, e] using h1
      have h2' : -M.vecMul y k ≤ 1 := by
        have := h2; simp only [A, blockPosNeg, Equiv.symm_apply_apply, Matrix.vecMul, dotProduct,
          e, mul_neg, Finset.sum_neg_distrib] at this ⊢; exact this
      exact ⟨by linarith, h1'⟩
    · intro hy j
      rw [← vecMul_apply_eq_dotProduct]
      change ∑ i, y i * blockPosNeg M i j ≤ 1
      cases hj : finSumFinEquiv.symm j with
      | inl k =>
          have : ∑ i, y i * blockPosNeg M i j = M.vecMul y k := by
            simp [blockPosNeg, hj, Matrix.vecMul, dotProduct]
          rw [this]; exact (hy k).2
      | inr k =>
          have : ∑ i, y i * blockPosNeg M i j = -M.vecMul y k := by
            simp [blockPosNeg, hj, Matrix.vecMul, dotProduct]
          rw [this]; linarith [(hy k).1]
  have hR : NonnegRadii (0 : Matrix (Fin m) (Fin (m + m)) ℝ) em (0 : Fin (m + m) → ℝ) :=
    ⟨fun _ _ => le_rfl, fun _ => by simp [em], fun _ => le_rfl⟩
  obtain ⟨s0, hs0_eq, hs0_max⟩ := thmOvrTypaOnumf_part1 m (m + m) A 0 e 0 em 0 α hR hα hfeas
  rw [hs0_eq]
  apply le_antisymm
  · obtain ⟨hp0, hd0⟩ := hfeas _ _ _ (pert_inBox hR hα s0)
    obtain ⟨x0, y0, hx0, hy0, heq0⟩ := strong_duality hp0 hd0
    have hpertA : pertA A 0 s0 α = A := by ext i j; simp [pertA]
    have hpertC : pertC e 0 α = e := by ext j; simp [pertC]
    have heq0' : dotProduct e x0 = dotProduct (pertB 0 em s0 α) y0 := by
      simpa [hpertC] using heq0
    rw [hpertA] at hx0 hy0 ⊢
    rw [hpertC] at hy0 ⊢
    rw [optimalValue_eq_of_primal_dual hx0 hy0 heq0', heq0']
    have hle : dotProduct (pertB 0 em s0 α) y0 ≤ α * ∑ i, |y0 i| := by
      simp only [dotProduct, pertB, zero_add, em, mul_one, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      cases hs : s0 i <;> simp [signVec, hs]
      · have := mul_le_mul_of_nonneg_left (neg_le_abs (y0 i)) hα; linarith
      · have := mul_le_mul_of_nonneg_left (le_abs_self (y0 i)) hα; linarith
    refine le_trans (EReal.coe_le_coe_iff.mpr hle) ?_
    exact le_sSup ⟨y0, (hdual_iff y0).mp hy0, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    let s : Fin m → Bool := fun i => decide (0 ≤ y i)
    have hpertA : pertA A 0 s α = A := by ext i j; simp [pertA]
    have hpertC : pertC e 0 α = e := by ext j; simp [pertC]
    obtain ⟨hps, hds⟩ := hfeas _ _ _ (pert_inBox hR hα s)
    obtain ⟨xs, ys, hxs, hys, heqs⟩ := strong_duality hps hds
    rw [hpertA] at hxs hys
    rw [hpertC] at hys
    have heq_y : dotProduct (pertB 0 em s α) y = α * ∑ i, |y i| := by
      simp only [dotProduct, pertB, zero_add, em, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 0 ≤ y i
      · simp [s, signVec, h, abs_of_nonneg h]
      · push_neg at h; simp [s, signVec, not_le.mpr h, abs_of_neg h]
    have hle_s : ((α * ∑ i, |y i| : ℝ) : EReal) ≤
        optimalValue (pertA A 0 s α) (pertB 0 em s α) (pertC e 0 α) := by
      rw [hpertA, hpertC, optimalValue_eq_of_primal_dual hxs hys (by simpa [hpertC] using heqs), ← heq_y]
      exact_mod_cast weak_duality hxs ((hdual_iff y).mpr hy)
    exact le_trans hle_s (hs0_max s)


/-! ## Section 3: Matrix perturbation bounds, (2), (3), and (6) -/

/-- Entrywise `ℓ¹` matrix norm `∑ i, ∑ j, |M i j|`, submultiplicative and elementary. -/
def matL1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |M i j|

def vecL1 {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ i, |v i|

lemma matL1_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matL1 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma vecL1_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecL1 v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_entry_le_matL1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |M i j| ≤ matL1 M :=
  le_trans (Finset.single_le_sum (fun j' _ => abs_nonneg (M i j')) (Finset.mem_univ j))
    (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (M i' j'))
      (Finset.mem_univ i))

lemma abs_entry_le_vecL1 {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : |v i| ≤ vecL1 v :=
  Finset.single_le_sum (fun i' _ => abs_nonneg (v i')) (Finset.mem_univ i)

lemma matL1_add_le {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    matL1 (M + N) ≤ matL1 M + matL1 N := by
  simp only [matL1, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_add_le _ _

lemma matL1_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : matL1 (-M) = matL1 M := by
  simp [matL1, abs_neg]

lemma matL1_sub_le {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    matL1 (M - N) ≤ matL1 M + matL1 N := by
  rw [sub_eq_add_neg]; exact (matL1_add_le M (-N)).trans (by rw [matL1_neg])

lemma vecL1_add_le {m : ℕ} (u v : Fin m → ℝ) : vecL1 (u + v) ≤ vecL1 u + vecL1 v := by
  simp only [vecL1, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

lemma matL1_mul_le {m k n : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (N : Matrix (Fin k) (Fin n) ℝ) :
    matL1 (M * N) ≤ matL1 M * matL1 N := by
  simp only [matL1, Matrix.mul_apply]
  calc ∑ i, ∑ j, |∑ t, M i t * N t j|
      ≤ ∑ i, ∑ j, ∑ t, |M i t| * |N t j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun t _ => by rw [abs_mul])
    _ = ∑ i, ∑ t, |M i t| * ∑ j, |N t j| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, ∑ t, |M i t| * matL1 N := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun t' _ => Finset.sum_nonneg fun j _ => abs_nonneg (N t' j))
              (Finset.mem_univ t)) (abs_nonneg _)
    _ = (∑ i, ∑ t, |M i t|) * matL1 N := by
          simp only [← Finset.sum_mul]

lemma vecL1_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecL1 (M.mulVec v) ≤ matL1 M * vecL1 v := by
  simp only [vecL1, matL1, Matrix.mulVec, dotProduct]
  calc ∑ i, |∑ j, M i j * v j|
      ≤ ∑ i, ∑ j, |M i j| * |v j| := by
          refine Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ => by rw [abs_mul])
    _ ≤ ∑ i, ∑ j, |M i j| * vecL1 v := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (abs_entry_le_vecL1 v j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |M i j|) * vecL1 v := by
          simp only [← Finset.sum_mul]

lemma vecL1_vecMul_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    vecL1 (M.vecMul y) ≤ matL1 M * vecL1 y := by
  have h : M.vecMul y = Mᵀ.mulVec y := by ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [h]
  refine (vecL1_mulVec_le Mᵀ y).trans ?_
  have ht : matL1 Mᵀ = matL1 M := by
    simp only [matL1, Matrix.transpose_apply]; exact Finset.sum_comm
  rw [ht]

lemma abs_dotProduct_le_vecL1 {m : ℕ} (u v : Fin m → ℝ) :
    |dotProduct u v| ≤ vecL1 u * vecL1 v := by
  simp only [dotProduct, vecL1]
  calc |∑ i, u i * v i|
      ≤ ∑ i, |u i| * |v i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => by rw [abs_mul])
    _ ≤ ∑ i, |u i| * ∑ j, |v j| :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))
              (abs_nonneg _)
    _ = (∑ i, |u i|) * (∑ j, |v j|) := (Finset.sum_mul _ _ _).symm

/-- Elementary perturbation invertibility: if `M0 * N0 = 1`, `N0 * M0 = 1`, and
`matL1 N0 * matL1 (M1 - M0) ≤ 1 / 2`, then `M1` is invertible with `matL1 M1⁻¹ ≤ 2 * matL1 N0`
and exact second-order resolvent identity. -/
lemma inv_perturb_bound {m : ℕ} (M0 N0 M1 : Matrix (Fin m) (Fin m) ℝ)
    (h1 : M0 * N0 = 1) (h2 : N0 * M0 = 1)
    (hsmall : matL1 N0 * matL1 (M1 - M0) ≤ 1 / 2) :
    IsUnit M1.det ∧
    matL1 M1⁻¹ ≤ 2 * matL1 N0 ∧
    M1⁻¹ - N0 = -(N0 * (M1 - M0) * N0) + N0 * (M1 - M0) * M1⁻¹ * (M1 - M0) * N0 := by
  set D := M1 - M0
  have hinj : ∀ v : Fin m → ℝ, M1.mulVec v = 0 → v = 0 := by
    intro v hv
    have h0 : N0.mulVec (M1.mulVec v) = 0 := by rw [hv, Matrix.mulVec_zero]
    have hsplit : M1 = M0 + D := by simp [D]
    rw [hsplit, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, h2,
        Matrix.one_mulVec] at h0
    have hv_eq : v = -(N0.mulVec (D.mulVec v)) := eq_neg_of_add_eq_zero_left h0
    have hnorm : vecL1 v ≤ (1 / 2) * vecL1 v := by
      calc vecL1 v
          = vecL1 (N0.mulVec (D.mulVec v)) := by
              conv_lhs => rw [hv_eq]
              simp only [vecL1, Pi.neg_apply, abs_neg]
        _ ≤ matL1 N0 * vecL1 (D.mulVec v) := vecL1_mulVec_le N0 _
        _ ≤ matL1 N0 * (matL1 D * vecL1 v) :=
            mul_le_mul_of_nonneg_left (vecL1_mulVec_le D v) (matL1_nonneg N0)
        _ = (matL1 N0 * matL1 D) * vecL1 v := by ring
        _ ≤ (1 / 2) * vecL1 v := mul_le_mul_of_nonneg_right hsmall (vecL1_nonneg v)
    have hv0 : vecL1 v = 0 := by linarith [vecL1_nonneg v]
    ext i
    have := abs_entry_le_vecL1 v i
    rw [hv0] at this; exact abs_nonpos_iff.mp this
  have hunit : IsUnit M1.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hinj v hv0)
  have hR : M1 * M1⁻¹ = 1 := Matrix.mul_nonsing_inv M1 hunit
  have hL : M1⁻¹ * M1 = 1 := Matrix.nonsing_inv_mul M1 hunit
  have hres1 : M1⁻¹ - N0 = -(M1⁻¹ * D * N0) := by
    have : M1⁻¹ - N0 = M1⁻¹ * (M0 - M1) * N0 := by
      calc M1⁻¹ - N0
          = M1⁻¹ * (M0 * N0) - (M1⁻¹ * M1) * N0 := by rw [h1, hL, mul_one, one_mul]
        _ = M1⁻¹ * (M0 - M1) * N0 := by noncomm_ring
    rw [this]; simp [D]; noncomm_ring
  have hres2 : M1⁻¹ - N0 = -(N0 * D * M1⁻¹) := by
    have : M1⁻¹ - N0 = N0 * (M0 - M1) * M1⁻¹ := by
      calc M1⁻¹ - N0
          = (N0 * M0) * M1⁻¹ - N0 * (M1 * M1⁻¹) := by rw [h2, hR, one_mul, mul_one]
        _ = N0 * (M0 - M1) * M1⁻¹ := by noncomm_ring
    rw [this]; simp [D]; noncomm_ring
  have hnorm : matL1 M1⁻¹ ≤ 2 * matL1 N0 := by
    have hsplit : M1⁻¹ = N0 - N0 * D * M1⁻¹ := by
      ext i j; have := congrFun (congrFun hres2 i) j
      simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢; linarith
    have hle : matL1 M1⁻¹ ≤ matL1 N0 + matL1 N0 * matL1 D * matL1 M1⁻¹ := by
      calc matL1 M1⁻¹
          = matL1 (N0 - N0 * D * M1⁻¹) := by conv_lhs => rw [hsplit]
        _ ≤ matL1 N0 + matL1 (N0 * D * M1⁻¹) := matL1_sub_le _ _
        _ ≤ matL1 N0 + matL1 (N0 * D) * matL1 M1⁻¹ :=
            add_le_add le_rfl (matL1_mul_le (N0 * D) M1⁻¹)
        _ ≤ matL1 N0 + (matL1 N0 * matL1 D) * matL1 M1⁻¹ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (matL1_mul_le N0 D) (matL1_nonneg M1⁻¹))
    have hhalf : (matL1 N0 * matL1 D) * matL1 M1⁻¹ ≤ (1 / 2) * matL1 M1⁻¹ :=
      mul_le_mul_of_nonneg_right hsmall (matL1_nonneg _)
    linarith
  have hid : M1⁻¹ - N0 = -(N0 * D * N0) + N0 * D * M1⁻¹ * D * N0 := by
    have hsub : M1⁻¹ = N0 - M1⁻¹ * D * N0 := by
      have := congrArg (fun X => N0 + X) hres1; simpa [sub_eq_add_neg] using this
    calc M1⁻¹ - N0
        = -(N0 * D * M1⁻¹) := hres2
      _ = -(N0 * D * (N0 - M1⁻¹ * D * N0)) := by rw [← hsub]
      _ = -(N0 * D * N0) + N0 * D * M1⁻¹ * D * N0 := by noncomm_ring
  exact ⟨hunit, hnorm, hid⟩

/-- Helper: given a basis `B` of cardinality `m` with linearly independent columns in `A`,
construct an equivalence `e : Fin m ≃ B` and the invertible square submatrix `A_B`. -/
lemma basis_submatrix_inv {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {B : Finset (Fin n)}
    (hcard : B.card = m)
    (hli : LinearIndependent ℝ (fun j : B => fun i : Fin m => A i j.1)) :
    ∃ e : Fin m ≃ B,
      let M : Matrix (Fin m) (Fin m) ℝ := fun i k => A i (e k).1
      IsUnit M.det ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  let e : Fin m ≃ B := (B.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin m) (Fin m) ℝ := fun i k => A i (e k).1
  have hunit : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum : ∑ j : B, v (e.symm j) • (fun i : Fin m => A i j.1) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have := congrFun hv0 i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at this
      rw [← Equiv.sum_comp e]
      simpa [mul_comm] using this
    have hz := Fintype.linearIndependent_iff.mp hli (fun j => v (e.symm j)) hsum
    apply hv_ne; ext k
    simpa using hz (e k)
  exact ⟨e, hunit, Matrix.mul_nonsing_inv M hunit, Matrix.nonsing_inv_mul M hunit⟩

/-- Exact second-order expansion for a single basis `B` remaining optimal at `(A', b', c')`. -/
lemma basis_val_expansion {m n : ℕ} {A RA : Matrix (Fin m) (Fin n) ℝ}
    {b Rb : Fin m → ℝ} {c Rc : Fin n → ℝ} {B : Finset (Fin n)}
    {x : Fin n → ℝ} {y : Fin m → ℝ} (hR : NonnegRadii RA Rb Rc)
    (hB : IsOptBasis A b c B x y) :
    ∃ α0 > 0, ∃ K ≥ 0, ∀ α, 0 ≤ α → α ≤ α0 →
      ∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
        (∃ x' y', IsOptBasis A' b' c' B x' y') →
        (∃ v : ℝ, optimalValue A' b' c' = v) ∧
        |(optimalValue A' b' c').toReal - (dotProduct c x + firstOrder A A' b b' c c' x y)| ≤
          K * α ^ 2 := by
  obtain ⟨e, hdet, hmulR, hmulL⟩ := basis_submatrix_inv hB.1 hB.2.1
  let M0 : Matrix (Fin m) (Fin m) ℝ := fun i k => A i (e k).1
  let N0 : Matrix (Fin m) (Fin m) ℝ := M0⁻¹
  set xB : Fin m → ℝ := fun k => x (e k).1
  set cB : Fin m → ℝ := fun k => c (e k).1
  have hxB_eq : xB = N0.mulVec b := by
    have hMx : M0.mulVec xB = b := by
      ext i
      have hi := congrFun hB.2.2.1.1 i
      simp only [Matrix.mulVec, dotProduct] at hi ⊢
      rw [← hi, ← Finset.sum_subset (Finset.subset_univ B)]
      · rw [← Finset.sum_coe_sort B (fun j => A i j * x j), ← Equiv.sum_comp e]
      · intro j _ hj; simp [hB.2.2.2.1 j hj]
    rw [← hMx, Matrix.mulVec_mulVec, hmulL, Matrix.one_mulVec]
  have hy_eq : y = N0ᵀ.mulVec cB := by
    have hMy : M0ᵀ.mulVec y = cB := by
      ext k
      have hk := hB.2.2.2.2.2 (e k).1 (e k).2
      calc M0ᵀ.mulVec y k = ∑ i, A i (e k).1 * y i := rfl
        _ = c (e k).1 := hk
    have hinv : N0ᵀ * M0ᵀ = 1 := by rw [← Matrix.transpose_mul, hmulR, Matrix.transpose_one]
    rw [← hMy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hcb_eq : dotProduct c x = dotProduct cB (N0.mulVec b) := by
    rw [← hxB_eq]; simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · rw [← Finset.sum_coe_sort B (fun j => c j * x j), ← Equiv.sum_comp e]
    · intro j _ hj; simp [hB.2.2.2.1 j hj]
  set rA := matL1 RA
  set rB := vecL1 Rb
  set rC := vecL1 Rc
  set n0 := matL1 N0
  set α0 : ℝ := (2 * (n0 * rA + 1))⁻¹
  have hden_pos : 0 < 2 * (n0 * rA + 1) := by
    have := mul_nonneg (matL1_nonneg N0) (matL1_nonneg RA); linarith
  have hα0_pos : 0 < α0 := inv_pos.mpr hden_pos
  -- Uniform bound constant K
  set bN := vecL1 b
  set cN := vecL1 cB
  set K : ℝ := 2 * n0 ^ 3 * rA ^ 2 * cN * bN +
    (2 * n0 ^ 2 * rA * rB * cN + 2 * n0 ^ 2 * rA * rC * bN + 2 * n0 * rC * rB) +
    (2 * n0 ^ 3 * rA ^ 2 * rC * bN + 2 * n0 ^ 3 * rA ^ 2 * cN * rB +
      2 * n0 ^ 2 * rA * rC * rB) * α0 +
    (2 * n0 ^ 3 * rA ^ 2 * rC * rB) * α0 ^ 2
  have hK_nn : 0 ≤ K := by
    have h1 := matL1_nonneg N0; have h2 := matL1_nonneg RA
    have h3 := vecL1_nonneg Rb; have h4 := vecL1_nonneg Rc
    have h5 := vecL1_nonneg b; have h6 := vecL1_nonneg cB
    positivity
  refine ⟨α0, hα0_pos, K, hK_nn, ?_⟩
  intro α hα0 hαle A' b' c' hbox ⟨x', y', hB'⟩
  let M1 : Matrix (Fin m) (Fin m) ℝ := fun i k => A' i (e k).1
  set D := M1 - M0
  set db := b' - b
  set dcB : Fin m → ℝ := fun k => c' (e k).1 - c (e k).1
  have hD_le : matL1 D ≤ α * rA := by
    simp only [matL1, D, M1, M0, Matrix.sub_apply, rA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      fun j _ _ => mul_nonneg hα0 (abs_nonneg (RA i j)))
    rw [← Finset.sum_coe_sort B (fun j => α * |RA i j|), ← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun k _ => ?_
    have hij := hbox.1 i (e k).1
    rw [abs_of_nonneg (hR.1 i (e k).1)]
    have h1 : -(α * RA i (e k).1) ≤ A' i (e k).1 - A i (e k).1 := by linarith [hij.1]
    have h2 : A' i (e k).1 - A i (e k).1 ≤ α * RA i (e k).1 := by linarith [hij.2]
    exact abs_le.mpr ⟨h1, h2⟩
  have hdb_le : vecL1 db ≤ α * rB := by
    simp only [vecL1, db, Pi.sub_apply, rB, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hbox.2.1 i
    rw [abs_of_nonneg (hR.2.1 i)]
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hdc_le : vecL1 dcB ≤ α * rC := by
    simp only [vecL1, dcB, rC, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      fun j _ _ => mul_nonneg hα0 (abs_nonneg (Rc j)))
    rw [← Finset.sum_coe_sort B (fun j => α * |Rc j|)]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun k _ => ?_
    have hj := hbox.2.2 (e k).1
    rw [abs_of_nonneg (hR.2.2 (e k).1)]
    exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hsmall : n0 * matL1 D ≤ 1 / 2 := by
    calc n0 * matL1 D
        ≤ n0 * (α * rA) := mul_le_mul_of_nonneg_left hD_le (matL1_nonneg N0)
      _ = α * (n0 * rA) := by ring
      _ ≤ α0 * (n0 * rA + 1) := by
          have hnn : 0 ≤ n0 * rA := mul_nonneg (matL1_nonneg N0) (matL1_nonneg RA)
          exact (mul_le_mul_of_nonneg_left (by linarith) hα0).trans
            (mul_le_mul_of_nonneg_right hαle (by linarith))
      _ = 1 / 2 := by
          dsimp only [α0]
          have h2 : n0 * rA + 1 ≠ 0 := by
            have := mul_nonneg (matL1_nonneg N0) (matL1_nonneg RA); linarith
          field_simp [h2]
  obtain ⟨hdet1, hinv_norm, hres⟩ := inv_perturb_bound M0 N0 M1 hmulR hmulL hsmall
  have hopt' := (optimalValue_eq_of_isOptBasis hB').2
  refine ⟨⟨dotProduct c' x', hopt'⟩, ?_⟩
  rw [hopt', EReal.toReal_coe]
  set xB' : Fin m → ℝ := fun k => x' (e k).1
  set cB' : Fin m → ℝ := fun k => c' (e k).1
  have hxB'_eq : xB' = M1⁻¹.mulVec b' := by
    have hMx : M1.mulVec xB' = b' := by
      ext i
      have hi := congrFun hB'.2.2.1.1 i
      simp only [Matrix.mulVec, dotProduct] at hi ⊢
      rw [← hi, ← Finset.sum_subset (Finset.subset_univ B)]
      · rw [← Finset.sum_coe_sort B (fun j => A' i j * x' j), ← Equiv.sum_comp e]
      · intro j _ hj; simp [hB'.2.2.2.1 j hj]
    rw [← hMx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M1 hdet1, Matrix.one_mulVec]
  have hcx'_eq : dotProduct c' x' = dotProduct cB' (M1⁻¹.mulVec b') := by
    rw [← hxB'_eq]; simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · rw [← Finset.sum_coe_sort B (fun j => c' j * x' j), ← Equiv.sum_comp e]
    · intro j _ hj; simp [hB'.2.2.2.1 j hj]
  have hfo_eq : firstOrder A A' b b' c c' x y =
      -(dotProduct cB ((N0 * D * N0).mulVec b)) +
      dotProduct cB (N0.mulVec db) + dotProduct dcB (N0.mulVec b) := by
    unfold firstOrder
    have h1 : dotProduct y ((A - A').mulVec x) = -(dotProduct cB ((N0 * D * N0).mulVec b)) := by
      rw [hy_eq]
      have hvec : (A - A').mulVec x = -(D.mulVec xB) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Pi.neg_apply, D, M1, M0]
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · rw [← Finset.sum_coe_sort B (fun j => (A i j - A' i j) * x j), ← Equiv.sum_comp e,
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => by change (A i (e k).1 - A' i (e k).1) * x (e k).1 = -((A' i (e k).1 - A i (e k).1) * x (e k).1); ring
        · intro j _ hj; simp [hB.2.2.2.1 j hj]
      rw [hvec, dotProduct_neg, hxB_eq]
      congr 1
      have : dotProduct (N0ᵀ.mulVec cB) (D.mulVec (N0.mulVec b)) =
          dotProduct cB (N0.mulVec (D.mulVec (N0.mulVec b))) := by
        rw [show N0ᵀ.mulVec cB = N0.vecMul cB from by ext k; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm],
            ← dotProduct_mulVec_eq_vecMul_dotProduct]
      rw [this, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h2 : dotProduct y (b' - b) = dotProduct cB (N0.mulVec db) := by
      rw [hy_eq, show N0ᵀ.mulVec cB = N0.vecMul cB from by ext k; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm],
          ← dotProduct_mulVec_eq_vecMul_dotProduct]
    have h3 : dotProduct x (c' - c) = dotProduct dcB (N0.mulVec b) := by
      rw [← hxB_eq, dotProduct_comm]
      simp only [dotProduct, Pi.sub_apply, dcB, xB]
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · rw [← Finset.sum_coe_sort B (fun j => (c' j - c j) * x j), ← Equiv.sum_comp e]
      · intro j _ hj; simp [hB.2.2.2.1 j hj]
    rw [h1, h2, h3]
  set E := N0 * D * M1⁻¹ * D * N0
  set dN := M1⁻¹ - N0
  have hdN_eq : dN = -(N0 * D * N0) + E := hres
  have herr_id : dotProduct c' x' - (dotProduct c x + firstOrder A A' b b' c c' x y) =
      dotProduct cB (E.mulVec b) +
      dotProduct cB (dN.mulVec db) +
      dotProduct dcB (dN.mulVec b) +
      dotProduct dcB (N0.mulVec db) +
      dotProduct dcB (dN.mulVec db) := by
    rw [hcx'_eq, hcb_eq, hfo_eq]
    have hcB' : cB' = cB + dcB := by ext k; simp [cB', cB, dcB]
    have hb' : b' = b + db := by ext i; simp [db]
    have hM1 : M1⁻¹ = N0 + dN := by simp [dN]
    rw [hcB', hb', hM1, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    simp only [add_dotProduct, dotProduct_add, hdN_eq, Matrix.add_mulVec, Matrix.neg_mulVec,
      dotProduct_neg]
    ring
  rw [herr_id]
  have hE_norm : matL1 E ≤ 2 * n0 ^ 3 * rA ^ 2 * α ^ 2 := by
    calc matL1 E
        = matL1 (N0 * D * M1⁻¹ * D * N0) := rfl
      _ ≤ matL1 (N0 * D * M1⁻¹ * D) * n0 := matL1_mul_le _ _
      _ ≤ (matL1 (N0 * D * M1⁻¹) * matL1 D) * n0 :=
          mul_le_mul_of_nonneg_right (matL1_mul_le _ _) (matL1_nonneg _)
      _ ≤ ((matL1 (N0 * D) * matL1 M1⁻¹) * matL1 D) * n0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (matL1_mul_le _ _) (matL1_nonneg _)) (matL1_nonneg _)
      _ ≤ (((n0 * matL1 D) * (2 * n0)) * matL1 D) * n0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (matL1_mul_le N0 D) hinv_norm (matL1_nonneg _)
              (mul_nonneg (matL1_nonneg _) (matL1_nonneg _))) (matL1_nonneg _)) (matL1_nonneg _)
      _ = 2 * n0 ^ 3 * (matL1 D) ^ 2 := by ring
      _ ≤ 2 * n0 ^ 3 * (α * rA) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (matL1_nonneg D) hD_le 2)
            (by have := matL1_nonneg N0; positivity)
      _ = 2 * n0 ^ 3 * rA ^ 2 * α ^ 2 := by ring
  have hdN_norm : matL1 dN ≤ 2 * n0 ^ 2 * rA * α := by
    have : dN = -(N0 * D * M1⁻¹) := by
      calc dN = N0 * (M0 - M1) * M1⁻¹ := by
              calc M1⁻¹ - N0 = (N0 * M0) * M1⁻¹ - N0 * (M1 * M1⁻¹) := by
                      rw [hmulL, Matrix.mul_nonsing_inv M1 hdet1, one_mul, mul_one]
                _ = N0 * (M0 - M1) * M1⁻¹ := by noncomm_ring
        _ = -(N0 * D * M1⁻¹) := by simp [D]; noncomm_ring
    calc matL1 dN
        = matL1 (N0 * D * M1⁻¹) := by rw [this, matL1_neg]
      _ ≤ matL1 (N0 * D) * matL1 M1⁻¹ := matL1_mul_le _ _
      _ ≤ (n0 * matL1 D) * (2 * n0) :=
          mul_le_mul (matL1_mul_le N0 D) hinv_norm (matL1_nonneg _)
            (mul_nonneg (matL1_nonneg _) (matL1_nonneg _))
      _ = 2 * n0 ^ 2 * matL1 D := by ring
      _ ≤ 2 * n0 ^ 2 * (α * rA) :=
          mul_le_mul_of_nonneg_left hD_le (by have := matL1_nonneg N0; positivity)
      _ = 2 * n0 ^ 2 * rA * α := by ring
  have t1 : |dotProduct cB (E.mulVec b)| ≤ (2 * n0 ^ 3 * rA ^ 2 * cN * bN) * α ^ 2 := by
    calc |dotProduct cB (E.mulVec b)|
        ≤ cN * vecL1 (E.mulVec b) := abs_dotProduct_le_vecL1 _ _
      _ ≤ cN * (matL1 E * bN) := mul_le_mul_of_nonneg_left (vecL1_mulVec_le E b) (vecL1_nonneg _)
      _ ≤ cN * ((2 * n0 ^ 3 * rA ^ 2 * α ^ 2) * bN) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE_norm (vecL1_nonneg _)) (vecL1_nonneg _)
      _ = (2 * n0 ^ 3 * rA ^ 2 * cN * bN) * α ^ 2 := by ring
  have t2 : |dotProduct cB (dN.mulVec db)| ≤ (2 * n0 ^ 2 * rA * rB * cN) * α ^ 2 := by
    calc |dotProduct cB (dN.mulVec db)|
        ≤ cN * (matL1 dN * vecL1 db) := (abs_dotProduct_le_vecL1 _ _).trans
            (mul_le_mul_of_nonneg_left (vecL1_mulVec_le dN db) (vecL1_nonneg _))
      _ ≤ cN * ((2 * n0 ^ 2 * rA * α) * (α * rB)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdN_norm hdb_le (vecL1_nonneg _)
            (by have := matL1_nonneg N0; have := matL1_nonneg RA; positivity)) (vecL1_nonneg _)
      _ = (2 * n0 ^ 2 * rA * rB * cN) * α ^ 2 := by ring
  have t3 : |dotProduct dcB (dN.mulVec b)| ≤ (2 * n0 ^ 2 * rA * rC * bN) * α ^ 2 := by
    calc |dotProduct dcB (dN.mulVec b)|
        ≤ vecL1 dcB * (matL1 dN * bN) := (abs_dotProduct_le_vecL1 _ _).trans
            (mul_le_mul_of_nonneg_left (vecL1_mulVec_le dN b) (vecL1_nonneg _))
      _ ≤ (α * rC) * ((2 * n0 ^ 2 * rA * α) * bN) :=
          mul_le_mul hdc_le (mul_le_mul_of_nonneg_right hdN_norm (vecL1_nonneg _))
            (mul_nonneg (matL1_nonneg _) (vecL1_nonneg _)) (mul_nonneg hα0 (vecL1_nonneg _))
      _ = (2 * n0 ^ 2 * rA * rC * bN) * α ^ 2 := by ring
  have t4 : |dotProduct dcB (N0.mulVec db)| ≤ (n0 * rC * rB) * α ^ 2 := by
    calc |dotProduct dcB (N0.mulVec db)|
        ≤ vecL1 dcB * (n0 * vecL1 db) := (abs_dotProduct_le_vecL1 _ _).trans
            (mul_le_mul_of_nonneg_left (vecL1_mulVec_le N0 db) (vecL1_nonneg _))
      _ ≤ (α * rC) * (n0 * (α * rB)) :=
          mul_le_mul hdc_le (mul_le_mul_of_nonneg_left hdb_le (matL1_nonneg _))
            (mul_nonneg (matL1_nonneg _) (vecL1_nonneg _)) (mul_nonneg hα0 (vecL1_nonneg _))
      _ = (n0 * rC * rB) * α ^ 2 := by ring
  have t5 : |dotProduct dcB (dN.mulVec db)| ≤ (2 * n0 ^ 2 * rA * rC * rB * α0) * α ^ 2 := by
    calc |dotProduct dcB (dN.mulVec db)|
        ≤ vecL1 dcB * (matL1 dN * vecL1 db) := (abs_dotProduct_le_vecL1 _ _).trans
            (mul_le_mul_of_nonneg_left (vecL1_mulVec_le dN db) (vecL1_nonneg _))
      _ ≤ (α * rC) * ((2 * n0 ^ 2 * rA * α) * (α * rB)) :=
          mul_le_mul hdc_le (mul_le_mul hdN_norm hdb_le (vecL1_nonneg _)
            (by have := matL1_nonneg N0; have := matL1_nonneg RA; positivity))
            (mul_nonneg (matL1_nonneg _) (vecL1_nonneg _)) (mul_nonneg hα0 (vecL1_nonneg _))
      _ = (2 * n0 ^ 2 * rA * rC * rB * α) * α ^ 2 := by ring
      _ ≤ (2 * n0 ^ 2 * rA * rC * rB * α0) * α ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαle
            (by have := matL1_nonneg N0; have := matL1_nonneg RA; have := vecL1_nonneg Rc; have := vecL1_nonneg Rb; positivity)) (sq_nonneg α)
  have h1 := abs_add_le
    (dotProduct cB (E.mulVec b) + dotProduct cB (dN.mulVec db) + dotProduct dcB (dN.mulVec b) +
      dotProduct dcB (N0.mulVec db))
    (dotProduct dcB (dN.mulVec db))
  have h2 := abs_add_le
    (dotProduct cB (E.mulVec b) + dotProduct cB (dN.mulVec db) + dotProduct dcB (dN.mulVec b))
    (dotProduct dcB (N0.mulVec db))
  have h3 := abs_add_le
    (dotProduct cB (E.mulVec b) + dotProduct cB (dN.mulVec db))
    (dotProduct dcB (dN.mulVec b))
  have h4 := abs_add_le (dotProduct cB (E.mulVec b)) (dotProduct cB (dN.mulVec db))
  have hpos_extra : 0 ≤ (n0 * rC * rB + (2 * n0 ^ 3 * rA ^ 2 * rC * bN +
      2 * n0 ^ 3 * rA ^ 2 * cN * bN * 0 + 2 * n0 ^ 3 * rA ^ 2 * cN * rB) * α0 +
      (2 * n0 ^ 3 * rA ^ 2 * rC * rB) * α0 ^ 2) * α ^ 2 := by
    have := matL1_nonneg N0; have := matL1_nonneg RA
    have := vecL1_nonneg Rb; have := vecL1_nonneg Rc
    have := vecL1_nonneg b; have := vecL1_nonneg cB
    positivity
  have hsum_abs : |dotProduct cB (E.mulVec b) + dotProduct cB (dN.mulVec db) +
      dotProduct dcB (dN.mulVec b) + dotProduct dcB (N0.mulVec db) +
      dotProduct dcB (dN.mulVec db)| ≤
      (2 * n0 ^ 3 * rA ^ 2 * cN * bN) * α ^ 2 +
      (2 * n0 ^ 2 * rA * rB * cN) * α ^ 2 +
      (2 * n0 ^ 2 * rA * rC * bN) * α ^ 2 +
      (n0 * rC * rB) * α ^ 2 +
      (2 * n0 ^ 2 * rA * rC * rB * α0) * α ^ 2 := by linarith
  have hK_eq : K * α ^ 2 =
      ((2 * n0 ^ 3 * rA ^ 2 * cN * bN) * α ^ 2 +
      (2 * n0 ^ 2 * rA * rB * cN) * α ^ 2 +
      (2 * n0 ^ 2 * rA * rC * bN) * α ^ 2 +
      (n0 * rC * rB) * α ^ 2 +
      (2 * n0 ^ 2 * rA * rC * rB * α0) * α ^ 2) +
      (n0 * rC * rB + (2 * n0 ^ 3 * rA ^ 2 * rC * bN +
        2 * n0 ^ 3 * rA ^ 2 * cN * bN * 0 + 2 * n0 ^ 3 * rA ^ 2 * cN * rB) * α0 +
        (2 * n0 ^ 3 * rA ^ 2 * rC * rB) * α0 ^ 2) * α ^ 2 := by dsimp only [K]; ring
  rw [hK_eq]
  linarith

/-- Nondegenerate perturbation persistence: for small `α`, the basis `B` remains optimal across
the entire `α`-box. -/
lemma nondeg_basis_persists {m n : ℕ} {A RA : Matrix (Fin m) (Fin n) ℝ}
    {b Rb : Fin m → ℝ} {c Rc : Fin n → ℝ} {B : Finset (Fin n)}
    {x : Fin n → ℝ} {y : Fin m → ℝ} (hR : NonnegRadii RA Rb Rc)
    (hB : IsNondegOptBasis A b c B x y) :
    ∃ α0 > 0, ∀ α, 0 ≤ α → α ≤ α0 →
      ∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
        ∃ x' y', IsOptBasis A' b' c' B x' y' := by
  obtain ⟨e, hdet, hmulR, hmulL⟩ := basis_submatrix_inv hB.1.1 hB.1.2.1
  let M0 : Matrix (Fin m) (Fin m) ℝ := fun i k => A i (e k).1
  let N0 : Matrix (Fin m) (Fin m) ℝ := M0⁻¹
  set xB : Fin m → ℝ := fun k => x (e k).1
  set cB : Fin m → ℝ := fun k => c (e k).1
  have hxB_eq : xB = N0.mulVec b := by
    have hMx : M0.mulVec xB = b := by
      ext i
      have hi := congrFun hB.1.2.2.1.1 i
      simp only [Matrix.mulVec, dotProduct] at hi ⊢
      rw [← hi, ← Finset.sum_subset (Finset.subset_univ B)]
      · rw [← Finset.sum_coe_sort B (fun j => A i j * x j), ← Equiv.sum_comp e]
      · intro j _ hj; simp [hB.1.2.2.2.1 j hj]
    rw [← hMx, Matrix.mulVec_mulVec, hmulL, Matrix.one_mulVec]
  have hy_eq : y = N0ᵀ.mulVec cB := by
    have hMy : M0ᵀ.mulVec y = cB := by
      ext k
      calc M0ᵀ.mulVec y k = ∑ i, A i (e k).1 * y i := rfl
        _ = c (e k).1 := hB.1.2.2.2.2.2 (e k).1 (e k).2
    have hinv : N0ᵀ * M0ᵀ = 1 := by rw [← Matrix.transpose_mul, hmulR, Matrix.transpose_one]
    rw [← hMy, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  -- Positive margins for basic variables and nonbasic reduced costs
  obtain ⟨δx, hδx_pos, hδx⟩ : ∃ δx > 0, ∀ k : Fin m, δx ≤ xB k := by
    by_cases hm : 0 < m
    · haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      obtain ⟨k0, _, hk0⟩ := Finset.exists_min_image Finset.univ xB Finset.univ_nonempty
      exact ⟨xB k0, hB.2.1 (e k0).1 (e k0).2, fun k => hk0 k (Finset.mem_univ k)⟩
    · exact ⟨1, one_pos, fun k => absurd k.2 (by omega)⟩
  set Nset : Finset (Fin n) := Finset.univ \ B
  obtain ⟨δs, hδs_pos, hδs⟩ : ∃ δs > 0, ∀ j ∈ Nset, δs ≤ c j - dotProduct (fun i => A i j) y := by
    by_cases hNe : Nset.Nonempty
    · obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image Nset
        (fun j => c j - dotProduct (fun i => A i j) y) hNe
      exact ⟨c j0 - dotProduct (fun i => A i j0) y,
        sub_pos.mpr (hB.2.2 j0 (Finset.mem_sdiff.mp hj0).2), hmin⟩
    · exact ⟨1, one_pos, fun j hj => absurd ⟨j, hj⟩ hNe⟩
  set n0 := matL1 N0
  set rA := matL1 RA
  set rB := vecL1 Rb
  set rC := vecL1 Rc
  set bN := vecL1 b
  set cN := vecL1 cB
  set yN := vecL1 y
  set Cx : ℝ := 2 * n0 ^ 2 * rA * bN + 2 * n0 * rB
  set Cy : ℝ := 2 * n0 ^ 2 * rA * cN + 2 * n0 * rC
  set Cs : ℝ := rC + rA * yN + (rA + matL1 A) * Cy
  set α0 : ℝ := min (min ((2 * (n0 * rA + 1))⁻¹) (δx / (Cx + 1))) (min 1 (δs / (Cs + 1)))
  have hden1 : 0 < 2 * (n0 * rA + 1) := by have := matL1_nonneg N0; have := matL1_nonneg RA; positivity
  have hden2 : 0 < Cx + 1 := by
    have := matL1_nonneg N0; have := matL1_nonneg RA; have := vecL1_nonneg Rb
    have := vecL1_nonneg b; positivity
  have hden3 : 0 < Cs + 1 := by
    have := matL1_nonneg N0; have := matL1_nonneg RA; have := matL1_nonneg A
    have := vecL1_nonneg Rc; have := vecL1_nonneg cB; have := vecL1_nonneg y; positivity
  have hα0_pos : 0 < α0 := by
    refine lt_min (lt_min (inv_pos.mpr hden1) (div_pos hδx_pos hden2))
      (lt_min one_pos (div_pos hδs_pos hden3))
  refine ⟨α0, hα0_pos, ?_⟩
  intro α hα0 hαle A' b' c' hbox
  have hα_1 : α ≤ (2 * (n0 * rA + 1))⁻¹ :=
    hαle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα_x : α ≤ δx / (Cx + 1) :=
    hαle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα_one : α ≤ 1 :=
    hαle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_s : α ≤ δs / (Cs + 1) :=
    hαle.trans ((min_le_right _ _).trans (min_le_right _ _))
  let M1 : Matrix (Fin m) (Fin m) ℝ := fun i k => A' i (e k).1
  set D := M1 - M0
  set db := b' - b
  set dcB : Fin m → ℝ := fun k => c' (e k).1 - c (e k).1
  have hD_le : matL1 D ≤ α * rA := by
    simp only [matL1, D, M1, M0, Matrix.sub_apply, rA, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      fun j _ _ => mul_nonneg hα0 (abs_nonneg (RA i j)))
    rw [← Finset.sum_coe_sort B (fun j => α * |RA i j|), ← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun k _ => ?_
    have hij := hbox.1 i (e k).1
    rw [abs_of_nonneg (hR.1 i (e k).1)]
    have h1 : -(α * RA i (e k).1) ≤ A' i (e k).1 - A i (e k).1 := by linarith [hij.1]
    have h2 : A' i (e k).1 - A i (e k).1 ≤ α * RA i (e k).1 := by linarith [hij.2]
    exact abs_le.mpr ⟨h1, h2⟩
  have hdb_le : vecL1 db ≤ α * rB := by
    simp only [vecL1, db, Pi.sub_apply, rB, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hbox.2.1 i
    rw [abs_of_nonneg (hR.2.1 i)]
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hdc_le : vecL1 dcB ≤ α * rC := by
    simp only [vecL1, dcB, rC, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      fun j _ _ => mul_nonneg hα0 (abs_nonneg (Rc j)))
    rw [← Finset.sum_coe_sort B (fun j => α * |Rc j|), ← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun k _ => ?_
    have hj := hbox.2.2 (e k).1; rw [abs_of_nonneg (hR.2.2 (e k).1)]
    exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hsmall : n0 * matL1 D ≤ 1 / 2 := by
    have := mul_nonneg (matL1_nonneg N0) (matL1_nonneg RA)
    calc n0 * matL1 D ≤ n0 * (α * rA) := mul_le_mul_of_nonneg_left hD_le (matL1_nonneg N0)
      _ = α * (n0 * rA) := by ring
      _ ≤ (2 * (n0 * rA + 1))⁻¹ * (n0 * rA + 1) := by nlinarith
      _ = 1 / 2 := by
          have h2 : n0 * rA + 1 ≠ 0 := by
            have := mul_nonneg (matL1_nonneg N0) (matL1_nonneg RA); linarith
          field_simp [h2]
  obtain ⟨hdet1, hinv_norm, _⟩ := inv_perturb_bound M0 N0 M1 hmulR hmulL hsmall
  have hdN_norm : matL1 (M1⁻¹ - N0) ≤ 2 * n0 ^ 2 * rA * α := by
    have hres : M1⁻¹ - N0 = -(N0 * D * M1⁻¹) := by
      have : M1⁻¹ - N0 = N0 * (M0 - M1) * M1⁻¹ := by
        calc M1⁻¹ - N0 = (N0 * M0) * M1⁻¹ - N0 * (M1 * M1⁻¹) := by
                rw [hmulL, Matrix.mul_nonsing_inv M1 hdet1, one_mul, mul_one]
          _ = N0 * (M0 - M1) * M1⁻¹ := by noncomm_ring
      rw [this]; simp [D]; noncomm_ring
    calc matL1 (M1⁻¹ - N0) = matL1 (N0 * D * M1⁻¹) := by rw [hres, matL1_neg]
      _ ≤ matL1 (N0 * D) * matL1 M1⁻¹ := matL1_mul_le _ _
      _ ≤ (n0 * matL1 D) * (2 * n0) :=
          mul_le_mul (matL1_mul_le N0 D) hinv_norm (matL1_nonneg _)
            (mul_nonneg (matL1_nonneg _) (matL1_nonneg _))
      _ = 2 * n0 ^ 2 * matL1 D := by ring
      _ ≤ 2 * n0 ^ 2 * (α * rA) :=
          mul_le_mul_of_nonneg_left hD_le (by have := matL1_nonneg N0; positivity)
      _ = 2 * n0 ^ 2 * rA * α := by ring
  let xB' : Fin m → ℝ := M1⁻¹.mulVec b'
  let x' : Fin n → ℝ := fun j => if hj : j ∈ B then xB' (e.symm ⟨j, hj⟩) else 0
  let y' : Fin m → ℝ := (M1⁻¹)ᵀ.mulVec (fun k => c' (e k).1)
  have hli' : LinearIndependent ℝ (fun j : B => fun i : Fin m => A' i j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let v : Fin m → ℝ := fun k => g (e k)
    have hv : M1.mulVec v = 0 := by
      ext i
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, M1, v, Pi.zero_apply]
      rw [← Equiv.sum_comp e] at hi
      simpa [mul_comm] using hi
    have hv0 : v = 0 := by
      have := congrArg (M1⁻¹).mulVec hv
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M1 hdet1] using this
    intro j
    have := congrFun hv0 (e.symm j); simpa [v] using this
  have hx'_diff : vecL1 (xB' - xB) ≤ Cx * α := by
    have heq : xB' - xB = (M1⁻¹ - N0).mulVec b + M1⁻¹.mulVec db := by
      simp only [xB', hxB_eq, db, Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
    rw [heq]
    calc vecL1 ((M1⁻¹ - N0).mulVec b + M1⁻¹.mulVec db)
        ≤ vecL1 ((M1⁻¹ - N0).mulVec b) + vecL1 (M1⁻¹.mulVec db) := vecL1_add_le _ _
      _ ≤ matL1 (M1⁻¹ - N0) * bN + matL1 M1⁻¹ * vecL1 db :=
          add_le_add (vecL1_mulVec_le _ _) (vecL1_mulVec_le _ _)
      _ ≤ (2 * n0 ^ 2 * rA * α) * bN + (2 * n0) * (α * rB) :=
          add_le_add (mul_le_mul_of_nonneg_right hdN_norm (vecL1_nonneg b))
            (mul_le_mul hinv_norm hdb_le (vecL1_nonneg db) (by linarith [matL1_nonneg N0]))
      _ = Cx * α := by ring
  have hy'_diff : vecL1 (y' - y) ≤ Cy * α := by
    have heq : y' - y = (M1⁻¹ - N0)ᵀ.mulVec cB + (M1⁻¹)ᵀ.mulVec dcB := by
      simp only [y', hy_eq, dcB, Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]
      have : (fun k => c' (e k).1) - cB = dcB := by ext k; simp [cB, dcB]
      have hsplit : (fun k => c' (e k).1) = cB + dcB := by ext k; simp [cB, dcB]
      rw [hsplit, Matrix.mulVec_add]; abel
    have htr : ∀ M : Matrix (Fin m) (Fin m) ℝ, matL1 Mᵀ = matL1 M := fun M => by
      simp only [matL1, Matrix.transpose_apply]; exact Finset.sum_comm
    rw [heq]
    calc vecL1 ((M1⁻¹ - N0)ᵀ.mulVec cB + (M1⁻¹)ᵀ.mulVec dcB)
        ≤ matL1 (M1⁻¹ - N0)ᵀ * cN + matL1 (M1⁻¹)ᵀ * vecL1 dcB :=
          (vecL1_add_le _ _).trans (add_le_add (vecL1_mulVec_le _ _) (vecL1_mulVec_le _ _))
      _ = matL1 (M1⁻¹ - N0) * cN + matL1 M1⁻¹ * vecL1 dcB := by rw [htr, htr]
      _ ≤ (2 * n0 ^ 2 * rA * α) * cN + (2 * n0) * (α * rC) :=
          add_le_add (mul_le_mul_of_nonneg_right hdN_norm (vecL1_nonneg cB))
            (mul_le_mul hinv_norm hdc_le (vecL1_nonneg dcB) (by linarith [matL1_nonneg N0]))
      _ = Cy * α := by ring
  refine ⟨x', y', hB.1.1, hli', ⟨?_, ?_⟩, fun j hj => by simp [x', hj], ?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    · rw [← Finset.sum_coe_sort B (fun j => A' i j * x' j), ← Equiv.sum_comp e]
      have := congrFun (show M1.mulVec xB' = b' by
        simp [xB', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M1 hdet1]) i
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => by simp [x', (e k).2, M1]
    · intro j _ hj; simp [x', hj]
  · intro j
    by_cases hj : j ∈ B
    · simp only [x', hj, ↓reduceDIte]
      set k := e.symm ⟨j, hj⟩
      have h1 : |xB' k - xB k| ≤ Cx * α := (abs_entry_le_vecL1 _ k).trans hx'_diff
      have h2 : Cx * α ≤ δx := by
        have := (le_div_iff₀ hden2).mp hα_x
        linarith [mul_nonneg hα0 (show (0 : ℝ) ≤ 1 by norm_num)]
      linarith [(abs_le.mp h1).1, hδx k]
    · simp [x', hj]
  · intro j
    by_cases hj : j ∈ B
    · set k := e.symm ⟨j, hj⟩
      have hk := congrFun (show M1ᵀ.mulVec y' = fun k => c' (e k).1 by
        simp only [y', Matrix.mulVec_mulVec]
        change (M1ᵀ * (M1⁻¹)ᵀ).mulVec (fun k => c' (e k).1) = fun k => c' (e k).1
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M1 hdet1, Matrix.transpose_one,
          Matrix.one_mulVec]) k
      have hek : (e k).1 = j := by simp [k]
      have heq : dotProduct (fun i => A' i j) y' = c' j := by
        calc dotProduct (fun i => A' i j) y'
            = M1ᵀ.mulVec y' k := by
                simp only [M1, Matrix.mulVec, Matrix.transpose_apply, dotProduct, hek]
                exact Finset.sum_congr rfl fun i _ => by change A' i j * y' i = A' i (e k).1 * y' i; rw [hek]
          _ = c' (e k).1 := hk
          _ = c' j := by rw [hek]
      exact heq.le
    · have hjN : j ∈ Nset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have hmarg := hδs j hjN
      have hdiff_c : c j - c' j ≤ α * rC := by
        have hcj := hbox.2.2 j
        have := abs_entry_le_vecL1 Rc j
        rw [abs_of_nonneg (hR.2.2 j)] at this
        nlinarith
      have hdiff_dp : dotProduct (fun i => A' i j) y' - dotProduct (fun i => A i j) y ≤
          (rA * yN + (rA + matL1 A) * Cy) * α := by
        have hsp : dotProduct (fun i => A' i j) y' - dotProduct (fun i => A i j) y =
            dotProduct (fun i => A' i j - A i j) y +
            dotProduct (fun i => A' i j - A i j) (y' - y) +
            dotProduct (fun i => A i j) (y' - y) := by
          simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hsp]
        have hAj : vecL1 (fun i => A' i j - A i j) ≤ α * rA := by
          simp only [vecL1, rA, matL1]
          calc ∑ i, |A' i j - A i j|
              ≤ ∑ i, α * RA i j := Finset.sum_le_sum fun i _ => by
                  have hij := hbox.1 i j; exact abs_le.mpr ⟨by linarith, by linarith⟩
            _ = α * ∑ i, RA i j := (Finset.mul_sum _ _ _).symm
            _ ≤ α * ∑ i, ∑ j', |RA i j'| := mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ => by
                  have := Finset.single_le_sum (fun j' _ => abs_nonneg (RA i j')) (Finset.mem_univ j)
                  rwa [abs_of_nonneg (hR.1 i j)] at this) hα0
        have hA0j : vecL1 (fun i => A i j) ≤ matL1 A := by
          simp only [vecL1, matL1]
          exact Finset.sum_le_sum fun i _ =>
            Finset.single_le_sum (fun j' _ => abs_nonneg (A i j')) (Finset.mem_univ j)
        have p1 : dotProduct (fun i => A' i j - A i j) y ≤ α * rA * yN :=
          (le_abs_self _).trans ((abs_dotProduct_le_vecL1 _ _).trans
            (mul_le_mul_of_nonneg_right hAj (vecL1_nonneg y)))
        have p2 : dotProduct (fun i => A' i j - A i j) (y' - y) ≤ rA * Cy * α := by
          calc _ ≤ vecL1 (fun i => A' i j - A i j) * vecL1 (y' - y) :=
                  (le_abs_self _).trans (abs_dotProduct_le_vecL1 _ _)
            _ ≤ (α * rA) * (Cy * α) := by
                  have := vecL1_nonneg (y' - y); have := matL1_nonneg RA
                  have hCy_nn : 0 ≤ Cy := by
                    have := matL1_nonneg N0; have := matL1_nonneg RA
                    have := vecL1_nonneg Rc; have := vecL1_nonneg cB; positivity
                  gcongr
            _ = (rA * Cy * α) * α := by ring
            _ ≤ (rA * Cy * 1) * α := by
                  have h1 := matL1_nonneg N0; have h2 := matL1_nonneg RA
                  have h3 := vecL1_nonneg Rc; have h4 := vecL1_nonneg cB
                  have hCy_nn : 0 ≤ Cy := by positivity
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_one
                    (mul_nonneg (matL1_nonneg RA) hCy_nn)) hα0
            _ = rA * Cy * α := by ring
        have p3 : dotProduct (fun i => A i j) (y' - y) ≤ matL1 A * Cy * α := by
          calc _ ≤ vecL1 (fun i => A i j) * vecL1 (y' - y) :=
                  (le_abs_self _).trans (abs_dotProduct_le_vecL1 _ _)
            _ ≤ matL1 A * (Cy * α) :=
                mul_le_mul hA0j hy'_diff (vecL1_nonneg _) (matL1_nonneg A)
            _ = matL1 A * Cy * α := by ring
        linarith
      have hCsα : Cs * α ≤ δs := by
        have := (le_div_iff₀ hden3).mp hα_s
        linarith
      linarith
  · intro j hj
    set k := e.symm ⟨j, hj⟩
    have hk := congrFun (show M1ᵀ.mulVec y' = fun k => c' (e k).1 by
      simp only [y', Matrix.mulVec_mulVec]
      change (M1ᵀ * (M1⁻¹)ᵀ).mulVec (fun k => c' (e k).1) = fun k => c' (e k).1
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M1 hdet1, Matrix.transpose_one,
        Matrix.one_mulVec]) k
    have hek : (e k).1 = j := by simp [k]
    calc dotProduct (fun i => A' i j) y'
        = M1ᵀ.mulVec y' k := by
            simp only [M1, Matrix.mulVec, Matrix.transpose_apply, dotProduct, hek]
            exact Finset.sum_congr rfl fun i _ => by change A' i j * y' i = A' i (e k).1 * y' i; rw [hek]
      _ = c' (e k).1 := hk
      _ = c' j := by rw [hek]

/-! ## Section 4: Nondegenerate parts (2) and (6) -/

lemma ereal_mul_pos_le_iff {β : ℝ} (hβ : 0 < β) {a b : EReal} :
    ((β : ℝ) : EReal) * a ≤ ((β : ℝ) : EReal) * b ↔ a ≤ b := by
  have hinv : 0 < β⁻¹ := inv_pos.mpr hβ
  have hmul : ∀ c d : EReal, c ≤ d → ((β : ℝ) : EReal) * c ≤ ((β : ℝ) : EReal) * d := fun c d h => by
    induction c with
    | bot =>
        rw [EReal.coe_mul_bot_of_pos hβ]; exact bot_le
    | top =>
        have : d = ⊤ := top_unique h; rw [this]
    | coe x =>
        induction d with
        | bot => exact absurd h (not_le_of_gt (EReal.bot_lt_coe x))
        | top => rw [EReal.coe_mul_top_of_pos hβ]; exact le_top
        | coe y =>
            rw [← EReal.coe_mul, ← EReal.coe_mul]
            exact_mod_cast mul_le_mul_of_nonneg_left (by exact_mod_cast h) hβ.le
  constructor
  · intro h
    have hmul' : ∀ c d : EReal, c ≤ d → ((β⁻¹ : ℝ) : EReal) * c ≤ ((β⁻¹ : ℝ) : EReal) * d :=
      fun c d hcd => by
        induction c with
        | bot => rw [EReal.coe_mul_bot_of_pos hinv]; exact bot_le
        | top => rw [top_unique hcd]
        | coe x =>
            induction d with
            | bot => exact absurd hcd (not_le_of_gt (EReal.bot_lt_coe x))
            | top => rw [EReal.coe_mul_top_of_pos hinv]; exact le_top
            | coe y =>
                rw [← EReal.coe_mul, ← EReal.coe_mul]
                exact_mod_cast mul_le_mul_of_nonneg_left (by exact_mod_cast hcd) hinv.le
    have hcancel : ∀ x : EReal, ((β⁻¹ : ℝ) : EReal) * (((β : ℝ) : EReal) * x) = x := fun x => by
      induction x with
      | bot => rw [EReal.coe_mul_bot_of_pos hβ, EReal.coe_mul_bot_of_pos hinv]
      | top => rw [EReal.coe_mul_top_of_pos hβ, EReal.coe_mul_top_of_pos hinv]
      | coe r =>
          rw [← EReal.coe_mul, ← EReal.coe_mul]; congr 1
          rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
    simpa only [hcancel] using hmul' _ _ h
  · exact hmul a b

lemma ereal_sInf_mul_pos {β : ℝ} (hβ : 0 < β) (S : Set EReal) :
    sInf ((fun z : EReal => ((β : ℝ) : EReal) * z) '' S) = ((β : ℝ) : EReal) * sInf S := by
  have hcancel : ∀ x : EReal, ((β : ℝ) : EReal) * (((β⁻¹ : ℝ) : EReal) * x) = x := fun x => by
    induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hβ), EReal.coe_mul_bot_of_pos hβ]
    | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hβ), EReal.coe_mul_top_of_pos hβ]
    | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_mul]; congr 1
        rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  apply le_antisymm
  · rw [← hcancel (sInf ((fun z : EReal => ((β : ℝ) : EReal) * z) '' S))]
    rw [ereal_mul_pos_le_iff hβ]
    refine le_sInf fun z hz => ?_
    rw [← ereal_mul_pos_le_iff hβ, hcancel]
    exact sInf_le ⟨z, hz, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (ereal_mul_pos_le_iff hβ).mpr (sInf_le hz)

lemma ereal_sSup_mul_pos {β : ℝ} (hβ : 0 < β) (S : Set EReal) :
    sSup ((fun z : EReal => ((β : ℝ) : EReal) * z) '' S) = ((β : ℝ) : EReal) * sSup S := by
  have hcancel : ∀ x : EReal, ((β : ℝ) : EReal) * (((β⁻¹ : ℝ) : EReal) * x) = x := fun x => by
    induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hβ), EReal.coe_mul_bot_of_pos hβ]
    | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hβ), EReal.coe_mul_top_of_pos hβ]
    | coe r =>
        rw [← EReal.coe_mul, ← EReal.coe_mul]; congr 1
        rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (ereal_mul_pos_le_iff hβ).mpr (le_sSup hz)
  · rw [← hcancel (sSup ((fun z : EReal => ((β : ℝ) : EReal) * z) '' S))]
    rw [ereal_mul_pos_le_iff hβ]
    refine sSup_le fun z hz => ?_
    rw [← ereal_mul_pos_le_iff hβ, hcancel]
    exact le_sSup ⟨z, hz, rfl⟩

lemma hasDerivWithinAt_of_quad_bound {f : ℝ → ℝ} {v0 d α0 K : ℝ}
    (hα0 : 0 < α0) (h0 : f 0 = v0)
    (hb : ∀ α, 0 ≤ α → α ≤ α0 → |f α - (v0 + α * d)| ≤ K * α ^ 2) :
    HasDerivWithinAt f d (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hK : K ≤ 0
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hα0), self_mem_nhdsWithin] with α hα1 hα0'
    have hα_nn : 0 ≤ α := hα0'
    have h1 := hb α hα_nn hα1.le
    simp only [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hα_nn]
    have hzero : |f α - (v0 + α * d)| = 0 :=
      le_antisymm (h1.trans (mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg α))) (abs_nonneg _)
    have heq : f α - v0 - α * d = f α - (v0 + α * d) := by ring
    rw [heq, hzero]; positivity
  · push_neg at hK
    set δ := min α0 (c / K)
    have hδ : 0 < δ := lt_min hα0 (div_pos hc hK)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ), self_mem_nhdsWithin] with α hα1 hα0'
    have hα_nn : 0 ≤ α := hα0'
    have h1 := hb α hα_nn (hα1.le.trans (min_le_left _ _))
    simp only [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hα_nn]
    have heq : f α - v0 - α * d = f α - (v0 + α * d) := by ring
    rw [heq]
    have hKα : K * α ≤ c := (le_div_iff₀' hK).mp (hα1.le.trans (min_le_right _ _))
    nlinarith

lemma nondeg_part2 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ)
      (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
      NonnegRadii RA Rb Rc → IsNondegOptBasis A b c B x y →
      (∃ α0 > 0, ∃ K ≥ 0, ∀ α, 0 ≤ α → α ≤ α0 →
        (∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
          (∃ v : ℝ, optimalValue A' b' c' = v) ∧
          |(optimalValue A' b' c').toReal - (dotProduct c x + firstOrder A A' b b' c c' x y)| ≤
            K * α ^ 2) ∧
        (∃ v : ℝ, boxWorst A b c RA Rb Rc α = v) ∧
        |(boxWorst A b c RA Rb Rc α).toReal - (dotProduct c x + α * dwVal x y RA Rb Rc)| ≤
          K * α ^ 2) ∧
      HasDerivWithinAt (fun α => (boxWorst A b c RA Rb Rc α).toReal)
        (dwVal x y RA Rb Rc) (Set.Ici 0) 0 := by
  intro m n A b c RA Rb Rc B x y hR hB
  obtain ⟨α1, hα1, hpers⟩ := nondeg_basis_persists hR hB
  obtain ⟨α2, hα2, K, hK, hexp⟩ := basis_val_expansion hR hB.1
  set α0 := min α1 α2
  have hα0 : 0 < α0 := lt_min hα1 hα2
  have hmain : ∀ α, 0 ≤ α → α ≤ α0 →
      (∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
        (∃ v : ℝ, optimalValue A' b' c' = v) ∧
        |(optimalValue A' b' c').toReal - (dotProduct c x + firstOrder A A' b b' c c' x y)| ≤
          K * α ^ 2) ∧
      (∃ v : ℝ, boxWorst A b c RA Rb Rc α = v) ∧
      |(boxWorst A b c RA Rb Rc α).toReal - (dotProduct c x + α * dwVal x y RA Rb Rc)| ≤
        K * α ^ 2 := by
    intro α hα_nn hα_le
    have hall : ∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
        (∃ v : ℝ, optimalValue A' b' c' = v) ∧
        |(optimalValue A' b' c').toReal - (dotProduct c x + firstOrder A A' b b' c c' x y)| ≤
          K * α ^ 2 := fun A' b' c' hbox =>
      hexp α hα_nn (hα_le.trans (min_le_right _ _)) A' b' c' hbox
        (hpers α hα_nn (hα_le.trans (min_le_left _ _)) A' b' c' hbox)
    set U := dotProduct c x + α * dwVal x y RA Rb Rc + K * α ^ 2
    set L := dotProduct c x + α * dwVal x y RA Rb Rc - K * α ^ 2
    have hbw_le : boxWorst A b c RA Rb Rc α ≤ (U : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨A', b', c', hbox, rfl⟩
      obtain ⟨⟨v, hv⟩, habs⟩ := hall A' b' c' hbox
      rw [hv] at habs ⊢; rw [EReal.toReal_coe] at habs
      have hfo := firstOrder_le_dwVal (y := y) hB.1.2.2.1.2 hbox
      exact_mod_cast (show v ≤ U by linarith [(abs_le.mp habs).2])
    let s : Fin m → Bool := fun i => decide (0 ≤ y i)
    have hps := pert_inBox (A := A) (b := b) (c := c) hR hα_nn s
    obtain ⟨⟨vs, hvs⟩, habss⟩ := hall _ _ _ hps
    have hfos := firstOrder_pert_eq_dwVal A RA b Rb c Rc x y α
    have hbw_ge : (L : EReal) ≤ boxWorst A b c RA Rb Rc α := by
      refine le_trans ?_ (le_sSup ⟨_, _, _, hps, hvs.symm⟩)
      rw [hvs, EReal.toReal_coe] at habss
      exact_mod_cast (show L ≤ vs by linarith [(abs_le.mp habss).1, hfos])
    have hne_top : boxWorst A b c RA Rb Rc α ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hbw_le
    have hne_bot : boxWorst A b c RA Rb Rc α ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hbw_ge
    set w := (boxWorst A b c RA Rb Rc α).toReal
    have hw_eq : boxWorst A b c RA Rb Rc α = (w : EReal) :=
      (EReal.coe_toReal hne_top hne_bot).symm
    have hw_le : w ≤ U := by exact_mod_cast (hw_eq ▸ hbw_le)
    have hw_ge : L ≤ w := by exact_mod_cast (hw_eq ▸ hbw_ge)
    exact ⟨hall, ⟨w, hw_eq⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨⟨α0, hα0, K, hK, hmain⟩, ?_⟩
  have h0 : (boxWorst A b c RA Rb Rc 0).toReal = dotProduct c x := by
    have h := (hmain 0 le_rfl hα0.le).2.2
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  exact hasDerivWithinAt_of_quad_bound hα0 h0 fun α h1 h2 => (hmain α h1 h2).2.2

lemma boxWorst_scale {m n : ℕ} (A RA : Matrix (Fin m) (Fin n) ℝ)
    (b Rb : Fin m → ℝ) (c Rc : Fin n → ℝ) {β γ α : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    boxWorst (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) α =
      ((β : ℝ) : EReal) * boxWorst A b c RA Rb Rc (γ * α / β) := by
  have hopt_scale : ∀ (A' : Matrix (Fin m) (Fin n) ℝ) (b' : Fin m → ℝ) (c' : Fin n → ℝ),
      optimalValue (β • A') (β • b') (β • c') = ((β : ℝ) : EReal) * optimalValue A' b' c' := by
    intro A' b' c'
    have hfeas_eq : feasible (β • A') (β • b') = feasible A' b' := by
      ext x; simp only [feasible, Set.mem_setOf_eq, Matrix.smul_mulVec]
      exact ⟨fun ⟨h1, h2⟩ => ⟨smul_right_injective _ hβ.ne' h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨by rw [h1], h2⟩⟩
    unfold optimalValue; rw [hfeas_eq, ← ereal_sInf_mul_pos hβ]
    congr 1; ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨((dotProduct c' x : ℝ) : EReal), ⟨x, hx, rfl⟩, by
        change ((β : ℝ) : EReal) * ((dotProduct c' x : ℝ) : EReal) = ((dotProduct (β • c') x : ℝ) : EReal)
        rw [← EReal.coe_mul]; congr 1; simp [smul_dotProduct]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by
        change ((dotProduct (β • c') x : ℝ) : EReal) = ((β : ℝ) : EReal) * ((dotProduct c' x : ℝ) : EReal)
        rw [← EReal.coe_mul]; congr 1; simp [smul_dotProduct]⟩
  unfold boxWorst; rw [← ereal_sSup_mul_pos hβ]
  congr 1; ext z; constructor
  · rintro ⟨A', b', c', hbox, rfl⟩
    refine ⟨optimalValue (β⁻¹ • A') (β⁻¹ • b') (β⁻¹ • c'),
      ⟨β⁻¹ • A', β⁻¹ • b', β⁻¹ • c', ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro i j
      have h := hbox.1 i j
      simp only [Matrix.smul_apply, smul_eq_mul] at h ⊢
      have hm : ∀ u v : ℝ, u ≤ v → β⁻¹ * u ≤ β⁻¹ * v := fun _ _ h' =>
        mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hβ.le)
      have h1 := hm _ _ h.1; have h2 := hm _ _ h.2
      have hpos : β⁻¹ * (β * A i j) = A i j := by field_simp
      have hrad : β⁻¹ * (α * (γ * RA i j)) = γ * α / β * RA i j := by field_simp
      constructor <;> linarith
    · intro i
      have h := hbox.2.1 i
      simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
      have h1 := mul_le_mul_of_nonneg_left h.1 (inv_nonneg.mpr hβ.le)
      have h2 := mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr hβ.le)
      have hpos : β⁻¹ * (β * b i) = b i := by field_simp
      have hrad : β⁻¹ * (α * (γ * Rb i)) = γ * α / β * Rb i := by field_simp
      constructor <;> linarith
    · intro j
      have h := hbox.2.2 j
      simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
      have h1 := mul_le_mul_of_nonneg_left h.1 (inv_nonneg.mpr hβ.le)
      have h2 := mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr hβ.le)
      have hpos : β⁻¹ * (β * c j) = c j := by field_simp
      have hrad : β⁻¹ * (α * (γ * Rc j)) = γ * α / β * Rc j := by field_simp
      constructor <;> linarith
    · dsimp only; rw [← hopt_scale, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hβ.ne',
          one_smul, one_smul, one_smul]
  · rintro ⟨_, ⟨A', b', c', hbox, rfl⟩, rfl⟩
    refine ⟨β • A', β • b', β • c', ⟨?_, ?_, ?_⟩, (hopt_scale A' b' c').symm⟩
    · intro i j
      have h := hbox.1 i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left h.1 hβ.le
      have h2 := mul_le_mul_of_nonneg_left h.2 hβ.le
      have hrad : β * (γ * α / β * RA i j) = α * (γ * RA i j) := by field_simp
      constructor <;> linarith
    · intro i
      have h := hbox.2.1 i
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left h.1 hβ.le
      have h2 := mul_le_mul_of_nonneg_left h.2 hβ.le
      have hrad : β * (γ * α / β * Rb i) = α * (γ * Rb i) := by field_simp
      constructor <;> linarith
    · intro j
      have h := hbox.2.2 j
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left h.1 hβ.le
      have h2 := mul_le_mul_of_nonneg_left h.2 hβ.le
      have hrad : β * (γ * α / β * Rc j) = α * (γ * Rc j) := by field_simp
      constructor <;> linarith

lemma normWorstDeriv_eq_of_nondeg {m n : ℕ} {A RA : Matrix (Fin m) (Fin n) ℝ}
    {b Rb : Fin m → ℝ} {c Rc : Fin n → ℝ} {B : Finset (Fin n)} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hR : NonnegRadii RA Rb Rc) (hB : IsNondegOptBasis A b c B x y)
    (hf : 0 < frobNorm RA Rb Rc) :
    normWorstDeriv A b c RA Rb Rc = dwVal x y RA Rb Rc / frobNorm RA Rb Rc := by
  set τ := (frobNorm RA Rb Rc)⁻¹
  have hτ : 0 < τ := inv_pos.mpr hf
  obtain ⟨⟨α0, hα0, K, hK, hmain⟩, _⟩ := nondeg_part2 m n A b c RA Rb Rc B x y hR hB
  have hdir : ∀ A' b' c', InBox A b c RA Rb Rc τ A' b' c' →
      HasDerivWithinAt
        (fun α : ℝ => (optimalValue (A + α • (A' - A)) (b + α • (b' - b)) (c + α • (c' - c))).toReal)
        (firstOrder A A' b b' c c' x y) (Set.Ici 0) 0 := by
    intro A' b' c' hbox
    have hbox_α : ∀ α ≥ 0,
        InBox A b c RA Rb Rc (α * τ)
          (A + α • (A' - A)) (b + α • (b' - b)) (c + α • (c' - c)) := by
      intro α hα
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · have h := hbox.1 i j
        have h1 := mul_le_mul_of_nonneg_left h.1 hα
        have h2 := mul_le_mul_of_nonneg_left h.2 hα
        simp; constructor <;> linarith
      · have h := hbox.2.1 i
        have h1 := mul_le_mul_of_nonneg_left h.1 hα
        have h2 := mul_le_mul_of_nonneg_left h.2 hα
        simp; constructor <;> linarith
      · have h := hbox.2.2 j
        have h1 := mul_le_mul_of_nonneg_left h.1 hα
        have h2 := mul_le_mul_of_nonneg_left h.2 hα
        simp; constructor <;> linarith
    have hfo_lin : ∀ α : ℝ,
        firstOrder A (A + α • (A' - A)) b (b + α • (b' - b)) c (c + α • (c' - c)) x y =
          α * firstOrder A A' b b' c c' x y := by
      intro α; unfold firstOrder
      have h1 : A - (A + α • (A' - A)) = α • (A - A') := by ext i j; simp; ring
      have h2 : b + α • (b' - b) - b = α • (b' - b) := by ext i; simp
      have h3 : c + α • (c' - c) - c = α • (c' - c) := by ext j; simp
      rw [h1, h2, h3, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_smul]
      simp only [smul_eq_mul]; ring
    have h0 : (optimalValue (A + (0 : ℝ) • (A' - A)) (b + (0 : ℝ) • (b' - b))
        (c + (0 : ℝ) • (c' - c))).toReal = dotProduct c x := by
      simp [(optimalValue_eq_of_isOptBasis hB.1).2]
    refine hasDerivWithinAt_of_quad_bound (α0 := α0 / τ) (K := K * τ ^ 2)
      (div_pos hα0 hτ) h0 fun α hα_nn hα_le => ?_
    have hατ_le : α * τ ≤ α0 := (le_div_iff₀ hτ).mp hα_le
    have hq := ((hmain (α * τ) (mul_nonneg hα_nn hτ.le) hατ_le).1 _ _ _ (hbox_α α hα_nn)).2
    rw [hfo_lin] at hq
    rw [show K * (α * τ) ^ 2 = K * τ ^ 2 * α ^ 2 by ring] at hq; exact hq
  unfold normWorstDeriv
  change sSup _ = dwVal x y RA Rb Rc * τ
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · refine ⟨firstOrder A (pertA A RA (fun i => decide (0 ≤ y i)) τ)
        b (pertB b Rb (fun i => decide (0 ≤ y i)) τ) c (pertC c Rc τ) x y,
        _, _, _, pert_inBox hR hτ.le _, hdir _ _ _ (pert_inBox hR hτ.le _)⟩
    · rintro r ⟨A', b', c', hbox, hr⟩
      have hr_eq : r = firstOrder A A' b b' c c' x y := by
        have h1 := hr.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
        have h2 := (hdir A' b' c' hbox).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
        exact h1.symm.trans h2
      rw [hr_eq]
      have hfo := firstOrder_le_dwVal (y := y) hB.1.2.2.1.2 hbox
      linarith
  · have hbdd : BddAbove {r : ℝ | ∃ A' b' c', InBox A b c RA Rb Rc τ A' b' c' ∧
        HasDerivWithinAt
          (fun α : ℝ => (optimalValue (A + α • (A' - A)) (b + α • (b' - b)) (c + α • (c' - c))).toReal)
          r (Set.Ici 0) 0} := by
      refine ⟨τ * dwVal x y RA Rb Rc, ?_⟩
      rintro r ⟨A', b', c', hbox, hr⟩
      have hr_eq : r = firstOrder A A' b b' c c' x y := by
        have h1 := hr.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
        have h2 := (hdir A' b' c' hbox).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
        exact h1.symm.trans h2
      rw [hr_eq]
      exact firstOrder_le_dwVal hB.1.2.2.1.2 hbox
    refine le_csSup hbdd ?_
    let s : Fin m → Bool := fun i => decide (0 ≤ y i)
    refine ⟨pertA A RA s τ, pertB b Rb s τ, pertC c Rc τ, pert_inBox hR hτ.le s, ?_⟩
    rw [mul_comm, ← firstOrder_pert_eq_dwVal A RA b Rb c Rc x y τ]
    exact hdir _ _ _ (pert_inBox hR hτ.le s)

lemma norm_part6a :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ)
      (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
      NonnegRadii RA Rb Rc → IsNondegOptBasis A b c B x y →
      (0 < frobNorm RA Rb Rc →
        normWorstDeriv A b c RA Rb Rc = dwVal x y RA Rb Rc / frobNorm RA Rb Rc) ∧
      (∀ β γ : ℝ, 0 < β → 0 < γ →
        (∀ α ≥ 0, boxWorst (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) α =
          ((β : ℝ) : EReal) * boxWorst A b c RA Rb Rc (γ * α / β)) ∧
        HasDerivWithinAt
          (fun α => (boxWorst (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) α).toReal)
          (γ * dwVal x y RA Rb Rc) (Set.Ici 0) 0 ∧
        (0 < frobNorm RA Rb Rc →
          normWorstDeriv (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) =
            normWorstDeriv A b c RA Rb Rc)) := by
  intro m n A b c RA Rb Rc B x y hR hB
  refine ⟨normWorstDeriv_eq_of_nondeg hR hB, fun β γ hβ hγ => ?_⟩
  have hsc : ∀ α ≥ 0, boxWorst (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) α =
      ((β : ℝ) : EReal) * boxWorst A b c RA Rb Rc (γ * α / β) :=
    fun α _ => boxWorst_scale A RA b Rb c Rc hβ hγ
  have hR' : NonnegRadii (γ • RA) (γ • Rb) (γ • Rc) :=
    ⟨fun i j => mul_nonneg hγ.le (hR.1 i j), fun i => mul_nonneg hγ.le (hR.2.1 i),
     fun j => mul_nonneg hγ.le (hR.2.2 j)⟩
  have hB' : IsNondegOptBasis (β • A) (β • b) (β • c) B x y := by
    refine ⟨⟨hB.1.1, ?_, ⟨?_, hB.1.2.2.1.2⟩, hB.1.2.2.2.1, ?_, ?_⟩, hB.2.1, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      apply Fintype.linearIndependent_iff.mp hB.1.2.1 g
      ext i
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have : β * ∑ j : B, g j * A i j.1 = 0 := by
        rw [Finset.mul_sum]; convert hi using 2 with j; ring
      exact (mul_eq_zero.mp this).resolve_left hβ.ne'
    · rw [Matrix.smul_mulVec, hB.1.2.2.1.1]
    · intro j
      have := mul_le_mul_of_nonneg_left (hB.1.2.2.2.2.1 j) hβ.le
      simpa [dotProduct, Finset.mul_sum, mul_assoc] using this
    · intro j hj
      have := congrArg (β * ·) (hB.1.2.2.2.2.2 j hj)
      simpa [dotProduct, Finset.mul_sum, mul_assoc] using this
    · intro j hj
      have := mul_lt_mul_of_pos_left (hB.2.2 j hj) hβ
      simpa [dotProduct, Finset.mul_sum, mul_assoc] using this
  have hdw_scale : dwVal x y (γ • RA) (γ • Rb) (γ • Rc) = γ * dwVal x y RA Rb Rc := by
    unfold dwVal; simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have t1 : ∑ i, ∑ j, |y i| * (γ * RA i j) * x j = ∑ i, ∑ j, γ * (|y i| * RA i j * x j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have t2 : ∑ i, |y i| * (γ * Rb i) = ∑ i, γ * (|y i| * Rb i) :=
      Finset.sum_congr rfl fun i _ => by ring
    have t3 : ∑ j, x j * (γ * Rc j) = ∑ j, γ * (x j * Rc j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [t1, t2, t3]; simp only [← Finset.mul_sum]; ring
  have hd : HasDerivWithinAt
      (fun α => (boxWorst (β • A) (β • b) (β • c) (γ • RA) (γ • Rb) (γ • Rc) α).toReal)
      (γ * dwVal x y RA Rb Rc) (Set.Ici 0) 0 := by
    rw [← hdw_scale]
    exact (nondeg_part2 m n _ _ _ _ _ _ B x y hR' hB').2
  refine ⟨hsc, hd, fun hf => ?_⟩
  have hf_scale : frobNorm (γ • RA) (γ • Rb) (γ • Rc) = γ * frobNorm RA Rb Rc := by
    unfold frobNorm
    have hsq : (∑ i, ∑ j, (γ * RA i j) ^ 2) + (∑ i, (γ * Rb i) ^ 2) + (∑ j, (γ * Rc j) ^ 2) =
        γ ^ 2 * ((∑ i, ∑ j, RA i j ^ 2) + (∑ i, Rb i ^ 2) + (∑ j, Rc j ^ 2)) := by
      simp only [mul_pow, ← Finset.mul_sum]; ring
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, hsq]
    rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
  have hf' : 0 < frobNorm (γ • RA) (γ • Rb) (γ • Rc) := hf_scale ▸ mul_pos hγ hf
  rw [normWorstDeriv_eq_of_nondeg hR' hB' hf', normWorstDeriv_eq_of_nondeg hR hB hf,
      hdw_scale, hf_scale, mul_div_mul_left _ _ hγ.ne']

lemma cor_part6b :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
      IsNondegOptBasis A b c B x y →
      (∀ j : Fin n,
        dwVal x y 0 0 (Pi.single j 1) = x j ∧
        normWorstDeriv A b c 0 0 (Pi.single j 1) = x j) ∧
      (∀ i : Fin m,
        dwVal x y 0 (Pi.single i 1) 0 = |y i| ∧
        normWorstDeriv A b c 0 (Pi.single i 1) 0 = |y i|) ∧
      (∀ (i : Fin m) (j : Fin n),
        let E : Matrix (Fin m) (Fin n) ℝ := fun r t => if r = i ∧ t = j then 1 else 0
        dwVal x y E 0 0 = |y i * x j| ∧
        normWorstDeriv A b c E 0 0 = |y i * x j|) := by
  intro m n A b c B x y hB
  refine ⟨fun j => ?_, fun i => ?_, fun i j => ?_⟩
  · have hR : NonnegRadii (0 : Matrix (Fin m) (Fin n) ℝ) 0 (Pi.single j 1) :=
      ⟨fun _ _ => le_rfl, fun _ => le_rfl, fun k => by by_cases h : k = j <;> simp [Pi.single_apply, h]⟩
    have hdw : dwVal x y 0 0 (Pi.single j 1) = x j := by
      simp [dwVal, Pi.single_apply]
    have hf : frobNorm (0 : Matrix (Fin m) (Fin n) ℝ) 0 (Pi.single j 1) = 1 := by
      simp [frobNorm, Pi.single_apply]
    exact ⟨hdw, by rw [normWorstDeriv_eq_of_nondeg hR hB (by rw [hf]; norm_num), hdw, hf, div_one]⟩
  · have hR : NonnegRadii (0 : Matrix (Fin m) (Fin n) ℝ) (Pi.single i 1) 0 :=
      ⟨fun _ _ => le_rfl, fun k => by by_cases h : k = i <;> simp [Pi.single_apply, h], fun _ => le_rfl⟩
    have hdw : dwVal x y 0 (Pi.single i 1) 0 = |y i| := by
      simp [dwVal, Pi.single_apply]
    have hf : frobNorm (0 : Matrix (Fin m) (Fin n) ℝ) (Pi.single i 1) 0 = 1 := by
      simp [frobNorm, Pi.single_apply]
    exact ⟨hdw, by rw [normWorstDeriv_eq_of_nondeg hR hB (by rw [hf]; norm_num), hdw, hf, div_one]⟩
  · intro E
    have hR : NonnegRadii E 0 0 :=
      ⟨fun r t => by dsimp only [E]; split_ifs <;> norm_num, fun _ => le_rfl, fun _ => le_rfl⟩
    have hdw : dwVal x y E 0 0 = |y i * x j| := by
      have hsum : ∑ r, ∑ t, |y r| * E r t * x t = |y i| * x j := by
        simp [E, ite_and]
      have : dwVal x y E 0 0 = |y i| * x j := by unfold dwVal; simp [hsum]
      rw [this, abs_mul, abs_of_nonneg (hB.1.2.2.1.2 j)]
    have hf : frobNorm E 0 0 = 1 := by
      unfold frobNorm
      have : ∑ r, ∑ t, E r t ^ 2 = 1 := by simp [E, ite_and]
      simp [this]
    exact ⟨hdw, by rw [normWorstDeriv_eq_of_nondeg hR hB (by rw [hf]; norm_num), hdw, hf, div_one]⟩
/-! ## Section 5: Regular degenerate case (4) and Remark (7b) -/

/-- Complementary slackness: for optimal primal `x` and optimal dual `y`, `x j > 0` implies
`(Aᵀ y) j = c j`. -/
lemma comp_slackness {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : x ∈ feasible A b) (hy : y ∈ dualFeasible A c)
    (heq : dotProduct c x = dotProduct b y) {j : Fin n} (hj : 0 < x j) :
    dotProduct (fun i => A i j) y = c j := by
  have hsum : ∑ k : Fin n, (c k - dotProduct (fun i => A i k) y) * x k = 0 := by
    have h1 : dotProduct (A.vecMul y) x = dotProduct b y := by
      rw [← dotProduct_mulVec_eq_vecMul_dotProduct, hx.1, dotProduct_comm]
    have h2 : ∑ k : Fin n, (c k - A.vecMul y k) * x k = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (heq.trans h1.symm)
    simpa only [vecMul_apply_eq_dotProduct] using h2
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (c k - dotProduct (fun i => A i k) y) * x k :=
    fun k _ => mul_nonneg (sub_nonneg.mpr (hy k)) (hx.2 k)
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
  have := (mul_eq_zero.mp hj0).resolve_right hj.ne'
  linarith

/-- Any optimal pair `(x, y)` extends to an optimal basis `B` once `supp(x)` is linearly independent
and `tight(y)` spans `ℝ^m`. -/
lemma extend_to_optBasis {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : x ∈ feasible A b) (hy : y ∈ dualFeasible A c)
    (heq : dotProduct c x = dotProduct b y)
    (hli_supp : LinearIndependent ℝ
      (fun j : (Finset.univ.filter fun j => x j ≠ 0) => fun i : Fin m => A i j.1))
    (hspan_tight : Submodule.span ℝ
      ((fun j => fun i : Fin m => A i j) '' {j : Fin n | dotProduct (fun i => A i j) y = c j}) = ⊤) :
    ∃ B : Finset (Fin n), IsOptBasis A b c B x y := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun j => x j ≠ 0
  set T : Set (Fin n) := {j : Fin n | dotProduct (fun i => A i j) y = c j}
  let col : Fin n → (Fin m → ℝ) := fun j i => A i j
  have hST : (S : Set (Fin n)) ⊆ T := fun j hj =>
    comp_slackness hx hy heq (lt_of_le_of_ne (hx.2 j) (Ne.symm (Finset.mem_filter.mp hj).2))
  have hli_on : LinearIndepOn ℝ col (S : Set (Fin n)) := hli_supp
  obtain ⟨W, hWT, hSW, hspanW, hliW⟩ := exists_linearIndepOn_extension hli_on hST
  let B : Finset (Fin n) := W.toFinset
  have hliB : LinearIndependent ℝ (fun j : B => col j.1) :=
    hliW.comp (fun j : B => ⟨j.1, Set.mem_toFinset.mp j.2⟩)
      (fun _ _ h => Subtype.ext (congrArg (Subtype.val : W → Fin n) h))
  have hspanB : Submodule.span ℝ (Set.range (fun j : B => col j.1)) = ⊤ := by
    apply top_unique
    rw [← hspan_tight, Submodule.span_le]
    intro v hv
    have hv' := hspanW hv
    have hset : col '' W = Set.range (fun j : B => col j.1) := by
      ext w; simp [B]
    rwa [hset] at hv'
  have hcardB : B.card = m := by
    have h := (finrank_span_eq_card hliB).symm
    rw [hspanB, finrank_top, Module.finrank_fin_fun] at h
    simpa using h
  refine ⟨B, hcardB, hliB, hx, ?_, hy, ?_⟩
  · intro j hj
    by_contra hne
    exact hj (Set.mem_toFinset.mpr (hSW (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)))
  · intro j hj
    exact hWT (Set.mem_toFinset.mp hj)

lemma dwVal_affine_x {m n : ℕ} (x d : Fin n → ℝ) (y : Fin m → ℝ)
    (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ) (t : ℝ) :
    dwVal (x + t • d) y RA Rb Rc =
      dwVal x y RA Rb Rc + t * ((∑ i, ∑ j, |y i| * RA i j * d j) + ∑ j, d j * Rc j) := by
  unfold dwVal
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  have t1 : ∑ i, ∑ j, |y i| * RA i j * (t * d j) =
      ∑ i, ∑ j, t * (|y i| * RA i j * d j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have t2 : ∑ j, t * d j * Rc j = ∑ j, t * (d j * Rc j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [t1, t2]; ring

lemma dwVal_convex_y {m n : ℕ} (x : Fin n → ℝ) (y d : Fin m → ℝ)
    (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ)
    (hR : NonnegRadii RA Rb Rc) (hx : ∀ j, 0 ≤ x j) {tp tm : ℝ} (htp : 0 < tp) (htm : 0 < tm) :
    dwVal x y RA Rb Rc ≤ max (dwVal x (y + tp • d) RA Rb Rc) (dwVal x (y - tm • d) RA Rb Rc) := by
  set a := tm / (tp + tm)
  set b := tp / (tp + tm)
  have hsum : tp + tm > 0 := by linarith
  have ha : 0 ≤ a := div_nonneg htm.le hsum.le
  have hb : 0 ≤ b := div_nonneg htp.le hsum.le
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp; ring
  have hcomb : ∀ i : Fin m, |y i| ≤ a * |y i + tp * d i| + b * |y i - tm * d i| := by
    intro i
    have heq : y i = a * (y i + tp * d i) + b * (y i - tm * d i) := by
      dsimp only [a, b]; field_simp; ring
    calc |y i| = |a * (y i + tp * d i) + b * (y i - tm * d i)| := by rw [← heq]
      _ ≤ |a * (y i + tp * d i)| + |b * (y i - tm * d i)| := abs_add_le _ _
      _ = a * |y i + tp * d i| + b * |y i - tm * d i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hconv : dwVal x y RA Rb Rc ≤
      a * dwVal x (y + tp • d) RA Rb Rc + b * dwVal x (y - tm • d) RA Rb Rc := by
    unfold dwVal
    have h1 : ∑ i, ∑ j, |y i| * RA i j * x j ≤
        a * (∑ i, ∑ j, |y i + tp * d i| * RA i j * x j) +
        b * (∑ i, ∑ j, |y i - tm * d i| * RA i j * x j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_right (hcomb i) (mul_nonneg (hR.1 i j) (hx j))
      linarith
    have h2 : ∑ i, |y i| * Rb i ≤
        a * (∑ i, |y i + tp * d i| * Rb i) + b * (∑ i, |y i - tm * d i| * Rb i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_right (hcomb i) (hR.2.1 i)
      linarith
    have h3 : ∑ j, x j * Rc j = a * (∑ j, x j * Rc j) + b * (∑ j, x j * Rc j) := by
      rw [← add_mul, hab, one_mul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hm1 := le_max_left (dwVal x (y + tp • d) RA Rb Rc) (dwVal x (y - tm • d) RA Rb Rc)
  have hm2 := le_max_right (dwVal x (y + tp • d) RA Rb Rc) (dwVal x (y - tm • d) RA Rb Rc)
  have h1 := mul_le_mul_of_nonneg_left hm1 ha
  have h2 := mul_le_mul_of_nonneg_left hm2 hb
  have h3 : (a + b) * max (dwVal x (y + tp • d) RA Rb Rc) (dwVal x (y - tm • d) RA Rb Rc) =
      max (dwVal x (y + tp • d) RA Rb Rc) (dwVal x (y - tm • d) RA Rb Rc) := by rw [hab, one_mul]
  linarith

lemma exists_orth_ne_zero {m : ℕ} (S : Submodule ℝ (Fin m → ℝ)) (hS : S ≠ ⊤) :
    ∃ d : Fin m → ℝ, d ≠ 0 ∧ ∀ v ∈ S, dotProduct v d = 0 := by
  obtain ⟨v0, _, hv0⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hS)
  obtain ⟨φ, hφ_v0, hφ_zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv0 inferInstance
  let d : Fin m → ℝ := fun i => φ (Pi.single i 1)
  have hd_eq : ∀ v : Fin m → ℝ, φ v = dotProduct v d := fun v => by
    conv_lhs => rw [show v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) by
      ext i; simp [Pi.single_apply]]
    rw [map_sum]; simp [dotProduct, d, map_smul]
  have hd_ne : d ≠ 0 := by
    intro hd0; apply hφ_v0; rw [hd_eq, hd0, dotProduct_zero]
  refine ⟨d, hd_ne, fun v hv => ?_⟩
  rw [← hd_eq]
  have hmem : φ v ∈ Submodule.map φ S := ⟨v, hv, rfl⟩
  rw [hφ_zero] at hmem; exact hmem

/-- Under `IsRegular`, any primal optimal `x` is dominated in `dwVal · y` by a primal optimal `x'`
with linearly independent support. -/
lemma dwVal_le_ext_primal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {RA : Matrix (Fin m) (Fin n) ℝ} {Rb : Fin m → ℝ} {Rc : Fin n → ℝ}
    (hreg : IsRegular A b c)
    {y0 : Fin m → ℝ} (hy0 : y0 ∈ dualFeasible A c)
    {x : Fin n → ℝ} (hx : x ∈ feasible A b) (hopt : dotProduct c x = dotProduct b y0)
    (y : Fin m → ℝ) :
    ∃ x' ∈ feasible A b, dotProduct c x' = dotProduct b y0 ∧
      LinearIndependent ℝ (fun j : (Finset.univ.filter fun j => x' j ≠ 0) => fun i => A i j.1) ∧
      dwVal x y RA Rb Rc ≤ dwVal x' y RA Rb Rc := by
  classical
  obtain ⟨yInt, hyInt⟩ := hreg.2.2
  have haux : ∀ k : ℕ, ∀ x ∈ feasible A b, dotProduct c x = dotProduct b y0 →
      (Finset.univ.filter fun j => x j ≠ 0).card ≤ k →
      ∃ x' ∈ feasible A b, dotProduct c x' = dotProduct b y0 ∧
        LinearIndependent ℝ (fun j : (Finset.univ.filter fun j => x' j ≠ 0) => fun i => A i j.1) ∧
        dwVal x y RA Rb Rc ≤ dwVal x' y RA Rb Rc := by
    intro k
    induction k with
    | zero =>
        intro x hx hopt hcard
        refine ⟨x, hx, hopt, ?_, le_rfl⟩
        have hempty : (Finset.univ.filter fun j => x j ≠ 0) = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        rw [Fintype.linearIndependent_iff]; intro g _ j
        exact absurd (hempty ▸ j.2) (Finset.notMem_empty j.1)
    | succ k ih =>
        intro x hx hopt hcard
        set S := Finset.univ.filter fun j => x j ≠ 0
        by_cases hli : LinearIndependent ℝ (fun j : S => fun i => A i j.1)
        · exact ⟨x, hx, hopt, hli, le_rfl⟩
        · rw [Fintype.linearIndependent_iff] at hli; push_neg at hli
          obtain ⟨g, hg0, j0, hj0⟩ := hli
          let d : Fin n → ℝ := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
          have hAd : A.mulVec d = 0 := by
            ext i; have hi := congrFun hg0 i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · rw [← Finset.sum_coe_sort S]
              convert hi using 2 with j; simp [d, j.2, mul_comm]
            · intro j _ hj; simp [d, hj]
          have hcd : dotProduct c d = 0 := by
            calc dotProduct c d
                = ∑ j : Fin n, A.vecMul y0 j * d j := by
                    refine Finset.sum_congr rfl fun j _ => ?_
                    by_cases hj : j ∈ S
                    · rw [vecMul_apply_eq_dotProduct, comp_slackness hx hy0 hopt
                        (lt_of_le_of_ne (hx.2 j) (Ne.symm (Finset.mem_filter.mp hj).2))]
                    · simp [d, hj]
              _ = dotProduct y0 (A.mulVec d) := (dotProduct_mulVec_eq_vecMul_dotProduct A d y0).symm
              _ = 0 := by rw [hAd, dotProduct_zero]
          have hno_nonneg : ∀ d' : Fin n → ℝ, A.mulVec d' = 0 → dotProduct c d' = 0 →
              (∀ j, 0 ≤ d' j) → d' = 0 := by
            intro d' hAd' hcd' hdnn
            have hsum : ∑ j : Fin n, (c j - dotProduct (fun i => A i j) yInt) * d' j = 0 := by
              have h1 : dotProduct (A.vecMul yInt) d' = 0 := by
                rw [← dotProduct_mulVec_eq_vecMul_dotProduct, hAd', dotProduct_zero]
              have h2 : ∑ j, (c j - A.vecMul yInt j) * d' j = 0 := by
                simp only [sub_mul, Finset.sum_sub_distrib]
                exact sub_eq_zero.mpr (hcd'.trans h1.symm)
              simpa only [vecMul_apply_eq_dotProduct] using h2
            have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
                0 ≤ (c j - dotProduct (fun i => A i j) yInt) * d' j :=
              fun j _ => mul_nonneg (sub_nonneg.mpr (hyInt j).le) (hdnn j)
            ext j
            have hjz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
            exact (mul_eq_zero.mp hjz).resolve_left (sub_pos.mpr (hyInt j)).ne'
          have hd_ne : d ≠ 0 := fun h => hj0 (by simpa [d, j0.2] using congrFun h j0.1)
          have hneg1 : ∃ j ∈ S, d j < 0 := by
            by_contra h; push_neg at h
            exact hd_ne (hno_nonneg d hAd hcd fun j => by
              by_cases hj : j ∈ S
              · exact h j hj
              · simp [d, hj])
          have hneg2 : ∃ j ∈ S, (-d) j < 0 := by
            by_contra h; push_neg at h
            have h0 := hno_nonneg (-d) (by rw [Matrix.mulVec_neg, hAd, neg_zero])
              (by rw [dotProduct_neg, hcd, neg_zero]) fun j => by
                by_cases hj : j ∈ S
                · exact h j hj
                · simp [d, hj]
            exact hd_ne (neg_eq_zero.mp h0)
          have hstep : ∀ d' : Fin n → ℝ, A.mulVec d' = 0 → dotProduct c d' = 0 →
              (∀ j ∉ S, d' j = 0) → (∃ j ∈ S, d' j < 0) →
              ∃ t : ℝ, 0 < t ∧ (x + t • d') ∈ feasible A b ∧ dotProduct c (x + t • d') = dotProduct b y0 ∧
                (Finset.univ.filter fun j => (x + t • d') j ≠ 0).card ≤ k := by
            intro d' hAd' hcd' hsupp ⟨jneg, hjneg, hdneg⟩
            let negS := S.filter fun j => d' j < 0
            obtain ⟨jm, hjm, hmin⟩ := Finset.exists_min_image negS (fun j => x j / (-d' j))
              ⟨jneg, Finset.mem_filter.mpr ⟨hjneg, hdneg⟩⟩
            have hjmS : jm ∈ S := (Finset.mem_filter.mp hjm).1
            have hdjm : d' jm < 0 := (Finset.mem_filter.mp hjm).2
            have hxjm : 0 < x jm := lt_of_le_of_ne (hx.2 jm) (Ne.symm (Finset.mem_filter.mp hjmS).2)
            set t := x jm / (-d' jm)
            have ht : 0 < t := div_pos hxjm (neg_pos.mpr hdjm)
            have hx_feas : (x + t • d') ∈ feasible A b := by
              refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAd', smul_zero, add_zero, hx.1],
                fun j => ?_⟩
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hd : d' j < 0
              · by_cases hj : j ∈ S
                · have := (le_div_iff₀ (neg_pos.mpr hd)).mp (hmin j (Finset.mem_filter.mpr ⟨hj, hd⟩))
                  linarith
                · rw [hsupp j hj] at hd; linarith
              · push_neg at hd; exact add_nonneg (hx.2 j) (mul_nonneg ht.le hd)
            have hopt' : dotProduct c (x + t • d') = dotProduct b y0 := by
              rw [dotProduct_add, dotProduct_smul, hcd', smul_zero, add_zero, hopt]
            have hsub : (Finset.univ.filter fun j => (x + t • d') j ≠ 0) ⊂ S := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun j hj => ?_, fun heq => ?_⟩
              · have hne' := (Finset.mem_filter.mp hj).2
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hne'
                by_contra hjS
                have hx0 : x j = 0 := by
                  have : ¬ x j ≠ 0 := fun h => hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
                  push_neg at this; exact this
                rw [hx0, hsupp j hjS, mul_zero, add_zero] at hne'; exact hne' rfl
              · have hzero : (x + t • d') jm = 0 := by
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
                  have hne' : -d' jm ≠ 0 := (neg_pos.mpr hdjm).ne'
                  have hd' : d' jm ≠ 0 := hdjm.ne
                  field_simp [hne', hd']; ring
                have : jm ∈ Finset.univ.filter fun j => (x + t • d') j ≠ 0 := heq.symm ▸ hjmS
                exact (Finset.mem_filter.mp this).2 hzero
            exact ⟨t, ht, hx_feas, hopt', Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard)⟩
          obtain ⟨tp, htp, hxp, hoptp, hcardp⟩ :=
            hstep d hAd hcd (fun j hj => by simp [d, hj]) hneg1
          obtain ⟨tm, htm, hxm, hoptm, hcardm⟩ :=
            hstep (-d) (by rw [Matrix.mulVec_neg, hAd, neg_zero])
              (by rw [dotProduct_neg, hcd, neg_zero]) (fun j hj => by simp [d, hj]) hneg2
          set s := (∑ i, ∑ j, |y i| * RA i j * d j) + ∑ j, d j * Rc j
          by_cases hs : 0 ≤ s
          · obtain ⟨x', hx', hopt', hli', hdw'⟩ := ih _ hxp hoptp hcardp
            have hle : dwVal x y RA Rb Rc ≤ dwVal (x + tp • d) y RA Rb Rc := by
              rw [dwVal_affine_x x d y RA Rb Rc tp]; nlinarith
            exact ⟨x', hx', hopt', hli', hle.trans hdw'⟩
          · push_neg at hs
            obtain ⟨x', hx', hopt', hli', hdw'⟩ := ih _ hxm hoptm hcardm
            have hle : dwVal x y RA Rb Rc ≤ dwVal (x + tm • (-d)) y RA Rb Rc := by
              rw [dwVal_affine_x x (-d) y RA Rb Rc tm]
              have : (∑ i, ∑ j, |y i| * RA i j * (-d j)) + ∑ j, (-d j) * Rc j = -s := by
                simp only [mul_neg, neg_mul, Finset.sum_neg_distrib, s]; ring
              change dwVal x y RA Rb Rc ≤
                dwVal x y RA Rb Rc + tm * ((∑ i, ∑ j, |y i| * RA i j * (-d j)) + ∑ j, (-d j) * Rc j)
              rw [this]; nlinarith
            exact ⟨x', hx', hopt', hli', hle.trans hdw'⟩
  exact haux (Finset.univ.filter fun j => x j ≠ 0).card x hx hopt le_rfl

/-- Under `IsRegular`, any dual optimal `y` is dominated in `dwVal x ·` by a dual optimal `y'`
whose tight columns span `ℝ^m`. -/
lemma dwVal_le_ext_dual {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {RA : Matrix (Fin m) (Fin n) ℝ} {Rb : Fin m → ℝ} {Rc : Fin n → ℝ}
    (hR : NonnegRadii RA Rb Rc) (hreg : IsRegular A b c)
    {x0 : Fin n → ℝ} (hx0 : x0 ∈ feasible A b)
    {x : Fin n → ℝ} (hxnn : ∀ j, 0 ≤ x j)
    {y : Fin m → ℝ} (hy : y ∈ dualFeasible A c) (hopt : dotProduct c x0 = dotProduct b y) :
    ∃ y' ∈ dualFeasible A c, dotProduct c x0 = dotProduct b y' ∧
      Submodule.span ℝ ((fun j => fun i : Fin m => A i j) ''
        {j : Fin n | dotProduct (fun i => A i j) y' = c j}) = ⊤ ∧
      dwVal x y RA Rb Rc ≤ dwVal x y' RA Rb Rc := by
  classical
  obtain ⟨xInt, hxInt_eq, hxInt_pos⟩ := hreg.2.1
  have haux : ∀ k : ℕ, ∀ y ∈ dualFeasible A c, dotProduct c x0 = dotProduct b y →
      n - (Finset.univ.filter fun j => dotProduct (fun i => A i j) y = c j).card ≤ k →
      ∃ y' ∈ dualFeasible A c, dotProduct c x0 = dotProduct b y' ∧
        Submodule.span ℝ ((fun j => fun i : Fin m => A i j) ''
          {j : Fin n | dotProduct (fun i => A i j) y' = c j}) = ⊤ ∧
        dwVal x y RA Rb Rc ≤ dwVal x y' RA Rb Rc := by
    intro k
    induction k with
    | zero =>
        intro y hy hopt hcard
        refine ⟨y, hy, hopt, ?_, le_rfl⟩
        have hT : (Finset.univ.filter fun j => dotProduct (fun i => A i j) y = c j) = Finset.univ := by
          have := Finset.card_le_card (Finset.subset_univ
            (Finset.univ.filter fun j => dotProduct (fun i => A i j) y = c j))
          exact Finset.eq_univ_of_card _ (by simp at this ⊢; omega)
        by_contra hne
        obtain ⟨d, hd_ne, hd_orth⟩ := exists_orth_ne_zero _ hne
        have hAd : A.vecMul d = 0 := by
          ext j; rw [vecMul_apply_eq_dotProduct]
          have hjT : dotProduct (fun i => A i j) y = c j := by
            have : j ∈ Finset.univ.filter fun j => dotProduct (fun i => A i j) y = c j := by
              rw [hT]; exact Finset.mem_univ j
            exact (Finset.mem_filter.mp this).2
          exact hd_orth _ (Submodule.subset_span ⟨j, hjT, rfl⟩)
        exact hd_ne (hreg.1 d hAd)
    | succ k ih =>
        intro y hy hopt hcard
        set T : Finset (Fin n) := Finset.univ.filter fun j => dotProduct (fun i => A i j) y = c j
        set sp := Submodule.span ℝ ((fun j => fun i : Fin m => A i j) ''
          {j : Fin n | dotProduct (fun i => A i j) y = c j})
        by_cases hsp : sp = ⊤
        · exact ⟨y, hy, hopt, hsp, le_rfl⟩
        · obtain ⟨d, hd_ne, hd_orth⟩ := exists_orth_ne_zero sp hsp
          have hTd : ∀ j ∈ T, dotProduct (fun i => A i j) d = 0 := fun j hj =>
            hd_orth _ (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)
          have hbd : dotProduct b d = 0 := by
            set N := Finset.univ \ T
            have hsm : ∃ ε > 0, ∀ j ∈ N, ε * |dotProduct (fun i => A i j) d| ≤
                c j - dotProduct (fun i => A i j) y := by
              by_cases hNe : N.Nonempty
              · let g : Fin n → ℝ := fun j =>
                  (c j - dotProduct (fun i => A i j) y) / (|dotProduct (fun i => A i j) d| + 1)
                obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image N g hNe
                have hpos : 0 < g j0 := div_pos
                  (sub_pos.mpr (lt_of_le_of_ne (hy j0) (fun h =>
                    (Finset.mem_sdiff.mp hj0).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, h⟩))))
                  (by positivity)
                refine ⟨g j0, hpos, fun j hj => ?_⟩
                have := (le_div_iff₀ (show 0 < |dotProduct (fun i => A i j) d| + 1 by positivity)).mp
                  (hmin j hj)
                nlinarith
              · exact ⟨1, one_pos, fun j hj => absurd ⟨j, hj⟩ hNe⟩
            obtain ⟨ε, hε, hε_b⟩ := hsm
            have hfeas_p : (y + ε • d) ∈ dualFeasible A c := by
              intro j
              by_cases hj : j ∈ T
              · simp [dotProduct_add, dotProduct_smul, (Finset.mem_filter.mp hj).2, hTd j hj]
              · have := hε_b j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
                have h1 : ε * dotProduct (fun i => A i j) d ≤ ε * |dotProduct (fun i => A i j) d| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
                simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
            have hfeas_m : (y - ε • d) ∈ dualFeasible A c := by
              intro j
              by_cases hj : j ∈ T
              · simp [dotProduct_sub, dotProduct_smul, (Finset.mem_filter.mp hj).2, hTd j hj]
              · have := hε_b j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
                have h1 : -(ε * dotProduct (fun i => A i j) d) ≤ ε * |dotProduct (fun i => A i j) d| := by
                  have := mul_le_mul_of_nonneg_left (neg_le_abs (dotProduct (fun i => A i j) d)) hε.le
                  linarith
                simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith
            have hp := weak_duality hx0 hfeas_p
            have hm := weak_duality hx0 hfeas_m
            simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hp hm
            nlinarith
          have hno_nonpos : ∀ d' : Fin m → ℝ, dotProduct b d' = 0 →
              (∀ j, dotProduct (fun i => A i j) d' ≤ 0) → d' = 0 := by
            intro d' hbd' hle
            have hsum : ∑ j : Fin n, (-(A.vecMul d' j)) * xInt j = 0 := by
              have h1 : dotProduct (A.vecMul d') xInt = 0 := by
                rw [← dotProduct_mulVec_eq_vecMul_dotProduct, hxInt_eq, dotProduct_comm, hbd']
              simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]; exact h1
            have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (-(A.vecMul d' j)) * xInt j :=
              fun j _ => mul_nonneg (neg_nonneg.mpr (by rw [vecMul_apply_eq_dotProduct]; exact hle j))
                (hxInt_pos j).le
            have h0 : A.vecMul d' = 0 := by
              ext j
              have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
              have := (mul_eq_zero.mp this).resolve_right (hxInt_pos j).ne'
              simp only [Pi.zero_apply]; linarith
            exact hreg.1 d' h0
          have hpos1 : ∃ j, 0 < dotProduct (fun i => A i j) d := by
            by_contra h; push_neg at h; exact hd_ne (hno_nonpos d hbd h)
          have hpos2 : ∃ j, 0 < dotProduct (fun i => A i j) (-d) := by
            by_contra h; push_neg at h
            exact hd_ne (neg_eq_zero.mp (hno_nonpos (-d) (by rw [dotProduct_neg, hbd, neg_zero]) h))
          have hstep : ∀ d' : Fin m → ℝ, dotProduct b d' = 0 →
              (∀ j ∈ T, dotProduct (fun i => A i j) d' = 0) →
              (∃ j, 0 < dotProduct (fun i => A i j) d') →
              ∃ t : ℝ, 0 < t ∧ (y + t • d') ∈ dualFeasible A c ∧
                dotProduct c x0 = dotProduct b (y + t • d') ∧
                n - (Finset.univ.filter fun j => dotProduct (fun i => A i j) (y + t • d') = c j).card ≤ k := by
            intro d' hbd' hTd' ⟨jpos, hjpos⟩
            let posS := Finset.univ.filter fun j : Fin n => 0 < dotProduct (fun i => A i j) d'
            let gap : Fin n → ℝ := fun j =>
              (c j - dotProduct (fun i => A i j) y) / dotProduct (fun i => A i j) d'
            obtain ⟨jm, hjm, hmin⟩ := Finset.exists_min_image posS gap
              ⟨jpos, Finset.mem_filter.mpr ⟨Finset.mem_univ jpos, hjpos⟩⟩
            have hdjm : 0 < dotProduct (fun i => A i jm) d' := (Finset.mem_filter.mp hjm).2
            have hjm_notT : jm ∉ T := fun h => hdjm.ne' (hTd' jm h)
            have hcjm : 0 < c jm - dotProduct (fun i => A i jm) y :=
              sub_pos.mpr (lt_of_le_of_ne (hy jm) fun h =>
                hjm_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ jm, h⟩))
            set t := gap jm
            have ht : 0 < t := div_pos hcjm hdjm
            have hy_feas : (y + t • d') ∈ dualFeasible A c := by
              intro j
              simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
              by_cases hd : 0 < dotProduct (fun i => A i j) d'
              · have := (le_div_iff₀ hd).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hd⟩))
                linarith
              · push_neg at hd; linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hd, hy j]
            have hopt' : dotProduct c x0 = dotProduct b (y + t • d') := by
              rw [dotProduct_add, dotProduct_smul, hbd', smul_zero, add_zero, hopt]
            have hsub : T ⊂ Finset.univ.filter fun j => dotProduct (fun i => A i j) (y + t • d') = c j := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
                simp [dotProduct_add, dotProduct_smul, (Finset.mem_filter.mp hj).2, hTd' j hj]⟩, ?_⟩
              intro heq
              have hjm_in : jm ∈ Finset.univ.filter fun j =>
                  dotProduct (fun i => A i j) (y + t • d') = c j := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ jm, ?_⟩
                simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, t, gap]
                have := hdjm.ne'; field_simp; ring
              exact hjm_notT (heq ▸ hjm_in)
            have hlt : T.card < (Finset.univ.filter fun j =>
                dotProduct (fun i => A i j) (y + t • d') = c j).card := Finset.card_lt_card hsub
            exact ⟨t, ht, hy_feas, hopt', by omega⟩
          obtain ⟨tp, htp, hyp, hoptp, hcardp⟩ := hstep d hbd hTd hpos1
          obtain ⟨tm, htm, hym, hoptm, hcardm⟩ :=
            hstep (-d) (by rw [dotProduct_neg, hbd, neg_zero])
              (fun j hj => by rw [dotProduct_neg, hTd j hj, neg_zero]) hpos2
          have hconv := dwVal_convex_y x y d RA Rb Rc hR hxnn htp htm
          rcases le_max_iff.mp hconv with h1 | h2
          · obtain ⟨y', hy', hopt', hsp', hdw'⟩ := ih _ hyp hoptp hcardp
            exact ⟨y', hy', hopt', hsp', h1.trans hdw'⟩
          · obtain ⟨y', hy', hopt', hsp', hdw'⟩ := ih _ hym hoptm hcardm
            refine ⟨y', hy', hopt', hsp', ?_⟩
            have : y + tm • (-d) = y - tm • d := by ext i; simp; ring
            exact h2.trans (this ▸ hdw')
  exact haux (n - (Finset.univ.filter fun j => dotProduct (fun i => A i j) y = c j).card) y hy hopt le_rfl

/-- Under `IsRegular`, `dwVal x y` for any optimal pair `(x, y)` is bounded by some optimal basis `B`. -/
lemma dwVal_le_max_optBasis {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {c : Fin n → ℝ} {RA : Matrix (Fin m) (Fin n) ℝ} {Rb : Fin m → ℝ} {Rc : Fin n → ℝ}
    (hR : NonnegRadii RA Rb Rc) (hreg : IsRegular A b c) :
    ∃ (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
      IsOptBasis A b c B x y ∧
      (∀ B' x' y', IsOptBasis A b c B' x' y' → dwVal x' y' RA Rb Rc ≤ dwVal x y RA Rb Rc) ∧
      (∀ x' ∈ feasible A b, ∀ y' ∈ dualFeasible A c, dotProduct c x' = dotProduct b y' →
        dwVal x' y' RA Rb Rc ≤ dwVal x y RA Rb Rc) := by
  classical
  obtain ⟨x0, hx0_eq, hx0_pos⟩ := hreg.2.1
  obtain ⟨y0, hy0_lt⟩ := hreg.2.2
  obtain ⟨xS, yS, hxS, hyS, heqS⟩ := strong_duality
    ⟨x0, hx0_eq, fun j => (hx0_pos j).le⟩ ⟨y0, fun j => (hy0_lt j).le⟩
  obtain ⟨xE, hxE, heqE, hliE, _⟩ := dwVal_le_ext_primal (RA := RA) (Rb := Rb) (Rc := Rc) hreg hyS hxS heqS yS
  obtain ⟨yE, hyE, heqE2, hspE, _⟩ := dwVal_le_ext_dual hR hreg hxE hxE.2 hyS heqE
  obtain ⟨B0, hB0⟩ := extend_to_optBasis hxE hyE heqE2 hliE hspE
  let isOptB (B : Finset (Fin n)) : Prop := ∃ x y, IsOptBasis A b c B x y
  let optBs : Finset (Finset (Fin n)) := Finset.univ.filter isOptB
  have hne : optBs.Nonempty := ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ B0, xE, yE, hB0⟩⟩
  let valB (B : Finset (Fin n)) : ℝ :=
    if h : isOptB B then dwVal (Classical.choose h) (Classical.choose (Classical.choose_spec h))
      RA Rb Rc else 0
  have hvalB_eq : ∀ B x y, IsOptBasis A b c B x y → valB B = dwVal x y RA Rb Rc := by
    intro B x y hB
    have h : isOptB B := ⟨x, y, hB⟩
    simp only [valB, h, ↓reduceDIte]
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    obtain ⟨hx, hy⟩ := isOptBasis_unique hspec hB
    exact congrArg₂ (fun u v => dwVal u v RA Rb Rc) hx hy
  obtain ⟨Bm, hBm, hmax⟩ := Finset.exists_max_image optBs valB hne
  obtain ⟨xm, ym, hBmm⟩ := (Finset.mem_filter.mp hBm).2
  refine ⟨Bm, xm, ym, hBmm, fun B' x' y' hB' => ?_, fun x' hx' y' hy' heq' => ?_⟩
  · rw [← hvalB_eq Bm xm ym hBmm, ← hvalB_eq B' x' y' hB']
    exact hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ B', x', y', hB'⟩)
  · obtain ⟨x1, hx1, heq1, hli1, hle1⟩ := dwVal_le_ext_primal hreg hy' hx' heq' y'
    obtain ⟨y1, hy1, heq2, hsp1, hle2⟩ := dwVal_le_ext_dual hR hreg hx1 hx1.2 hy' heq1
    obtain ⟨B1, hB1⟩ := extend_to_optBasis hx1 hy1 heq2 hli1 hsp1
    have hle3 : dwVal x1 y1 RA Rb Rc ≤ dwVal xm ym RA Rb Rc := by
      rw [← hvalB_eq Bm xm ym hBmm, ← hvalB_eq B1 x1 y1 hB1]
      exact hmax B1 (Finset.mem_filter.mpr ⟨Finset.mem_univ B1, x1, y1, hB1⟩)
    exact (hle1.trans hle2).trans hle3

/-- Regularity persists across small `α`-boxes with a uniform bound on dual optimal solutions. -/
lemma regular_persists_dual_bdd {m n : ℕ} {A RA : Matrix (Fin m) (Fin n) ℝ}
    {b Rb : Fin m → ℝ} {c Rc : Fin n → ℝ}
    (hR : NonnegRadii RA Rb Rc) (hreg : IsRegular A b c) :
    ∃ α0 > 0, ∃ My ≥ 0, ∀ α, 0 ≤ α → α ≤ α0 →
      ∀ A' b' c', InBox A b c RA Rb Rc α A' b' c' →
        (feasible A' b').Nonempty ∧ (dualFeasible A' c').Nonempty ∧
        ∃ x' y', x' ∈ feasible A' b' ∧ y' ∈ dualFeasible A' c' ∧
          dotProduct c' x' = dotProduct b' y' ∧ vecL1 y' ≤ My := by
  have hAAt_det : IsUnit (A * Aᵀ).det := by
    rw [isUnit_iff_ne_zero]; intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum : ∑ j : Fin n, (A.vecMul v j) ^ 2 = 0 := by
      have h0 : dotProduct v ((A * Aᵀ).mulVec v) = 0 := by rw [hv0, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_vecMul_dotProduct] at h0
      have hsum_eq : dotProduct (A.vecMul v) (A.vecMul v) = 0 := by
        simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using h0
      simpa [dotProduct, sq] using hsum_eq
    have hAv : A.vecMul v = 0 := by
      ext j
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sq_nonneg (A.vecMul v j)).mp hsum j (Finset.mem_univ j))
    exact hv_ne (hreg.1 v hAv)
  let Rmat : Matrix (Fin n) (Fin m) ℝ := Aᵀ * (A * Aᵀ)⁻¹
  have hAR : A * Rmat = 1 := by
    simp only [Rmat, ← Matrix.mul_assoc]; exact Matrix.mul_nonsing_inv (A * Aᵀ) hAAt_det
  obtain ⟨x0, hx0_eq, hx0_pos⟩ := hreg.2.1
  obtain ⟨y0, hy0_lt⟩ := hreg.2.2
  obtain ⟨δx, hδx_pos, hδx⟩ : ∃ δx > 0, ∀ j : Fin n, δx ≤ x0 j := by
    by_cases hn : 0 < n
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨j0, _, hj0⟩ := Finset.exists_min_image Finset.univ x0 Finset.univ_nonempty
      exact ⟨x0 j0, hx0_pos j0, fun j => hj0 j (Finset.mem_univ j)⟩
    · exact ⟨1, one_pos, fun j => absurd j.2 (by omega)⟩
  obtain ⟨δy, hδy_pos, hδy⟩ : ∃ δy > 0, ∀ j : Fin n, δy ≤ c j - dotProduct (fun i => A i j) y0 := by
    by_cases hn : 0 < n
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨j0, _, hj0⟩ := Finset.exists_min_image Finset.univ
        (fun j => c j - dotProduct (fun i => A i j) y0) Finset.univ_nonempty
      exact ⟨_, sub_pos.mpr (hy0_lt j0), fun j => hj0 j (Finset.mem_univ j)⟩
    · exact ⟨1, one_pos, fun j => absurd j.2 (by omega)⟩
  set rA := matL1 RA
  set rB := vecL1 Rb
  set rC := vecL1 Rc
  set rM := matL1 Rmat
  set I1 : Matrix (Fin m) (Fin m) ℝ := 1
  set nI := matL1 I1
  set Cx0 : ℝ := 2 * rM * nI * (rB + rA * vecL1 x0)
  set Cy0 : ℝ := rC + rA * vecL1 y0
  set α0 : ℝ := min (min ((2 * (nI * rA * rM + 1))⁻¹) (δx / (2 * (Cx0 + 1))))
    (min 1 (δy / (Cy0 + 1)))
  have hα0 : 0 < α0 := by
    have := matL1_nonneg RA; have := matL1_nonneg Rmat; have := matL1_nonneg I1
    have := vecL1_nonneg Rb; have := vecL1_nonneg Rc; have := vecL1_nonneg x0
    have := vecL1_nonneg y0
    exact lt_min (lt_min (inv_pos.mpr (by positivity)) (div_pos hδx_pos (by positivity)))
      (lt_min one_pos (div_pos hδy_pos (by positivity)))
  set Cs : ℝ := (vecL1 c + rC) * (vecL1 x0 + δx * n) + vecL1 y0 * (vecL1 b + rB)
  set My : ℝ := 2 * nI * rM * n * (vecL1 c + rC + 2 * (Cs + 1) / δx)
  have hMy : 0 ≤ My := by
    have := matL1_nonneg I1; have := matL1_nonneg Rmat; have := vecL1_nonneg c
    have := vecL1_nonneg Rc; have := vecL1_nonneg x0; have := vecL1_nonneg y0
    have := vecL1_nonneg b; have := vecL1_nonneg Rb
    positivity
  refine ⟨α0, hα0, My, hMy, ?_⟩
  intro α hα_nn hα_le A' b' c' hbox
  have hα_1 : α ≤ (2 * (nI * rA * rM + 1))⁻¹ := hα_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα_x : α ≤ δx / (2 * (Cx0 + 1)) := hα_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα_one : α ≤ 1 := hα_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_y : α ≤ δy / (Cy0 + 1) := hα_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hDA : matL1 (A' - A) ≤ α * rA := by
    simp only [matL1, Matrix.sub_apply, rA, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [abs_of_nonneg (hR.1 i j)]
      exact abs_le.mpr ⟨by linarith [(hbox.1 i j).1], by linarith [(hbox.1 i j).2]⟩
  have hdb : vecL1 (b' - b) ≤ α * rB := by
    simp only [vecL1, Pi.sub_apply, rB, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_of_nonneg (hR.2.1 i)]
      exact abs_le.mpr ⟨by linarith [(hbox.2.1 i).1], by linarith [(hbox.2.1 i).2]⟩
  have hdc : vecL1 (c' - c) ≤ α * rC := by
    simp only [vecL1, Pi.sub_apply, rC, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_of_nonneg (hR.2.2 j)]
      exact abs_le.mpr ⟨by linarith [(hbox.2.2 j).1], by linarith [(hbox.2.2 j).2]⟩
  have hsmall : matL1 I1 * matL1 (A' * Rmat - 1) ≤ 1 / 2 := by
    have heq : A' * Rmat - 1 = (A' - A) * Rmat := by rw [Matrix.sub_mul, hAR]
    rw [heq]
    calc nI * matL1 ((A' - A) * Rmat)
        ≤ nI * (matL1 (A' - A) * rM) := mul_le_mul_of_nonneg_left (matL1_mul_le _ _) (matL1_nonneg _)
      _ ≤ nI * ((α * rA) * rM) := by have := matL1_nonneg I1; have := matL1_nonneg Rmat; gcongr
      _ = α * (nI * rA * rM) := by ring
      _ ≤ (2 * (nI * rA * rM + 1))⁻¹ * (nI * rA * rM + 1) := by
          have hpos : 0 ≤ nI * rA * rM + 1 := by
            have := matL1_nonneg I1; have := matL1_nonneg RA; have := matL1_nonneg Rmat; positivity
          exact (mul_le_mul_of_nonneg_left (by linarith) hα_nn).trans
            (mul_le_mul_of_nonneg_right hα_1 hpos)
      _ = 1 / 2 := by
          have hpos : 0 < nI * rA * rM + 1 := by
            have := matL1_nonneg I1; have := matL1_nonneg RA; have := matL1_nonneg Rmat; positivity
          field_simp [hpos.ne']
  obtain ⟨hdetR, hinvR_norm, _⟩ := inv_perturb_bound 1 I1 (A' * Rmat) (one_mul _) (one_mul _) hsmall
  let xS : Fin n → ℝ := x0 + Rmat.mulVec ((A' * Rmat)⁻¹.mulVec (b' - A'.mulVec x0))
  have hxS_eq : A'.mulVec xS = b' := by
    simp only [xS, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdetR, Matrix.one_mulVec]
    exact add_sub_cancel (A'.mulVec x0) b' 
  have hxS_diff : vecL1 (xS - x0) ≤ Cx0 * α := by
    have hrhs : b' - A'.mulVec x0 = (b' - b) - (A' - A).mulVec x0 := by
      rw [Matrix.sub_mulVec, hx0_eq]; abel
    have hdiff_eq : xS - x0 = Rmat.mulVec ((A' * Rmat)⁻¹.mulVec ((b' - b) - (A' - A).mulVec x0)) := by
      simp [xS, hrhs]
    have hb_norm : vecL1 ((b' - b) - (A' - A).mulVec x0) ≤ α * (rB + rA * vecL1 x0) := by
      have h1 : vecL1 ((b' - b) - (A' - A).mulVec x0) ≤ vecL1 (b' - b) + vecL1 ((A' - A).mulVec x0) := by
        rw [sub_eq_add_neg]; exact (vecL1_add_le _ _).trans (by simp [vecL1])
      have h2 := vecL1_mulVec_le (A' - A) x0
      have h3 := mul_le_mul_of_nonneg_right hDA (vecL1_nonneg x0)
      linarith
    rw [hdiff_eq]
    calc vecL1 (Rmat.mulVec ((A' * Rmat)⁻¹.mulVec ((b' - b) - (A' - A).mulVec x0)))
        ≤ rM * (matL1 (A' * Rmat)⁻¹ * vecL1 ((b' - b) - (A' - A).mulVec x0)) :=
            (vecL1_mulVec_le _ _).trans
              (mul_le_mul_of_nonneg_left (vecL1_mulVec_le _ _) (matL1_nonneg _))
      _ ≤ rM * ((2 * nI) * (α * (rB + rA * vecL1 x0))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hinvR_norm hb_norm (vecL1_nonneg _)
              (by linarith [matL1_nonneg I1])) (matL1_nonneg _)
      _ = Cx0 * α := by ring
  have hCxα : Cx0 * α ≤ δx / 2 := by
    have hden : 0 < 2 * (Cx0 + 1) := by
      have := matL1_nonneg Rmat; have := matL1_nonneg I1; have := vecL1_nonneg Rb
      have := matL1_nonneg RA; have := vecL1_nonneg x0; positivity
    have := (le_div_iff₀ hden).mp hα_x; nlinarith
  have hxS_ge : ∀ j : Fin n, δx / 2 ≤ xS j := fun j => by
    have h1 := (abs_entry_le_vecL1 (xS - x0) j).trans hxS_diff
    have hsub : xS j - x0 j ≥ -(Cx0 * α) := (abs_le.mp h1).1
    have hge : δx ≤ x0 j := hδx j
    linarith
  have hp : (feasible A' b').Nonempty := ⟨xS, hxS_eq, fun j => by linarith [hxS_ge j]⟩
  have hy0_feas : y0 ∈ dualFeasible A' c' := by
    intro j
    have h1 : |dotProduct (fun i => A' i j - A i j) y0| ≤ α * rA * vecL1 y0 := by
      refine (abs_dotProduct_le_vecL1 _ _).trans (mul_le_mul_of_nonneg_right ?_ (vecL1_nonneg _))
      calc ∑ i, |A' i j - A i j|
          ≤ ∑ i, ∑ j', |(A' - A) i j'| := Finset.sum_le_sum fun i _ => by
              exact Finset.single_le_sum (f := fun j' => |(A' - A) i j'|)
                (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ α * rA := hDA
    have h2 : |c' j - c j| ≤ α * rC := (abs_entry_le_vecL1 (c' - c) j).trans hdc
    have h3 : dotProduct (fun i => A' i j) y0 - dotProduct (fun i => A i j) y0 =
        dotProduct (fun i => A' i j - A i j) y0 := by
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
    have hCyα : Cy0 * α ≤ δy := by
      have hden : 0 < Cy0 + 1 := by
        have := vecL1_nonneg Rc; have := matL1_nonneg RA; have := vecL1_nonneg y0; positivity
      have := (le_div_iff₀ hden).mp hα_y; nlinarith
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1, hδy j]
  have hd : (dualFeasible A' c').Nonempty := ⟨y0, hy0_feas⟩
  obtain ⟨x', y', hx', hy', heq'⟩ := strong_duality hp hd
  refine ⟨hp, hd, x', y', hx', hy', heq', ?_⟩
  have hslack_sum : (δx / 2) * ∑ j : Fin n, (c' j - A'.vecMul y' j) ≤
      dotProduct c' xS - dotProduct b' y0 := by
    have h1 : dotProduct c' xS - dotProduct b' y' = ∑ j : Fin n, (c' j - A'.vecMul y' j) * xS j := by
      rw [← hxS_eq, dotProduct_comm (A'.mulVec xS) y', dotProduct_mulVec_eq_vecMul_dotProduct]
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
    have h2 : dotProduct b' y0 ≤ dotProduct b' y' := by
      rw [← heq']; exact weak_duality hx' hy0_feas
    have h3 : (δx / 2) * ∑ j : Fin n, (c' j - A'.vecMul y' j) ≤
        ∑ j : Fin n, (c' j - A'.vecMul y' j) * xS j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hs_nn : 0 ≤ c' j - A'.vecMul y' j := by
        rw [vecMul_apply_eq_dotProduct]; exact sub_nonneg.mpr (hy' j)
      have := mul_le_mul_of_nonneg_left (hxS_ge j) hs_nn
      linarith
    linarith
  have hc'_norm : vecL1 c' ≤ vecL1 c + rC := by
    have : c' = c + (c' - c) := by ext j; simp
    rw [this]; refine (vecL1_add_le _ _).trans (by have := vecL1_nonneg Rc; nlinarith)
  have hb'_norm : vecL1 b' ≤ vecL1 b + rB := by
    have : b' = b + (b' - b) := by ext i; simp
    rw [this]; refine (vecL1_add_le _ _).trans (by have := vecL1_nonneg Rb; nlinarith)
  have hxS_norm : vecL1 xS ≤ vecL1 x0 + δx * n := by
    have : xS = x0 + (xS - x0) := by ext j; simp
    rw [this]; refine (vecL1_add_le _ _).trans ?_
    have : vecL1 (xS - x0) ≤ δx / 2 := hxS_diff.trans hCxα
    by_cases hn : n = 0
    · subst hn; simp [vecL1]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      nlinarith
  have hrhs_le : dotProduct c' xS - dotProduct b' y0 ≤ Cs + 1 := by
    have h1 := (le_abs_self _).trans (abs_dotProduct_le_vecL1 c' xS)
    have h2 := (neg_le_abs _).trans (abs_dotProduct_le_vecL1 b' y0)
    have h3 : vecL1 c' * vecL1 xS ≤ (vecL1 c + rC) * (vecL1 x0 + δx * n) :=
      mul_le_mul hc'_norm hxS_norm (vecL1_nonneg _) (add_nonneg (vecL1_nonneg _) (vecL1_nonneg _))
    have h4 : vecL1 b' * vecL1 y0 ≤ (vecL1 b + rB) * vecL1 y0 :=
      mul_le_mul_of_nonneg_right hb'_norm (vecL1_nonneg _)
    linarith
  set Sbound := 2 * (Cs + 1) / δx
  have hSbound : ∀ j : Fin n, 0 ≤ c' j - A'.vecMul y' j ∧ c' j - A'.vecMul y' j ≤ Sbound := by
    intro j
    have hnn : ∀ k, 0 ≤ c' k - A'.vecMul y' k := fun k => by
      rw [vecMul_apply_eq_dotProduct]; exact sub_nonneg.mpr (hy' k)
    refine ⟨hnn j, ?_⟩
    have hle := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
    have hmul : (δx / 2) * (c' j - A'.vecMul y' j) ≤ Cs + 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (hslack_sum.trans hrhs_le)
    rw [show Sbound = (Cs + 1) / (δx / 2) by dsimp only [Sbound]; ring]
    exact (le_div_iff₀' (by positivity)).mpr hmul
  have hAy'_norm : vecL1 (A'.vecMul y') ≤ n * (vecL1 c + rC + Sbound) := by
    calc ∑ j : Fin n, |A'.vecMul y' j|
        ≤ ∑ j : Fin n, (vecL1 c + rC + Sbound) := Finset.sum_le_sum fun j _ => by
            have hs := hSbound j
            have hcj := (abs_entry_le_vecL1 c' j).trans hc'_norm
            exact abs_le.mpr ⟨by linarith [(abs_le.mp hcj).1, hs.2],
              by linarith [(abs_le.mp hcj).2, hs.1]⟩
      _ = n * (vecL1 c + rC + Sbound) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hy'_eq : y' = ((A' * Rmat)⁻¹)ᵀ.mulVec (Rmatᵀ.mulVec (A'.vecMul y')) := by
    have h1 : Rmatᵀ.mulVec (A'.vecMul y') = (A' * Rmat)ᵀ.mulVec y' := by
      have hv : A'.vecMul y' = A'ᵀ.mulVec y' := by ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    rw [h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdetR,
      Matrix.transpose_one, Matrix.one_mulVec]
  have htr : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ), matL1 Mᵀ = matL1 M := fun M => by
    simp only [matL1, Matrix.transpose_apply]; exact Finset.sum_comm
  rw [hy'_eq]
  calc vecL1 (((A' * Rmat)⁻¹)ᵀ.mulVec (Rmatᵀ.mulVec (A'.vecMul y')))
      ≤ matL1 ((A' * Rmat)⁻¹)ᵀ * (matL1 Rmatᵀ * vecL1 (A'.vecMul y')) :=
          (vecL1_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left (vecL1_mulVec_le _ _) (matL1_nonneg _))
    _ = matL1 (A' * Rmat)⁻¹ * (rM * vecL1 (A'.vecMul y')) := by rw [htr, htr]
    _ ≤ (2 * nI) * (rM * (n * (vecL1 c + rC + Sbound))) :=
          mul_le_mul hinvR_norm (mul_le_mul_of_nonneg_left hAy'_norm (matL1_nonneg _))
            (mul_nonneg (matL1_nonneg _) (vecL1_nonneg _)) (by linarith [matL1_nonneg I1])
    _ = My := by ring

lemma propDwUpperBound_part4 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (RA : Matrix (Fin m) (Fin n) ℝ) (Rb : Fin m → ℝ) (Rc : Fin n → ℝ),
      NonnegRadii RA Rb Rc → IsRegular A b c →
      ∃ (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
        IsOptBasis A b c B x y ∧
        (∀ B' x' y', IsOptBasis A b c B' x' y' →
          dwVal x' y' RA Rb Rc ≤ dwVal x y RA Rb Rc) ∧
        (∃ α0 > 0, ∀ α, 0 ≤ α → α ≤ α0 → ∃ v : ℝ, boxWorst A b c RA Rb Rc α = v) ∧
        (∀ ε > 0, ∃ α0 > 0, ∀ α, 0 < α → α ≤ α0 →
          ((boxWorst A b c RA Rb Rc α).toReal - (optimalValue A b c).toReal) / α ≤
            dwVal x y RA Rb Rc + ε) := by
  intro m n A b c RA Rb Rc hR hreg
  obtain ⟨Bm, xm, ym, hBm, hmaxB, hmaxAll⟩ := dwVal_le_max_optBasis hR hreg
  obtain ⟨hopt_eq, hopt_val⟩ := optimalValue_eq_of_isOptBasis hBm
  obtain ⟨α1, hα1, My, hMy, hpers⟩ := regular_persists_dual_bdd hR hreg
  have hdw_nn : 0 ≤ dwVal xm ym RA Rb Rc := by
    unfold dwVal
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (hR.1 i j)) (hBm.2.2.1.2 j))
      (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hR.2.1 i)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hBm.2.2.1.2 j) (hR.2.2 j))
  have hid_pd : ∀ A' b' c' y', y' ∈ dualFeasible A' c' →
      dotProduct b' y' - dotProduct c xm ≤ firstOrder A A' b b' c c' xm y' := by
    intro A' b' c' y' hy'
    unfold firstOrder
    have hcomp : dotProduct (A'.vecMul y' - c') xm ≤ 0 :=
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by
          rw [vecMul_apply_eq_dotProduct]; exact hy' j)) (hBm.2.2.1.2 j)
    have h1 : dotProduct y' ((A - A').mulVec xm) = dotProduct b y' - dotProduct (A'.vecMul y') xm := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hBm.2.2.1.1, dotProduct_comm y' b,
        dotProduct_mulVec_eq_vecMul_dotProduct]
    have h2 : dotProduct y' (b' - b) = dotProduct b' y' - dotProduct b y' := by
      rw [dotProduct_sub, dotProduct_comm y' b', dotProduct_comm y' b]
    have h3 : dotProduct xm (c' - c) = dotProduct c' xm - dotProduct c xm := by
      rw [dotProduct_sub, dotProduct_comm xm c', dotProduct_comm xm c]
    have h4 : dotProduct (A'.vecMul y' - c') xm = dotProduct (A'.vecMul y') xm - dotProduct c' xm :=
      sub_dotProduct _ _ _
    linarith
  have hfin : ∀ α, 0 ≤ α → α ≤ α1 → ∃ v : ℝ, boxWorst A b c RA Rb Rc α = v := by
    intro α hα0 hαle
    have hupper : boxWorst A b c RA Rb Rc α ≤
        ((dotProduct c xm + α * (My * (vecL1 Rb + matL1 RA * vecL1 xm) + vecL1 xm * vecL1 Rc) : ℝ) : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨A', b', c', hbox, rfl⟩
      obtain ⟨_, _, x', y', hx', hy', heq', hy'bdd⟩ := hpers α hα0 hαle A' b' c' hbox
      rw [optimalValue_eq_of_primal_dual hx' hy' heq', heq']
      have hid := hid_pd A' b' c' y' hy'
      have hfo := firstOrder_le_dwVal (y := y') hBm.2.2.1.2 hbox
      have hdw_bdd : dwVal xm y' RA Rb Rc ≤ My * (vecL1 Rb + matL1 RA * vecL1 xm) + vecL1 xm * vecL1 Rc := by
        unfold dwVal
        have t1 : ∑ i, ∑ j, |y' i| * RA i j * xm j ≤ My * (matL1 RA * vecL1 xm) := by
          calc ∑ i, ∑ j, |y' i| * RA i j * xm j
              ≤ ∑ i, ∑ j, |y' i| * (|RA i j| * vecL1 xm) := Finset.sum_le_sum fun i _ =>
                  Finset.sum_le_sum fun j _ => by
                    rw [abs_of_nonneg (hR.1 i j)]
                    have hx := abs_entry_le_vecL1 xm j
                    rw [abs_of_nonneg (hBm.2.2.1.2 j)] at hx
                    have := mul_le_mul_of_nonneg_left hx (hR.1 i j)
                    have := mul_le_mul_of_nonneg_left this (abs_nonneg (y' i))
                    linarith
            _ ≤ ∑ i, ∑ j, My * (|RA i j| * vecL1 xm) := Finset.sum_le_sum fun i _ =>
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                    ((abs_entry_le_vecL1 y' i).trans hy'bdd)
                    (mul_nonneg (abs_nonneg _) (vecL1_nonneg _))
            _ = My * (matL1 RA * vecL1 xm) := by
                  simp only [matL1, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        have t2 : ∑ i, |y' i| * Rb i ≤ My * vecL1 Rb := by
          calc ∑ i, |y' i| * Rb i
              ≤ ∑ i, |y' i| * vecL1 Rb := Finset.sum_le_sum fun i _ => by
                  have := abs_entry_le_vecL1 Rb i; rw [abs_of_nonneg (hR.2.1 i)] at this
                  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
            _ = vecL1 y' * vecL1 Rb := (Finset.sum_mul _ _ _).symm
            _ ≤ My * vecL1 Rb := mul_le_mul_of_nonneg_right hy'bdd (vecL1_nonneg _)
        have t3 : ∑ j, xm j * Rc j ≤ vecL1 xm * vecL1 Rc := by
          calc ∑ j, xm j * Rc j
              ≤ ∑ j, |xm j| * vecL1 Rc := Finset.sum_le_sum fun j _ => by
                  rw [abs_of_nonneg (hBm.2.2.1.2 j)]
                  have := abs_entry_le_vecL1 Rc j; rw [abs_of_nonneg (hR.2.2 j)] at this
                  exact mul_le_mul_of_nonneg_left this (hBm.2.2.1.2 j)
            _ = vecL1 xm * vecL1 Rc := (Finset.sum_mul _ _ _).symm
        linarith
      exact_mod_cast (by nlinarith)
    have hlower : ((dotProduct c xm - α * dwVal xm ym RA Rb Rc : ℝ) : EReal) ≤
        boxWorst A b c RA Rb Rc α := by
      have hnom : InBox A b c RA Rb Rc α A b c :=
        ⟨fun i j => ⟨by linarith [mul_nonneg hα0 (hR.1 i j)], by linarith [mul_nonneg hα0 (hR.1 i j)]⟩,
         fun i => ⟨by linarith [mul_nonneg hα0 (hR.2.1 i)], by linarith [mul_nonneg hα0 (hR.2.1 i)]⟩,
         fun j => ⟨by linarith [mul_nonneg hα0 (hR.2.2 j)], by linarith [mul_nonneg hα0 (hR.2.2 j)]⟩⟩
      refine le_trans ?_ (le_sSup ⟨A, b, c, hnom, hopt_val.symm⟩)
      exact_mod_cast (by nlinarith)
    exact ⟨(boxWorst A b c RA Rb Rc α).toReal,
      (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hupper)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlower)).symm⟩
  refine ⟨Bm, xm, ym, hBm, hmaxB, ⟨α1, hα1, hfin⟩, fun ε hε => ?_⟩
  by_contra hnot
  push_neg at hnot
  have hseq : ∀ k : ℕ, ∃ (α : ℝ) (y : Fin m → ℝ),
      0 < α ∧ α ≤ min α1 (1 / (k + 1 : ℝ)) ∧ vecL1 y ≤ My ∧
      (∀ j, dotProduct (fun i => A i j) y ≤ c j + α * (matL1 RA * My + vecL1 Rc)) ∧
      dotProduct c xm - α * (vecL1 Rb * My + matL1 RA * My * vecL1 xm + vecL1 Rc * vecL1 xm) ≤
        dotProduct b y ∧
      dwVal xm ym RA Rb Rc + ε / 2 ≤ dwVal xm y RA Rb Rc := by
    intro k
    set δ := min α1 (1 / (k + 1 : ℝ))
    have hδ : 0 < δ := lt_min hα1 (by positivity)
    obtain ⟨α, hα_pos, hα_le, hquot⟩ := hnot δ hδ
    have hα_1 : α ≤ α1 := hα_le.trans (min_le_left _ _)
    obtain ⟨w, hw⟩ := hfin α hα_pos.le hα_1
    rw [hw, hopt_val, EReal.toReal_coe, EReal.toReal_coe] at hquot
    have hlt_bw : ((dotProduct c xm + α * (dwVal xm ym RA Rb Rc + ε / 2) : ℝ) : EReal) <
        boxWorst A b c RA Rb Rc α := by
      rw [hw]; exact_mod_cast (by have := (lt_div_iff₀ hα_pos).mp hquot; nlinarith)
    obtain ⟨_, ⟨A', b', c', hbox, rfl⟩, hv_gt⟩ := lt_sSup_iff.mp hlt_bw
    obtain ⟨_, _, x', y', hx', hy', heq', hy'bdd⟩ := hpers α hα_pos.le hα_1 A' b' c' hbox
    rw [optimalValue_eq_of_primal_dual hx' hy' heq', heq'] at hv_gt
    have hv_gt' : dotProduct c xm + α * (dwVal xm ym RA Rb Rc + ε / 2) < dotProduct b' y' := by
      exact_mod_cast hv_gt
    have hdw_ge : dwVal xm ym RA Rb Rc + ε / 2 ≤ dwVal xm y' RA Rb Rc := by
      have hid := hid_pd A' b' c' y' hy'
      have hfo := firstOrder_le_dwVal (y := y') hBm.2.2.1.2 hbox
      nlinarith
    refine ⟨α, y', hα_pos, hα_le, hy'bdd, fun j => ?_, ?_, hdw_ge⟩
    · have h1 : |dotProduct (fun i => A i j - A' i j) y'| ≤ α * matL1 RA * My := by
        calc _ ≤ vecL1 (fun i => A i j - A' i j) * vecL1 y' := abs_dotProduct_le_vecL1 _ _
          _ ≤ (α * matL1 RA) * My := mul_le_mul (by
              calc ∑ i, |A i j - A' i j|
                  ≤ ∑ i, α * RA i j := Finset.sum_le_sum fun i _ =>
                      abs_le.mpr ⟨by linarith [(hbox.1 i j).2], by linarith [(hbox.1 i j).1]⟩
                _ = α * ∑ i, RA i j := (Finset.mul_sum _ _ _).symm
                _ ≤ α * matL1 RA := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
                      have := Finset.single_le_sum (fun j' _ => abs_nonneg (RA i j')) (Finset.mem_univ j)
                      rwa [abs_of_nonneg (hR.1 i j)] at this) hα_pos.le)
              hy'bdd (vecL1_nonneg _) (mul_nonneg hα_pos.le (matL1_nonneg _))
          _ = α * matL1 RA * My := by ring
      have h2 : c' j - c j ≤ α * vecL1 Rc := by
        have := abs_entry_le_vecL1 Rc j; rw [abs_of_nonneg (hR.2.2 j)] at this
        nlinarith [(hbox.2.2 j).2]
      have h3 : dotProduct (fun i => A i j) y' - dotProduct (fun i => A' i j) y' =
          dotProduct (fun i => A i j - A' i j) y' := by
        simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
      linarith [(abs_le.mp h1).2, hy' j]
    · have hdiff : dotProduct b' y' - dotProduct b y' ≤ α * vecL1 Rb * My := by
        have heq_b : dotProduct b' y' - dotProduct b y' = dotProduct (b' - b) y' :=
          (sub_dotProduct _ _ _).symm
        rw [heq_b]
        calc dotProduct (b' - b) y'
            ≤ vecL1 (b' - b) * vecL1 y' := (le_abs_self _).trans (abs_dotProduct_le_vecL1 _ _)
          _ ≤ (α * vecL1 Rb) * My := mul_le_mul (by
              simp only [vecL1, Pi.sub_apply, Finset.mul_sum]
              exact Finset.sum_le_sum fun i _ => by
                rw [abs_of_nonneg (hR.2.1 i)]
                exact abs_le.mpr ⟨by linarith [(hbox.2.1 i).1], by linarith [(hbox.2.1 i).2]⟩)
              hy'bdd (vecL1_nonneg _) (mul_nonneg hα_pos.le (vecL1_nonneg _))
          _ = α * vecL1 Rb * My := by ring
      have hextra : 0 ≤ α * (matL1 RA * My * vecL1 xm + vecL1 Rc * vecL1 xm) := by
        have := matL1_nonneg RA; have := vecL1_nonneg xm; have := vecL1_nonneg Rc; positivity
      nlinarith
  choose αs ys hαs_pos hαs_le hys_bdd hys_df hys_by hys_dw using hseq
  have hmemK : ∀ k, ys k ∈ Set.pi Set.univ (fun _ : Fin m => Set.Icc (-My) My) :=
    fun k i _ => abs_le.mp ((abs_entry_le_vecL1 (ys k) i).trans (hys_bdd k))
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (-My) My)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨yL, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmemK
  have hα_tend : Tendsto (fun k => αs (φ k)) atTop (nhds 0) :=
    squeeze_zero (fun k => (hαs_pos _).le) (fun k => (hαs_le _).trans (min_le_right _ _))
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have hcoord : ∀ i : Fin m, Tendsto (fun k => ys (φ k) i) atTop (nhds (yL i)) :=
    fun i => (tendsto_pi_nhds.mp hφ_tend) i
  have hyL_df : yL ∈ dualFeasible A c := fun j =>
    le_of_tendsto_of_tendsto
      (tendsto_finset_sum _ fun i _ => (hcoord i).const_mul _)
      (by simpa using tendsto_const_nhds.add (hα_tend.mul_const _))
      (Eventually.of_forall fun k => hys_df (φ k) j)
  have hyL_opt : dotProduct c xm ≤ dotProduct b yL :=
    le_of_tendsto_of_tendsto
      (by simpa using tendsto_const_nhds.sub (hα_tend.mul_const _))
      (tendsto_finset_sum _ fun i _ => (hcoord i).const_mul _)
      (Eventually.of_forall fun k => hys_by (φ k))
  have hyL_eq : dotProduct c xm = dotProduct b yL :=
    le_antisymm hyL_opt (weak_duality hBm.2.2.1 hyL_df)
  have hdw_tend : Tendsto (fun k => dwVal xm (ys (φ k)) RA Rb Rc) atTop
      (nhds (dwVal xm yL RA Rb Rc)) := by
    unfold dwVal
    exact (Tendsto.add (tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (((hcoord i).abs.mul_const _).mul_const _))
      (tendsto_finset_sum _ fun i _ => (hcoord i).abs.mul_const _)).add tendsto_const_nhds
  have hdw_ge : dwVal xm ym RA Rb Rc + ε / 2 ≤ dwVal xm yL RA Rb Rc :=
    ge_of_tendsto hdw_tend (Eventually.of_forall fun k => hys_dw (φ k))
  have hdw_le := hmaxAll xm hBm.2.2.1 yL hyL_df hyL_eq
  linarith

lemma remark_part7b :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (Rc : Fin n → ℝ), (∀ j, 0 ≤ Rc j) → IsRegular A b c →
      ∃ (B : Finset (Fin n)) (x : Fin n → ℝ) (y : Fin m → ℝ),
        IsOptBasis A b c B x y ∧
        (∀ B' x' y', IsOptBasis A b c B' x' y' →
          dwVal x' y' 0 0 Rc ≤ dwVal x y 0 0 Rc) ∧
        (∀ x' ∈ feasible A b, ((dotProduct c x' : ℝ) : EReal) = optimalValue A b c →
          dotProduct x' Rc ≤ dwVal x y 0 0 Rc) := by
  intro m n A b c Rc hRc hreg
  have hR : NonnegRadii (0 : Matrix (Fin m) (Fin n) ℝ) 0 Rc :=
    ⟨fun _ _ => le_rfl, fun _ => le_rfl, hRc⟩
  obtain ⟨B, x, y, hB, hmaxB, hmaxAll⟩ := dwVal_le_max_optBasis hR hreg
  obtain ⟨heq, hval⟩ := optimalValue_eq_of_isOptBasis hB
  refine ⟨B, x, y, hB, hmaxB, fun x' hx' hopt' => ?_⟩
  have heq' : dotProduct c x' = dotProduct b y := by
    have : ((dotProduct c x' : ℝ) : EReal) = ((dotProduct c x : ℝ) : EReal) := hopt'.trans hval
    exact (by exact_mod_cast this : dotProduct c x' = dotProduct c x).trans heq
  simpa [dwVal, dotProduct] using hmaxAll x' hx' y hB.2.2.2.2.1 heq'

/-! ## Section 6: Explicit `3 × 5` regular counterexample refuting `propDwAttain` (5) -/

private lemma vec3_eq {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma fin5_all {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ j : Fin 5, P j := by
  intro j; fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma v5_0 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 0 = a := rfl
private lemma v5_1 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 1 = b := rfl
private lemma v5_2 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 2 = c := rfl
private lemma v5_3 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 3 = d := rfl
private lemma v5_4 (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 4 = e := rfl
private lemma v3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma v3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma v3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma ceA_mulVec_0 (x : Fin 5 → ℝ) :
    ceA.mulVec x 0 = x 0 + x 1 + x 2 + 2 * x 3 - 5 * x 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, ceA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ceA_mulVec_1 (x : Fin 5 → ℝ) :
    ceA.mulVec x 1 = -x 2 + x 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, ceA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ceA_mulVec_2 (x : Fin 5 → ℝ) :
    ceA.mulVec x 2 = x 3 - x 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, ceA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ceA_dp_0 (y : Fin 3 → ℝ) : dotProduct (fun i => ceA i 0) y = y 0 := by
  simp only [dotProduct, Fin.sum_univ_three, ceA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ceA_dp_1 (y : Fin 3 → ℝ) : dotProduct (fun i => ceA i 1) y = y 0 := by
  simp only [dotProduct, Fin.sum_univ_three, ceA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ceA_dp_2 (y : Fin 3 → ℝ) : dotProduct (fun i => ceA i 2) y = y 0 - y 1 := by
  simp only [dotProduct, Fin.sum_univ_three, ceA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ceA_dp_3 (y : Fin 3 → ℝ) : dotProduct (fun i => ceA i 3) y = 2 * y 0 + y 2 := by
  simp only [dotProduct, Fin.sum_univ_three, ceA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ceA_dp_4 (y : Fin 3 → ℝ) : dotProduct (fun i => ceA i 4) y = -5 * y 0 + y 1 - y 2 := by
  simp only [dotProduct, Fin.sum_univ_three, ceA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertA_mulVec_0 (s : Fin 3 → Bool) (α : ℝ) (x : Fin 5 → ℝ) :
    (pertA ceA ceRA s α).mulVec x 0 =
      (1 - 2 * α * signVec s 0) * x 0 + x 1 + x 2 +
      (2 - 2 * α * signVec s 0) * x 3 + (-5 - α * signVec s 0) * x 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, pertA, ceA, ceRA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertA_mulVec_1 (s : Fin 3 → Bool) (α : ℝ) (x : Fin 5 → ℝ) :
    (pertA ceA ceRA s α).mulVec x 1 =
      (-1 - 2 * α * signVec s 1) * x 2 + (-α * signVec s 1) * x 3 +
      (1 - 2 * α * signVec s 1) * x 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, pertA, ceA, ceRA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertA_mulVec_2 (s : Fin 3 → Bool) (α : ℝ) (x : Fin 5 → ℝ) :
    (pertA ceA ceRA s α).mulVec x 2 =
      (-2 * α * signVec s 2) * x 1 + (-α * signVec s 2) * x 2 + x 3 +
      (-1 - α * signVec s 2) * x 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, pertA, ceA, ceRA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertA_dp_0 (s : Fin 3 → Bool) (α : ℝ) (y : Fin 3 → ℝ) :
    dotProduct (fun i => pertA ceA ceRA s α i 0) y = (1 - 2 * α * signVec s 0) * y 0 := by
  simp only [dotProduct, Fin.sum_univ_three, pertA, ceA, ceRA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertA_dp_1 (s : Fin 3 → Bool) (α : ℝ) (y : Fin 3 → ℝ) :
    dotProduct (fun i => pertA ceA ceRA s α i 1) y = y 0 + (-2 * α * signVec s 2) * y 2 := by
  simp only [dotProduct, Fin.sum_univ_three, pertA, ceA, ceRA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertA_dp_2 (s : Fin 3 → Bool) (α : ℝ) (y : Fin 3 → ℝ) :
    dotProduct (fun i => pertA ceA ceRA s α i 2) y =
      y 0 + (-1 - 2 * α * signVec s 1) * y 1 + (-α * signVec s 2) * y 2 := by
  simp only [dotProduct, Fin.sum_univ_three, pertA, ceA, ceRA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertA_dp_3 (s : Fin 3 → Bool) (α : ℝ) (y : Fin 3 → ℝ) :
    dotProduct (fun i => pertA ceA ceRA s α i 3) y =
      (2 - 2 * α * signVec s 0) * y 0 + (-α * signVec s 1) * y 1 + y 2 := by
  simp only [dotProduct, Fin.sum_univ_three, pertA, ceA, ceRA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertA_dp_4 (s : Fin 3 → Bool) (α : ℝ) (y : Fin 3 → ℝ) :
    dotProduct (fun i => pertA ceA ceRA s α i 4) y =
      (-5 - α * signVec s 0) * y 0 + (1 - 2 * α * signVec s 1) * y 1 +
      (-1 - α * signVec s 2) * y 2 := by
  simp only [dotProduct, Fin.sum_univ_three, pertA, ceA, ceRA, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_pertB_0 (s : Fin 3 → Bool) (α : ℝ) : pertB ceB ceRb s α 0 = 1 := by
  simp only [pertB, ceB, ceRb, Matrix.cons_val_zero]; ring

private lemma ce_pertB_1 (s : Fin 3 → Bool) (α : ℝ) : pertB ceB ceRb s α 1 = 2 * α * signVec s 1 := by
  simp only [pertB, ceB, ceRb, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private lemma ce_pertB_2 (s : Fin 3 → Bool) (α : ℝ) : pertB ceB ceRb s α 2 = α * signVec s 2 := by
  simp only [pertB, ceB, ceRb, Matrix.cons_val]; ring

private lemma ce_pertC_0 (α : ℝ) : pertC ceC ceRc α 0 = 1 + 2 * α := by
  change (1 : ℝ) + α * 2 = 1 + 2 * α; ring
private lemma ce_pertC_1 (α : ℝ) : pertC ceC ceRc α 1 = 1 + α := by
  change (1 : ℝ) + α * 1 = 1 + α; ring
private lemma ce_pertC_2 (α : ℝ) : pertC ceC ceRc α 2 = 3 := by
  change (3 : ℝ) + α * 0 = 3; ring
private lemma ce_pertC_3 (α : ℝ) : pertC ceC ceRc α 3 = 1 + 2 * α := by
  change (1 : ℝ) + α * 2 = 1 + 2 * α; ring
private lemma ce_pertC_4 (α : ℝ) : pertC ceC ceRc α 4 = 3 := by
  change (3 : ℝ) + α * 0 = 3; ring

private lemma ce_pertC_dp (α : ℝ) (x : Fin 5 → ℝ) :
    dotProduct (pertC ceC ceRc α) x =
      (1 + 2 * α) * x 0 + (1 + α) * x 1 + 3 * x 2 + (1 + 2 * α) * x 3 + 3 * x 4 := by
  simp only [dotProduct, Fin.sum_univ_five, pertC, ceC, ceRc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ce_dwVal (x : Fin 5 → ℝ) (y : Fin 3 → ℝ) :
    dwVal x y ceRA ceRb ceRc =
      |y 0| * (2 * x 0 + 2 * x 3 + x 4) +
      |y 1| * (2 * x 2 + x 3 + 2 * x 4) +
      |y 2| * (2 * x 1 + x 2 + x 4) +
      (|y 1| * 2 + |y 2|) +
      (x 0 * 2 + x 1 + x 3 * 2) := by
  simp only [dwVal, Fin.sum_univ_three, Fin.sum_univ_five, ceRA, ceRb, ceRc, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma ceB_val : ceB 0 = 1 ∧ ceB 1 = 0 ∧ ceB 2 = 0 := ⟨rfl, rfl, rfl⟩
private lemma ceC_val : ceC 0 = 1 ∧ ceC 1 = 1 ∧ ceC 2 = 3 ∧ ceC 3 = 1 ∧ ceC 4 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma ce_nonneg : NonnegRadii ceRA ceRb ceRc := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ceRA] <;> norm_num
  · fin_cases i <;> simp [ceRb] <;> norm_num
  · fin_cases j <;> simp [ceRc] <;> norm_num

lemma ce_regular : IsRegular ceA ceB ceC := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have h0 : y 0 = 0 := by
      have h := congrFun hy 0
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, ceA, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h
    have h1 : y 1 = 0 := by
      have h := congrFun hy 2
      have h' : y 0 - y 1 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, ceA, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_eq_add_neg] using h
      linarith
    have h2 : y 2 = 0 := by
      have h := congrFun hy 3
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, ceA, h0, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h
    exact vec3_eq h0 h1 h2
  · refine ⟨![2, 1, 1, 1, 1], ?_,
      fin5_all
        (by rw [v5_0]; norm_num) (by rw [v5_1]; norm_num) (by rw [v5_2]; norm_num)
        (by rw [v5_3]; norm_num) (by rw [v5_4]; norm_num)⟩
    exact vec3_eq
      (by rw [ceA_mulVec_0, v5_0, v5_1, v5_2, v5_3, v5_4, ceB_val.1]; norm_num)
      (by rw [ceA_mulVec_1, v5_2, v5_4, ceB_val.2.1]; norm_num)
      (by rw [ceA_mulVec_2, v5_3, v5_4, ceB_val.2.2]; norm_num)
  · refine ⟨0, fun j => ?_⟩
    fin_cases j <;> simp [dotProduct, ceC] <;> norm_num

lemma ce_optVal : optimalValue ceA ceB ceC = ((1 : ℝ) : EReal) := by
  have h := optimalValue_eq_of_primal_dual (A := ceA) (b := ceB) (c := ceC)
    (x := ![1, 0, 0, 0, 0]) (y := ![1, -2, -1])
    ⟨vec3_eq
        (by rw [ceA_mulVec_0, v5_0, v5_1, v5_2, v5_3, v5_4, ceB_val.1]; norm_num)
        (by rw [ceA_mulVec_1, v5_2, v5_4, ceB_val.2.1]; norm_num)
        (by rw [ceA_mulVec_2, v5_3, v5_4, ceB_val.2.2]; norm_num),
     fin5_all
       (by rw [v5_0]; norm_num) (by rw [v5_1]) (by rw [v5_2])
       (by rw [v5_3]) (by rw [v5_4])⟩
    (fin5_all
      (by rw [ceA_dp_0, v3_0, ceC_val.1])
      (by rw [ceA_dp_1, v3_0, ceC_val.2.1])
      (by rw [ceA_dp_2, v3_0, v3_1, ceC_val.2.2.1]; norm_num)
      (by rw [ceA_dp_3, v3_0, v3_2, ceC_val.2.2.2.1]; norm_num)
      (by rw [ceA_dp_4, v3_0, v3_1, v3_2, ceC_val.2.2.2.2]; norm_num))
    (by simp [dotProduct, Fin.sum_univ_five, Fin.sum_univ_three, ceB, ceC])
  simpa [dotProduct, Fin.sum_univ_five, ceC] using h

lemma ce_nonbasic_witness :
    ∃ x y, x ∈ feasible ceA ceB ∧ y ∈ dualFeasible ceA ceC ∧
      dotProduct ceC x = 1 ∧ dotProduct ceB y = 1 ∧
      dwVal x y ceRA ceRb ceRc = 37 / 2 := by
  refine ⟨![1 / 2, 1 / 2, 0, 0, 0], ![1, 13 / 2, -3 / 2],
    ⟨vec3_eq
        (by rw [ceA_mulVec_0, v5_0, v5_1, v5_2, v5_3, v5_4, ceB_val.1]; norm_num)
        (by rw [ceA_mulVec_1, v5_2, v5_4, ceB_val.2.1]; norm_num)
        (by rw [ceA_mulVec_2, v5_3, v5_4, ceB_val.2.2]; norm_num),
     fin5_all
       (by rw [v5_0]; norm_num) (by rw [v5_1]; norm_num) (by rw [v5_2])
       (by rw [v5_3]) (by rw [v5_4])⟩,
    fin5_all
      (by rw [ceA_dp_0, v3_0, ceC_val.1])
      (by rw [ceA_dp_1, v3_0, ceC_val.2.1])
      (by rw [ceA_dp_2, v3_0, v3_1, ceC_val.2.2.1]; norm_num)
      (by rw [ceA_dp_3, v3_0, v3_2, ceC_val.2.2.2.1]; norm_num)
      (by rw [ceA_dp_4, v3_0, v3_1, v3_2, ceC_val.2.2.2.2]; norm_num),
    by simp [dotProduct, Fin.sum_univ_five, ceC]; norm_num,
    by simp [dotProduct, Fin.sum_univ_three, ceB],
    by rw [ce_dwVal, v5_0, v5_1, v5_2, v5_3, v5_4, v3_0, v3_1, v3_2]; norm_num⟩

/-- Every optimal basis of `(ceA, ceB, ceC)` has integer `x ∈ {e0, e1}` and integer
`y ∈ {(1, -2, -1), (1, -2, -10), (1, 7, -1)}`. -/
lemma ce_optBasis_int {B : Finset (Fin 5)} {x : Fin 5 → ℝ} {y : Fin 3 → ℝ}
    (hB : IsOptBasis ceA ceB ceC B x y) :
    (∀ j : Fin 5, ∃ z : ℤ, x j = z) ∧ (∀ i : Fin 3, ∃ z : ℤ, y i = z) := by
  have hcard : B.card = 3 := hB.1
  have hx := hB.2.2.1
  have hxz := hB.2.2.2.1
  have hyB := hB.2.2.2.2.2
  have hopt_x : dotProduct ceC x = 1 := by
    have hv := (optimalValue_eq_of_isOptBasis hB).2.symm.trans ce_optVal
    exact_mod_cast hv
  have hopt_y : dotProduct ceB y = 1 := by
    rw [← (optimalValue_eq_of_isOptBasis hB).1, hopt_x]
  have hy0 : y 0 = 1 := by simpa [dotProduct, Fin.sum_univ_three, ceB] using hopt_y
  have hx_eq0 : x 0 + x 1 + x 2 + 2 * x 3 - 5 * x 4 = 1 := by
    have h := congrFun hx.1 0
    rw [ceA_mulVec_0] at h; simpa [ceB] using h
  have hx_eq1 : -x 2 + x 4 = 0 := by
    have h := congrFun hx.1 1
    rw [ceA_mulVec_1] at h; simpa [ceB] using h
  have hx_eq2 : x 3 - x 4 = 0 := by
    have h := congrFun hx.1 2
    rw [ceA_mulVec_2] at h; simpa [ceB] using h
  have hcx : x 0 + x 1 + 3 * x 2 + x 3 + 3 * x 4 = 1 := by
    simpa [dotProduct, Fin.sum_univ_five, ceC] using hopt_x
  have hx2 : x 2 = 0 := by linarith [hx.2 2, hx.2 3, hx.2 4]
  have hx3 : x 3 = 0 := by linarith
  have hx4 : x 4 = 0 := by linarith
  have hx01 : x 0 + x 1 = 1 := by linarith
  have hnot_both : ¬ ((0 : Fin 5) ∈ B ∧ (1 : Fin 5) ∈ B) := by
    rintro ⟨h0B, h1B⟩
    have heq : (fun i : Fin 3 => ceA i 0) = (fun i : Fin 3 => ceA i 1) := by
      ext i; fin_cases i <;> simp [ceA]
    have hsub : (⟨0, h0B⟩ : B) = ⟨1, h1B⟩ := hB.2.1.injective heq
    have h01 : (0 : Fin 5) = 1 := congrArg Subtype.val hsub
    exact absurd h01 (by decide)
  have hx_int : ∀ j : Fin 5, ∃ z : ℤ, x j = z := by
    intro j
    by_cases h0B : (0 : Fin 5) ∈ B
    · have h1not : (1 : Fin 5) ∉ B := fun h1B => hnot_both ⟨h0B, h1B⟩
      have hx1 : x 1 = 0 := hxz 1 h1not
      have hx0 : x 0 = 1 := by linarith
      fin_cases j
      · exact ⟨1, by simpa using hx0⟩
      · exact ⟨0, by simpa using hx1⟩
      · exact ⟨0, by simpa using hx2⟩
      · exact ⟨0, by simpa using hx3⟩
      · exact ⟨0, by simpa using hx4⟩
    · have hx0 : x 0 = 0 := hxz 0 h0B
      have hx1 : x 1 = 1 := by linarith
      fin_cases j
      · exact ⟨0, by simpa using hx0⟩
      · exact ⟨1, by simpa using hx1⟩
      · exact ⟨0, by simpa using hx2⟩
      · exact ⟨0, by simpa using hx3⟩
      · exact ⟨0, by simpa using hx4⟩
  have htwo_234 : ((2 : Fin 5) ∈ B ∧ (3 : Fin 5) ∈ B) ∨
      ((2 : Fin 5) ∈ B ∧ (4 : Fin 5) ∈ B) ∨ ((3 : Fin 5) ∈ B ∧ (4 : Fin 5) ∈ B) := by
    by_contra hnone
    push_neg at hnone
    have hc1 : (B ∩ {0, 1}).card ≤ 1 := by
      by_cases h0 : (0 : Fin 5) ∈ B
      · have h1 : (1 : Fin 5) ∉ B := fun h => hnot_both ⟨h0, h⟩
        have : B ∩ {0, 1} = {0} := by ext j; fin_cases j <;> simp [h0, h1]
        simp [this]
      · have : B ∩ {0, 1} ⊆ {1} := fun j hj => by
          have hj1 := (Finset.mem_inter.mp hj).2
          have hj0 := (Finset.mem_inter.mp hj).1
          fin_cases j <;> simp_all
        exact (Finset.card_le_card this).trans (by simp)
    have hc2 : (B ∩ {2, 3, 4}).card ≤ 1 := by
      by_cases h2 : (2 : Fin 5) ∈ B
      · have h3 : (3 : Fin 5) ∉ B := hnone.1 h2
        have h4 : (4 : Fin 5) ∉ B := hnone.2.1 h2
        have : B ∩ {2, 3, 4} = {2} := by ext j; fin_cases j <;> simp [h2, h3, h4]
        simp [this]
      · by_cases h3 : (3 : Fin 5) ∈ B
        · have h4 : (4 : Fin 5) ∉ B := hnone.2.2 h3
          have : B ∩ {2, 3, 4} = {3} := by ext j; fin_cases j <;> simp [h2, h3, h4]
          simp [this]
        · have : B ∩ {2, 3, 4} ⊆ {4} := fun j hj => by
            have hj1 := (Finset.mem_inter.mp hj).2
            have hj0 := (Finset.mem_inter.mp hj).1
            fin_cases j <;> simp_all
          exact (Finset.card_le_card this).trans (by simp)
    have hsplit : B = (B ∩ {0, 1}) ∪ (B ∩ {2, 3, 4}) := by
      ext j; fin_cases j <;> simp
    have : B.card ≤ 2 := by
      calc B.card = ((B ∩ {0, 1}) ∪ (B ∩ {2, 3, 4})).card := by rw [← hsplit]
        _ ≤ (B ∩ {0, 1}).card + (B ∩ {2, 3, 4}).card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    omega
  have hy_int : ∀ i : Fin 3, ∃ z : ℤ, y i = z := by
    have ht2 : (2 : Fin 5) ∈ B → y 1 = -2 := fun h2 => by
      have h := hyB 2 h2; rw [ceA_dp_2, hy0, ceC_val.2.2.1] at h; linarith
    have ht3 : (3 : Fin 5) ∈ B → y 2 = -1 := fun h3 => by
      have h := hyB 3 h3; rw [ceA_dp_3, hy0, ceC_val.2.2.2.1] at h; linarith
    have ht4 : (4 : Fin 5) ∈ B → y 1 - y 2 = 8 := fun h4 => by
      have h := hyB 4 h4; rw [ceA_dp_4, hy0, ceC_val.2.2.2.2] at h; linarith
    rcases htwo_234 with ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩
    · intro i; fin_cases i
      · exact ⟨1, by simpa using hy0⟩
      · exact ⟨-2, by simpa using ht2 h2⟩
      · exact ⟨-1, by simpa using ht3 h3⟩
    · have hy1 := ht2 h2; have hy2 : y 2 = -10 := by linarith [ht4 h4]
      intro i; fin_cases i
      · exact ⟨1, by simpa using hy0⟩
      · exact ⟨-2, by simpa using hy1⟩
      · exact ⟨-10, by simpa using hy2⟩
    · have hy2 := ht3 h3; have hy1 : y 1 = 7 := by linarith [ht4 h4]
      intro i; fin_cases i
      · exact ⟨1, by simpa using hy0⟩
      · exact ⟨7, by simpa using hy1⟩
      · exact ⟨-1, by simpa using hy2⟩
  exact ⟨hx_int, hy_int⟩

lemma ce_no_basis_eq_37_2 :
    ∀ B1 x1 y1 B2 x2 y2, IsOptBasis ceA ceB ceC B1 x1 y1 → IsOptBasis ceA ceB ceC B2 x2 y2 →
      dwVal x1 y2 ceRA ceRb ceRc ≠ 37 / 2 := by
  intro B1 x1 y1 B2 x2 y2 h1 h2 heq
  obtain ⟨hx_int, _⟩ := ce_optBasis_int h1
  obtain ⟨_, hy_int⟩ := ce_optBasis_int h2
  choose zx hzx using hx_int
  choose zy hzy using hy_int
  let z : ℤ :=
    |zy 0| * (2 * zx 0 + 2 * zx 3 + zx 4) +
    |zy 1| * (2 * zx 2 + zx 3 + 2 * zx 4) +
    |zy 2| * (2 * zx 1 + zx 2 + zx 4) +
    (|zy 1| * 2 + |zy 2|) +
    (zx 0 * 2 + zx 1 + zx 3 * 2)
  have hz : dwVal x1 y2 ceRA ceRb ceRc = (z : ℝ) := by
    rw [ce_dwVal]
    simp only [hzx, hzy, z]
    push_cast
    ring
  rw [hz] at heq
  have : (2 * z : ℤ) = 37 := by
    have : ((2 * z : ℤ) : ℝ) = (37 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma ce_cert_dual {α : ℝ} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20) :
    let sstar : Fin 3 → Bool := ![true, true, false]
    ∃ ystar : Fin 3 → ℝ,
      ystar ∈ dualFeasible (pertA ceA ceRA sstar α) (pertC ceC ceRc α) ∧
      1 + α * (37 / 2) - 200 * α ^ 2 ≤ dotProduct (pertB ceB ceRb sstar α) ystar := by
  have hds_pos : 0 < 1 - 2 * α := by linarith
  have hds_ne : 1 - 2 * α ≠ 0 := hds_pos.ne'
  have hpos2 : 0 < 2 * (1 - 2 * α) ^ 2 := by positivity
  have hsq_nn : 0 ≤ α ^ 2 := sq_nonneg α
  let sstar : Fin 3 → Bool := ![true, true, false]
  have hs0 : signVec sstar 0 = 1 := rfl
  have hs1 : signVec sstar 1 = 1 := rfl
  have hs2 : signVec sstar 2 = -1 := rfl
  refine ⟨![(1 + 2 * α) / (1 - 2 * α),
      (13 + 11 * α + 6 * α ^ 2) / (2 * (1 - 2 * α) ^ 2),
      -(3 - 4 * α - 4 * α ^ 2) / (2 * (1 - 2 * α) ^ 2)], ?_, ?_⟩
  · refine fin5_all ?_ ?_ ?_ ?_ ?_
    · rw [ce_pertA_dp_0, hs0, v3_0, ce_pertC_0]
      have : (1 - 2 * α * 1) * ((1 + 2 * α) / (1 - 2 * α)) = 1 + 2 * α := by
        field_simp [hds_ne]
      linarith
    · rw [ce_pertA_dp_1, hs2, v3_0, v3_2, ce_pertC_1]
      have : (1 + 2 * α) / (1 - 2 * α) +
          (-2 * α * -1) * (-(3 - 4 * α - 4 * α ^ 2) / (2 * (1 - 2 * α) ^ 2)) = 1 + α := by
        field_simp [hds_ne]; ring
      linarith
    · rw [ce_pertA_dp_2, hs1, hs2, v3_0, v3_1, v3_2, ce_pertC_2]
      have hdiff : 3 - ((1 + 2 * α) / (1 - 2 * α) +
          (-1 - 2 * α * 1) * ((13 + 11 * α + 6 * α ^ 2) / (2 * (1 - 2 * α) ^ 2)) +
          (-α * -1) * (-(3 - 4 * α - 4 * α ^ 2) / (2 * (1 - 2 * α) ^ 2))) =
          (17 + 16 * α + 56 * α ^ 2 + 8 * α ^ 3) / (2 * (1 - 2 * α) ^ 2) := by
        field_simp [hds_ne]; ring
      have hnn : 0 ≤ (17 + 16 * α + 56 * α ^ 2 + 8 * α ^ 3) / (2 * (1 - 2 * α) ^ 2) :=
        div_nonneg (by positivity) hpos2.le
      linarith
    · rw [ce_pertA_dp_3, hs0, hs1, v3_0, v3_1, v3_2, ce_pertC_3]
      have hdiff : (1 + 2 * α) -
          ((2 - 2 * α * 1) * ((1 + 2 * α) / (1 - 2 * α)) +
          (-α * 1) * ((13 + 11 * α + 6 * α ^ 2) / (2 * (1 - 2 * α) ^ 2)) +
          (-(3 - 4 * α - 4 * α ^ 2) / (2 * (1 - 2 * α) ^ 2))) =
          (1 + 9 * α + 15 * α ^ 2 + 6 * α ^ 3) / (2 * (1 - 2 * α) ^ 2) := by
        field_simp [hds_ne]; ring
      have hnn : 0 ≤ (1 + 9 * α + 15 * α ^ 2 + 6 * α ^ 3) / (2 * (1 - 2 * α) ^ 2) :=
        div_nonneg (by positivity) hpos2.le
      linarith
    · rw [ce_pertA_dp_4, hs0, hs1, hs2, v3_0, v3_1, v3_2, ce_pertC_4]
      have : (-5 - α * 1) * ((1 + 2 * α) / (1 - 2 * α)) +
          (1 - 2 * α * 1) * ((13 + 11 * α + 6 * α ^ 2) / (2 * (1 - 2 * α) ^ 2)) +
          (-1 - α * -1) * (-(3 - 4 * α - 4 * α ^ 2) / (2 * (1 - 2 * α) ^ 2)) = 3 := by
        have hm : ((-5 - α * 1) * ((1 + 2 * α) / (1 - 2 * α)) +
            (1 - 2 * α * 1) * ((13 + 11 * α + 6 * α ^ 2) / (2 * (1 - 2 * α) ^ 2)) +
            (-1 - α * -1) * (-(3 - 4 * α - 4 * α ^ 2) / (2 * (1 - 2 * α) ^ 2))) *
            (2 * (1 - 2 * α) ^ 2) = 3 * (2 * (1 - 2 * α) ^ 2) := by
          rw [add_mul, add_mul, mul_assoc (-5 - α * 1), mul_assoc (1 - 2 * α * 1), mul_assoc (-1 - α * -1),
            show (1 + 2 * α) / (1 - 2 * α) * (2 * (1 - 2 * α) ^ 2) =
              2 * (1 + 2 * α) * (1 - 2 * α) by
              calc (1 + 2 * α) / (1 - 2 * α) * (2 * (1 - 2 * α) ^ 2)
                  = ((1 + 2 * α) / (1 - 2 * α) * (1 - 2 * α)) * (2 * (1 - 2 * α)) := by ring
                _ = (1 + 2 * α) * (2 * (1 - 2 * α)) := by rw [div_mul_cancel₀ _ hds_ne]
                _ = 2 * (1 + 2 * α) * (1 - 2 * α) := by ring,
            div_mul_cancel₀ _ hpos2.ne',
            div_mul_cancel₀ _ hpos2.ne']
          ring
        exact mul_right_cancel₀ hpos2.ne' hm
      linarith
  · have hby_eq : dotProduct (pertB ceB ceRb sstar α)
        ![(1 + 2 * α) / (1 - 2 * α),
          (13 + 11 * α + 6 * α ^ 2) / (2 * (1 - 2 * α) ^ 2),
          -(3 - 4 * α - 4 * α ^ 2) / (2 * (1 - 2 * α) ^ 2)] =
        1 + (37 * α + 2 * α ^ 2 + 8 * α ^ 3) / (2 * (1 - 2 * α) ^ 2) := by
      simp only [dotProduct, Fin.sum_univ_three, ce_pertB_0, ce_pertB_1, ce_pertB_2,
        hs1, hs2, v3_0, v3_1, v3_2]
      field_simp [hds_ne]; ring
    rw [hby_eq]
    have hdiff : (37 * α + 2 * α ^ 2 + 8 * α ^ 3) / (2 * (1 - 2 * α) ^ 2) - α * (37 / 2) =
        α ^ 2 * (150 - 140 * α) / (2 * (1 - 2 * α) ^ 2) := by
      have hm : ((37 * α + 2 * α ^ 2 + 8 * α ^ 3) / (2 * (1 - 2 * α) ^ 2) - α * (37 / 2)) *
          (2 * (1 - 2 * α) ^ 2) =
          (α ^ 2 * (150 - 140 * α) / (2 * (1 - 2 * α) ^ 2)) * (2 * (1 - 2 * α) ^ 2) := by
        rw [sub_mul, div_mul_cancel₀ _ hpos2.ne', div_mul_cancel₀ _ hpos2.ne']
        ring
      exact mul_right_cancel₀ hpos2.ne' hm
    have hnn : 0 ≤ α ^ 2 * (150 - 140 * α) / (2 * (1 - 2 * α) ^ 2) :=
      div_nonneg (mul_nonneg hsq_nn (by linarith)) hpos2.le
    linarith

private lemma ce_cert_000 {α : ℝ} {s : Fin 3 → Bool} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20)
    (hs0 : signVec s 0 = -1) (hs1 : signVec s 1 = -1) (hs2 : signVec s 2 = -1) :
    ∃ x : Fin 5 → ℝ, x ∈ feasible (pertA ceA ceRA s α) (pertB ceB ceRb s α) ∧
      dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
  have hsq : α ^ 2 ≤ 1 / 400 := by nlinarith
  have hcube : α ^ 3 ≤ 1 / 8000 := by nlinarith
  set d := 1 - 2 * α - 8 * α ^ 2
  have hd : 0 < d := by linarith
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨![(1 - 2 * α - α ^ 2) / d, 0, (3 * α + 6 * α ^ 2) / d, 0, (α + 2 * α ^ 2) / d],
    ⟨vec3_eq
      (by rw [ce_pertA_mulVec_0, ce_pertB_0, hs0, v5_0, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_1, ce_pertB_1, hs1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_2, ce_pertB_2, hs2, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring),
     fin5_all (by rw [v5_0]; exact div_nonneg (by linarith) hd.le) (by rw [v5_1])
       (by rw [v5_2]; exact div_nonneg (by linarith [sq_nonneg α]) hd.le) (by rw [v5_3])
       (by rw [v5_4]; exact div_nonneg (by linarith [sq_nonneg α]) hd.le)⟩, ?_⟩
  rw [ce_pertC_dp, v5_0, v5_1, v5_2, v5_3, v5_4]
  have he : (1 + 2 * α) * ((1 - 2 * α - α ^ 2) / d) + (1 + α) * 0 +
      3 * ((3 * α + 6 * α ^ 2) / d) + (1 + 2 * α) * 0 + 3 * ((α + 2 * α ^ 2) / d) =
      1 + (14 * α + 27 * α ^ 2 - 2 * α ^ 3) / d := by
    field_simp [hd_ne]; dsimp only [d]; ring
  have hcmp : (14 * α + 27 * α ^ 2 - 2 * α ^ 3) / d ≤ α * (37 / 2) + 200 * α ^ 2 :=
    (div_le_iff₀ hd).mpr (by dsimp only [d]; nlinarith [sq_nonneg α])
  linarith

private lemma ce_cert_001 {α : ℝ} {s : Fin 3 → Bool} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20)
    (hs0 : signVec s 0 = -1) (hs1 : signVec s 1 = -1) (hs2 : signVec s 2 = 1) :
    ∃ x : Fin 5 → ℝ, x ∈ feasible (pertA ceA ceRA s α) (pertB ceB ceRb s α) ∧
      dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
  have hsq : α ^ 2 ≤ 1 / 400 := by nlinarith
  have hcube : α ^ 3 ≤ 1 / 8000 := by nlinarith
  set d := 1 + 2 * α - 3 * α ^ 2 - 8 * α ^ 3
  have hd : 0 < d := by linarith
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨![0, (1 - 6 * α - 4 * α ^ 2) / d, (2 * α + 11 * α ^ 2 + 8 * α ^ 3) / d,
    (3 * α - 8 * α ^ 2) / d, 0],
    ⟨vec3_eq
      (by rw [ce_pertA_mulVec_0, ce_pertB_0, hs0, v5_0, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_1, ce_pertB_1, hs1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_2, ce_pertB_2, hs2, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring),
     fin5_all (by rw [v5_0]) (by rw [v5_1]; exact div_nonneg (by linarith) hd.le)
       (by rw [v5_2]; exact div_nonneg (by linarith [sq_nonneg α, pow_nonneg hα0' 3]) hd.le)
       (by rw [v5_3]; exact div_nonneg (by nlinarith) hd.le) (by rw [v5_4])⟩, ?_⟩
  rw [ce_pertC_dp, v5_0, v5_1, v5_2, v5_3, v5_4]
  have he : (1 + 2 * α) * 0 + (1 + α) * ((1 - 6 * α - 4 * α ^ 2) / d) +
      3 * ((2 * α + 11 * α ^ 2 + 8 * α ^ 3) / d) +
      (1 + 2 * α) * ((3 * α - 8 * α ^ 2) / d) + 3 * 0 =
      1 + (2 * α + 24 * α ^ 2 + 12 * α ^ 3) / d := by
    field_simp [hd_ne]; dsimp only [d]; ring
  have hcmp : (2 * α + 24 * α ^ 2 + 12 * α ^ 3) / d ≤ α * (37 / 2) + 200 * α ^ 2 :=
    (div_le_iff₀ hd).mpr (by dsimp only [d]; nlinarith [sq_nonneg α, pow_nonneg hα0' 4])
  linarith

private lemma ce_cert_010 {α : ℝ} {s : Fin 3 → Bool} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20)
    (hs0 : signVec s 0 = -1) (hs1 : signVec s 1 = 1) (hs2 : signVec s 2 = -1) :
    ∃ x : Fin 5 → ℝ, x ∈ feasible (pertA ceA ceRA s α) (pertB ceB ceRb s α) ∧
      dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
  have hsq : α ^ 2 ≤ 1 / 400 := by nlinarith
  have hcube : α ^ 3 ≤ 1 / 8000 := by nlinarith
  set d := 1 - α - 5 * α ^ 2 + 2 * α ^ 3
  have hd : 0 < d := by linarith [pow_nonneg hα0' 3]
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨![(1 + 5 * α - 8 * α ^ 2 + α ^ 3) / d, 0, 0, (α + 2 * α ^ 2) / d,
    (2 * α + 3 * α ^ 2 - 2 * α ^ 3) / d],
    ⟨vec3_eq
      (by rw [ce_pertA_mulVec_0, ce_pertB_0, hs0, v5_0, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_1, ce_pertB_1, hs1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_2, ce_pertB_2, hs2, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring),
     fin5_all (by rw [v5_0]; exact div_nonneg (by linarith [pow_nonneg hα0' 3]) hd.le)
       (by rw [v5_1]) (by rw [v5_2])
       (by rw [v5_3]; exact div_nonneg (by linarith [sq_nonneg α]) hd.le)
       (by rw [v5_4]; exact div_nonneg (by nlinarith) hd.le)⟩, ?_⟩
  rw [ce_pertC_dp, v5_0, v5_1, v5_2, v5_3, v5_4]
  have he : (1 + 2 * α) * ((1 + 5 * α - 8 * α ^ 2 + α ^ 3) / d) + (1 + α) * 0 + 3 * 0 +
      (1 + 2 * α) * ((α + 2 * α ^ 2) / d) + 3 * ((2 * α + 3 * α ^ 2 - 2 * α ^ 3) / d) =
      1 + (15 * α + 20 * α ^ 2 - 19 * α ^ 3 + 2 * α ^ 4) / d := by
    field_simp [hd_ne]; dsimp only [d]; ring
  have hcmp : (15 * α + 20 * α ^ 2 - 19 * α ^ 3 + 2 * α ^ 4) / d ≤
      α * (37 / 2) + 200 * α ^ 2 :=
    (div_le_iff₀ hd).mpr (by dsimp only [d]; nlinarith [sq_nonneg α, pow_nonneg hα0' 4])
  linarith

private lemma ce_cert_011 {α : ℝ} {s : Fin 3 → Bool} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20)
    (hs0 : signVec s 0 = -1) (hs1 : signVec s 1 = 1) (hs2 : signVec s 2 = 1) :
    ∃ x : Fin 5 → ℝ, x ∈ feasible (pertA ceA ceRA s α) (pertB ceB ceRb s α) ∧
      dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
  have hsq : α ^ 2 ≤ 1 / 400 := by nlinarith
  have hcube : α ^ 3 ≤ 1 / 8000 := by nlinarith
  set d := 1 + α - 15 * α ^ 2 - 6 * α ^ 3
  have hd : 0 < d := by linarith
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨![0, (1 + α - 4 * α ^ 2 - α ^ 3) / d, 0,
    (5 * α + 16 * α ^ 2 - 4 * α ^ 3) / d, (2 * α + 11 * α ^ 2 + 8 * α ^ 3) / d],
    ⟨vec3_eq
      (by rw [ce_pertA_mulVec_0, ce_pertB_0, hs0, v5_0, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_1, ce_pertB_1, hs1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_2, ce_pertB_2, hs2, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring),
     fin5_all (by rw [v5_0]) (by rw [v5_1]; exact div_nonneg (by linarith) hd.le) (by rw [v5_2])
       (by rw [v5_3]; exact div_nonneg (by nlinarith) hd.le)
       (by rw [v5_4]; exact div_nonneg (by linarith [sq_nonneg α, pow_nonneg hα0' 3]) hd.le)⟩, ?_⟩
  rw [ce_pertC_dp, v5_0, v5_1, v5_2, v5_3, v5_4]
  have he : (1 + 2 * α) * 0 + (1 + α) * ((1 + α - 4 * α ^ 2 - α ^ 3) / d) + 3 * 0 +
      (1 + 2 * α) * ((5 * α + 16 * α ^ 2 - 4 * α ^ 3) / d) +
      3 * ((2 * α + 11 * α ^ 2 + 8 * α ^ 3) / d) =
      1 + (12 * α + 71 * α ^ 2 + 53 * α ^ 3 - 9 * α ^ 4) / d := by
    field_simp [hd_ne]; dsimp only [d]; ring
  have hcmp : (12 * α + 71 * α ^ 2 + 53 * α ^ 3 - 9 * α ^ 4) / d ≤
      α * (37 / 2) + 200 * α ^ 2 :=
    (div_le_iff₀ hd).mpr (by dsimp only [d]; nlinarith [sq_nonneg α, pow_nonneg hα0' 4])
  linarith

private lemma ce_cert_100 {α : ℝ} {s : Fin 3 → Bool} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20)
    (hs0 : signVec s 0 = 1) (hs1 : signVec s 1 = -1) (hs2 : signVec s 2 = -1) :
    ∃ x : Fin 5 → ℝ, x ∈ feasible (pertA ceA ceRA s α) (pertB ceB ceRb s α) ∧
      dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
  have hsq : α ^ 2 ≤ 1 / 400 := by nlinarith
  have hcube : α ^ 3 ≤ 1 / 8000 := by nlinarith
  set d := 1 - 6 * α + 8 * α ^ 2
  have hd : 0 < d := by linarith [sq_nonneg α]
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨![(1 - 2 * α + α ^ 2) / d, 0, (3 * α - 6 * α ^ 2) / d, 0, (α - 2 * α ^ 2) / d],
    ⟨vec3_eq
      (by rw [ce_pertA_mulVec_0, ce_pertB_0, hs0, v5_0, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_1, ce_pertB_1, hs1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_2, ce_pertB_2, hs2, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring),
     fin5_all (by rw [v5_0]; exact div_nonneg (by linarith [sq_nonneg α]) hd.le) (by rw [v5_1])
       (by rw [v5_2]; exact div_nonneg (by nlinarith) hd.le) (by rw [v5_3])
       (by rw [v5_4]; exact div_nonneg (by nlinarith) hd.le)⟩, ?_⟩
  rw [ce_pertC_dp, v5_0, v5_1, v5_2, v5_3, v5_4]
  have he : (1 + 2 * α) * ((1 - 2 * α + α ^ 2) / d) + (1 + α) * 0 +
      3 * ((3 * α - 6 * α ^ 2) / d) + (1 + 2 * α) * 0 + 3 * ((α - 2 * α ^ 2) / d) =
      1 + (18 * α - 35 * α ^ 2 + 2 * α ^ 3) / d := by
    field_simp [hd_ne]; dsimp only [d]; ring
  have hcmp : (18 * α - 35 * α ^ 2 + 2 * α ^ 3) / d ≤ α * (37 / 2) + 200 * α ^ 2 :=
    (div_le_iff₀ hd).mpr (by dsimp only [d]; nlinarith [sq_nonneg α, pow_nonneg hα0' 3])
  linarith

private lemma ce_cert_101 {α : ℝ} {s : Fin 3 → Bool} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20)
    (hs0 : signVec s 0 = 1) (hs1 : signVec s 1 = -1) (hs2 : signVec s 2 = 1) :
    ∃ x : Fin 5 → ℝ, x ∈ feasible (pertA ceA ceRA s α) (pertB ceB ceRb s α) ∧
      dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
  have hsq : α ^ 2 ≤ 1 / 400 := by nlinarith
  have hcube : α ^ 3 ≤ 1 / 8000 := by nlinarith
  set d := 1 + 2 * α - 11 * α ^ 2 + 8 * α ^ 3
  have hd : 0 < d := by linarith [pow_nonneg hα0' 3]
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨![0, (1 - 6 * α) / d, (2 * α + 11 * α ^ 2 - 8 * α ^ 3) / d,
    (3 * α - 8 * α ^ 2) / d, 0],
    ⟨vec3_eq
      (by rw [ce_pertA_mulVec_0, ce_pertB_0, hs0, v5_0, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_1, ce_pertB_1, hs1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_2, ce_pertB_2, hs2, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring),
     fin5_all (by rw [v5_0]) (by rw [v5_1]; exact div_nonneg (by linarith) hd.le)
       (by rw [v5_2]; exact div_nonneg (by nlinarith) hd.le)
       (by rw [v5_3]; exact div_nonneg (by nlinarith) hd.le) (by rw [v5_4])⟩, ?_⟩
  rw [ce_pertC_dp, v5_0, v5_1, v5_2, v5_3, v5_4]
  have he : (1 + 2 * α) * 0 + (1 + α) * ((1 - 6 * α) / d) +
      3 * ((2 * α + 11 * α ^ 2 - 8 * α ^ 3) / d) +
      (1 + 2 * α) * ((3 * α - 8 * α ^ 2) / d) + 3 * 0 =
      1 + (2 * α + 36 * α ^ 2 - 48 * α ^ 3) / d := by
    field_simp [hd_ne]; dsimp only [d]; ring
  have hcmp : (2 * α + 36 * α ^ 2 - 48 * α ^ 3) / d ≤ α * (37 / 2) + 200 * α ^ 2 :=
    (div_le_iff₀ hd).mpr (by dsimp only [d]; nlinarith [sq_nonneg α, pow_nonneg hα0' 4])
  linarith

private lemma ce_cert_110 {α : ℝ} {s : Fin 3 → Bool} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20)
    (hs0 : signVec s 0 = 1) (hs1 : signVec s 1 = 1) (hs2 : signVec s 2 = -1) :
    ∃ x : Fin 5 → ℝ, x ∈ feasible (pertA ceA ceRA s α) (pertB ceB ceRb s α) ∧
      dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
  have hds_pos : 0 < 1 - 2 * α := by linarith
  set d := 2 * (1 - 2 * α) ^ 2
  have hd : 0 < d := by positivity
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨![(1 + 16 * α + 4 * α ^ 2) / d, (1 - 2 * α) / d, 0, 0,
    (4 * α - 8 * α ^ 2) / d],
    ⟨vec3_eq
      (by rw [ce_pertA_mulVec_0, ce_pertB_0, hs0, v5_0, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_1, ce_pertB_1, hs1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_2, ce_pertB_2, hs2, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring),
     fin5_all (by rw [v5_0]; exact div_nonneg (by positivity) hd.le)
       (by rw [v5_1]; exact div_nonneg (by linarith) hd.le) (by rw [v5_2]) (by rw [v5_3])
       (by rw [v5_4]; exact div_nonneg (by nlinarith) hd.le)⟩, ?_⟩
  rw [ce_pertC_dp, v5_0, v5_1, v5_2, v5_3, v5_4]
  have he : (1 + 2 * α) * ((1 + 16 * α + 4 * α ^ 2) / d) +
      (1 + α) * ((1 - 2 * α) / d) + 3 * 0 + (1 + 2 * α) * 0 +
      3 * ((4 * α - 8 * α ^ 2) / d) =
      1 + (37 * α + 2 * α ^ 2 + 8 * α ^ 3) / d := by
    field_simp [hd_ne]; dsimp only [d]; ring
  have hcmp : (37 * α + 2 * α ^ 2 + 8 * α ^ 3) / d ≤ α * (37 / 2) + 200 * α ^ 2 :=
    (div_le_iff₀ hd).mpr (by dsimp only [d]; nlinarith [sq_nonneg α, pow_nonneg hα0' 3])
  linarith

private lemma ce_cert_111 {α : ℝ} {s : Fin 3 → Bool} (hα0' : 0 ≤ α) (hα_s : α ≤ 1 / 20)
    (hs0 : signVec s 0 = 1) (hs1 : signVec s 1 = 1) (hs2 : signVec s 2 = 1) :
    ∃ x : Fin 5 → ℝ, x ∈ feasible (pertA ceA ceRA s α) (pertB ceB ceRb s α) ∧
      dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
  have hsq : α ^ 2 ≤ 1 / 400 := by nlinarith
  have hcube : α ^ 3 ≤ 1 / 8000 := by nlinarith
  set d := 1 + α - 23 * α ^ 2 + 6 * α ^ 3
  have hd : 0 < d := by linarith [pow_nonneg hα0' 3]
  have hd_ne : d ≠ 0 := hd.ne'
  refine ⟨![0, (1 + α + 12 * α ^ 2 + α ^ 3) / d, 0,
    (5 * α + 16 * α ^ 2 + 4 * α ^ 3) / d, (2 * α + 11 * α ^ 2 - 8 * α ^ 3) / d],
    ⟨vec3_eq
      (by rw [ce_pertA_mulVec_0, ce_pertB_0, hs0, v5_0, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_1, ce_pertB_1, hs1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring)
      (by rw [ce_pertA_mulVec_2, ce_pertB_2, hs2, v5_1, v5_2, v5_3, v5_4]; field_simp [hd_ne]; dsimp only [d]; ring),
     fin5_all (by rw [v5_0]) (by rw [v5_1]; exact div_nonneg (by positivity) hd.le) (by rw [v5_2])
       (by rw [v5_3]; exact div_nonneg (by positivity) hd.le)
       (by rw [v5_4]; exact div_nonneg (by nlinarith) hd.le)⟩, ?_⟩
  rw [ce_pertC_dp, v5_0, v5_1, v5_2, v5_3, v5_4]
  have he : (1 + 2 * α) * 0 + (1 + α) * ((1 + α + 12 * α ^ 2 + α ^ 3) / d) + 3 * 0 +
      (1 + 2 * α) * ((5 * α + 16 * α ^ 2 + 4 * α ^ 3) / d) +
      3 * ((2 * α + 11 * α ^ 2 - 8 * α ^ 3) / d) =
      1 + (12 * α + 95 * α ^ 2 + 19 * α ^ 3 + 9 * α ^ 4) / d := by
    field_simp [hd_ne]; dsimp only [d]; ring
  have hcmp : (12 * α + 95 * α ^ 2 + 19 * α ^ 3 + 9 * α ^ 4) / d ≤
      α * (37 / 2) + 200 * α ^ 2 :=
    (div_le_iff₀ hd).mpr (by dsimp only [d]; nlinarith [sq_nonneg α, pow_nonneg hα0' 4])
  linarith

/-- Exact right derivative `d_w = 37 / 2` for `(ceA, ceB, ceC, ceRA, ceRb, ceRc)`. -/
lemma ce_hasDeriv :
    HasDerivWithinAt (fun α => (boxWorst ceA ceB ceC ceRA ceRb ceRc α).toReal)
      (37 / 2) (Set.Ici 0) 0 := by
  obtain ⟨αr, hαr, _, _, hreg_p⟩ := regular_persists_dual_bdd ce_nonneg ce_regular
  set α0 := min αr (1 / 20 : ℝ)
  have hα0 : 0 < α0 := lt_min hαr (by norm_num)
  have hbound : ∀ α : ℝ, 0 ≤ α → α ≤ α0 →
      (∃ v : ℝ, boxWorst ceA ceB ceC ceRA ceRb ceRc α = v) ∧
      |(boxWorst ceA ceB ceC ceRA ceRb ceRc α).toReal - (1 + α * (37 / 2))| ≤ 200 * α ^ 2 := by
    intro α hα0' hαle
    have hα_r : α ≤ αr := hαle.trans (min_le_left _ _)
    have hα_s : α ≤ 1 / 20 := hαle.trans (min_le_right _ _)
    have hfeas : ∀ A' b' c', InBox ceA ceB ceC ceRA ceRb ceRc α A' b' c' →
        (feasible A' b').Nonempty ∧ (dualFeasible A' c').Nonempty := fun A' b' c' hb =>
      let h := hreg_p α hα0' hα_r A' b' c' hb; ⟨h.1, h.2.1⟩
    obtain ⟨s0, hs0_eq, hs0_max⟩ := thmOvrTypaOnumf_part1 3 5 ceA ceB ceC ceRA ceRb ceRc α
      ce_nonneg hα0' hfeas
    have hlow : ((1 + α * (37 / 2) - 200 * α ^ 2 : ℝ) : EReal) ≤
        boxWorst ceA ceB ceC ceRA ceRb ceRc α := by
      let sstar : Fin 3 → Bool := ![true, true, false]
      obtain ⟨ystar, hy_feas, hby_ge⟩ := ce_cert_dual hα0' hα_s
      obtain ⟨hps, hds⟩ := hfeas _ _ _ (pert_inBox ce_nonneg hα0' sstar)
      obtain ⟨xs, ys, hxs, hys, heqs⟩ := strong_duality hps hds
      have hle_s : ((1 + α * (37 / 2) - 200 * α ^ 2 : ℝ) : EReal) ≤
          optimalValue (pertA ceA ceRA sstar α) (pertB ceB ceRb sstar α) (pertC ceC ceRc α) := by
        rw [optimalValue_eq_of_primal_dual hxs hys heqs]
        exact_mod_cast (hby_ge.trans (weak_duality hxs hy_feas))
      rw [hs0_eq]; exact hle_s.trans (hs0_max sstar)
    have hup : boxWorst ceA ceB ceC ceRA ceRb ceRc α ≤
        ((1 + α * (37 / 2) + 200 * α ^ 2 : ℝ) : EReal) := by
      rw [hs0_eq]
      have hcert : ∃ x : Fin 5 → ℝ,
          x ∈ feasible (pertA ceA ceRA s0 α) (pertB ceB ceRb s0 α) ∧
          dotProduct (pertC ceC ceRc α) x ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by
        cases h0 : s0 0 <;> cases h1 : s0 1 <;> cases h2 : s0 2
        · exact ce_cert_000 hα0' hα_s (by simp [signVec, h0]) (by simp [signVec, h1]) (by simp [signVec, h2])
        · exact ce_cert_001 hα0' hα_s (by simp [signVec, h0]) (by simp [signVec, h1]) (by simp [signVec, h2])
        · exact ce_cert_010 hα0' hα_s (by simp [signVec, h0]) (by simp [signVec, h1]) (by simp [signVec, h2])
        · exact ce_cert_011 hα0' hα_s (by simp [signVec, h0]) (by simp [signVec, h1]) (by simp [signVec, h2])
        · exact ce_cert_100 hα0' hα_s (by simp [signVec, h0]) (by simp [signVec, h1]) (by simp [signVec, h2])
        · exact ce_cert_101 hα0' hα_s (by simp [signVec, h0]) (by simp [signVec, h1]) (by simp [signVec, h2])
        · exact ce_cert_110 hα0' hα_s (by simp [signVec, h0]) (by simp [signVec, h1]) (by simp [signVec, h2])
        · exact ce_cert_111 hα0' hα_s (by simp [signVec, h0]) (by simp [signVec, h1]) (by simp [signVec, h2])
      obtain ⟨x0, hx0, hcx0⟩ := hcert
      unfold optimalValue
      refine le_trans (sInf_le ⟨x0, hx0, rfl⟩) ?_
      exact EReal.coe_le_coe_iff.mpr hcx0
    have hne_top : boxWorst ceA ceB ceC ceRA ceRb ceRc α ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hup
    have hne_bot : boxWorst ceA ceB ceC ceRA ceRb ceRc α ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow
    set w := (boxWorst ceA ceB ceC ceRA ceRb ceRc α).toReal
    have hw_eq : boxWorst ceA ceB ceC ceRA ceRb ceRc α = (w : EReal) :=
      (EReal.coe_toReal hne_top hne_bot).symm
    have hw_le : w ≤ 1 + α * (37 / 2) + 200 * α ^ 2 := by exact_mod_cast (hw_eq ▸ hup)
    have hw_ge : 1 + α * (37 / 2) - 200 * α ^ 2 ≤ w := by exact_mod_cast (hw_eq ▸ hlow)
    exact ⟨⟨w, hw_eq⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h0 : (boxWorst ceA ceB ceC ceRA ceRb ceRc 0).toReal = 1 := by
    have h := (hbound 0 le_rfl hα0.le).2
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  exact hasDerivWithinAt_of_quad_bound hα0 h0 fun α h1 h2 => (hbound α h1 h2).2

end OMA.P_arxiv_2307_06733_c2

/-- Solution assembling all 12 conjuncts of `OMA.S_arxiv_2307_06733_c2.main`. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06733_c2.main :=
  ⟨OMA.P_arxiv_2307_06733_c2.parent_part0,
   OMA.P_arxiv_2307_06733_c2.thmOvrTypaOnumf_part1,
   OMA.P_arxiv_2307_06733_c2.nondeg_part2,
   fun _ _ _ _ _ _ _ _ _ _ _ hR hB => OMA.P_arxiv_2307_06733_c2.basis_val_expansion hR hB,
   OMA.P_arxiv_2307_06733_c2.propDwUpperBound_part4,
   ⟨OMA.P_arxiv_2307_06733_c2.ce_nonneg,
    OMA.P_arxiv_2307_06733_c2.ce_regular,
    OMA.P_arxiv_2307_06733_c2.ce_optVal,
    OMA.P_arxiv_2307_06733_c2.ce_hasDeriv,
    OMA.P_arxiv_2307_06733_c2.ce_no_basis_eq_37_2,
    OMA.P_arxiv_2307_06733_c2.ce_nonbasic_witness⟩,
   OMA.P_arxiv_2307_06733_c2.norm_part6a,
   OMA.P_arxiv_2307_06733_c2.cor_part6b,
   OMA.P_arxiv_2307_06733_c2.propDwNP_part7a,
   OMA.P_arxiv_2307_06733_c2.remark_part7b,
   OMA.P_arxiv_2307_06733_c2.ineq_part8a,
   OMA.P_arxiv_2307_06733_c2.ineq_part8b⟩
