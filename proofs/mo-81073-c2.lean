import OMAStatements.S_mo_81073_c2

namespace OMA.P_mo_81073_c2

open Module MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open InnerProductSpace OMA.S_mo_81073_c2
open scoped Classical ENNReal NNReal RealInnerProductSpace Matrix Pointwise

/-! ### Part 1: Parent rounding bound -/

private lemma parent_rounding {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : ℕ) (b : Fin n → V) (t : Fin n → ℝ) :
    ∃ z : Fin n → ℤ, ‖∑ i, (t i - (z i : ℝ)) • b i‖ ≤ (∑ i, ‖b i‖) / 2 := by
  refine ⟨fun i => round (t i), ?_⟩
  calc ‖∑ i, (t i - (round (t i) : ℝ)) • b i‖
      ≤ ∑ i, ‖(t i - (round (t i) : ℝ)) • b i‖ := norm_sum_le _ _
    _ = ∑ i, |t i - round (t i)| * ‖b i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, (1 / 2 : ℝ) * ‖b i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (abs_sub_round (t i)) (norm_nonneg _)
    _ = (∑ i, ‖b i‖) / 2 := by rw [← Finset.mul_sum]; ring

/-! ### Part 2: Voronoi-cell equivalence and Babai nearest-plane bound -/

private lemma sigma_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective (sigma K) :=
  (euclidean.toMixed K).symm.injective.comp (mixedEmbedding_injective K)

private lemma sigma_add (K : Type) [Field K] [NumberField K] (a b : K) :
    sigma K (a + b) = sigma K a + sigma K b := by
  simp [sigma, map_add]

private lemma sigma_sub (K : Type) [Field K] [NumberField K] (a b : K) :
    sigma K (a - b) = sigma K a - sigma K b := by
  simp [sigma, map_sub]

private lemma sigma_zero (K : Type) [Field K] [NumberField K] :
    sigma K 0 = 0 := by
  simp [sigma]

private lemma sigma_zsmul (K : Type) [Field K] [NumberField K] (m : ℤ) (a : K) :
    sigma K (m * a) = m • sigma K a := by
  change (euclidean.toMixed K).symm (mixedEmbedding K ((m : K) * a)) =
    m • (euclidean.toMixed K).symm (mixedEmbedding K a)
  rw [map_mul, map_intCast, ← zsmul_eq_mul, map_zsmul]

private lemma sigma_norm_sq (K : Type) [Field K] [NumberField K] (α : K) :
    ‖sigma K α‖ ^ 2 = ∑ w : InfinitePlace K, (w α) ^ 2 := by
  have h1 : ‖sigma K α‖ ^ 2 =
      (∑ w : {w : InfinitePlace K // IsReal w}, ‖((WithLp.fst (sigma K α)) w)‖ ^ 2) +
      (∑ w : {w : InfinitePlace K // IsComplex w}, ‖((WithLp.snd (sigma K α)) w)‖ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [h1]
  have hR : ∑ w : {w : InfinitePlace K // IsReal w}, ‖((WithLp.fst (sigma K α)) w)‖ ^ 2 =
      ∑ w : {w : InfinitePlace K // IsReal w}, (w.1 α) ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    have : (WithLp.fst (sigma K α)) w = embedding_of_isReal w.2 α := rfl
    rw [this, ← Complex.norm_real, embedding_of_isReal_apply, norm_embedding_eq]
  have hC : ∑ w : {w : InfinitePlace K // IsComplex w}, ‖((WithLp.snd (sigma K α)) w)‖ ^ 2 =
      ∑ w : {w : InfinitePlace K // IsComplex w}, (w.1 α) ^ 2 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    have : (WithLp.snd (sigma K α)) w = w.1.embedding α := rfl
    rw [this, norm_embedding_eq]
  rw [hR, hC]
  have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K => IsReal w)
    (fun w => (w α) ^ 2)).symm
  rw [hsplit]
  congr 1
  exact (Fintype.sum_equiv (Equiv.subtypeEquivRight (fun w : InfinitePlace K => @not_isReal_iff_isComplex K _ w))
    (fun w => (w.1 α) ^ 2) (fun w => (w.1 α) ^ 2) fun _ => rfl).symm

private lemma sigma_finite_ball (K : Type) [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ α ∈ O, IsIntegral ℤ α) (x : euclidean.mixedSpace K) (r : ℝ) :
    {α : K | α ∈ O ∧ ‖x - sigma K α‖ ≤ r}.Finite := by
  have hsub : {α : K | α ∈ O ∧ ‖x - sigma K α‖ ≤ r} ⊆
      {α : K | IsIntegral ℤ α ∧ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ ‖x‖ + r} := by
    intro α ⟨hα, hdist⟩
    refine ⟨hInt α hα, fun φ => ?_⟩
    have hnorm : ‖sigma K α‖ ≤ ‖x‖ + r := by
      have := norm_sub_le x (x - sigma K α)
      simp only [sub_sub_cancel] at this
      linarith
    have hw : (InfinitePlace.mk φ) α ≤ ‖sigma K α‖ := by
      have hsq : ((InfinitePlace.mk φ) α) ^ 2 ≤ ‖sigma K α‖ ^ 2 := by
        rw [sigma_norm_sq]
        exact Finset.single_le_sum (fun w _ => sq_nonneg (w α)) (Finset.mem_univ (InfinitePlace.mk φ))
      nlinarith [apply_nonneg (InfinitePlace.mk φ) α, norm_nonneg (sigma K α)]
    have hφ : ‖φ α‖ = (InfinitePlace.mk φ) α := rfl
    linarith [hφ]
  exact (Embeddings.finite_of_norm_le K ℂ (‖x‖ + r)).subset hsub

private lemma voronoi_iff (K : Type) [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ α ∈ O, IsIntegral ℤ α) (B : ℝ) :
    (∀ x, ∃ α ∈ O, ‖x - sigma K α‖ ≤ B) ↔ (∀ x ∈ voronoiZero K O, ‖x‖ ≤ B) := by
  constructor
  · intro hcov x hx
    obtain ⟨α, hα, hle⟩ := hcov x
    exact (hx α hα).trans hle
  · intro hvor x
    let S : Set K := {α : K | α ∈ O ∧ ‖x - sigma K α‖ ≤ ‖x‖}
    have hfin : S.Finite := sigma_finite_ball K O hInt x ‖x‖
    have h0 : (0 : K) ∈ S := ⟨O.zero_mem, by simp [sigma_zero]⟩
    have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr h0⟩
    obtain ⟨α, hα_mem, hα_min⟩ := hfin.toFinset.exists_min_image (fun β => ‖x - sigma K β‖) hne
    have hαO : α ∈ O := (hfin.mem_toFinset.mp hα_mem).1
    have hα_le : ‖x - sigma K α‖ ≤ ‖x‖ := (hfin.mem_toFinset.mp hα_mem).2
    refine ⟨α, hαO, hvor (x - sigma K α) fun β hβ => ?_⟩
    rw [sub_sub, ← sigma_add]
    by_cases hcmp : ‖x - sigma K (α + β)‖ ≤ ‖x‖
    · exact hα_min (α + β) (hfin.mem_toFinset.mpr ⟨O.add_mem hαO hβ, hcmp⟩)
    · linarith

private lemma gramSchmidt_prefix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (u : Fin (m + 1) → E) (i : Fin m) :
    gramSchmidt ℝ (u ∘ Fin.castSucc) i = gramSchmidt ℝ u i.castSucc := by
  have hgen : ∀ k (hk : k < m),
      gramSchmidt ℝ (u ∘ Fin.castSucc) ⟨k, hk⟩ = gramSchmidt ℝ u ⟨k, Nat.lt_succ_of_lt hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rw [gramSchmidt_def, gramSchmidt_def]
      simp only [Function.comp_apply]
      congr 1
      refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Iio] at hj ⊢
        exact Fin.castSucc_lt_castSucc_iff.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_inj.mp h
      · intro l hl
        simp only [Finset.mem_Iio] at hl
        exact ⟨⟨l.val, lt_trans (Fin.lt_def.mp hl) hk⟩,
          by simp only [Finset.mem_Iio]; exact Fin.mk_lt_mk.mpr (Fin.lt_def.mp hl), Fin.ext rfl⟩
      · intro j hj
        have hjlt : j.val < k := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
        have hrec := ih j.val hjlt j.isLt
        change (ℝ ∙ gramSchmidt ℝ (u ∘ Fin.castSucc) j).starProjection (u ⟨k, Nat.lt_succ_of_lt hk⟩) =
          (ℝ ∙ gramSchmidt ℝ u j.castSucc).starProjection (u ⟨k, Nat.lt_succ_of_lt hk⟩)
        rw [show gramSchmidt ℝ (u ∘ Fin.castSucc) j = gramSchmidt ℝ u j.castSucc from hrec]
  exact hgen i.val i.isLt

private lemma gramSchmidt_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (u : Fin m → E) (i : Fin m) :
    ‖gramSchmidt ℝ u i‖ ≤ ‖u i‖ := by
  have hdef := gramSchmidt_def'' ℝ u i
  let p : E := ∑ j ∈ Finset.Iio i, (⟪gramSchmidt ℝ u j, u i⟫ / ‖gramSchmidt ℝ u j‖ ^ 2) •
    gramSchmidt ℝ u j
  have hsplit : u i = gramSchmidt ℝ u i + p := by
    simpa [p] using hdef
  have horth : ⟪gramSchmidt ℝ u i, p⟫ = 0 := by
    dsimp only [p]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ u (ne_of_gt (Finset.mem_Iio.mp hj)),
      mul_zero]
  have hpyth : ‖u i‖ ^ 2 = ‖gramSchmidt ℝ u i‖ ^ 2 + ‖p‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  nlinarith [norm_nonneg (gramSchmidt ℝ u i), norm_nonneg (u i), sq_nonneg ‖p‖]

private lemma babai_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ (m : ℕ) (u : Fin m → E) (_hu : LinearIndependent ℝ u) (x : E),
      x ∈ Submodule.span ℝ (Set.range u) →
      ∃ z : Fin m → ℤ,
        ‖x - ∑ i, (z i : ℝ) • u i‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ u i‖ ^ 2) / 4
  | 0, u, _, x, hx => by
    have hx0 : x = 0 := by
      have : Set.range u = ∅ := Set.range_eq_empty u
      rw [this, Submodule.span_empty] at hx
      exact hx
    refine ⟨Fin.elim0, ?_⟩
    simp [hx0]
  | m + 1, u, hu, x, hx => by
    let g := gramSchmidt ℝ u
    let w : E := g (Fin.last m)
    have hw_ne : w ≠ 0 := gramSchmidt_ne_zero (Fin.last m) hu
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let k : ℤ := round (⟪x, w⟫ / ‖w‖ ^ 2)
    let x' : E := x - (k : ℝ) • u (Fin.last m)
    let u0 : Fin m → E := u ∘ Fin.castSucc
    have hu0 : LinearIndependent ℝ u0 := hu.comp Fin.castSucc (Fin.castSucc_injective m)
    have hw_orth_u0 : ∀ j : Fin m, ⟪u0 j, w⟫ = 0 := by
      intro j
      have hjmem : u0 j ∈ Submodule.span ℝ (g '' Set.Iio (Fin.last m)) := by
        rw [span_gramSchmidt_Iio ℝ u (Fin.last m)]
        exact Submodule.subset_span ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩
      refine Submodule.span_induction (p := fun y _ => ⟪y, w⟫ = 0) ?_ (inner_zero_left w)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hjmem
      rintro _ ⟨l, hl, rfl⟩
      exact gramSchmidt_orthogonal ℝ u (ne_of_lt hl)
    have hu_last_sub : u (Fin.last m) - w ∈ Submodule.span ℝ (Set.range u0) := by
      have hdef := gramSchmidt_def'' ℝ u (Fin.last m)
      have heq : u (Fin.last m) - w =
          ∑ j ∈ Finset.Iio (Fin.last m), (⟪g j, u (Fin.last m)⟫ / ‖g j‖ ^ 2) • g j := by
        dsimp only [w, g] at hdef ⊢
        exact (eq_sub_of_add_eq' hdef.symm).symm
      rw [heq]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      have hmem : g j ∈ Submodule.span ℝ (u '' Set.Iio (Fin.last m)) := by
        rw [← span_gramSchmidt_Iio ℝ u (Fin.last m)]
        exact Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩
      have hsub : u '' Set.Iio (Fin.last m) ⊆ Set.range u0 := by
        rintro _ ⟨l, hl, rfl⟩
        exact ⟨⟨l.val, hl⟩, rfl⟩
      exact Submodule.span_mono hsub hmem
    have hinner_last : ⟪u (Fin.last m), w⟫ = ‖w‖ ^ 2 := by
      have hsub_orth : ⟪u (Fin.last m) - w, w⟫ = 0 := by
        refine Submodule.span_induction (p := fun y _ => ⟪y, w⟫ = 0) ?_ (inner_zero_left w)
          (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hu_last_sub
        rintro _ ⟨j, rfl⟩
        exact hw_orth_u0 j
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsub_orth
      linarith
    have hinner_x' : ⟪x', w⟫ = ⟪x, w⟫ - (k : ℝ) * ‖w‖ ^ 2 := by
      dsimp only [x']
      rw [inner_sub_left, real_inner_smul_left, hinner_last]
    let xperp : E := (⟪x', w⟫ / ‖w‖ ^ 2) • w
    let xpar : E := x' - xperp
    have hx_decomp : x ∈ Submodule.span ℝ (Set.range u0) ⊔ Submodule.span ℝ {w} := by
      have hspan_eq : Submodule.span ℝ (Set.range u) ≤
          Submodule.span ℝ (Set.range u0) ⊔ Submodule.span ℝ {w} := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have : u (Fin.last m) = (u (Fin.last m) - w) + w := by abel
          rw [this]
          exact Submodule.add_mem _ (Submodule.mem_sup_left hu_last_sub)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
      exact hspan_eq hx
    have hxpar_mem : xpar ∈ Submodule.span ℝ (Set.range u0) := by
      have hx'_mem : x' ∈ Submodule.span ℝ (Set.range u0) ⊔ Submodule.span ℝ {w} := by
        have hl : u (Fin.last m) ∈ Submodule.span ℝ (Set.range u0) ⊔ Submodule.span ℝ {w} := by
          have : u (Fin.last m) = (u (Fin.last m) - w) + w := by abel
          rw [this]
          exact Submodule.add_mem _ (Submodule.mem_sup_left hu_last_sub)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
        exact Submodule.sub_mem _ hx_decomp (Submodule.smul_mem _ _ hl)
      have hxperp_mem : xperp ∈ Submodule.span ℝ (Set.range u0) ⊔ Submodule.span ℝ {w} :=
        Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
      have hmem := Submodule.sub_mem _ hx'_mem hxperp_mem
      rw [Submodule.mem_sup] at hmem
      obtain ⟨p, hp, q, hq, hpq⟩ := hmem
      rw [Submodule.mem_span_singleton] at hq
      obtain ⟨c, rfl⟩ := hq
      have hxw : ⟪xpar, w⟫ = 0 := by
        dsimp only [xpar, xperp]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (ne_of_gt hw_pos), sub_self]
      have hpw : ⟪p, w⟫ = 0 := by
        refine Submodule.span_induction (p := fun y _ => ⟪y, w⟫ = 0) ?_ (inner_zero_left w)
          (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun r a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hp
        rintro _ ⟨j, rfl⟩
        exact hw_orth_u0 j
      have hcw : c * ‖w‖ ^ 2 = 0 := by
        have := congrArg (fun t => ⟪t, w⟫) hpq
        simp only [inner_add_left, hpw, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq] at this
        exact this.trans hxw
      have hc0 : c = 0 := (mul_eq_zero.mp hcw).resolve_right (ne_of_gt hw_pos)
      rw [hc0, zero_smul, add_zero] at hpq
      change x' - xperp ∈ Submodule.span ℝ (Set.range u0)
      rw [← hpq]; exact hp
    obtain ⟨z', hz'⟩ := babai_span m u0 hu0 xpar hxpar_mem
    let z : Fin (m + 1) → ℤ := Fin.snoc z' k
    refine ⟨z, ?_⟩
    have hsum_eq : ∑ i, (z i : ℝ) • u i = (∑ j : Fin m, (z' j : ℝ) • u0 j) + (k : ℝ) • u (Fin.last m) := by
      rw [Fin.sum_univ_castSucc]
      simp [z, u0]
    have herr : x - ∑ i, (z i : ℝ) • u i = (xpar - ∑ j : Fin m, (z' j : ℝ) • u0 j) + xperp := by
      rw [hsum_eq]; dsimp only [xpar, x']; abel
    have horth_err : ⟪xpar - ∑ j : Fin m, (z' j : ℝ) • u0 j, xperp⟫ = 0 := by
      have hdiff_mem : xpar - ∑ j : Fin m, (z' j : ℝ) • u0 j ∈ Submodule.span ℝ (Set.range u0) :=
        Submodule.sub_mem _ hxpar_mem (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      dsimp only [xperp]
      rw [real_inner_smul_right]
      have h0 : ⟪xpar - ∑ j : Fin m, (z' j : ℝ) • u0 j, w⟫ = 0 := by
        refine Submodule.span_induction (p := fun y _ => ⟪y, w⟫ = 0) ?_ (inner_zero_left w)
          (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hdiff_mem
        rintro _ ⟨j, rfl⟩
        exact hw_orth_u0 j
      rw [h0, mul_zero]
    have hperp_sq : ‖xperp‖ ^ 2 ≤ ‖w‖ ^ 2 / 4 := by
      have hround : |⟪x, w⟫ / ‖w‖ ^ 2 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have hquot : ⟪x', w⟫ / ‖w‖ ^ 2 = ⟪x, w⟫ / ‖w‖ ^ 2 - (k : ℝ) := by
        rw [hinner_x', sub_div, mul_div_cancel_right₀ _ (ne_of_gt hw_pos)]
      dsimp only [xperp]
      rw [_root_.norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hquot]
      have hsq_le : (⟪x, w⟫ / ‖w‖ ^ 2 - (k : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have := abs_le.mp hround
        nlinarith
      nlinarith [hw_pos]
    have hgs_sum : ∑ i : Fin (m + 1), ‖g i‖ ^ 2 = (∑ j : Fin m, ‖gramSchmidt ℝ u0 j‖ ^ 2) + ‖w‖ ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gramSchmidt_prefix u j]
    rw [herr, norm_add_sq_real, horth_err, mul_zero, add_zero, hgs_sum]
    linarith

private lemma babai_order (K : Type) [Field K] [NumberField K] (O : Subring K)
    (v : Fin (finrank ℚ K) → O)
    (hv : LinearIndependent ℝ (fun i => sigma K (v i : K)))
    (x : euclidean.mixedSpace K) :
    ∃ α ∈ O,
      ‖x - sigma K α‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ (fun j => sigma K (v j : K)) i‖ ^ 2) / 4 ∧
      (∑ i, ‖gramSchmidt ℝ (fun j => sigma K (v j : K)) i‖ ^ 2) / 4 ≤
        (∑ i, ‖sigma K (v i : K)‖ ^ 2) / 4 := by
  have : Nonempty (Fin (finrank ℚ K)) := ⟨⟨0, Module.finrank_pos (R := ℚ) (M := K)⟩⟩
  have htop : Submodule.span ℝ (Set.range (fun i => sigma K (v i : K))) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, euclidean.finrank])
  obtain ⟨z, hz⟩ := babai_span (finrank ℚ K) (fun i => sigma K (v i : K)) hv x (by rw [htop]; trivial)
  refine ⟨∑ i, (z i : K) * (v i : K), ?_, ?_, ?_⟩
  · exact O.sum_mem fun i _ => O.mul_mem (intCast_mem O (z i)) (v i).2
  · have hsig : sigma K (∑ i, (z i : K) * (v i : K)) = ∑ i, (z i : ℝ) • sigma K (v i : K) := by
      have : ∀ (s : Finset (Fin (finrank ℚ K))),
          sigma K (∑ i ∈ s, (z i : K) * (v i : K)) = ∑ i ∈ s, (z i : ℝ) • sigma K (v i : K) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [sigma_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, sigma_add, ih, sigma_zsmul]
          congr 1
          exact (Int.cast_smul_eq_zsmul ℝ (z a) (sigma K (v a : K))).symm
      exact this Finset.univ
    rwa [hsig]
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    exact pow_le_pow_left₀ (norm_nonneg _) (gramSchmidt_norm_le _ i) 2

/-! ### Part 3: Shortest-vector lower bounds for orders -/

private lemma abs_norm_ge_one (K : Type) [Field K] [NumberField K] (α : K)
    (hInt : IsIntegral ℤ α) (hα : α ≠ 0) :
    (1 : ℝ) ≤ |(Algebra.norm ℚ α : ℝ)| := by
  let a : 𝓞 K := ⟨α, hInt⟩
  have hnorm_int : (Algebra.norm ℤ a : ℚ) = Algebra.norm ℚ α := Algebra.coe_norm_int a
  have hne : Algebra.norm ℤ a ≠ 0 := by
    intro h0
    have : Algebra.norm ℚ α = 0 := by rw [← hnorm_int, h0, Int.cast_zero]
    exact hα (Algebra.norm_eq_zero_iff.mp this)
  have hge : (1 : ℤ) ≤ |Algebra.norm ℤ a| := Int.one_le_abs hne
  have hcast : (1 : ℝ) ≤ |(Algebra.norm ℤ a : ℝ)| := by exact_mod_cast hge
  have hq : ((Algebra.norm ℚ α : ℚ) : ℝ) = (Algebra.norm ℤ a : ℝ) := by
    rw [← hnorm_int]; norm_cast
  have hq' : |((Algebra.norm ℚ α : ℚ) : ℝ)| = |(Algebra.norm ℤ a : ℝ)| := congrArg abs hq
  rwa [hq']

private lemma shortest_vector (K : Type) [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ α ∈ O, IsIntegral ℤ α) (α : K) (hαO : α ∈ O) (hα : α ≠ 0) :
    (finrank ℚ K : ℝ) / 2 ≤ ‖sigma K α‖ ^ 2 ∧
    ∃ c : mixedEmbedding.index K, 1 / Real.sqrt 2 ≤ |sigmaCoord K α c| := by
  have hN : (1 : ℝ) ≤ |(Algebra.norm ℚ α : ℝ)| := abs_norm_ge_one K α (hInt α hαO) hα
  have hprod : ∏ w : InfinitePlace K, (w α) ^ w.mult = |(Algebra.norm ℚ α : ℝ)| := by
    simpa [Rat.cast_abs] using (InfinitePlace.prod_eq_abs_norm α)
  have hsum_mult : ∑ w : InfinitePlace K, w.mult = finrank ℚ K := InfinitePlace.sum_mult_eq
  have hn_pos : (0 : ℝ) < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  constructor
  · have hw_nonneg : ∀ w ∈ (Finset.univ : Finset (InfinitePlace K)),
        (0 : ℝ) ≤ (w.mult : ℝ) / (finrank ℚ K : ℝ) := fun w _ =>
      div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hw_sum : ∑ w ∈ (Finset.univ : Finset (InfinitePlace K)),
        (w.mult : ℝ) / (finrank ℚ K : ℝ) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hsum_mult, div_self (ne_of_gt hn_pos)]
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun w : InfinitePlace K => (w.mult : ℝ) / (finrank ℚ K : ℝ))
      (fun w : InfinitePlace K => (w α) ^ 2)
      hw_nonneg hw_sum (fun w _ => sq_nonneg _)
    have hgm_ge : (1 : ℝ) ≤ ∏ w : InfinitePlace K, ((w α) ^ 2) ^ ((w.mult : ℝ) / (finrank ℚ K : ℝ)) := by
      have heq : ∏ w : InfinitePlace K, ((w α) ^ 2) ^ ((w.mult : ℝ) / (finrank ℚ K : ℝ)) =
          (∏ w : InfinitePlace K, (w α) ^ w.mult) ^ ((2 : ℝ) / (finrank ℚ K : ℝ)) := by
        rw [show (∏ w : InfinitePlace K, (w α) ^ w.mult) ^ ((2 : ℝ) / (finrank ℚ K : ℝ)) =
            ∏ w : InfinitePlace K, ((w α) ^ w.mult) ^ ((2 : ℝ) / (finrank ℚ K : ℝ)) from
          (Real.finsetProd_rpow Finset.univ (fun w : InfinitePlace K => (w α) ^ w.mult)
            (fun w _ => pow_nonneg (apply_nonneg w α) _) ((2 : ℝ) / (finrank ℚ K : ℝ))).symm]
        refine Finset.prod_congr rfl fun w _ => ?_
        rw [← Real.rpow_natCast (w α) 2, ← Real.rpow_natCast (w α) w.mult,
          ← Real.rpow_mul (apply_nonneg w α), ← Real.rpow_mul (apply_nonneg w α)]
        congr 1; push_cast; ring
      rw [heq, hprod]
      exact Real.one_le_rpow hN (div_nonneg (by norm_num) hn_pos.le)
    have ham_le : ∑ w : InfinitePlace K, ((w.mult : ℝ) / (finrank ℚ K : ℝ)) * (w α) ^ 2 ≤
        (2 * ‖sigma K α‖ ^ 2) / (finrank ℚ K : ℝ) := by
      rw [sigma_norm_sq, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun w _ => ?_
      have hmult_le : (w.mult : ℝ) ≤ 2 := by
        by_cases hr : IsReal w
        · rw [InfinitePlace.mult_isReal ⟨w, hr⟩]; norm_num
        · rw [InfinitePlace.mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hr⟩]; norm_num
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmult_le (sq_nonneg _)) hn_pos.le
    have h1 : (1 : ℝ) ≤ (2 * ‖sigma K α‖ ^ 2) / (finrank ℚ K : ℝ) := hgm_ge.trans (hgm.trans ham_le)
    have h2 : (finrank ℚ K : ℝ) ≤ 2 * ‖sigma K α‖ ^ 2 := by rwa [one_le_div hn_pos] at h1
    linarith
  · by_contra hall
    push_neg at hall
    have hlt1 : ∀ w : InfinitePlace K, w α < 1 := by
      intro w
      by_cases hr : IsReal w
      · have hc := hall (Sum.inl ⟨w, hr⟩)
        have hval : sigmaCoord K α (Sum.inl ⟨w, hr⟩) = embedding_of_isReal hr α := by
          simp [sigmaCoord, euclidean.stdOrthonormalBasis, OrthonormalBasis.repr_apply_apply,
            WithLp.prod_inner_apply]
          change ⟪EuclideanSpace.single ⟨w, hr⟩ (1 : ℝ), WithLp.fst (sigma K α)⟫ = embedding_of_isReal hr α
          rw [EuclideanSpace.inner_single_left]; simp; rfl
        have hw_eq : w α = |embedding_of_isReal hr α| := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, embedding_of_isReal_apply, norm_embedding_eq]
        rw [hval] at hc
        rw [hw_eq]
        have hsq : (1 : ℝ) / Real.sqrt 2 < 1 := by
          rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
          have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
          exact this
        exact lt_trans hc hsq
      · have hc : IsComplex w := not_isReal_iff_isComplex.mp hr
        have h1 := hall (Sum.inr (⟨w, hc⟩, (0 : Fin 2)))
        have h2 := hall (Sum.inr (⟨w, hc⟩, (1 : Fin 2)))
        have hre : sigmaCoord K α (Sum.inr (⟨w, hc⟩, (0 : Fin 2))) = (w.embedding α).re := by
          simp [sigmaCoord, euclidean.stdOrthonormalBasis, OrthonormalBasis.repr_apply_apply,
            WithLp.prod_inner_apply, PiLp.inner_apply, Complex.orthonormalBasisOneI,
            Complex.inner, apply_ite Complex.re, Finset.sum_ite_eq']
          rfl
        have him : sigmaCoord K α (Sum.inr (⟨w, hc⟩, (1 : Fin 2))) = (w.embedding α).im := by
          simp [sigmaCoord, euclidean.stdOrthonormalBasis, OrthonormalBasis.repr_apply_apply,
            WithLp.prod_inner_apply, PiLp.inner_apply, Complex.orthonormalBasisOneI,
            Complex.inner, apply_ite Complex.re, apply_ite Complex.im, Finset.sum_ite_eq']
          rfl
        rw [hre] at h1; rw [him] at h2
        have hsq1 : (w.embedding α).re ^ 2 < 1 / 2 := by
          have hs : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          nlinarith [abs_lt.mp h1, sq_abs (w.embedding α).re]
        have hsq2 : (w.embedding α).im ^ 2 < 1 / 2 := by
          have hs : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          nlinarith [abs_lt.mp h2, sq_abs (w.embedding α).im]
        have hw_sq : (w α) ^ 2 = (w.embedding α).re ^ 2 + (w.embedding α).im ^ 2 := by
          rw [← norm_embedding_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith [apply_nonneg w α]
    have hprod_lt : ∏ w : InfinitePlace K, (w α) ^ w.mult < 1 := by
      obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
      have hne : (Finset.univ : Finset (InfinitePlace K)).Nonempty :=
        ⟨InfinitePlace.mk φ, Finset.mem_univ _⟩
      have hterm : ∀ w : InfinitePlace K, 0 ≤ (w α) ^ w.mult ∧ (w α) ^ w.mult < 1 := fun w => by
        have hm : 0 < w.mult := by
          by_cases hr : IsReal w
          · rw [InfinitePlace.mult_isReal ⟨w, hr⟩]; omega
          · rw [InfinitePlace.mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hr⟩]; omega
        exact ⟨pow_nonneg (apply_nonneg w α) _, pow_lt_one₀ (apply_nonneg w α) (hlt1 w) (ne_of_gt hm)⟩
      have hgen : ∀ s : Finset (InfinitePlace K), s.Nonempty → ∏ w ∈ s, (w α) ^ w.mult < 1 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp at hs
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          by_cases hse : s.Nonempty
          · exact mul_lt_one_of_nonneg_of_lt_one_left (hterm a).1 (hterm a).2 (ih hse).le
          · rw [Finset.not_nonempty_iff_eq_empty.mp hse, Finset.prod_empty, mul_one]
            exact (hterm a).2
      exact hgen Finset.univ hne
    rw [hprod] at hprod_lt
    linarith [hN]

/-! ### Part 4a: Exact covolume formula for orders -/

private lemma order_basis_to_K (K : Type) [Field K] [NumberField K] (O : Subring K)
    (b : Basis (Fin (finrank ℚ K)) ℤ O) :
    LinearIndependent ℚ (fun i => (b i : K)) := by
  refine linearIndependent_iff'.mpr fun s g hsum i hi => ?_
  let d : ℕ := ∏ j ∈ s, (g j).den
  have hd_pos : 0 < d := Finset.prod_pos fun j _ => (g j).pos
  let c : Fin (finrank ℚ K) → ℤ := fun j =>
    if j ∈ s then (g j).num * ((d / (g j).den : ℕ) : ℤ) else 0
  have hc_cast : ∀ j ∈ s, (c j : ℚ) = (d : ℚ) * g j := by
    intro j hj
    simp only [c, hj, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
    have hdiv : (g j).den ∣ d := Finset.dvd_prod_of_mem _ hj
    have hd_eq : (d : ℚ) = ((d / (g j).den : ℕ) : ℚ) * ((g j).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdiv).symm
    have hmul_den : g j * ((g j).den : ℚ) = ((g j).num : ℚ) := by
      have h := Rat.mul_den_eq_num (g j)
      simpa using h
    calc ((g j).num : ℚ) * ((d / (g j).den : ℕ) : ℚ)
        = (g j * ((g j).den : ℚ)) * ((d / (g j).den : ℕ) : ℚ) := by rw [hmul_den]
      _ = (((d / (g j).den : ℕ) : ℚ) * ((g j).den : ℚ)) * g j := by ring
      _ = (d : ℚ) * g j := congrArg (· * g j) hd_eq.symm
  have hsum_O : ∑ j ∈ s, c j • b j = 0 := by
    apply Subtype.ext
    have hval_sum : ((∑ j ∈ s, c j • b j : O) : K) = ∑ j ∈ s, (c j : K) * (b j : K) := by
      simp [zsmul_eq_mul]
    rw [hval_sum]
    have hmul : ∑ j ∈ s, (c j : K) * (b j : K) = (d : K) * ∑ j ∈ s, g j • (b j : K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Algebra.smul_def, ← mul_assoc]
      congr 1
      have := congrArg (algebraMap ℚ K) (hc_cast j hj)
      simpa using this
    rw [hmul, hsum, mul_zero]; rfl
  have hci : c i = 0 := (linearIndependent_iff'.mp b.linearIndependent) s c hsum_O i hi
  have hq0 : (d : ℚ) * g i = 0 := by rw [← hc_cast i hi, hci, Int.cast_zero]
  exact (mul_eq_zero.mp hq0).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')

private noncomputable def sigmaCoordIndexEquiv (K : Type) [Field K] [NumberField K] :
    mixedEmbedding.index K ≃ Fin (finrank ℚ K) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_congr (mixedEmbedding.indexEquiv K), Embeddings.card])

private noncomputable def sigmaCoordEquiv (K : Type) [Field K] [NumberField K] :
    euclidean.mixedSpace K ≃L[ℝ] (Fin (finrank ℚ K) → ℝ) :=
  let eF := sigmaCoordIndexEquiv K
  ((euclidean.stdOrthonormalBasis K).repr.toLinearEquiv.trans
    ((WithLp.linearEquiv 2 ℝ (mixedEmbedding.index K → ℝ)).trans
      (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) eF))).toContinuousLinearEquiv

private lemma sigmaCoordEquiv_mp (K : Type) [Field K] [NumberField K] :
    MeasurePreserving (sigmaCoordEquiv K) := by
  let eF := sigmaCoordIndexEquiv K
  have h1 : MeasurePreserving (euclidean.stdOrthonormalBasis K).repr :=
    (euclidean.stdOrthonormalBasis K).measurePreserving_repr
  have h2 : MeasurePreserving (WithLp.linearEquiv 2 ℝ (mixedEmbedding.index K → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (mixedEmbedding.index K)
  have h3 : MeasurePreserving (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) eF) :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) eF
  exact h3.comp (h2.comp h1)

private lemma sigmaCoordEquiv_symm_mp (K : Type) [Field K] [NumberField K] :
    MeasurePreserving (sigmaCoordEquiv K).symm := by
  let e : euclidean.mixedSpace K ≃ᵐ (Fin (finrank ℚ K) → ℝ) :=
    (sigmaCoordEquiv K).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e := sigmaCoordEquiv_mp K
  exact hmp.symm e

private lemma orderLattice_discrete (K : Type) [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ α ∈ O, IsIntegral ℤ α) : DiscreteTopology (orderLattice K O) := by
  have hO_le_int : orderLattice K O ≤ euclidean.integerLattice K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨⟨α, hInt α hα⟩, rfl⟩
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨x, hx⟩
  have hopen : IsOpen ({⟨x, hO_le_int hx⟩} : Set (euclidean.integerLattice K)) :=
    isOpen_discrete _
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen
  refine isOpen_induced_iff.mpr ⟨U, hU_open, ?_⟩
  ext ⟨y, hy⟩
  have := Set.ext_iff.mp hU_eq ⟨y, hO_le_int hy⟩
  simpa [Subtype.ext_iff] using this

private lemma orderLattice_isZLattice (K : Type) [Field K] [NumberField K] (O : Subring K)
    (b : Basis (Fin (finrank ℚ K)) ℤ O)
    [DiscreteTopology (orderLattice K O)] :
    IsZLattice ℝ (orderLattice K O) := by
  have : Nonempty (Fin (finrank ℚ K)) := ⟨⟨0, Module.finrank_pos (R := ℚ) (M := K)⟩⟩
  have hli_K : LinearIndependent ℚ (fun i => (b i : K)) := order_basis_to_K K O b
  have hcard_K : Fintype.card (Fin (finrank ℚ K)) = finrank ℚ K := Fintype.card_fin _
  let bK : Basis (Fin (finrank ℚ K)) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hli_K hcard_K
  have hbj : ∀ j, bK j = (b j : K) := fun j =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli_K hcard_K) j
  have hclear : ∀ α : K, ∃ m : ℤ, m ≠ 0 ∧ m • α ∈ O := fun α => by
    let c := bK.repr α
    let d : ℕ := ∏ j : Fin (finrank ℚ K), (c j).den
    have hd_pos : 0 < d := Finset.prod_pos fun j _ => (c j).pos
    refine ⟨d, by exact_mod_cast hd_pos.ne', ?_⟩
    have hsum : (d : K) * α =
        ∑ j, ((((c j).num * ((d / (c j).den : ℕ) : ℤ)) : ℤ) : K) * (b j : K) := by
      have hrep := (bK.sum_repr α).symm
      rw [hrep, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hdiv : (c j).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hq : (d : ℚ) * c j = (((c j).num * ((d / (c j).den : ℕ) : ℤ) : ℤ) : ℚ) := by
        have hd_eq : (d : ℚ) = ((d / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel hdiv).symm
        have hm : c j * ((c j).den : ℚ) = ((c j).num : ℚ) := by simp [Rat.mul_den_eq_num]
        push_cast
        calc (d : ℚ) * c j = ((d / (c j).den : ℕ) : ℚ) * (c j * ((c j).den : ℚ)) := by
              rw [hd_eq]; ring
          _ = ((c j).num : ℚ) * ((d / (c j).den : ℕ) : ℚ) := by rw [hm]; ring
      have hqK := congrArg (algebraMap ℚ K) hq
      rw [hbj j, Algebra.smul_def, ← mul_assoc]
      have hl : (d : K) * algebraMap ℚ K (c j) =
          ((((c j).num * ((d / (c j).den : ℕ) : ℤ)) : ℤ) : K) := by
        simpa [map_mul, map_natCast, map_intCast] using hqK
      rw [hl]
    rw [zsmul_eq_mul, Int.cast_natCast, hsum]
    exact O.sum_mem fun j _ => O.mul_mem (intCast_mem O ((c j).num * ((d / (c j).den : ℕ) : ℤ))) (b j).2
  refine ⟨?_⟩
  rw [eq_top_iff]; intro y _
  have hlat_top : Submodule.span ℝ (euclidean.integerLattice K : Set (euclidean.mixedSpace K)) = ⊤ :=
    IsZLattice.span_top
  have hy : y ∈ Submodule.span ℝ (euclidean.integerLattice K : Set (euclidean.mixedSpace K)) := by
    rw [hlat_top]; trivial
  refine Submodule.span_induction
    (p := fun z _ => z ∈ Submodule.span ℝ (orderLattice K O : Set (euclidean.mixedSpace K)))
    ?_ (Submodule.zero_mem _) (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
    (fun r a _ ha => Submodule.smul_mem _ r ha) hy
  rintro z ⟨α, hα⟩
  have hz_eq : z = sigma K (α : K) := by
    have h1 : euclidean.toMixed K z = mixedEmbedding K (α : K) := hα.symm
    have h2 := congrArg (euclidean.toMixed K).symm h1
    simpa [sigma] using h2
  rw [hz_eq]
  obtain ⟨m, hm_ne, hmO⟩ := hclear (α : K)
  have hmem : sigma K (m • (α : K)) ∈
      Submodule.span ℝ (orderLattice K O : Set (euclidean.mixedSpace K)) :=
    Submodule.subset_span (Submodule.subset_span ⟨m • (α : K), hmO, rfl⟩)
  rw [zsmul_eq_mul, sigma_zsmul, ← Int.cast_smul_eq_zsmul ℝ] at hmem
  have h1 := Submodule.smul_mem _ ((m : ℝ)⁻¹) hmem
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
  rwa [smul_smul, inv_mul_cancel₀ hmR, one_smul] at h1

private lemma order_covolume_both (K : Type) [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ α ∈ O, IsIntegral ℤ α) (b : Basis (Fin (finrank ℚ K)) ℤ O) :
    ZLattice.covolume (orderLattice K O) =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(orderDiscr K O b : ℝ)| ∧
    |Matrix.det (Matrix.of fun i j => sigmaCoordEquiv K (sigma K (b i : K)) j)| =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(orderDiscr K O b : ℝ)| := by
  let n := finrank ℚ K
  have : Nonempty (Fin n) := ⟨⟨0, Module.finrank_pos (R := ℚ) (M := K)⟩⟩
  let eIdx : Fin n ≃ Free.ChooseBasisIndex ℤ (𝓞 K) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (RingOfIntegers.basis K)]
      exact (RingOfIntegers.rank K).symm)
  let bO : Basis (Fin n) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex eIdx.symm
  let ιO : O →ₗ[ℤ] 𝓞 K :=
    { toFun := fun x => ⟨x.1, hInt x.1 x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M : Matrix (Fin n) (Fin n) ℤ := fun i j => bO.repr (ιO (b i)) j
  have hM_rel : ∀ i, ιO (b i) = ∑ j, M i j • bO j := fun i => (bO.sum_repr (ιO (b i))).symm
  have hbK_li : LinearIndependent ℚ (fun i => (b i : K)) := order_basis_to_K K O b
  let bK : Basis (Fin n) ℚ K := basisOfLinearIndependentOfCardEqFinrank hbK_li (Fintype.card_fin n)
  let b0K : Basis (Fin n) ℚ K := (integralBasis K).reindex eIdx.symm
  have hleft_eq : ∀ x : O, (Algebra.leftMulMatrix b x).map (Int.castRingHom ℚ) =
      Algebra.leftMulMatrix bK (x : K) := by
    intro x; ext i j
    simp only [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, eq_intCast]
    have hx := b.sum_repr (x * b j)
    have hxK : (x : K) * bK j = ∑ k, ((b.repr (x * b j) k : ℤ) : ℚ) • bK k := by
      have := congrArg (fun y : O => (y : K)) hx
      have hval : ((∑ k, b.repr (x * b j) k • b k : O) : K) =
          ∑ k, ((b.repr (x * b j) k : ℤ) : ℚ) • (b k : K) := by
        simp [Algebra.smul_def, zsmul_eq_mul]
      have hbK_apply : ∀ k, (b k : K) = bK k := fun k => by simp [bK]
      have hrhs : ∑ k, ((b.repr (x * b j) k : ℤ) : ℚ) • bK k =
          ∑ k, ((b.repr (x * b j) k : ℤ) : ℚ) • (b k : K) :=
        Finset.sum_congr rfl fun k _ => by rw [hbK_apply]
      rw [hrhs, ← hval]
      have hxval : ((x * b j : O) : K) = (x : K) * bK j := by rw [← hbK_apply]; rfl
      rw [← hxval]
      exact congrArg (fun y : O => (y : K)) hx.symm
    rw [hxK, map_sum]; simp [bK.repr_self, Finsupp.single_apply]
  have hdiscr_eq : (orderDiscr K O b : ℚ) = Algebra.discr ℚ (fun i => (b i : K)) := by
    have htrace : ∀ x : O, (Algebra.trace ℤ O x : ℚ) = Algebra.trace ℚ K (x : K) := fun x => by
      rw [Algebra.trace_eq_matrix_trace b x, Algebra.trace_eq_matrix_trace bK (x : K),
        ← hleft_eq x, Matrix.trace, Matrix.trace]
      simp [Matrix.diag]
      rfl
    unfold orderDiscr Algebra.discr
    rw [show ((Algebra.traceMatrix ℤ b).det : ℚ) =
        ((Algebra.traceMatrix ℤ b).map (Int.castRingHom ℚ)).det from
      RingHom.map_det (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ b)]
    congr 1; ext i j
    simp [Algebra.traceMatrix_apply, htrace]
  have hdisc_rel : (orderDiscr K O b : ℚ) = (M.det : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
    let MQ : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
    have hvec : (fun i => (b i : K)) =
        (MQ.map (algebraMap ℚ K)).mulVec (fun j => (b0K j : K)) := by
      funext i
      have h1 := congrArg (fun x : 𝓞 K => (x : K)) (hM_rel i)
      have hsum : ((∑ j, M i j • bO j : 𝓞 K) : K) = ∑ j, (M i j : ℚ) • (b0K j : K) := by
        simp [b0K, bO, Algebra.smul_def, zsmul_eq_mul, integralBasis_apply]
      have h2 : (b i : K) = ∑ j, (M i j : ℚ) • (b0K j : K) :=
        h1.trans hsum
      rw [h2, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [MQ, Algebra.smul_def]
    rw [hdiscr_eq, hvec, Algebra.discr_of_matrix_mulVec (fun j => (b0K j : K)) MQ]
    have hdet : MQ.det = (M.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) M).symm
    have hdiscrK : Algebra.discr ℚ (fun j => (b0K j : K)) = (NumberField.discr K : ℚ) := by
      rw [NumberField.coe_discr K]
      have hb0_coe : (fun j => (b0K j : K)) = ⇑(integralBasis K) ∘ ⇑(eIdx.symm).symm :=
        Basis.coe_reindex (integralBasis K) eIdx.symm
      rw [hb0_coe]
      exact Algebra.discr_reindex (A := ℚ) (integralBasis K) eIdx.symm
    rw [hdet, hdiscrK]
  let Φ : euclidean.mixedSpace K ≃L[ℝ] (Fin n → ℝ) := sigmaCoordEquiv K
  let vO : Fin n → (Fin n → ℝ) := fun i => Φ (sigma K (b i : K))
  let v0 : Fin n → (Fin n → ℝ) := fun j => Φ (sigma K (bO j : K))
  have hv_rel : ∀ i, vO i = ∑ j, (M i j : ℝ) • v0 j := by
    intro i
    have h1 := congrArg (fun x : 𝓞 K => (x : K)) (hM_rel i)
    have hsum : ((∑ j, M i j • bO j : 𝓞 K) : K) = ∑ j, M i j • (bO j : K) := by
      simp [AddSubmonoidClass.coe_finsetSum]
    have h2 : (b i : K) = ∑ j, M i j • (bO j : K) := by
      change (ιO (b i) : K) = _
      exact h1.trans hsum
    change Φ (sigma K (b i : K)) = _
    rw [h2]
    have hlin : ∀ s : Finset (Fin n),
        Φ (sigma K (∑ j ∈ s, M i j • (bO j : K))) = ∑ j ∈ s, (M i j : ℝ) • v0 j := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [sigma_zero, map_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, sigma_add, map_add, ih]
        congr 1
        have hz : sigma K (M i a • (bO a : K)) = M i a • sigma K (bO a : K) := by
          rw [zsmul_eq_mul]; exact sigma_zsmul K (M i a) (bO a : K)
        rw [hz, map_zsmul, Int.cast_smul_eq_zsmul ℝ]
    exact hlin Finset.univ
  have hcov_int : ZLattice.covolume (euclidean.integerLattice K) =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| := by
    have h1 := ZLattice.covolume_comap (mixedEmbedding.integerLattice K) volume volume
      (euclidean.volumePreserving_toMixed K)
    simpa [euclidean.integerLattice, mixedEmbedding.covolume_integerLattice K] using h1
  have hv0_span : Submodule.span ℤ (Set.range v0) =
      ZLattice.comap ℝ (euclidean.integerLattice K) Φ.symm.toLinearMap := by
    ext y; constructor
    · intro hy
      refine Submodule.span_induction (p := fun z _ => z ∈ ZLattice.comap ℝ (euclidean.integerLattice K) Φ.symm.toLinearMap)
        ?_ (Submodule.zero_mem _) (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
        (fun c a _ ha => Submodule.smul_mem _ c ha) hy
      rintro _ ⟨j, rfl⟩
      change Φ.symm (Φ (sigma K (bO j : K))) ∈ euclidean.integerLattice K
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact ⟨bO j, rfl⟩
    · intro hy
      obtain ⟨α, hα⟩ := (hy : Φ.symm y ∈ euclidean.integerLattice K)
      have hy_eq : y = Φ (sigma K (α : K)) := by
        have h1 : Φ.symm y = sigma K (α : K) := congrArg (euclidean.toMixed K).symm hα.symm
        rw [← h1, ContinuousLinearEquiv.apply_symm_apply]
      rw [hy_eq, ← bO.sum_repr α]
      have hlin : ∀ s : Finset (Fin n),
          Φ (sigma K (∑ j ∈ s, bO.repr α j • (bO j : K))) ∈ Submodule.span ℤ (Set.range v0) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [sigma_zero, map_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, sigma_add, map_add]
          refine Submodule.add_mem _ ?_ ih
          have hz : sigma K (bO.repr α a • (bO a : K)) = bO.repr α a • sigma K (bO a : K) := by
            rw [zsmul_eq_mul]; exact sigma_zsmul K (bO.repr α a) (bO a : K)
          rw [hz, map_zsmul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      have hval : ((∑ j, bO.repr α j • bO j : 𝓞 K) : K) = ∑ j, bO.repr α j • (bO j : K) := by
        simp [AddSubmonoidClass.coe_finset_sum]
      rw [hval]; exact hlin Finset.univ
  have hv0_cov : ZLattice.covolume (Submodule.span ℤ (Set.range v0)) =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)| := by
    rw [hv0_span, ← hcov_int]
    exact ZLattice.covolume_comap (euclidean.integerLattice K) volume volume
      (sigmaCoordEquiv_symm_mp K)
  have hspan_O : Submodule.span ℤ (Set.range vO) =
      ZLattice.comap ℝ (orderLattice K O) Φ.symm.toLinearMap := by
    ext y; constructor
    · intro hy
      refine Submodule.span_induction (p := fun z _ => z ∈ ZLattice.comap ℝ (orderLattice K O) Φ.symm.toLinearMap)
        ?_ (Submodule.zero_mem _) (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
        (fun c a _ ha => Submodule.smul_mem _ c ha) hy
      rintro _ ⟨i, rfl⟩
      change Φ.symm (Φ (sigma K (b i : K))) ∈ orderLattice K O
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact Submodule.subset_span ⟨(b i : K), (b i).2, rfl⟩
    · intro hy
      have : ∀ x ∈ orderLattice K O, Φ x ∈ Submodule.span ℤ (Set.range vO) := by
        intro x hx
        refine Submodule.span_induction (p := fun z _ => Φ z ∈ Submodule.span ℤ (Set.range vO))
          ?_ (by simp) (fun a c _ _ ha hc => by rw [map_add]; exact Submodule.add_mem _ ha hc)
          (fun c a _ ha => by rw [map_zsmul]; exact Submodule.smul_mem _ c ha) hx
        rintro _ ⟨α, hαO, rfl⟩
        have hα_eq : α = ∑ i, b.repr ⟨α, hαO⟩ i • (b i : K) := by
          have := congrArg Subtype.val (b.sum_repr ⟨α, hαO⟩)
          simpa [AddSubmonoidClass.coe_finset_sum] using this.symm
        rw [hα_eq]
        have hlin : ∀ s : Finset (Fin n),
            Φ (sigma K (∑ i ∈ s, b.repr ⟨α, hαO⟩ i • (b i : K))) ∈ Submodule.span ℤ (Set.range vO) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [sigma_zero, map_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, sigma_add, map_add]
            refine Submodule.add_mem _ ?_ ih
            have hz : sigma K (b.repr ⟨α, hαO⟩ a • (b a : K)) =
                b.repr ⟨α, hαO⟩ a • sigma K (b a : K) := by
              rw [zsmul_eq_mul]; exact sigma_zsmul K (b.repr ⟨α, hαO⟩ a) (b a : K)
            rw [hz, map_zsmul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
        exact hlin Finset.univ
      simpa [LinearEquiv.apply_symm_apply] using this (Φ.symm y) hy
  haveI : DiscreteTopology (orderLattice K O) := orderLattice_discrete K O hInt
  haveI : IsZLattice ℝ (orderLattice K O) := orderLattice_isZLattice K O b
  have hvO_cov : ZLattice.covolume (orderLattice K O) =
      ZLattice.covolume (Submodule.span ℤ (Set.range vO)) := by
    rw [hspan_O]
    exact (ZLattice.covolume_comap (orderLattice K O) volume volume
      (sigmaCoordEquiv_symm_mp K)).symm
  have hM_ne : M.det ≠ 0 := by
    intro h0
    have h1 : (orderDiscr K O b : ℚ) = 0 := by rw [hdisc_rel, h0]; simp
    have hbK_eq : (fun i => (b i : K)) = ⇑bK := by funext i; simp [bK]
    exact Algebra.discr_not_zero_of_basis ℚ bK (by rw [← hbK_eq, ← hdiscr_eq, h1])
  let MvO : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => vO i j
  let Mv0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => v0 i j
  have hdet_mul : |MvO.det| = |(M.det : ℝ)| * |Mv0.det| := by
    have hmat : MvO = (M.map (Int.castRingHom ℝ)) * Mv0 := by
      ext i j; simp only [MvO, Mv0, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, eq_intCast]
      rw [hv_rel i, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply]
    rw [hmat, Matrix.det_mul, abs_mul]; congr 1
    have hd : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [hd]
  have hv0_li : LinearIndependent ℝ v0 := by
    have hspan_top : Submodule.span ℝ (Set.range v0) = ⊤ := by
      have hlat : Submodule.span ℤ (Set.range (fun j => mixedEmbedding K (bO j : K))) =
          mixedEmbedding.integerLattice K := by
        ext z; constructor
        · intro hz
          refine Submodule.span_induction (p := fun w _ => w ∈ mixedEmbedding.integerLattice K)
            ?_ (Submodule.zero_mem _) (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
            (fun c a _ ha => Submodule.smul_mem _ c ha) hz
          rintro _ ⟨j, rfl⟩; exact ⟨bO j, rfl⟩
        · rintro ⟨α, rfl⟩
          have hval : ((∑ j, bO.repr α j • bO j : 𝓞 K) : K) = ∑ j, bO.repr α j • (bO j : K) := by
            simp [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower]
          change mixedEmbedding K (α : K) ∈ _
          rw [← bO.sum_repr α, hval]
          have hlin : ∀ s : Finset (Fin n),
              mixedEmbedding K (∑ j ∈ s, bO.repr α j • (bO j : K)) ∈
                Submodule.span ℤ (Set.range (fun j => mixedEmbedding K (bO j : K))) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp [map_zero]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, map_add]
              refine Submodule.add_mem _ ?_ ih
              rw [zsmul_eq_mul, map_mul, map_intCast, ← zsmul_eq_mul]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
          exact hlin Finset.univ
      have heq_span : Submodule.span ℝ (Set.range (fun j => mixedEmbedding K (bO j : K))) = ⊤ := by
        have htop : Submodule.span ℝ (mixedEmbedding.integerLattice K : Set (mixedEmbedding.mixedSpace K)) = ⊤ :=
          IsZLattice.span_top
        rw [← htop, ← hlat]
        exact le_antisymm (Submodule.span_mono Submodule.subset_span)
          (Submodule.span_le.mpr fun x hx =>
            Submodule.span_induction (p := fun w _ => w ∈ Submodule.span ℝ (Set.range (fun j => mixedEmbedding K (bO j : K))))
              (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
              (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
              (fun c a _ ha => by rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ ha) hx)
      have hcomp : Set.range (fun j => sigma K (bO j : K)) =
          (euclidean.toMixed K).symm.toLinearMap '' Set.range (fun j => mixedEmbedding K (bO j : K)) := by
        ext z; simp [sigma]
      have hcomp2 : Set.range v0 = Φ.toLinearMap '' Set.range (fun j => sigma K (bO j : K)) := by
        ext z; simp [v0]
      have hmap1 : Submodule.span ℝ (Set.range (fun j => sigma K (bO j : K))) = ⊤ := by
        rw [hcomp, ← Submodule.map_span (euclidean.toMixed K).symm.toLinearMap, heq_span,
          Submodule.map_top, LinearMap.range_eq_top.mpr (euclidean.toMixed K).symm.surjective]
      rw [hcomp2, ← Submodule.map_span Φ.toLinearMap, hmap1, Submodule.map_top,
        LinearMap.range_eq_top.mpr Φ.surjective]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge
      (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hvO_li : LinearIndependent ℝ vO := by
    have hdet_ne : MvO.det ≠ 0 := by
      intro h0
      have hv0_det : Mv0.det ≠ 0 := by
        let B0 : Basis (Fin n) ℝ (Fin n → ℝ) :=
          basisOfLinearIndependentOfCardEqFinrank hv0_li (by rw [Fintype.card_fin, Module.finrank_fin_fun])
        have h1 : Mv0 = ((Pi.basisFun ℝ (Fin n)).toMatrix B0)ᵀ := by
          ext i j; simp [Mv0, B0, Matrix.of_apply, Basis.toMatrix_apply]
        rw [h1, Matrix.det_transpose]
        have hmul1 : (B0.toMatrix (Pi.basisFun ℝ (Fin n))) * ((Pi.basisFun ℝ (Fin n)).toMatrix B0) = 1 := by
          rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]
        have hdm := congrArg Matrix.det hmul1
        rw [Matrix.det_mul, Matrix.det_one] at hdm
        exact right_ne_zero_of_mul (hdm.symm ▸ one_ne_zero)
      rw [h0, abs_zero] at hdet_mul
      exact (mul_eq_zero.mp hdet_mul.symm).elim
        (fun h => Int.cast_ne_zero.mpr hM_ne (abs_eq_zero.mp h))
        (fun h => hv0_det (abs_eq_zero.mp h))
    exact Matrix.linearIndependent_rows_of_det_ne_zero hdet_ne
  have hcov_B0 : ZLattice.covolume (Submodule.span ℤ (Set.range v0)) = |Mv0.det| := by
    haveI : DiscreteTopology (Submodule.span ℤ (Set.range v0)) := by
      rw [hv0_span]; infer_instance
    haveI : IsZLattice ℝ (Submodule.span ℤ (Set.range v0)) := ⟨by
      have h1 : Submodule.span ℝ (Submodule.span ℤ (Set.range v0) : Set (Fin n → ℝ)) =
          Submodule.span ℝ (Set.range v0) :=
        le_antisymm (Submodule.span_le.mpr fun y hy =>
          Submodule.span_induction (fun z hz => Submodule.subset_span hz) (Submodule.zero_mem _)
            (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
            (fun r a _ ha => by rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ ha) hy)
          (Submodule.span_mono Submodule.subset_span)
      rw [h1]
      exact hv0_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])⟩
    let b0Z : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range v0)) :=
      Basis.span (R := ℤ) (hv0_li.restrict_scalars (fun a c h => by
        exact_mod_cast (by simpa [zsmul_eq_mul] using h : (a : ℝ) = (c : ℝ))))
    have h1 := ZLattice.covolume_eq_det (Submodule.span ℤ (Set.range v0)) b0Z
    have hmat_eq : Matrix.of (Subtype.val ∘ ⇑b0Z) = Mv0 := by
      ext i j; simp [b0Z, Mv0, Matrix.of_apply, Basis.span_apply]
    rwa [hmat_eq] at h1
  have hcov_BO : ZLattice.covolume (Submodule.span ℤ (Set.range vO)) = |MvO.det| := by
    haveI : DiscreteTopology (Submodule.span ℤ (Set.range vO)) := by
      rw [hspan_O]; infer_instance
    haveI : IsZLattice ℝ (Submodule.span ℤ (Set.range vO)) := ⟨by
      have h1 : Submodule.span ℝ (Submodule.span ℤ (Set.range vO) : Set (Fin n → ℝ)) =
          Submodule.span ℝ (Set.range vO) :=
        le_antisymm (Submodule.span_le.mpr fun y hy =>
          Submodule.span_induction (fun z hz => Submodule.subset_span hz) (Submodule.zero_mem _)
            (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
            (fun r a _ ha => by rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ ha) hy)
          (Submodule.span_mono Submodule.subset_span)
      rw [h1]
      exact hvO_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])⟩
    let bOZ : Basis (Fin n) ℤ (Submodule.span ℤ (Set.range vO)) :=
      Basis.span (R := ℤ) (hvO_li.restrict_scalars (fun a c h => by
        exact_mod_cast (by simpa [zsmul_eq_mul] using h : (a : ℝ) = (c : ℝ))))
    have h1 := ZLattice.covolume_eq_det (Submodule.span ℤ (Set.range vO)) bOZ
    have hmat_eq : Matrix.of (Subtype.val ∘ ⇑bOZ) = MvO := by
      ext i j; simp [bOZ, MvO, Matrix.of_apply, Basis.span_apply]
    rwa [hmat_eq] at h1
  have hres_cov : ZLattice.covolume (orderLattice K O) =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(orderDiscr K O b : ℝ)| := by
    rw [hvO_cov, hcov_BO, hdet_mul, ← hcov_B0, hv0_cov]
    have hsqrt_disc : |(M.det : ℝ)| * Real.sqrt |(NumberField.discr K : ℝ)| =
        Real.sqrt |(orderDiscr K O b : ℝ)| := by
      have hd_real : (orderDiscr K O b : ℝ) = (M.det : ℝ) ^ 2 * (NumberField.discr K : ℝ) := by
        exact_mod_cast hdisc_rel
      rw [hd_real, abs_mul, abs_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [mul_left_comm, hsqrt_disc]
  exact ⟨hres_cov, by rw [← hcov_BO, ← hvO_cov, hres_cov]⟩

private lemma order_covolume (K : Type) [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ α ∈ O, IsIntegral ℤ α) (b : Basis (Fin (finrank ℚ K)) ℤ O) :
    ZLattice.covolume (orderLattice K O) =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(orderDiscr K O b : ℝ)| :=
  (order_covolume_both K O hInt b).1

/-! ### Part 4b: Minkowski's second theorem for the cube `[-1, 1]^n` -/

private abbrev Torus (k : ℕ) := Fin k → AddCircle (1 : ℝ)

private def toTorus (k : ℕ) : (Fin k → ℝ) →+ Torus k where
  toFun x i := (x i : AddCircle (1 : ℝ))
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

private lemma toTorus_continuous (k : ℕ) : Continuous (toTorus k) :=
  continuous_pi fun i => continuous_quot_mk.comp (continuous_apply i)

private lemma toTorus_isOpenMap (k : ℕ) : IsOpenMap (toTorus k) := by
  intro S hS
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.isOpen_iff] at hS
  obtain ⟨ε, hε, hball⟩ := hS x hx
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), fun y hy => ?_⟩
  have hpre : ∀ i : Fin k, ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = y i ∧ |t - x i| < min ε (1 / 4) := by
    intro i
    have hi : dist (y i) (x i : AddCircle (1 : ℝ)) < min ε (1 / 4) :=
      lt_of_le_of_lt (dist_le_pi_dist y (toTorus k x) i) hy
    let t0 : ℝ := (y i).out
    have ht0 : (t0 : AddCircle (1 : ℝ)) = y i := QuotientAddGroup.out_eq' (y i)
    have hnorm : ‖((t0 - x i : ℝ) : AddCircle (1 : ℝ))‖ < min ε (1 / 4) := by
      have hd : dist (y i) (x i : AddCircle (1 : ℝ)) = ‖((t0 - x i : ℝ) : AddCircle (1 : ℝ))‖ := by
        rw [← ht0, dist_eq_norm, ← QuotientAddGroup.mk_sub]
      rw [← hd]
      exact hi
    rw [AddCircle.norm_eq, inv_one, one_mul, mul_one] at hnorm
    refine ⟨t0 - (round (t0 - x i) : ℝ), ?_, by
      convert hnorm using 2; ring⟩
    rw [QuotientAddGroup.mk_sub, ht0,
      show ((round (t0 - x i) : ℝ) : AddCircle (1 : ℝ)) = 0 by
        rw [show (round (t0 - x i) : ℝ) = round (t0 - x i) • (1 : ℝ) by simp,
          AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero],
      sub_zero]
  let t : Fin k → ℝ := fun i => (hpre i).choose
  refine ⟨t, hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    exact lt_of_lt_of_le ((hpre i).choose_spec.2) (min_le_left _ _)), ?_⟩
  funext i
  exact (hpre i).choose_spec.1

private lemma torus_volume_univ (k : ℕ) : volume (Set.univ : Set (Torus k)) = 1 := by
  have : (Set.univ : Set (Torus k)) = Set.univ.pi (fun _ : Fin k => (Set.univ : Set (AddCircle (1 : ℝ)))) := by
    ext x; simp
  rw [this, volume_pi_pi]
  simp [AddCircle.measure_univ]

private lemma torus_translate_volume (k : ℕ) (S : Set (Fin k → ℝ)) (v : Fin k → ℝ) :
    volume (toTorus k '' ((· + v) '' S)) = volume (toTorus k '' S) := by
  have hImg : toTorus k '' ((· + v) '' S) = (· + toTorus k v) '' (toTorus k '' S) := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨toTorus k x, ⟨x, hx, rfl⟩, (map_add (toTorus k) x v).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x + v, ⟨x, hx, rfl⟩, map_add (toTorus k) x v⟩
  rw [hImg]
  have hpre : (· + toTorus k v) '' (toTorus k '' S) = (· + (-toTorus k v)) ⁻¹' (toTorus k '' S) := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro hy; exact ⟨y + (-toTorus k v), hy, by abel⟩
  rw [hpre, measure_preimage_add_right]

private lemma addCircle_measure_singleton_zero :
    volume ({(0 : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) = 0 := by
  let mkC : ℝ → AddCircle (1 : ℝ) := fun r => (r : AddCircle (1 : ℝ))
  have h1 : MeasurePreserving mkC (volume.restrict (Set.Ioc (0 : ℝ) 1)) volume := by
    simpa [zero_add] using (AddCircle.measurePreserving_mk (1 : ℝ) 0)
  have hmkC : Measurable mkC := h1.measurable
  have hpre := h1.measure_preimage (measurableSet_singleton (0 : AddCircle (1 : ℝ))).nullMeasurableSet
  rw [← hpre, Measure.restrict_apply ((measurableSet_singleton _).preimage hmkC)]
  refine measure_mono_null ?_ (Real.volume_singleton (a := (1 : ℝ)))
  rintro r ⟨hr0, hrI⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hr0
  change (r : AddCircle (1 : ℝ)) = 0 at hr0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hr0
  obtain ⟨m, hm⟩ := hr0
  simp only [zsmul_eq_mul, mul_one] at hm
  have h1m : 0 < m := by exact_mod_cast (by linarith [hrI.1] : (0 : ℝ) < m)
  have h2m : m ≤ 1 := by exact_mod_cast (by linarith [hrI.2] : (m : ℝ) ≤ 1)
  have hm1 : m = 1 := by omega
  rw [Set.mem_singleton_iff, ← hm, hm1, Int.cast_one]

private lemma torus_hyperplane_null (k : ℕ) (i : Fin k) :
    volume ({y : Torus k | y i = 0}) = 0 := by
  have hsub : {y : Torus k | y i = 0} ⊆
      Set.univ.pi (fun j : Fin k => if j = i then ({0} : Set (AddCircle (1 : ℝ))) else Set.univ) := by
    intro y hy j _
    by_cases hji : j = i
    · subst hji; simpa using hy
    · simp [hji]
  refine le_antisymm ?_ bot_le
  calc volume ({y : Torus k | y i = 0})
      ≤ volume (Set.univ.pi (fun j : Fin k =>
          if j = i then ({0} : Set (AddCircle (1 : ℝ))) else Set.univ)) := measure_mono hsub
    _ = ∏ j : Fin k, volume (if j = i then ({0} : Set (AddCircle (1 : ℝ))) else Set.univ) :=
        Measure.pi_pi _ _
    _ = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [addCircle_measure_singleton_zero]

private lemma real_hyperplane_null (k : ℕ) (i : Fin k) (r : ℝ) :
    volume ({x : Fin k → ℝ | x i = r}) = 0 := by
  have hsub : {x : Fin k → ℝ | x i = r} =
      Set.univ.pi (fun j : Fin k => if j = i then ({r} : Set ℝ) else Set.univ) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
    constructor
    · intro hx j; by_cases hji : j = i
      · subst hji; simpa using hx
      · simp [hji]
    · intro hx; simpa using hx i
  rw [hsub, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma toTorus_measurePreserving_Ioo (k : ℕ) :
    MeasurePreserving (toTorus k)
      (volume.restrict (Set.univ.pi fun _ : Fin k => Set.Ioo (0 : ℝ) 1)) volume := by
  have hIoo_ae : (volume.restrict (Set.univ.pi fun _ : Fin k => Set.Ioo (0 : ℝ) 1)) =
      volume.restrict (Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1) := by
    refine Measure.restrict_congr_set ?_
    have hdiff : (Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1) \
        (Set.univ.pi fun _ : Fin k => Set.Ioo (0 : ℝ) 1) ⊆
        ⋃ i : Fin k, {x : Fin k → ℝ | x i = 0} := by
      intro x ⟨hco, hnoo⟩
      simp only [Set.mem_univ_pi, Set.mem_Ioo, not_forall, not_and] at hnoo
      obtain ⟨i, hi⟩ := hnoo
      have hci := hco i (Set.mem_univ i)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change x i = 0
      by_contra h0
      exact hi (lt_of_le_of_ne hci.1 (Ne.symm h0)) hci.2
    have hsub : (Set.univ.pi fun _ : Fin k => Set.Ioo (0 : ℝ) 1) ⊆
        Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1 :=
      Set.pi_mono fun _ _ => Set.Ioo_subset_Ico_self
    have hnull : volume ((Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1) \
        (Set.univ.pi fun _ : Fin k => Set.Ioo (0 : ℝ) 1)) = 0 :=
      measure_mono_null hdiff (measure_iUnion_null fun i => real_hyperplane_null k i 0)
    exact Filter.eventuallyEq_set.mpr (measure_mono_null (fun x hx => by
      change ¬ ((x ∈ Set.univ.pi fun _ : Fin k => Set.Ioo (0 : ℝ) 1) ↔
        (x ∈ Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1)) at hx
      by_cases hco : x ∈ Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1
      · exact ⟨hco, fun hoo => hx ⟨fun _ => hco, fun _ => hoo⟩⟩
      · exfalso; exact hx ⟨fun hoo => hsub hoo, fun hc => absurd hc hco⟩) hnull)
  rw [hIoo_ae]
  let mkC : ℝ → AddCircle (1 : ℝ) := fun r => (r : AddCircle (1 : ℝ))
  have h1 : MeasurePreserving mkC (volume.restrict (Set.Ioc (0 : ℝ) 1)) volume := by
    simpa [zero_add] using (AddCircle.measurePreserving_mk 1 0)
  have hmkC : Measurable mkC := h1.measurable
  have hIco_Ioc : (volume.restrict (Set.univ.pi fun _ : Fin k => Set.Ico (0 : ℝ) 1)) =
      volume.restrict (Set.univ.pi fun _ : Fin k => Set.Ioc (0 : ℝ) 1) := by
    refine Measure.restrict_congr_set ?_
    refine Filter.eventuallyEq_set.mpr ?_
    refine measure_mono_null ?_ (measure_iUnion_null fun i : Fin k =>
      measure_union_null (real_hyperplane_null k i 0) (real_hyperplane_null k i 1))
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ico, Set.mem_Ioc] at hx
    by_cases hco : ∀ i : Fin k, 0 ≤ x i ∧ x i < 1
    · have hnoc : ¬ (∀ i : Fin k, 0 < x i ∧ x i ≤ 1) := fun hoc => hx ⟨fun _ => hoc, fun _ => hco⟩
      push_neg at hnoc; obtain ⟨i, hi⟩ := hnoc
      have hci := hco i
      refine Set.mem_iUnion.mpr ⟨i, Or.inl ?_⟩
      change x i = 0
      by_contra h0
      exact not_le.mpr (hi (lt_of_le_of_ne hci.1 (Ne.symm h0))) hci.2.le
    · have hoc : ∀ i : Fin k, 0 < x i ∧ x i ≤ 1 := by
        by_contra hnoc; exact hx ⟨fun hc => absurd hc hco, fun ho => absurd ho hnoc⟩
      push_neg at hco; obtain ⟨i, hi⟩ := hco
      have hci := hoc i
      refine Set.mem_iUnion.mpr ⟨i, Or.inr ?_⟩
      change x i = 1
      by_contra h1ne
      exact not_lt.mpr (hi hci.1.le) (lt_of_le_of_ne hci.2 h1ne)
  rw [hIco_Ioc]
  refine ⟨(toTorus_continuous k).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (toTorus_continuous k).measurable (MeasurableSet.univ_pi hs)]
  have hpre : toTorus k ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => mkC ⁻¹' s i) := by
    ext x; simp [toTorus, mkC]
  have hpi : (Set.univ.pi fun i => mkC ⁻¹' s i) ∩ (Set.univ.pi fun _ : Fin k => Set.Ioc (0 : ℝ) 1) =
      Set.univ.pi fun i => mkC ⁻¹' s i ∩ Set.Ioc (0 : ℝ) 1 := by
    ext x; simp [forall_and]
  rw [hpre, Measure.restrict_apply (MeasurableSet.univ_pi fun i => (hs i).preimage hmkC),
    hpi, volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := h1.measure_preimage (hs i).nullMeasurableSet
  rw [Measure.restrict_apply ((hs i).preimage hmkC)] at hi
  exact hi

private lemma toTorus_inj_volume (k : ℕ) (S : Set (Fin k → ℝ)) (hS : IsOpen S)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i, ∃ m : ℤ, x i - y i = m) → x = y) :
    volume (toTorus k '' S) = volume S := by
  let openCell (m : Fin k → ℤ) : Set (Fin k → ℝ) :=
    Set.univ.pi fun i => Set.Ioo (m i : ℝ) ((m i : ℝ) + 1)
  let bdry : Set (Fin k → ℝ) := ⋃ (i : Fin k) (r : ℤ), {x : Fin k → ℝ | x i = (r : ℝ)}
  have hbdry_null : volume bdry = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun r => real_hyperplane_null k i (r : ℝ)
  have hbdry_T_null : volume (toTorus k '' bdry) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null fun i => torus_hyperplane_null k i)
    rintro _ ⟨x, hx, rfl⟩
    simp only [bdry, Set.mem_iUnion, Set.mem_setOf_eq] at hx
    obtain ⟨i, r, hr⟩ := hx
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change ((x i : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [hr, show (r : ℝ) = r • (1 : ℝ) by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have hcov : ∀ x : Fin k → ℝ, x ∉ bdry → ∃! m : Fin k → ℤ, x ∈ openCell m := by
    intro x hx
    refine ⟨fun i => ⌊x i⌋, ?_, ?_⟩
    · intro i _
      have hne : x i ≠ (⌊x i⌋ : ℝ) := fun heq =>
        hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⌊x i⌋, heq⟩⟩)
      exact ⟨lt_of_le_of_ne (Int.floor_le (x i)) (Ne.symm hne), Int.lt_floor_add_one (x i)⟩
    · intro m hm
      funext i
      have hi := hm i (Set.mem_univ i)
      exact (Int.floor_eq_iff.mpr ⟨hi.1.le, hi.2⟩).symm
  have hU_S : S \ bdry = ⋃ m : Fin k → ℤ, (S ∩ openCell m) := by
    ext x; simp only [Set.mem_diff, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨hxS, hxb⟩; obtain ⟨m, hm, _⟩ := hcov x hxb; exact ⟨m, hxS, hm⟩
    · rintro ⟨m, hxS, hxc⟩
      refine ⟨hxS, fun hxb => ?_⟩
      simp only [bdry, Set.mem_iUnion, Set.mem_setOf_eq] at hxb
      obtain ⟨i, r, hr⟩ := hxb
      have hi := hxc i (Set.mem_univ i)
      rw [hr] at hi
      have h1 : m i < r := by exact_mod_cast hi.1
      have h2 : r < m i + 1 := by exact_mod_cast hi.2
      omega
  have hopen_piece : ∀ m, IsOpen (S ∩ openCell m) := fun m =>
    hS.inter (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
  have hdisj_S : Pairwise (Function.onFun Disjoint fun m : Fin k → ℤ => S ∩ openCell m) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr fun x ⟨_, hx₁⟩ ⟨_, hx₂⟩ => hne ?_
    have hxb : x ∉ bdry := fun hxb => by
      simp only [bdry, Set.mem_iUnion, Set.mem_setOf_eq] at hxb
      obtain ⟨i, r, hr⟩ := hxb
      have hi := hx₁ i (Set.mem_univ i)
      rw [hr] at hi
      have h1 : m₁ i < r := by exact_mod_cast hi.1
      have h2 : r < m₁ i + 1 := by exact_mod_cast hi.2
      omega
    obtain ⟨m, _, huniq⟩ := hcov x hxb
    exact (huniq m₁ hx₁).trans (huniq m₂ hx₂).symm
  have hdisj_T : Pairwise (Function.onFun Disjoint fun m : Fin k → ℤ => toTorus k '' (S ∩ openCell m)) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hdiff : ∀ i, ∃ m : ℤ, x₁ i - x₂ i = m := by
      intro i
      have hi : ((x₁ i : ℝ) : AddCircle (1 : ℝ)) = ((x₂ i : ℝ) : AddCircle (1 : ℝ)) :=
        (congrFun heq i).symm
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
      obtain ⟨m, hm⟩ := hi
      exact ⟨-m, by simp only [zsmul_eq_mul, mul_one] at hm; push_cast; linarith⟩
    have hx_eq : x₁ = x₂ := hinj x₁ hx₁.1 x₂ hx₂.1 hdiff
    subst hx_eq
    exact Set.disjoint_left.mp (hdisj_S hne) hx₁ hx₂
  have hpiece : ∀ m : Fin k → ℤ, volume (toTorus k '' (S ∩ openCell m)) = volume (S ∩ openCell m) := by
    intro m
    let T0 : Set (Fin k → ℝ) := (· + (fun i => -(m i : ℝ))) '' (S ∩ openCell m)
    have hT0_open : IsOpen T0 := (isOpenMap_add_right _) _ (hopen_piece m)
    have hT0_sub : T0 ⊆ Set.univ.pi (fun _ : Fin k => Set.Ioo (0 : ℝ) 1) := by
      rintro _ ⟨x, ⟨_, hxc⟩, rfl⟩ i _
      have hi := hxc i (Set.mem_univ i)
      simp only [Set.mem_Ioo] at hi ⊢
      simp only [Pi.add_apply]; constructor <;> linarith
    have htrans := torus_translate_volume k (S ∩ openCell m) (fun i => -(m i : ℝ))
    rw [← htrans]
    have hvol_T0 : volume T0 = volume (S ∩ openCell m) := by
      have : T0 = (· + (fun i => (m i : ℝ))) ⁻¹' (S ∩ openCell m) := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [Set.mem_preimage]
          convert hx using 1; funext i; simp
        · intro hy; exact ⟨y + (fun i => (m i : ℝ)), hy, by funext i; simp⟩
      rw [this, measure_preimage_add_right]
    rw [← hvol_T0]
    have hmp := toTorus_measurePreserving_Ioo k
    have hsub_inj : Set.InjOn (toTorus k) (Set.univ.pi fun _ : Fin k => Set.Ioo (0 : ℝ) 1) := by
      intro x hx y hy heq
      funext i
      have hi := congrFun heq i
      change ((x i : ℝ) : AddCircle (1 : ℝ)) = ((y i : ℝ) : AddCircle (1 : ℝ)) at hi
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
      obtain ⟨r, hr⟩ := hi
      simp only [zsmul_eq_mul, mul_one] at hr
      have hxi := hx i (Set.mem_univ i)
      have hyi := hy i (Set.mem_univ i)
      simp only [Set.mem_Ioo] at hxi hyi
      have hr0 : r = 0 := by
        by_contra hrn
        rcases lt_or_gt_of_ne hrn with hlt | hgt
        · have : (r : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hlt)
          linarith [hxi.1, hyi.2, hr]
        · have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Int.add_one_le_of_lt hgt)
          linarith [hxi.2, hyi.1, hr]
      simp only [hr0, Int.cast_zero] at hr
      linarith
    have hpre_eq : toTorus k ⁻¹' (toTorus k '' T0) ∩
        Set.univ.pi (fun _ : Fin k => Set.Ioo (0 : ℝ) 1) = T0 := by
      ext y; constructor
      · rintro ⟨⟨x, hx, hxy⟩, hy⟩; rwa [← hsub_inj (hT0_sub hx) hy hxy]
      · intro hy; exact ⟨⟨y, hy, rfl⟩, hT0_sub hy⟩
    have hmeas_img : MeasurableSet (toTorus k '' T0) := (toTorus_isOpenMap k T0 hT0_open).measurableSet
    have hvol_eq := hmp.measure_preimage hmeas_img.nullMeasurableSet
    rw [Measure.restrict_apply (hmeas_img.preimage (toTorus_continuous k).measurable), hpre_eq] at hvol_eq
    exact hvol_eq.symm
  have hdiff_eq_T : volume (toTorus k '' (S \ bdry)) = volume (toTorus k '' S) := by
    refine le_antisymm (measure_mono (Set.image_mono Set.diff_subset)) ?_
    calc volume (toTorus k '' S)
        ≤ volume (toTorus k '' (S \ bdry) ∪ toTorus k '' bdry) := measure_mono (by
            rintro _ ⟨x, hx, rfl⟩
            by_cases hxb : x ∈ bdry
            · exact Or.inr ⟨x, hxb, rfl⟩
            · exact Or.inl ⟨x, ⟨hx, hxb⟩, rfl⟩)
      _ ≤ volume (toTorus k '' (S \ bdry)) + volume (toTorus k '' bdry) := measure_union_le _ _
      _ = volume (toTorus k '' (S \ bdry)) := by rw [hbdry_T_null, add_zero]
  have hdiff_eq_S : volume (S \ bdry) = volume S := by
    rw [measure_diff_null hbdry_null]
  rw [← hdiff_eq_T, ← hdiff_eq_S, hU_S, Set.image_iUnion,
    measure_iUnion hdisj_T (fun m => (toTorus_isOpenMap k _ (hopen_piece m)).measurableSet),
    measure_iUnion hdisj_S (fun m => (hopen_piece m).measurableSet)]
  exact tsum_congr hpiece

private def finSplitEquiv (n j : ℕ) (hj : j ≤ n) : Fin n ≃ Fin j ⊕ Fin (n - j) where
  toFun i := if h : i.val < j then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - j, by omega⟩
  invFun
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr b => ⟨j + b.val, by omega⟩
  left_inv i := by
    dsimp only; split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp only; omega)
  right_inv
    | Sum.inl a => by simp [a.isLt]
    | Sum.inr b => by simp [show ¬ (j + b.val < j) by omega]

private def realSplit (n j : ℕ) (hj : j ≤ n) :
    (Fin n → ℝ) ≃ᵐ (Fin j → ℝ) × (Fin (n - j) → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finSplitEquiv n j hj)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin (n - j) => ℝ))

private lemma realSplit_mp (n j : ℕ) (hj : j ≤ n) :
    MeasurePreserving (realSplit n j hj) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin j ⊕ Fin (n - j) => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (finSplitEquiv n j hj))

private def torusSplit (n j : ℕ) (hj : j ≤ n) :
    Torus n ≃ᵐ Torus j × Torus (n - j) :=
  (MeasurableEquiv.piCongrLeft (fun _ => AddCircle (1 : ℝ)) (finSplitEquiv n j hj)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin (n - j) => AddCircle (1 : ℝ)))

private lemma torusSplit_mp (n j : ℕ) (hj : j ≤ n) :
    MeasurePreserving (torusSplit n j hj) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin j ⊕ Fin (n - j) => AddCircle (1 : ℝ))).comp
    (volume_measurePreserving_piCongrLeft (fun _ => AddCircle (1 : ℝ)) (finSplitEquiv n j hj))

private lemma torusSplit_comm (n j : ℕ) (hj : j ≤ n) (x : Fin n → ℝ) :
    torusSplit n j hj (toTorus n x) =
      (toTorus j (realSplit n j hj x).1, toTorus (n - j) (realSplit n j hj x).2) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · simp [torusSplit, realSplit, toTorus, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  · simp [torusSplit, realSplit, toTorus, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

private lemma slice_volume_measurable (n j : ℕ) (hj : j ≤ n) (S : Set (Fin n → ℝ)) (hS : IsOpen S) :
    Measurable (fun z : Fin (n - j) → ℝ =>
      volume (toTorus j '' {y : Fin j → ℝ | (realSplit n j hj).symm (y, z) ∈ S})) := by
  let S' : Set ((Fin j → ℝ) × (Fin (n - j) → ℝ)) := (realSplit n j hj) '' S
  have hS'_open : IsOpen S' := by
    have hcont : Continuous (realSplit n j hj).symm := by
      refine continuous_pi fun i => ?_
      have heq : (fun p : (Fin j → ℝ) × (Fin (n - j) → ℝ) => (realSplit n j hj).symm p i) =
          fun p => Sum.elim p.1 p.2 (finSplitEquiv n j hj i) := by
        funext p
        simp [realSplit, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft]
        cases finSplitEquiv n j hj i <;> rfl
      rw [heq]
      cases finSplitEquiv n j hj i with
      | inl a => exact (continuous_apply a).comp continuous_fst
      | inr b => exact (continuous_apply b).comp continuous_snd
    simpa [S', MeasurableEquiv.image_eq_preimage_symm] using hS.preimage hcont
  let f : (Fin (n - j) → ℝ) → ℝ≥0∞ := fun z =>
    volume (toTorus j '' {y : Fin j → ℝ | (y, z) ∈ S'})
  have hf_eq : (fun z => volume (toTorus j '' {y : Fin j → ℝ | (realSplit n j hj).symm (y, z) ∈ S})) = f := by
    funext z; congr 2; ext y
    simp only [S', Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hy; exact ⟨(realSplit n j hj).symm (y, z), hy, (realSplit n j hj).apply_symm_apply _⟩
    · rintro ⟨x, hx, hxe⟩; rwa [← hxe, (realSplit n j hj).symm_apply_apply]
  rw [hf_eq]
  refine LowerSemicontinuous.measurable ?_
  intro z₀ c hc
  let W (m : ℕ) : Set (Fin j → ℝ) :=
    {y : Fin j → ℝ | ∃ r : ℝ, 0 < r ∧ Metric.ball y r ×ˢ Metric.ball z₀ (1 / (m + 1 : ℝ)) ⊆ S'}
  have hW_open : ∀ m, IsOpen (W m) := by
    intro m; rw [Metric.isOpen_iff]
    rintro y ⟨r, hr, hsub⟩
    refine ⟨r, hr, fun y' hy' => ?_⟩
    refine ⟨r - dist y' y, sub_pos.mpr hy', fun p hp => hsub ⟨?_, hp.2⟩⟩
    exact lt_of_le_of_lt (dist_triangle p.1 y' y) (by linarith [hp.1, Metric.mem_ball.mp hp.1])
  have hW_mono : Monotone W := by
    intro m₁ m₂ hm y ⟨r, hr, hsub⟩
    refine ⟨r, hr, fun p hp => hsub ⟨hp.1, lt_of_lt_of_le (Metric.mem_ball.mp hp.2) ?_⟩⟩
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hW_union : (⋃ m : ℕ, toTorus j '' W m) = toTorus j '' {y : Fin j → ℝ | (y, z₀) ∈ S'} := by
    rw [← Set.image_iUnion]
    congr 1; ext y; simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨m, r, hr, hsub⟩
      exact hsub ⟨Metric.mem_ball_self hr, Metric.mem_ball_self (by positivity)⟩
    · intro hy
      rw [Metric.isOpen_iff] at hS'_open
      obtain ⟨ε, hε, hball⟩ := hS'_open (y, z₀) hy
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      refine ⟨m, ε, hε, fun p hp => hball ?_⟩
      change max (dist p.1 y) (dist p.2 z₀) < ε
      exact max_lt hp.1 (lt_trans hp.2 hm)
  have hsup : ⨆ m : ℕ, volume (toTorus j '' W m) = volume (toTorus j '' {y : Fin j → ℝ | (y, z₀) ∈ S'}) := by
    rw [← hW_union]
    exact (Monotone.measure_iUnion fun m₁ m₂ hm => Set.image_mono (hW_mono hm)).symm
  rw [show f z₀ = ⨆ m : ℕ, volume (toTorus j '' W m) from hsup.symm, gt_iff_lt, lt_iSup_iff] at hc
  obtain ⟨m, hm⟩ := hc
  filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))] with z hz
  refine lt_of_lt_of_le hm (measure_mono (Set.image_mono ?_))
  rintro y ⟨r, hr, hsub⟩
  exact hsub ⟨Metric.mem_ball_self hr, hz⟩

private lemma toTorus_split_lintegral (n j : ℕ) (hj : j ≤ n) (S : Set (Fin n → ℝ)) (hS : IsOpen S)
    (hdisj : ∀ x ∈ S, ∀ y ∈ S, (∀ i, ∃ m : ℤ, x i - y i = m) →
      ∀ i : Fin n, j ≤ i.val → x i = y i) :
    volume (toTorus n '' S) =
      ∫⁻ z : Fin (n - j) → ℝ,
        volume (toTorus j '' {y : Fin j → ℝ | (realSplit n j hj).symm (y, z) ∈ S}) := by
  let sl (z : Fin (n - j) → ℝ) : Set (Fin j → ℝ) := {y | (realSplit n j hj).symm (y, z) ∈ S}
  have hsl_open : ∀ z, IsOpen (sl z) := fun z => by
    have hcont : Continuous (fun y : Fin j → ℝ => (realSplit n j hj).symm (y, z)) := by
      refine continuous_pi fun i => ?_
      have heq : (fun y : Fin j → ℝ => (realSplit n j hj).symm (y, z) i) =
          fun y => Sum.elim y z (finSplitEquiv n j hj i) := by
        funext y
        simp [realSplit, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft]
        cases finSplitEquiv n j hj i <;> rfl
      rw [heq]
      cases finSplitEquiv n j hj i with
      | inl a => exact continuous_apply a
      | inr b => exact continuous_const
    exact hS.preimage hcont
  let T' : Set (Torus j × Torus (n - j)) := torusSplit n j hj '' (toTorus n '' S)
  have hT'_meas : MeasurableSet T' :=
    ((torusSplit n j hj).measurableSet_image).mpr (toTorus_isOpenMap n S hS).measurableSet
  have hvol_eq : volume (toTorus n '' S) = ∫⁻ w : Torus (n - j), volume ((fun u => (u, w)) ⁻¹' T') := by
    have h1 := (torusSplit_mp n j hj).measure_preimage hT'_meas.nullMeasurableSet
    rw [show (torusSplit n j hj) ⁻¹' T' = toTorus n '' S from
      Set.preimage_image_eq _ (torusSplit n j hj).injective] at h1
    rw [h1]
    have hprod : volume T' = ∫⁻ w : Torus (n - j), volume ((fun u => (u, w)) ⁻¹' T') := by
      change (volume.prod volume) T' = _
      exact Measure.prod_apply_symm hT'_meas
    exact hprod
  rw [hvol_eq]
  have hfib : ∀ (z0 : Fin (n - j) → ℝ),
      volume ((fun u => (u, toTorus (n - j) z0)) ⁻¹' T') =
      ∑' m : Fin (n - j) → ℤ, volume (toTorus j '' sl (z0 + fun i => (m i : ℝ))) := by
    intro z0
    have hU : ((fun u => (u, toTorus (n - j) z0)) ⁻¹' T') =
        ⋃ m : Fin (n - j) → ℤ, toTorus j '' sl (z0 + fun i => (m i : ℝ)) := by
      ext u; constructor
      · intro hu
        obtain ⟨_, ⟨x, hxS, rfl⟩, hxe⟩ := hu
        rw [torusSplit_comm] at hxe
        have hu_eq : toTorus j (realSplit n j hj x).1 = u := congrArg Prod.fst hxe
        have hw_eq : toTorus (n - j) (realSplit n j hj x).2 = toTorus (n - j) z0 :=
          congrArg Prod.snd hxe
        have hm_ex : ∀ i : Fin (n - j), ∃ r : ℤ, (realSplit n j hj x).2 i - z0 i = r := by
          intro i
          have hi := congrFun hw_eq i
          change (((realSplit n j hj x).2 i : ℝ) : AddCircle (1 : ℝ)) =
            ((z0 i : ℝ) : AddCircle (1 : ℝ)) at hi
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
          obtain ⟨r, hr⟩ := hi
          exact ⟨-r, by simp only [zsmul_eq_mul, mul_one] at hr; push_cast; linarith⟩
        let m : Fin (n - j) → ℤ := fun i => (hm_ex i).choose
        have hz_eq : (realSplit n j hj x).2 = z0 + fun i => (m i : ℝ) := by
          funext i; have hsp := (hm_ex i).choose_spec; dsimp only [Pi.add_apply]; linarith
        refine Set.mem_iUnion.mpr ⟨m, (realSplit n j hj x).1, ?_, hu_eq⟩
        change (realSplit n j hj).symm ((realSplit n j hj x).1, z0 + fun i => (m i : ℝ)) ∈ S
        rw [← hz_eq, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]; exact hxS
      · simp only [Set.mem_iUnion, Set.mem_image]
        rintro ⟨m, y, hy, rfl⟩
        refine ⟨toTorus n ((realSplit n j hj).symm (y, z0 + fun i => (m i : ℝ))),
          ⟨_, hy, rfl⟩, ?_⟩
        rw [torusSplit_comm, MeasurableEquiv.apply_symm_apply]
        refine Prod.ext rfl ?_
        funext i
        change ((z0 i + (m i : ℝ) : ℝ) : AddCircle (1 : ℝ)) = ((z0 i : ℝ) : AddCircle (1 : ℝ))
        rw [QuotientAddGroup.mk_add, show (m i : ℝ) = m i • (1 : ℝ) by simp,
          AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    have hpair : Pairwise (Function.onFun Disjoint fun m : Fin (n - j) → ℤ =>
        toTorus j '' sl (z0 + fun i => (m i : ℝ))) := by
      intro m₁ m₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      let x₁ := (realSplit n j hj).symm (y₁, z0 + fun i => (m₁ i : ℝ))
      let x₂ := (realSplit n j hj).symm (y₂, z0 + fun i => (m₂ i : ℝ))
      have hdiff : ∀ i : Fin n, ∃ r : ℤ, x₁ i - x₂ i = r := by
        intro i
        cases h : finSplitEquiv n j hj i with
        | inl a =>
          have ha : ((y₁ a : ℝ) : AddCircle (1 : ℝ)) = ((y₂ a : ℝ) : AddCircle (1 : ℝ)) :=
            congrFun heq a |>.symm
          rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at ha
          obtain ⟨r, hr⟩ := ha
          refine ⟨-r, ?_⟩
          change Sum.elim y₁ _ (finSplitEquiv n j hj i) - Sum.elim y₂ _ (finSplitEquiv n j hj i) = _
          rw [h]; simp only [Sum.elim_inl]; simp only [zsmul_eq_mul, mul_one] at hr; push_cast; linarith
        | inr b =>
          refine ⟨m₁ b - m₂ b, ?_⟩
          change Sum.elim y₁ _ (finSplitEquiv n j hj i) - Sum.elim y₂ _ (finSplitEquiv n j hj i) = _
          rw [h]; simp only [Sum.elim_inr, Pi.add_apply]; push_cast; ring
      have heq_tail := hdisj x₁ hy₁ x₂ hy₂ hdiff
      apply hne; funext b
      have hb := heq_tail ⟨j + b.val, by omega⟩ (by simp)
      have hf : finSplitEquiv n j hj ⟨j + b.val, by omega⟩ = Sum.inr b := by
        simp [finSplitEquiv, show ¬ (j + b.val < j) by omega]
      change Sum.elim y₁ _ (finSplitEquiv n j hj ⟨j + b.val, by omega⟩) =
        Sum.elim y₂ _ (finSplitEquiv n j hj ⟨j + b.val, by omega⟩) at hb
      rw [hf] at hb; simp only [Sum.elim_inr, Pi.add_apply] at hb
      exact_mod_cast (by linarith : (m₁ b : ℝ) = (m₂ b : ℝ))
    rw [hU, measure_iUnion hpair (fun m => (toTorus_isOpenMap j _ (hsl_open _)).measurableSet)]
  have hmp := toTorus_measurePreserving_Ioo (n - j)
  have hmeas_g : Measurable (fun z : Fin (n - j) → ℝ => volume (toTorus j '' sl z)) :=
    slice_volume_measurable n j hj S hS
  have hmeas_F : Measurable (fun w : Torus (n - j) => volume ((fun u => (u, w)) ⁻¹' T')) :=
    _root_.measurable_measure_prodMk_right hT'_meas
  rw [← hmp.lintegral_comp hmeas_F]
  calc ∫⁻ z0 in Set.univ.pi (fun _ : Fin (n - j) => Set.Ioo (0 : ℝ) 1),
          volume ((fun u => (u, toTorus (n - j) z0)) ⁻¹' T')
      = ∫⁻ z0 in Set.univ.pi (fun _ : Fin (n - j) => Set.Ioo (0 : ℝ) 1),
          ∑' m : Fin (n - j) → ℤ, volume (toTorus j '' sl (z0 + fun i => (m i : ℝ))) :=
        lintegral_congr fun z0 => hfib z0
    _ = ∑' m : Fin (n - j) → ℤ,
          ∫⁻ z0 in Set.univ.pi (fun _ : Fin (n - j) => Set.Ioo (0 : ℝ) 1),
            volume (toTorus j '' sl (z0 + fun i => (m i : ℝ))) :=
        lintegral_tsum fun m => (hmeas_g.comp (measurable_id.add_const _)).aemeasurable
    _ = ∑' m : Fin (n - j) → ℤ,
          ∫⁻ z in Set.univ.pi (fun i : Fin (n - j) => Set.Ioo (m i : ℝ) ((m i : ℝ) + 1)),
            volume (toTorus j '' sl z) := by
        refine tsum_congr fun m => ?_
        let shift : (Fin (n - j) → ℝ) → (Fin (n - j) → ℝ) := (· + fun i => (m i : ℝ))
        have himg : shift '' Set.univ.pi (fun _ : Fin (n - j) => Set.Ioo (0 : ℝ) 1) =
            Set.univ.pi (fun i : Fin (n - j) => Set.Ioo (m i : ℝ) ((m i : ℝ) + 1)) := by
          ext z; constructor
          · rintro ⟨x, hx, rfl⟩ i _
            have hi := hx i (Set.mem_univ i)
            simp only [Set.mem_Ioo] at hi ⊢
            simp only [shift, Pi.add_apply]; constructor <;> linarith
          · intro hz; refine ⟨z + fun i => -(m i : ℝ), fun i _ => ?_, by funext i; simp [shift]⟩
            have hi := hz i (Set.mem_univ i)
            simp only [Set.mem_Ioo] at hi ⊢
            simp only [Pi.add_apply]; constructor <;> linarith
        rw [← himg]
        exact (measurePreserving_add_right volume (fun i => (m i : ℝ))).setLIntegral_comp_emb
          (measurableEmbedding_addRight _) (fun z => volume (toTorus j '' sl z)) _
    _ = ∫⁻ z in ⋃ m : Fin (n - j) → ℤ,
          Set.univ.pi (fun i : Fin (n - j) => Set.Ioo (m i : ℝ) ((m i : ℝ) + 1)),
          volume (toTorus j '' sl z) := by
        symm
        refine lintegral_iUnion (fun m => MeasurableSet.univ_pi fun _ => measurableSet_Ioo) ?_ _
        intro m₁ m₂ hne
        refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
        funext i
        have h1 := hz₁ i (Set.mem_univ i)
        have h2 := hz₂ i (Set.mem_univ i)
        have : m₁ i < m₂ i + 1 := by exact_mod_cast (lt_trans h1.1 h2.2)
        have : m₂ i < m₁ i + 1 := by exact_mod_cast (lt_trans h2.1 h1.2)
        omega
    _ = ∫⁻ z : Fin (n - j) → ℝ, volume (toTorus j '' sl z) := by
        have hcompl : (⋃ m : Fin (n - j) → ℤ,
            Set.univ.pi (fun i : Fin (n - j) => Set.Ioo (m i : ℝ) ((m i : ℝ) + 1)))ᶜ ⊆
            ⋃ (i : Fin (n - j)) (r : ℤ), {z : Fin (n - j) → ℝ | z i = (r : ℝ)} := by
          intro z hz
          by_contra hno
          simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at hno
          apply hz
          refine Set.mem_iUnion.mpr ⟨fun i => ⌊z i⌋, fun i _ => ?_⟩
          exact ⟨lt_of_le_of_ne (Int.floor_le (z i)) (Ne.symm (hno i ⌊z i⌋)), Int.lt_floor_add_one (z i)⟩
        have hnull : volume (⋃ m : Fin (n - j) → ℤ,
            Set.univ.pi (fun i : Fin (n - j) => Set.Ioo (m i : ℝ) ((m i : ℝ) + 1)))ᶜ = 0 :=
          measure_mono_null hcompl (measure_iUnion_null fun i =>
            measure_iUnion_null fun r => real_hyperplane_null (n - j) i (r : ℝ))
        have hres : volume.restrict (⋃ m : Fin (n - j) → ℤ,
            Set.univ.pi (fun i : Fin (n - j) => Set.Ioo (m i : ℝ) ((m i : ℝ) + 1))) = volume :=
          Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hnull)
        rw [hres]

private lemma minkowski_step (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n)
    (K : Set (Fin n → ℝ)) (hK_open : IsOpen K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    {μ lam : ℝ} (hμ : 0 < μ) (hμlam : μ ≤ lam)
    (hdisj : ∀ x ∈ (2 * lam) • K, (∀ i, ∃ m : ℤ, x i = m) →
      ∀ i : Fin n, j ≤ i.val → x i = 0) :
    ENNReal.ofReal ((lam / μ) ^ (n - j)) * volume (toTorus n '' (μ • K)) ≤
      volume (toTorus n '' (lam • K)) := by
  have hlam : 0 < lam := lt_of_lt_of_le hμ hμlam
  have hc : 1 ≤ lam / μ := (one_le_div hμ).mpr hμlam
  have hdiff_disj : ∀ (t : ℝ), 0 < t → t ≤ lam →
      ∀ x ∈ t • K, ∀ y ∈ t • K, (∀ i, ∃ m : ℤ, x i - y i = m) →
        ∀ i : Fin n, j ≤ i.val → x i = y i := by
    intro t ht htl x hx y hy hxy i hi
    obtain ⟨kx, hkx, rfl⟩ := hx
    obtain ⟨ky, hky, rfl⟩ := hy
    have hmid : (1 / 2 : ℝ) • (kx + (-ky)) ∈ K := by
      have := hK_conv hkx (hK_symm ky hky) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [smul_add] using this
    have hmem : t • kx - t • ky ∈ (2 * lam) • K := by
      refine ⟨(t / lam) • ((1 / 2 : ℝ) • (kx + (-ky))), ?_, ?_⟩
      · have htl' : t / lam ≤ 1 := (div_le_one hlam).mpr htl
        have h0K : (0 : Fin n → ℝ) ∈ K := by
          have := hK_conv hkx (hK_symm kx hkx) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simpa using this
        have := hK_conv hmid h0K
          (div_nonneg ht.le hlam.le) (sub_nonneg.mpr htl') (add_sub_cancel _ _)
        simpa using this
      · simp only [smul_smul]
        rw [show (t / lam) * (1 / 2) = t / (2 * lam) by ring,
          show 2 * lam * (t / (2 * lam)) = t by field_simp [hlam.ne'],
          sub_eq_add_neg, smul_add, smul_neg]
    have h0 := hdisj _ hmem hxy i hi
    simp only [Pi.sub_apply] at h0; linarith
  have hopen_smul : ∀ t : ℝ, 0 < t → IsOpen (t • K) := fun t ht =>
    (Homeomorph.smulOfNeZero t ht.ne').isOpenMap K hK_open
  rw [toTorus_split_lintegral n j hjn (μ • K) (hopen_smul μ hμ) (hdiff_disj μ hμ hμlam),
    toTorus_split_lintegral n j hjn (lam • K) (hopen_smul lam hlam) (hdiff_disj lam hlam le_rfl)]
  let c : ℝ := lam / μ
  have hc_pos : 0 < c := div_pos hlam hμ
  let g (z : Fin (n - j) → ℝ) : ℝ≥0∞ :=
    volume (toTorus j '' {y : Fin j → ℝ | (realSplit n j hjn).symm (y, z) ∈ lam • K})
  have hchg : ∫⁻ z' : Fin (n - j) → ℝ, g z' =
      ENNReal.ofReal (c ^ (n - j)) * ∫⁻ z : Fin (n - j) → ℝ, g (c • z) := by
    have hmp : Measure.map (fun z : Fin (n - j) → ℝ => c • z) volume =
        ENNReal.ofReal (|c|⁻¹ ^ Fintype.card (Fin (n - j))) • volume := by
      have h1 := Measure.map_addHaar_smul (volume : Measure (Fin (n - j) → ℝ)) hc_pos.ne'
      simpa [Module.finrank_fin_fun, abs_pow, inv_pow, abs_inv] using h1
    have hg_meas : Measurable g := slice_volume_measurable n j hjn (lam • K) (hopen_smul lam hlam)
    have h1 := lintegral_map (μ := volume) hg_meas (measurable_const_smul c)
    rw [hmp, lintegral_smul_measure, smul_eq_mul, Fintype.card_fin, abs_of_pos hc_pos, inv_pow] at h1
    rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc_pos.le _),
      mul_inv_cancel₀ (pow_ne_zero _ hc_pos.ne'), ENNReal.ofReal_one, one_mul]
  rw [show (∫⁻ z, volume (toTorus j '' {y | (realSplit n j hjn).symm (y, z) ∈ lam • K})) =
      ∫⁻ z', g z' from rfl, hchg]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun z => ?_) bot_le
  let slμ : Set (Fin j → ℝ) := {y | (realSplit n j hjn).symm (y, z) ∈ μ • K}
  let sll : Set (Fin j → ℝ) := {y | (realSplit n j hjn).symm (y, c • z) ∈ lam • K}
  change volume (toTorus j '' slμ) ≤ volume (toTorus j '' sll)
  by_cases hne : slμ.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hsub : (· + (c - 1) • p) '' slμ ⊆ sll := by
      rintro _ ⟨q, hq, rfl⟩
      have hconv_mem : (1 - c⁻¹) • (realSplit n j hjn).symm (p, z) +
          c⁻¹ • (realSplit n j hjn).symm (q, z) ∈ μ • K := by
        have h1 : 0 ≤ 1 - c⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hc)
        have h2 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc_pos.le
        obtain ⟨kp, hkp, heqp⟩ := hp
        obtain ⟨kq, hkq, heqq⟩ := hq
        refine ⟨(1 - c⁻¹) • kp + c⁻¹ • kq, hK_conv hkp hkq h1 h2 (by ring), ?_⟩
        dsimp only at heqp heqq ⊢
        rw [← heqp, ← heqq, smul_add, smul_comm μ (1 - c⁻¹), smul_comm μ c⁻¹]
      obtain ⟨k0, hk0, hk0_eq⟩ := hconv_mem
      refine ⟨k0, hk0, ?_⟩
      have hlin : (realSplit n j hjn).symm (q + (c - 1) • p, c • z) =
          c • ((1 - c⁻¹) • (realSplit n j hjn).symm (p, z) +
            c⁻¹ • (realSplit n j hjn).symm (q, z)) := by
        funext i
        cases h : finSplitEquiv n j hjn i with
        | inl a =>
          change Sum.elim (q + (c - 1) • p) (c • z) (finSplitEquiv n j hjn i) =
            c * ((1 - c⁻¹) * Sum.elim p z (finSplitEquiv n j hjn i) +
              c⁻¹ * Sum.elim q z (finSplitEquiv n j hjn i))
          rw [h]; simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hc_pos.ne']; ring
        | inr b =>
          change Sum.elim (q + (c - 1) • p) (c • z) (finSplitEquiv n j hjn i) =
            c * ((1 - c⁻¹) * Sum.elim p z (finSplitEquiv n j hjn i) +
              c⁻¹ * Sum.elim q z (finSplitEquiv n j hjn i))
          rw [h]; simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
          field_simp [hc_pos.ne']; ring
      rw [hlin, ← hk0_eq, smul_smul, show c * μ = lam by dsimp [c]; field_simp [hμ.ne']]
    rw [← torus_translate_volume j slμ ((c - 1) • p)]
    exact measure_mono (Set.image_mono hsub)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]; exact bot_le

private lemma cubeMinkowskiSecond_aux (n : ℕ) (hn : 1 ≤ n)
    (K : Set (Fin n → ℝ)) (hK_open : IsOpen K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (lam : Fin n → ℝ) (hlam_pos : ∀ k, 0 < lam k) (hlam_mono : Monotone lam)
    (hdisj : ∀ k : Fin n, ∀ x ∈ (2 * lam k) • K, (∀ i, ∃ m : ℤ, x i = m) →
      ∀ i : Fin n, k.val ≤ i.val → x i = 0) :
    (∏ k : Fin n, ENNReal.ofReal (lam k)) * volume K ≤ 1 := by
  have hind : ∀ (k : ℕ) (hk : k < n),
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k), ENNReal.ofReal (lam i)) *
        ENNReal.ofReal ((lam ⟨k, hk⟩) ^ (n - 1 - k)) * volume K ≤
      volume (toTorus n '' (lam ⟨k, hk⟩ • K)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val ≤ 0) = {⟨0, hk⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hfilt, Finset.prod_singleton, mul_assoc, ← mul_assoc (ENNReal.ofReal (lam ⟨0, hk⟩)),
        ← ENNReal.ofReal_mul (hlam_pos ⟨0, hk⟩).le,
        show lam ⟨0, hk⟩ * lam ⟨0, hk⟩ ^ (n - 1 - 0) = lam ⟨0, hk⟩ ^ n by
          rw [← pow_succ']; congr 1; omega]
      have hinj : ∀ x ∈ lam ⟨0, hk⟩ • K, ∀ y ∈ lam ⟨0, hk⟩ • K,
          (∀ i, ∃ m : ℤ, x i - y i = m) → x = y := by
        intro x hx y hy hxy
        obtain ⟨kx, hkx, rfl⟩ := hx
        obtain ⟨ky, hky, rfl⟩ := hy
        have hmid : (1 / 2 : ℝ) • (kx + (-ky)) ∈ K := by
          have := hK_conv hkx (hK_symm ky hky) (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          simpa [smul_add] using this
        have hmem : lam ⟨0, hk⟩ • kx - lam ⟨0, hk⟩ • ky ∈ (2 * lam ⟨0, hk⟩) • K :=
          ⟨(1 / 2 : ℝ) • (kx + (-ky)), hmid, by
            simp only [smul_smul]
            rw [show 2 * lam ⟨0, hk⟩ * (1 / 2) = lam ⟨0, hk⟩ by ring, smul_add, smul_neg, sub_eq_add_neg]⟩
        funext i
        have := hdisj ⟨0, hk⟩ _ hmem hxy i (Nat.zero_le _)
        simp only [Pi.sub_apply] at this; linarith
      have hopen0 : IsOpen (lam ⟨0, hk⟩ • K) :=
        (Homeomorph.smulOfNeZero (lam ⟨0, hk⟩) (hlam_pos ⟨0, hk⟩).ne').isOpenMap K hK_open
      rw [toTorus_inj_volume n (lam ⟨0, hk⟩ • K) hopen0 hinj,
        Measure.addHaar_smul_of_nonneg volume (hlam_pos ⟨0, hk⟩).le,
        Module.finrank_fin_fun]
    | succ k ih =>
      intro hk1
      have hk : k < n := Nat.lt_of_succ_lt hk1
      have hstep := minkowski_step n (k + 1) (Nat.succ_pos k) (Nat.le_of_lt_succ (by omega))
        K hK_open hK_conv hK_symm (hlam_pos ⟨k, hk⟩)
        (hlam_mono (by exact show k ≤ k + 1 by omega)) (hdisj ⟨k + 1, hk1⟩)
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val ≤ k + 1) =
          insert ⟨k + 1, hk1⟩ (Finset.univ.filter (fun i : Fin n => i.val ≤ k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : ⟨k + 1, hk1⟩ ∉ Finset.univ.filter (fun i : Fin n => i.val ≤ k) := by
        simp
      have hlhs :
          (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k + 1), ENNReal.ofReal (lam i)) *
            ENNReal.ofReal ((lam ⟨k + 1, hk1⟩) ^ (n - 1 - (k + 1))) * volume K =
          ENNReal.ofReal ((lam ⟨k + 1, hk1⟩ / lam ⟨k, hk⟩) ^ (n - (k + 1))) *
            ((∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k), ENNReal.ofReal (lam i)) *
              ENNReal.ofReal ((lam ⟨k, hk⟩) ^ (n - 1 - k)) * volume K) := by
        rw [hfilt, Finset.prod_insert hnotmem]
        have heq_r : (lam ⟨k + 1, hk1⟩ / lam ⟨k, hk⟩) ^ (n - (k + 1)) * lam ⟨k, hk⟩ ^ (n - 1 - k) =
            lam ⟨k + 1, hk1⟩ * lam ⟨k + 1, hk1⟩ ^ (n - 1 - (k + 1)) := by
          have hexp : n - (k + 1) = n - 1 - k := by omega
          rw [hexp, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (hlam_pos ⟨k, hk⟩).ne'),
            ← pow_succ']
          congr 1; omega
        have hpos1 : 0 ≤ lam ⟨k + 1, hk1⟩ := (hlam_pos ⟨k + 1, hk1⟩).le
        have hpos2 : 0 ≤ lam ⟨k, hk⟩ := (hlam_pos ⟨k, hk⟩).le
        calc ENNReal.ofReal (lam ⟨k + 1, hk1⟩) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k), ENNReal.ofReal (lam i)) *
                ENNReal.ofReal (lam ⟨k + 1, hk1⟩ ^ (n - 1 - (k + 1))) * volume K
            = (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k), ENNReal.ofReal (lam i)) *
                ENNReal.ofReal (lam ⟨k + 1, hk1⟩ * lam ⟨k + 1, hk1⟩ ^ (n - 1 - (k + 1))) * volume K := by
              rw [ENNReal.ofReal_mul hpos1]; ring
          _ = (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k), ENNReal.ofReal (lam i)) *
                ENNReal.ofReal ((lam ⟨k + 1, hk1⟩ / lam ⟨k, hk⟩) ^ (n - (k + 1)) * lam ⟨k, hk⟩ ^ (n - 1 - k)) *
                volume K := by rw [heq_r]
          _ = _ := by
              rw [ENNReal.ofReal_mul (pow_nonneg (div_nonneg hpos1 hpos2) _)]; ring
      rw [hlhs]
      exact (mul_le_mul_of_nonneg_left (ih hk) bot_le).trans hstep
  have hfin := hind (n - 1) (by omega)
  have hall : Finset.univ.filter (fun i : Fin n => i.val ≤ n - 1) = Finset.univ := by
    ext i; simp; omega
  rw [hall, Nat.sub_self, pow_zero, ENNReal.ofReal_one, mul_one] at hfin
  exact hfin.trans ((measure_mono (Set.subset_univ _)).trans_eq (torus_volume_univ n))

private lemma exists_flag_zbasis {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ (m : ℕ) (L : Submodule ℤ E) (b : Basis (Fin m) ℤ L) (v : Fin m → L),
      LinearIndependent ℝ (fun i => (v i : E)) →
      ∃ w : Basis (Fin m) ℤ L,
        ∀ k : ℕ,
          Submodule.span ℝ ((fun i : Fin m => (w i : E)) '' {i | i.val < k}) =
          Submodule.span ℝ ((fun i : Fin m => (v i : E)) '' {i | i.val < k})
  | 0, L, b, _, _ => ⟨b, fun k => by
      have he : {i : Fin 0 | i.val < k} = ∅ := by ext i; exact i.elim0
      simp [he]⟩
  | m + 1, L, b, v, hv => by
    let v0 : L := v 0
    have hv0_ne : (v0 : E) ≠ 0 := hv.ne_zero 0
    have hsat_ex : ∃ i₀ : Fin (m + 1), b.repr v0 i₀ ≠ 0 := by
      by_contra h
      push_neg at h
      have : v0 = 0 := b.repr.injective (by ext i; simp [h i])
      exact hv0_ne (congrArg Subtype.val this)
    obtain ⟨i₀, hi₀⟩ := hsat_ex
    let S : Submodule ℤ L :=
      { carrier := {x : L | ∃ t : ℝ, (x : E) = t • (v0 : E)}
        add_mem' := by rintro a c ⟨ta, hta⟩ ⟨tc, htc⟩; exact ⟨ta + tc, by
          simp [add_smul, hta, htc]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by rintro r a ⟨ta, hta⟩; exact ⟨(r : ℝ) * ta, by
          rw [Submodule.coe_smul_of_tower, hta, mul_smul, Int.cast_smul_eq_zsmul]⟩ }
    let φ : S →ₗ[ℤ] ℤ :=
      { toFun := fun x => b.repr x.1 i₀
        map_add' := fun x y => by simp
        map_smul' := fun r x => by simp }
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      obtain ⟨tx, htx⟩ := x.2
      obtain ⟨ty, hty⟩ := y.2
      have hdiff_E : ((x.1 - y.1 : L) : E) = (tx - ty) • (v0 : E) := by
        rw [Submodule.coe_sub, htx, hty, sub_smul]
      have hrel_coord : ∀ i : Fin (m + 1), (b.repr (x.1 - y.1) i : ℝ) = (tx - ty) * (b.repr v0 i : ℝ) := by
        have hsum_L := (b.sum_repr (x.1 - y.1)).symm
        have hsum_v := (b.sum_repr v0).symm
        have heq_E : ∑ i, (b.repr (x.1 - y.1) i : ℝ) • (b i : E) =
            ∑ i, ((tx - ty) * (b.repr v0 i : ℝ)) • (b i : E) := by
          have h1 : ((x.1 - y.1 : L) : E) = ∑ i, (b.repr (x.1 - y.1) i : ℝ) • (b i : E) := by
            conv_lhs => rw [hsum_L]
            rw [AddSubmonoidClass.coe_finsetSum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
          have h2 : (v0 : E) = ∑ i, (b.repr v0 i : ℝ) • (b i : E) := by
            conv_lhs => rw [hsum_v]
            rw [AddSubmonoidClass.coe_finsetSum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ]
          rw [← h1, hdiff_E, h2, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
        have hb_li : LinearIndependent ℝ (fun i => (b i : E)) := by
          let W := Submodule.span ℝ (Set.range (fun i => (b i : E)))
          haveI : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
          have hspan_v : Submodule.span ℝ (Set.range (fun i => (v i : E))) ≤ W := by
            rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            change (v j : E) ∈ W
            have hvj_eq : (v j : E) = ∑ i, b.repr (v j) i • (b i : E) := by
              have h := congrArg Subtype.val (b.sum_repr (v j)).symm
              rw [h, AddSubmonoidClass.coe_finsetSum]
              refine Finset.sum_congr rfl fun i _ => Submodule.coe_smul_of_tower _ _
            rw [hvj_eq]
            refine Submodule.sum_mem _ fun i _ => ?_
            rw [← Int.cast_smul_eq_zsmul ℝ]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          have hcard_v : finrank ℝ (Submodule.span ℝ (Set.range (fun i => (v i : E)))) = m + 1 := by
            rw [finrank_span_eq_card hv, Fintype.card_fin]
          have hle_W : finrank ℝ W ≤ m + 1 :=
            (finrank_range_le_card (R := ℝ) (fun i => (b i : E))).trans (by simp)
          have hfin_W : finrank ℝ W = m + 1 := by
            have hge : m + 1 ≤ finrank ℝ W := by
              rw [← hcard_v]; exact Submodule.finrank_mono hspan_v
            exact le_antisymm hle_W hge
          let bW : Fin (m + 1) → W := fun i => ⟨(b i : E), Submodule.subset_span ⟨i, rfl⟩⟩
          have hbW_top : ⊤ ≤ Submodule.span ℝ (Set.range bW) := by
            rintro ⟨x, hx⟩ _
            refine Submodule.span_induction ?_ (Submodule.zero_mem _)
              (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
              (fun r a _ ha => Submodule.smul_mem _ r ha) hx
            rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
          have hbW_li : LinearIndependent ℝ bW :=
            linearIndependent_of_top_le_span_of_card_eq_finrank hbW_top (by
              rw [Fintype.card_fin, hfin_W])
          exact (hbW_li.map' W.subtype (Submodule.ker_subtype W))
        exact fun i => by
          have := (Fintype.linearIndependent_iff.mp hb_li)
            (fun i => (b.repr (x.1 - y.1) i : ℝ) - (tx - ty) * (b.repr v0 i : ℝ))
            (by simp_rw [sub_smul, Finset.sum_sub_distrib, heq_E, sub_self]) i
          linarith
      have h0 : (b.repr (x.1 - y.1) i₀ : ℝ) = 0 := by
        have : φ x - φ y = 0 := sub_eq_zero.mpr hxy
        exact_mod_cast (by simpa [φ] using this)
      have ht0 : tx - ty = 0 := by
        have := hrel_coord i₀
        rw [h0] at this
        exact (mul_eq_zero.mp this.symm).resolve_right (Int.cast_ne_zero.mpr hi₀)
      have hxy_L : x.1 - y.1 = 0 := b.repr.injective (by
        ext i; have := hrel_coord i; rw [ht0, zero_mul] at this
        simpa using Int.cast_eq_zero.mp this)
      exact sub_eq_zero.mp hxy_L
    have hv0_mem : v0 ∈ S := ⟨1, by simp⟩
    let I : Ideal ℤ := LinearMap.range φ
    have hI_ne : I ≠ ⊥ := by
      intro hbot
      have h0 : φ ⟨v0, hv0_mem⟩ = 0 := by
        have hmem : φ ⟨v0, hv0_mem⟩ ∈ (⊥ : Ideal ℤ) := by rw [← hbot]; exact ⟨⟨v0, hv0_mem⟩, rfl⟩
        exact (Submodule.mem_bot ℤ).mp hmem
      exact hi₀ h0
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I)
    have hg_ne : g ≠ 0 := by
      intro h0; apply hI_ne; rw [hg, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero]
    have hg_mem : g ∈ I := hg ▸ Ideal.subset_span (Set.mem_singleton g)
    obtain ⟨⟨w0, hw0S⟩, hw0_eq⟩ := hg_mem
    have hS_gen : ∀ x ∈ S, ∃ c : ℤ, x = c • w0 := by
      intro x hx
      have hmem : φ ⟨x, hx⟩ ∈ I := ⟨⟨x, hx⟩, rfl⟩
      rw [hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c, ?_⟩
      have hφeq : φ ⟨x, hx⟩ = φ ⟨c • w0, S.smul_mem c hw0S⟩ := by
        rw [show φ ⟨c • w0, S.smul_mem c hw0S⟩ = c * φ ⟨w0, hw0S⟩ from by
          simpa using map_zsmul φ c ⟨w0, hw0S⟩, hw0_eq, mul_comm, hc]
      exact congrArg Subtype.val (hφ_inj hφeq)
    obtain ⟨c0, hc0⟩ := hS_gen v0 hv0_mem
    have hc0_ne : c0 ≠ 0 := fun h0 => hv0_ne (by
      have : v0 = 0 := by rw [hc0, h0, zero_smul]
      exact congrArg Subtype.val this)
    have hQ_tf : Module.IsTorsionFree ℤ (L ⧸ S) := by
      refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun c x hcx => ?_
      by_cases hc : c = 0
      · exact Or.inl hc
      · right
        induction x using Submodule.Quotient.induction_on with
        | H a =>
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcx
          rw [Submodule.Quotient.mk_eq_zero]
          obtain ⟨t, ht⟩ := hcx
          refine ⟨t / (c : ℝ), ?_⟩
          rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ] at ht
          have := congrArg ((c : ℝ)⁻¹ • ·) ht
          simp only [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero (α := ℝ).mpr hc), one_smul] at this
          rwa [div_eq_inv_mul]
    haveI : Module.Finite ℤ L := Module.Finite.of_basis b
    haveI : Module.Finite ℤ (L ⧸ S) := Module.Finite.quotient ℤ S
    haveI : Module.IsTorsionFree ℤ (L ⧸ S) := hQ_tf
    have hrank_S : finrank ℤ S = 1 := by
      haveI : Module.Free ℤ S := Module.Free.of_equiv (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton ℤ S ⟨w0, hw0S⟩)
        ⟨fun a c h => by
          have := congrArg (fun x : S => φ x) h
          simp only [LinearMap.toSpanSingleton_apply, map_zsmul, smul_eq_mul, hw0_eq] at this
          exact mul_right_cancel₀ hg_ne this,
         fun ⟨x, hx⟩ => by
          obtain ⟨c, rfl⟩ := hS_gen x hx
          exact ⟨c, rfl⟩⟩)
      exact finrank_eq_one_iff'.mpr ⟨⟨w0, hw0S⟩, fun h0 => hg_ne (by
        rw [← hw0_eq, h0]; exact map_zero φ),
        fun ⟨x, hx⟩ => by
          obtain ⟨c, rfl⟩ := hS_gen x hx
          exact ⟨c, rfl⟩⟩
    have hrank_Q : finrank ℤ (L ⧸ S) = m := by
      have hadd := Submodule.finrank_quotient_add_finrank (R := ℤ) S
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin, hrank_S] at hadd
      omega
    let qB : Basis (Fin m) ℤ (L ⧸ S) :=
      (Module.finBasis ℤ (L ⧸ S)).reindex (finCongr hrank_Q)
    let u : Fin m → L := fun j => (Submodule.Quotient.mk_surjective S (qB j)).choose
    have hu_spec : ∀ j, Submodule.Quotient.mk (p := S) (u j) = qB j :=
      fun j => (Submodule.Quotient.mk_surjective S (qB j)).choose_spec
    let L' : Submodule ℤ E := Submodule.span ℤ (Set.range (fun j => (u j : E)))
    have hdecomp : ∀ x : L, ∃ (a : ℤ) (c : Fin m → ℤ), x = a • w0 + ∑ j, c j • u j := by
      intro x
      let c := qB.repr (Submodule.Quotient.mk (p := S) x)
      have hdiff_mem : x - ∑ j, c j • u j ∈ S := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change S.mkQ (x - ∑ j, c j • u j) = 0
        have : S.mkQ (∑ j, c j • u j) = ∑ j, c j • qB j := by
          simp [map_sum, map_zsmul, Submodule.mkQ_apply, hu_spec]
        rw [map_sub, this, qB.sum_repr, Submodule.mkQ_apply, sub_self]
      obtain ⟨a, ha⟩ := hS_gen _ hdiff_mem
      exact ⟨a, fun j => c j, by rw [← ha]; abel⟩
    let wAll : Fin (m + 1) → L := Fin.cons w0 u
    have hwAll_li : LinearIndependent ℤ wAll := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      rw [Fin.sum_univ_succ] at hg
      simp only [wAll, Fin.cons_zero, Fin.cons_succ] at hg
      have hq0 : ∑ j : Fin m, g j.succ • qB j = 0 := by
        have := congrArg (S.mkQ) hg
        have hw0q : S.mkQ w0 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hw0S
        simp only [map_add, map_zsmul, map_sum, map_zero, Submodule.mkQ_apply, hu_spec] at this
        rw [show (Submodule.Quotient.mk w0 : L ⧸ S) = 0 from hw0q, smul_zero, zero_add] at this
        exact this
      have hgs : ∀ j : Fin m, g j.succ = 0 := Fintype.linearIndependent_iff.mp qB.linearIndependent _ hq0
      have hg0 : g 0 • w0 = 0 := by simpa [hgs] using hg
      have h0 : g 0 = 0 := by
        have := congrArg (fun x : L => b.repr x i₀) hg0
        simp only [map_zsmul, map_zero, smul_eq_mul] at this
        have hw0_i0 : b.repr w0 i₀ ≠ 0 := by simpa [φ] using (hw0_eq ▸ hg_ne)
        exact (mul_eq_zero.mp this).resolve_right hw0_i0
      intro i; refine Fin.cases h0 hgs i
    let BAll : Basis (Fin (m + 1)) ℤ L := Basis.mk hwAll_li (by
      intro x _
      obtain ⟨a, c, rfl⟩ := hdecomp x
      refine Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j.succ, rfl⟩)))
    let u' : Fin m → L' := fun j => ⟨(u j : E), Submodule.subset_span ⟨j, rfl⟩⟩
    have hu'_li : LinearIndependent ℤ u' := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      have hg_L : ∑ j : Fin m, g j • u j = 0 := by
        apply Subtype.ext
        simpa [u'] using congrArg Subtype.val hg
      have := (Fintype.linearIndependent_iff.mp hwAll_li) (Fin.cons 0 g) (by
        rw [Fin.sum_univ_succ]; simpa [wAll] using hg_L)
      exact fun j => this j.succ
    let b' : Basis (Fin m) ℤ L' := Basis.mk hu'_li (by
      intro ⟨x, hx⟩ _
      refine Submodule.span_induction (p := fun y hy => (⟨y, hy⟩ : L') ∈ Submodule.span ℤ (Set.range u'))
        ?_ (Submodule.zero_mem _)
        (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
        (fun r a _ ha => Submodule.smul_mem _ r ha) hx
      rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩)
    let v' : Fin m → L' := fun j =>
      ⟨∑ l : Fin m, (BAll.repr (v j.succ) l.succ : ℤ) • (u l : E),
       Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)⟩
    have hv_split : ∀ j : Fin m, (v j.succ : E) =
        (BAll.repr (v j.succ) 0 : ℝ) • (w0 : E) + (v' j : E) := by
      intro j
      have hrep := (BAll.sum_repr (v j.succ)).symm
      rw [Fin.sum_univ_succ] at hrep
      have h1 := congrArg Subtype.val hrep
      have h0 : BAll 0 = w0 := by simp [BAll, wAll]
      have hs : ∀ l : Fin m, BAll l.succ = u l := fun l => by simp [BAll, wAll]
      simp only [h0, hs, Submodule.coe_add, Submodule.coe_smul_of_tower,
        AddSubmonoidClass.coe_finsetSum] at h1
      simpa [v', Int.cast_smul_eq_zsmul] using h1
    have hw0_v0 : (w0 : E) ≠ 0 := fun h0 => hg_ne (by
      have : (⟨w0, hw0S⟩ : S) = 0 := Subtype.ext (Subtype.ext h0)
      rw [← hw0_eq, this]; exact map_zero φ)
    have hv0_eq_c0 : (v0 : E) = (c0 : ℝ) • (w0 : E) := by
      have := congrArg Subtype.val hc0
      simpa [Int.cast_smul_eq_zsmul] using this
    have hv'_li : LinearIndependent ℝ (fun j => (v' j : E)) := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      have hcomb : (-(∑ j : Fin m, g j * (BAll.repr (v j.succ) 0 : ℝ)) / (c0 : ℝ)) • (v 0 : E) +
          ∑ j : Fin m, g j • (v j.succ : E) = 0 := by
        have h1 : ∑ j : Fin m, g j • (v j.succ : E) =
            (∑ j : Fin m, g j * (BAll.repr (v j.succ) 0 : ℝ)) • (w0 : E) +
            ∑ j : Fin m, g j • (v' j : E) := by
          simp_rw [hv_split, smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]
        rw [h1, hg, add_zero, show (v 0 : E) = (c0 : ℝ) • (w0 : E) from hv0_eq_c0, smul_smul,
          div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hc0_ne), neg_smul, neg_add_cancel]
      have hfin := Fintype.linearIndependent_iff.mp hv
        (Fin.cons (-(∑ j : Fin m, g j * (BAll.repr (v j.succ) 0 : ℝ)) / (c0 : ℝ)) g)
        (by rw [Fin.sum_univ_succ]; exact hcomb)
      exact fun j => hfin j.succ
    obtain ⟨w', hw'⟩ := exists_flag_zbasis m L' b' v' hv'_li
    have hw'_in_L : ∀ j : Fin m, (w' j : E) ∈ L := fun j =>
      Submodule.span_induction (p := fun y _ => y ∈ L) (by rintro _ ⟨l, rfl⟩; exact (u l).2)
        L.zero_mem (fun _ _ _ _ ha hc => L.add_mem ha hc) (fun r _ _ ha => L.smul_mem r ha) (w' j).2
    let wFin : Fin (m + 1) → L := Fin.cons w0 (fun j => ⟨(w' j : E), hw'_in_L j⟩)
    have hwFin_li : LinearIndependent ℤ wFin := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      rw [Fin.sum_univ_succ] at hg
      simp only [wFin, Fin.cons_zero, Fin.cons_succ] at hg
      have hq0 : S.mkQ (∑ j : Fin m, g j.succ • (⟨(w' j : E), hw'_in_L j⟩ : L)) = 0 := by
        have := congrArg S.mkQ hg
        have hw0q : S.mkQ w0 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hw0S
        simp only [map_add, map_zsmul, map_zero, hw0q, smul_zero, zero_add] at this
        exact this
      have hL'_cap : ∑ j : Fin m, g j.succ • (w' j) = 0 := by
        have hmem_L : ∑ j : Fin m, g j.succ • (⟨(w' j : E), hw'_in_L j⟩ : L) ∈ S :=
          (Submodule.Quotient.mk_eq_zero S).mp hq0
        obtain ⟨a, ha⟩ := hS_gen _ hmem_L
        have ha_zero : a = 0 := by
          have : ∑ j : Fin m, g j.succ • (w' j : E) = ∑ l : Fin m, (∑ j : Fin m, g j.succ * b'.repr (w' j) l) • (u l : E) := by
            conv_lhs =>
              arg 2; ext j
              rw [show (w' j : E) = ∑ l, b'.repr (w' j) l • (u l : E) from by
                simpa [b', u'] using congrArg Subtype.val (b'.sum_repr (w' j)).symm]
            simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
          have hrel := congrArg (fun x : E => x) (show a • (w0 : E) =
            ∑ l : Fin m, (∑ j : Fin m, g j.succ * b'.repr (w' j) l) • (u l : E) by
            rw [← this]; simpa using congrArg Subtype.val ha.symm)
          have hL_rel : a • w0 - ∑ l : Fin m, (∑ j : Fin m, g j.succ * b'.repr (w' j) l) • u l = 0 :=
            Subtype.ext (by simpa [sub_eq_zero] using hrel)
          exact (Fintype.linearIndependent_iff.mp hwAll_li)
            (Fin.cons a (fun l => -(∑ j : Fin m, g j.succ * b'.repr (w' j) l)))
            (by rw [Fin.sum_univ_succ]; simpa [wAll, sub_eq_add_neg] using hL_rel) 0
        have : ∑ j : Fin m, g j.succ • (w' j : E) = 0 := by
          have := congrArg Subtype.val ha; rw [ha_zero, zero_smul] at this; simpa using this
        exact Subtype.ext (by simpa using this)
      have hgs : ∀ j : Fin m, g j.succ = 0 :=
        Fintype.linearIndependent_iff.mp w'.linearIndependent (fun j => g j.succ) hL'_cap
      have hg0 : g 0 = 0 := by
        have : g 0 • w0 = 0 := by simpa [hgs] using hg
        have := congrArg (fun x : L => b.repr x i₀) this
        simp only [map_zsmul, map_zero, smul_eq_mul] at this
        have hw0_i0 : b.repr w0 i₀ ≠ 0 := by simpa [φ] using (hw0_eq ▸ hg_ne)
        exact (mul_eq_zero.mp this).resolve_right hw0_i0
      exact Fin.cases hg0 hgs
    let wB : Basis (Fin (m + 1)) ℤ L := Basis.mk hwFin_li (by
      intro x _
      obtain ⟨a, c, rfl⟩ := hdecomp x
      refine Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ (c l) ?_)
      have hrep := (w'.sum_repr (u' l)).symm
      have hu_eq : u l = ∑ j : Fin m, w'.repr (u' l) j • wFin j.succ := by
        apply Subtype.ext
        have hv : ((u' l : L') : E) = ∑ j : Fin m, w'.repr (u' l) j • ((w' j : L') : E) := by
          rw [congrArg Subtype.val hrep, AddSubmonoidClass.coe_finsetSum]
          exact Finset.sum_congr rfl fun j _ => Submodule.coe_smul_of_tower _ _
        rw [hv, AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun j _ => (Submodule.coe_smul_of_tower _ _).symm
      rw [hu_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
    refine ⟨wB, fun k => ?_⟩
    cases k with
    | zero => simp
    | succ k' =>
      have hIH := hw' k'
      have hspan_w0 : Submodule.span ℝ {(w0 : E)} = Submodule.span ℝ {(v 0 : E)} := by
        apply le_antisymm
        · rw [Submodule.span_singleton_le_iff_mem, show (w0 : E) = ((c0 : ℝ)⁻¹) • (v 0 : E) by
            rw [show (v 0 : E) = (c0 : ℝ) • (w0 : E) from hv0_eq_c0, smul_smul,
              inv_mul_cancel₀ (Int.cast_ne_zero.mpr hc0_ne), one_smul]]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · rw [Submodule.span_singleton_le_iff_mem, show (v 0 : E) = (c0 : ℝ) • (w0 : E) from hv0_eq_c0]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      have hsplit_w : Submodule.span ℝ ((fun i : Fin (m + 1) => (wB i : E)) '' {i | i.val < k' + 1}) =
          Submodule.span ℝ {(w0 : E)} ⊔
          Submodule.span ℝ ((fun j : Fin m => (w' j : E)) '' {j | j.val < k'}) := by
        rw [← Submodule.span_union]; congr 1; ext x; constructor
        · rintro ⟨i, hi, rfl⟩
          refine Fin.cases (fun _ => Or.inl (by simp [wB, wFin]))
            (fun j hj => Or.inr ⟨j, by simpa using hj, by dsimp only; simp [wB, wFin]⟩) i hi
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨0, by simp, by simp [wB, wFin]⟩
          · exact ⟨j.succ, by simpa using hj, by simp [wB, wFin]⟩
      have hsplit_v : Submodule.span ℝ ((fun i : Fin (m + 1) => (v i : E)) '' {i | i.val < k' + 1}) =
          Submodule.span ℝ {(v 0 : E)} ⊔
          Submodule.span ℝ ((fun j : Fin m => (v' j : E)) '' {j | j.val < k'}) := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩
          refine Fin.cases (fun _ => Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
            (fun j hj => ?_) i hi
          change (v j.succ : E) ∈ _
          rw [hv_split j]
          refine Submodule.add_mem _ (Submodule.mem_sup_left ?_)
            (Submodule.mem_sup_right (Submodule.subset_span ⟨j, by simpa using hj, rfl⟩))
          rw [← hspan_w0]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · refine sup_le ?_ ?_
          · rw [Submodule.span_singleton_le_iff_mem]
            exact Submodule.subset_span ⟨0, by simp, rfl⟩
          · rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
            have : (v' j : E) = (v j.succ : E) - (BAll.repr (v j.succ) 0 : ℝ) • (w0 : E) := by
              rw [hv_split j]; abel
            change (v' j : E) ∈ _
            rw [this]
            refine Submodule.sub_mem _ (Submodule.subset_span ⟨j.succ, by simpa using hj, rfl⟩) ?_
            have hw0_in : (w0 : E) ∈ Submodule.span ℝ {(v 0 : E)} := by
              rw [← hspan_w0]; exact Submodule.mem_span_singleton_self _
            exact Submodule.smul_mem _ _ (Submodule.span_mono (by
              rintro _ rfl; exact ⟨0, by simp, rfl⟩) hw0_in)
      rw [hsplit_w, hsplit_v, hspan_w0, hIH]

private lemma cubeMinkowskiSecond_proof (n : ℕ) : cubeMinkowskiSecond n := by
  intro b
  cases n with
  | zero =>
    refine ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    change (1 : ℝ) ≤ |(Matrix.of fun i j : Fin 0 => b i j).det|
    rw [Matrix.det_isEmpty]; norm_num
  | succ m =>
    let n := m + 1
    let L : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range b)
    have hL_fin : ∀ R : ℝ, ((L : Set (Fin n → ℝ)) ∩ Metric.closedBall (0 : Fin n → ℝ) R).Finite := by
      intro R
      have hcoord_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, ‖x‖ ≤ R → ∀ i : Fin n, |b.repr x i| ≤ C := by
        let f : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i =>
          ((LinearMap.proj i).comp b.equivFun.toLinearMap).toContinuousLinearMap
        refine ⟨∑ i : Fin n, ‖f i‖ * max R 0, Finset.sum_nonneg fun i _ =>
          mul_nonneg (norm_nonneg _) (le_max_right _ _), fun x hx i => ?_⟩
        calc |b.repr x i| = ‖f i x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖f i‖ * ‖x‖ := (f i).le_opNorm x
          _ ≤ ‖f i‖ * max R 0 := mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (norm_nonneg _)
          _ ≤ _ := Finset.single_le_sum (fun j _ => mul_nonneg (norm_nonneg _) (le_max_right _ _)) (Finset.mem_univ i)
      let C : ℝ := hcoord_bdd.choose
      have hC : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → ∀ i : Fin n, |b.repr x i| ≤ C := hcoord_bdd.choose_spec.2
      let B : ℤ := ⌈C⌉
      let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-B) B
      refine (box.finite_toSet.image (fun c : Fin n → ℤ => ∑ i, (c i : ℝ) • b i)).subset ?_
      rintro x ⟨hxL, hxB⟩
      have hx_int : ∀ i : Fin n, ∃ c : ℤ, b.repr x i = (c : ℝ) := by
        refine Submodule.span_induction ?_ (fun _ => ⟨0, by simp⟩)
          (fun a c _ _ ha hc i => by
            obtain ⟨ca, hca⟩ := ha i; obtain ⟨cc, hcc⟩ := hc i
            exact ⟨ca + cc, by simp [hca, hcc]⟩)
          (fun r a _ ha i => by
            obtain ⟨ca, hca⟩ := ha i
            refine ⟨r * ca, ?_⟩
            rw [show (r • a : Fin n → ℝ) = (r : ℝ) • a from (Int.cast_smul_eq_zsmul ℝ r a).symm,
              map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hca, Int.cast_mul]) hxL
        rintro _ ⟨j, rfl⟩ i
        refine ⟨if j = i then 1 else 0, by simp [b.repr_self, Finsupp.single_apply]⟩
      let c : Fin n → ℤ := fun i => (hx_int i).choose
      have hc_eq : ∀ i, b.repr x i = (c i : ℝ) := fun i => (hx_int i).choose_spec
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hi := hC x (mem_closedBall_zero_iff.mp hxB) i
        rw [hc_eq i] at hi
        constructor
        · have : -(B : ℝ) ≤ (c i : ℝ) := by linarith [(abs_le.mp hi).1, Int.le_ceil C]
          exact_mod_cast this
        · have : (c i : ℝ) ≤ (B : ℝ) := by linarith [(abs_le.mp hi).2, Int.le_ceil C]
          exact_mod_cast this
      · have := b.sum_repr x
        simpa [hc_eq] using this
    have hstep_min : ∀ (k : ℕ) (prev : Fin k → (Fin n → ℝ)), k < n →
        ∃ v : Fin n → ℝ, v ∈ L ∧ v ∉ Submodule.span ℝ (Set.range prev) ∧
          ∀ x ∈ L, x ∉ Submodule.span ℝ (Set.range prev) → ‖v‖ ≤ ‖x‖ := by
      intro k prev hk
      have hex_out : ∃ j : Fin n, b j ∉ Submodule.span ℝ (Set.range prev) := by
        by_contra hall
        push_neg at hall
        have htop : Submodule.span ℝ (Set.range prev) = ⊤ :=
          eq_top_iff.mpr (by rw [← b.span_eq, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hall j)
        have hle := finrank_span_le_card (R := ℝ) (Set.range prev)
        rw [htop, finrank_top, Module.finrank_fin_fun] at hle
        have hcard : (Set.range prev).toFinset.card ≤ k :=
          (Set.toFinset_range prev ▸ Finset.card_image_le).trans (by simp)
        omega
      obtain ⟨j₀, hj₀⟩ := hex_out
      let cand := (hL_fin ‖b j₀‖).toFinset.filter (fun x => x ∉ Submodule.span ℝ (Set.range prev))
      have hne : cand.Nonempty := ⟨b j₀, Finset.mem_filter.mpr
        ⟨(hL_fin _).mem_toFinset.mpr ⟨Submodule.subset_span ⟨j₀, rfl⟩,
          mem_closedBall_zero_iff.mpr le_rfl⟩, hj₀⟩⟩
      obtain ⟨v, hv_mem, hv_min⟩ := cand.exists_min_image norm hne
      have hv_L : v ∈ L := ((hL_fin _).mem_toFinset.mp (Finset.mem_filter.mp hv_mem).1).1
      have hv_not : v ∉ Submodule.span ℝ (Set.range prev) := (Finset.mem_filter.mp hv_mem).2
      refine ⟨v, hv_L, hv_not, fun x hxL hxnot => ?_⟩
      by_cases hle : ‖x‖ ≤ ‖b j₀‖
      · exact hv_min x (Finset.mem_filter.mpr
          ⟨(hL_fin _).mem_toFinset.mpr ⟨hxL, mem_closedBall_zero_iff.mpr hle⟩, hxnot⟩)
      · exact le_trans (hv_min (b j₀) (Finset.mem_filter.mpr
          ⟨(hL_fin _).mem_toFinset.mpr ⟨Submodule.subset_span ⟨j₀, rfl⟩,
            mem_closedBall_zero_iff.mpr le_rfl⟩, hj₀⟩)) (le_of_not_ge hle)
    let buildVec : ∀ (k : ℕ), k ≤ n →
        { prev : Fin k → (Fin n → ℝ) //
          (∀ i, prev i ∈ L) ∧ LinearIndependent ℝ prev ∧
          (∀ i : Fin k, ∀ x ∈ L, ‖x‖ < ‖prev i‖ →
            x ∈ Submodule.span ℝ (prev '' {j | j.val < i.val})) } := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
      | succ k ih =>
        intro hk1
        obtain ⟨prev, hprevL, hprevLI, hprevMin⟩ := ih (Nat.le_of_succ_le hk1)
        have hsm := hstep_min k prev (Nat.lt_of_succ_le hk1)
        let v := hsm.choose
        have hvL := hsm.choose_spec.1
        have hvnot := hsm.choose_spec.2.1
        have hvmin := hsm.choose_spec.2.2
        refine ⟨Fin.snoc prev v, ?_, ?_, ?_⟩
        · intro i; refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]; exact hvL
          · intro j; simp only [Fin.snoc_castSucc]; exact hprevL j
        · refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
          rw [Fin.sum_univ_castSucc] at hg
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
          have hglast : g (Fin.last k) = 0 := by
            by_contra hne
            apply hvnot
            have hv_eq : v = -((g (Fin.last k))⁻¹ • ∑ j : Fin k, g j.castSucc • prev j) := by
              have h1 : g (Fin.last k) • v = -(∑ j : Fin k, g j.castSucc • prev j) :=
                eq_neg_of_add_eq_zero_right hg
              have := congrArg ((g (Fin.last k))⁻¹ • ·) h1
              simpa [smul_smul, inv_mul_cancel₀ hne] using this
            change hsm.choose ∈ _
            rw [show hsm.choose = v from rfl, hv_eq]
            exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
          have hgs := Fintype.linearIndependent_iff.mp hprevLI (fun j => g j.castSucc)
            (by simpa [hglast] using hg)
          exact Fin.lastCases hglast hgs
        · intro i x hxL hxlt
          revert hxlt
          refine Fin.lastCases ?_ (fun j => ?_) i
          · intro hxlt; simp only [Fin.val_last] at hxlt ⊢
            by_contra hnot
            have hnot' : x ∉ Submodule.span ℝ (Set.range prev) := by
              intro hm; apply hnot
              refine Submodule.span_mono ?_ hm
              rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, by simpa using j.isLt, by simp⟩
            have hle := hvmin x hxL hnot'
            have hvn : ‖v‖ ≤ ‖x‖ := hle
            have hlt' : ‖x‖ < ‖v‖ := by simpa only [Fin.snoc_last] using hxlt
            linarith
          · intro hxlt; simp only [Fin.val_castSucc] at hxlt ⊢
            have hxlt' : ‖x‖ < ‖prev j‖ := by simpa only [Fin.snoc_castSucc] using hxlt
            have h1 := hprevMin j x hxL hxlt'
            refine Submodule.span_mono ?_ h1
            rintro _ ⟨l, hl, rfl⟩; exact ⟨l.castSucc, hl, by simp⟩
    obtain ⟨v, hvL, hvLI, hvMin⟩ := buildVec n le_rfl
    have hlam_pos : ∀ k : Fin n, 0 < ‖v k‖ := fun k => norm_pos_iff.mpr (hvLI.ne_zero k)
    have hlam_mono : Monotone (fun k : Fin n => ‖v k‖) := by
      intro i j hij
      by_contra hlt; push_neg at hlt
      have hmem := hvMin i (v j) (hvL j) hlt
      have hle := Submodule.span_mono (by
        rintro _ ⟨l, hl, rfl⟩; exact ⟨l, ne_of_lt (lt_of_lt_of_le hl hij), rfl⟩ :
          v '' {l | l.val < i.val} ⊆ v '' {l | l ≠ j}) hmem
      exact hvLI.notMem_span_image (by simp) hle
    let bL : Basis (Fin n) ℤ L :=
      Basis.span (R := ℤ) (b.linearIndependent.restrict_scalars (fun a c h => by
        exact_mod_cast (by simpa [zsmul_eq_mul] using h : (a : ℝ) = (c : ℝ))))
    let vL : Fin n → L := fun i => ⟨v i, hvL i⟩
    obtain ⟨w, hw⟩ := exists_flag_zbasis n L bL vL hvLI
    have hw_li_R : LinearIndependent ℝ (fun i => (w i : Fin n → ℝ)) := by
      have hspan : Submodule.span ℝ (Set.range (fun i => (w i : Fin n → ℝ))) =
          Submodule.span ℝ (Set.range v) := by
        have h := hw n
        simpa [Set.image_univ, show {i : Fin n | i.val < n} = Set.univ from by ext i; simp] using h
      have htop : Submodule.span ℝ (Set.range (fun i => (w i : Fin n → ℝ))) = ⊤ := by
        rw [hspan]; exact hvLI.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])
      exact linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
        (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    let wB : Basis (Fin n) ℝ (Fin n → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hw_li_R (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    have hdet_w : |Matrix.det (Matrix.of fun i j => wB i j)| = |Matrix.det (Matrix.of fun i j => b i j)| := by
      let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => bL.repr (w i) j
      let Minv : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => w.repr (bL i) j
      have hmul1 : M * Minv = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.one_apply, M, Minv, Matrix.of_apply]
        have hmul_eq : ∑ k, bL.repr (w i) k * w.repr (bL k) j = w.repr (w i) j := by
          have hw1 : w i = ∑ k, bL.repr (w i) k • bL k := (bL.sum_repr (w i)).symm
          conv_rhs => rw [hw1]
          simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hmul_eq, w.repr_self, Finsupp.single_apply]
      have hM_unit : |M.det| = 1 := by
        have h1 : M.det * Minv.det = 1 := by rw [← Matrix.det_mul, hmul1, Matrix.det_one]
        rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> simp [h]
      have hmat : Matrix.of (fun i j => wB i j) =
          (M.map (Int.castRingHom ℝ)) * Matrix.of (fun i j => b i j) := by
        ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, eq_intCast, M]
        have hi : (w i : Fin n → ℝ) = ∑ k, (bL.repr (w i) k : ℝ) • b k := by
          have h := congrArg Subtype.val (bL.sum_repr (w i)).symm
          rw [h, AddSubmonoidClass.coe_finsetSum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ,
              show (bL k : Fin n → ℝ) = b k from congrArg Subtype.val (Basis.span_apply _ k)]
        rw [show wB i = (w i : Fin n → ℝ) by simp [wB], hi, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply]
      rw [hmat, Matrix.det_mul, abs_mul,
        show (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) from
          (RingHom.map_det (Int.castRingHom ℝ) M).symm]
      rw [show |(M.det : ℝ)| = 1 by exact_mod_cast hM_unit, one_mul]
    let Q : Set (Fin n → ℝ) := {x | ‖x‖ < 1 / 2}
    let K : Set (Fin n → ℝ) := wB.equivFun '' Q
    have hQ_ball : Q = Metric.ball (0 : Fin n → ℝ) (1 / 2) := by
      ext x; simp [Q, Metric.mem_ball, dist_zero_right]
    have hK_open : IsOpen K := by
      have hQ : IsOpen Q := hQ_ball ▸ Metric.isOpen_ball
      exact (wB.equivFun.toContinuousLinearEquiv.toHomeomorph).isOpenMap Q hQ
    have hK_conv : Convex ℝ K := by
      change Convex ℝ (wB.equivFun.toLinearMap '' Q)
      rw [hQ_ball]
      exact (convex_ball (0 : Fin n → ℝ) (1 / 2)).linear_image wB.equivFun.toLinearMap
    have hK_symm : ∀ x ∈ K, -x ∈ K := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨-q, by simpa [Q, norm_neg] using hq, map_neg _ _⟩
    have hK_vol : volume K = ENNReal.ofReal (|Matrix.det (Matrix.of fun i j => b i j)|⁻¹) := by
      have hQ_eq : Q = Set.univ.pi (fun _ : Fin n => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
        ext x; simp only [Q, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ioo,
          pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2), Real.norm_eq_abs, abs_lt]
      have hQ_vol : volume Q = 1 := by
        rw [hQ_eq, volume_pi_pi]; simp [Real.volume_Ioo]; norm_num
      change volume (wB.equivFun.toLinearMap '' Q) = _
      rw [Measure.addHaar_image_linearMap volume wB.equivFun.toLinearMap Q, hQ_vol, mul_one,
        ← hdet_w]
      have hdet_eq : LinearMap.det wB.equivFun.toLinearMap =
          (Matrix.det (Matrix.of fun i j => wB i j))⁻¹ := by
        have hM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) wB.equivFun.symm.toLinearMap =
            (Matrix.of fun i j => wB i j)ᵀ := by
          ext i j
          simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.transpose_apply,
            Matrix.of_apply, Pi.basisFun_repr, LinearEquiv.coe_coe,
            Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        have hinv : LinearMap.det wB.equivFun.toLinearMap * LinearMap.det wB.equivFun.symm.toLinearMap = 1 := by
          rw [← LinearMap.det_comp]; simp
        have hsymm : LinearMap.det wB.equivFun.symm.toLinearMap = Matrix.det (Matrix.of fun i j => wB i j) := by
          rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)), hM, Matrix.det_transpose]
        rw [hsymm] at hinv
        exact eq_inv_of_mul_eq_one_left hinv
      rw [hdet_eq, abs_inv]
    have hdisj_K : ∀ k : Fin n, ∀ y ∈ (2 * ‖v k‖) • K, (∀ i, ∃ r : ℤ, y i = r) →
        ∀ i : Fin n, k.val ≤ i.val → y i = 0 := by
      intro k y hy hy_int i hi
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hy
      let x : Fin n → ℝ := (2 * ‖v k‖) • q
      have hx_eq : wB.equivFun x = (2 * ‖v k‖) • wB.equivFun q := map_smul _ _ _
      have hxL : x ∈ L := by
        have hx_sum : x = ∑ j, (wB.equivFun x j) • (w j : Fin n → ℝ) := by
          have := (wB.sum_repr x).symm
          simpa [wB] using this
        rw [hx_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        obtain ⟨r, hr⟩ := hy_int j
        rw [show wB.equivFun x j = (r : ℝ) by rw [hx_eq]; exact hr, Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ r (w j).2
      have hx_norm : ‖x‖ < ‖v k‖ := by
        rw [show x = (2 * ‖v k‖) • q from rfl, _root_.norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (by norm_num) (hlam_pos k))]
        have : ‖q‖ < 1 / 2 := hq
        nlinarith [hlam_pos k]
      have hx_span : x ∈ Submodule.span ℝ ((fun j : Fin n => (w j : Fin n → ℝ)) '' {j | j.val < k.val}) := by
        rw [hw k.val]
        exact hvMin k x hxL hx_norm
      change ((2 * ‖v k‖) • wB.equivFun q) i = 0
      rw [← hx_eq]
      have hcoord0 : ∀ u ∈ Submodule.span ℝ ((fun j : Fin n => (w j : Fin n → ℝ)) '' {j | j.val < k.val}),
          wB.equivFun u i = 0 := by
        intro u hu
        refine Submodule.span_induction (p := fun z _ => wB.equivFun z i = 0) ?_ (by simp)
          (fun a c _ _ ha hc => by simp only [map_add, Pi.add_apply, ha, hc, add_zero])
          (fun r a _ ha => by simp only [map_smul, Pi.smul_apply, smul_eq_mul, ha, mul_zero]) hu
        rintro _ ⟨j, hj, rfl⟩
        have hji : j ≠ i := fun heq => by subst heq; exact absurd hi (not_le_of_gt hj)
        have hwj : (w j : Fin n → ℝ) = wB j := by simp [wB]
        change wB.equivFun (w j : Fin n → ℝ) i = 0
        rw [hwj]
        change wB.repr (wB j) i = 0
        simp [wB.repr_self, Finsupp.single_apply, hji]
      exact hcoord0 x hx_span
    have hmink := cubeMinkowskiSecond_aux n (Nat.succ_pos m) K hK_open hK_conv hK_symm
      (fun k => ‖v k‖) hlam_pos hlam_mono hdisj_K
    rw [hK_vol, ← ENNReal.ofReal_prod_of_nonneg (fun k _ => (hlam_pos k).le),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => (hlam_pos k).le),
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hmink
    have hdet_pos : 0 < |Matrix.det (Matrix.of fun i j => b i j)| := by
      rw [← hdet_w]; refine abs_pos.mpr ?_
      have hM : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) wB.equivFun.symm.toLinearMap =
          (Matrix.of fun i j => wB i j)ᵀ := by
        ext i j
        simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.transpose_apply,
          Matrix.of_apply, Pi.basisFun_repr, LinearEquiv.coe_coe,
          Basis.equivFun_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [← Matrix.det_transpose (Matrix.of fun i j => wB i j), ← hM, LinearMap.det_toMatrix,
        ← LinearEquiv.coe_det wB.equivFun.symm]
      exact Units.ne_zero _
    refine ⟨v, hvLI, hvL, ?_⟩
    calc ∏ k : Fin n, ‖v k‖
        = (∏ k : Fin n, ‖v k‖) * |Matrix.det (Matrix.of fun i j => b i j)|⁻¹ *
            |Matrix.det (Matrix.of fun i j => b i j)| := by field_simp [hdet_pos.ne']
      _ ≤ 1 * |Matrix.det (Matrix.of fun i j => b i j)| :=
            mul_le_mul_of_nonneg_right hmink hdet_pos.le
      _ = |Matrix.det (Matrix.of fun i j => b i j)| := one_mul _

/-! ### Part 5: Explicit covering-radius bound in terms of `[K : ℚ]`, `r₂`, and `|disc(O)|` -/

private lemma sum_le_of_prod_le : ∀ (m : ℕ) (x : Fin m → ℝ) (D : ℝ),
    1 ≤ m → (∀ i, (1 / 2 : ℝ) ≤ x i) → (∏ i, x i) ≤ D →
    ∑ i, x i ≤ ((m - 1 : ℕ) : ℝ) / 2 + (2 : ℝ) ^ (m - 1) * D
  | 0, _, _, hm, _, _ => by omega
  | 1, x, D, _, _, hprod => by simpa using hprod
  | m + 2, x, D, _, hx, hprod => by
    let D' := ∏ i : Fin (m + 1), x i.castSucc
    have hIH := sum_le_of_prod_le (m + 1) (fun i => x i.castSucc) D' (Nat.succ_pos m)
      (fun i => hx i.castSucc) le_rfl
    have hD'_ge : (1 / 2 : ℝ) ^ (m + 1) ≤ D' := by
      calc (1 / 2 : ℝ) ^ (m + 1) = ∏ _ : Fin (m + 1), (1 / 2 : ℝ) := by simp
        _ ≤ ∏ i : Fin (m + 1), x i.castSucc :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => hx i.castSucc)
    have hb_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ m * D' := by
      have : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m + 1) = 1 / 2 := by
        rw [pow_succ, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m + 1) := this.symm
        _ ≤ (2 : ℝ) ^ m * D' := mul_le_mul_of_nonneg_left hD'_ge (by positivity)
    have hpair : ∀ a b : ℝ, (1 / 2 : ℝ) ≤ a → (1 / 2 : ℝ) ≤ b → a + b ≤ 1 / 2 + 2 * a * b := by
      intro a b ha hb; nlinarith
    have hprod_eq : x (Fin.last (m + 1)) * D' ≤ D := by
      rw [Fin.prod_univ_castSucc, mul_comm] at hprod; exact hprod
    rw [Fin.sum_univ_castSucc]
    have hstep := hpair (x (Fin.last (m + 1))) ((2 : ℝ) ^ m * D') (hx _) hb_ge
    have hmul : 2 * x (Fin.last (m + 1)) * ((2 : ℝ) ^ m * D') =
        (2 : ℝ) ^ (m + 1) * (x (Fin.last (m + 1)) * D') := by rw [pow_succ]; ring
    have hpow : (2 : ℝ) ^ (m + 1) * (x (Fin.last (m + 1)) * D') ≤ (2 : ℝ) ^ (m + 1) * D :=
      mul_le_mul_of_nonneg_left hprod_eq (by positivity)
    simp only [Nat.add_sub_cancel] at hIH ⊢
    rw [show m + 2 - 1 = m + 1 by omega]
    push_cast
    linarith [hIH, hstep, hmul, hpow]

private lemma discr_bound_order (K : Type) [Field K] [NumberField K] (O : Subring K)
    (hInt : ∀ α ∈ O, IsIntegral ℤ α) (b : Basis (Fin (finrank ℚ K)) ℤ O)
    (x : euclidean.mixedSpace K) :
    ∃ α ∈ O, ‖x - sigma K α‖ ≤
      discrCoverBound (finrank ℚ K) (nrComplexPlaces K) |(orderDiscr K O b : ℝ)| := by
  let n := finrank ℚ K
  have hn_pos : 1 ≤ n := Module.finrank_pos (R := ℚ) (M := K)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  haveI : DiscreteTopology (orderLattice K O) := orderLattice_discrete K O hInt
  haveI : IsZLattice ℝ (orderLattice K O) := orderLattice_isZLattice K O b
  let eF : mixedEmbedding.index K ≃ Fin n := sigmaCoordIndexEquiv K
  let Φ : euclidean.mixedSpace K ≃L[ℝ] (Fin n → ℝ) := sigmaCoordEquiv K
  let σe : euclidean.mixedSpace K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (mixedEmbedding.index K) :=
    (euclidean.stdOrthonormalBasis K).repr
  have hv_li : LinearIndependent ℝ (fun i => Φ (sigma K (b i : K))) := by
    have hspan_O : Submodule.span ℤ (Set.range (fun i => sigma K (b i : K))) = orderLattice K O := by
      ext z; constructor
      · intro hz
        refine Submodule.span_induction (p := fun w _ => w ∈ orderLattice K O) ?_ (Submodule.zero_mem _)
          (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
          (fun r a _ ha => Submodule.smul_mem _ r ha) hz
        rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨(b i : K), (b i).2, rfl⟩
      · intro hz
        refine Submodule.span_induction (p := fun w _ => w ∈ Submodule.span ℤ (Set.range (fun i => sigma K (b i : K))))
          ?_ (Submodule.zero_mem _) (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
          (fun r a _ ha => Submodule.smul_mem _ r ha) hz
        rintro _ ⟨α, hα, rfl⟩
        have hrep := b.sum_repr ⟨α, hα⟩
        have hα_eq : α = ∑ i, b.repr ⟨α, hα⟩ i • (b i : K) := by
          have := congrArg Subtype.val hrep; simpa using this.symm
        rw [hα_eq]
        have hlin : ∀ s : Finset (Fin n),
            sigma K (∑ i ∈ s, b.repr ⟨α, hα⟩ i • (b i : K)) ∈
              Submodule.span ℤ (Set.range (fun i => sigma K (b i : K))) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [sigma_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, sigma_add]
            refine Submodule.add_mem _ ?_ ih
            rw [zsmul_eq_mul, sigma_zsmul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
        exact hlin Finset.univ
    have h1 : ∀ s : Set (euclidean.mixedSpace K),
        Submodule.span ℝ (Submodule.span ℤ s : Set _) = Submodule.span ℝ s := fun s =>
      le_antisymm (Submodule.span_le.mpr fun y hy =>
        Submodule.span_induction (fun z hz => Submodule.subset_span hz) (Submodule.zero_mem _)
          (fun a c _ _ ha hc => Submodule.add_mem _ ha hc)
          (fun r a _ ha => by rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ ha) hy)
        (Submodule.span_mono Submodule.subset_span)
    have hord_span : Submodule.span ℝ (orderLattice K O : Set (euclidean.mixedSpace K)) = ⊤ :=
      IsZLattice.span_top
    have hspan_top : Submodule.span ℝ (Set.range (fun i => Φ (sigma K (b i : K)))) = ⊤ := by
      have hmap : Submodule.span ℝ (Set.range (fun i => sigma K (b i : K))) = ⊤ := by
        rw [← h1, hspan_O, hord_span]
      have hcomp : Set.range (fun i => Φ (sigma K (b i : K))) =
          Φ.toLinearMap '' Set.range (fun i => sigma K (b i : K)) := by ext z; simp
      rw [hcomp, ← Submodule.map_span Φ.toLinearMap, hmap, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr Φ.surjective
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top.ge
      (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  let bLat : Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  obtain ⟨v, hvLI, hvSpan, hprod_le⟩ := cubeMinkowskiSecond_proof n bLat
  have hPhi_in_O : ∀ y ∈ Submodule.span ℤ (Set.range bLat), ∃ α ∈ O, Φ (sigma K α) = y := by
    intro y hy
    refine Submodule.span_induction ?_ ⟨0, O.zero_mem, by simp [sigma_zero]⟩
      (by rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
          exact ⟨a + c, O.add_mem ha hc, by rw [sigma_add, map_add]⟩)
      (by rintro r _ _ ⟨a, ha, rfl⟩
          exact ⟨r * a, O.mul_mem (intCast_mem O r) ha, by rw [sigma_zsmul, map_zsmul]⟩) hy
    rintro _ ⟨i, rfl⟩
    exact ⟨(b i : K), (b i).2, by simp [bLat]⟩
  let vO : Fin n → O := fun i => ⟨(hPhi_in_O (v i) (hvSpan i)).choose, (hPhi_in_O (v i) (hvSpan i)).choose_spec.1⟩
  have hvO_eq : ∀ i, Φ (sigma K (vO i : K)) = v i :=
    fun i => (hPhi_in_O (v i) (hvSpan i)).choose_spec.2
  have hvO_li : LinearIndependent ℝ (fun i => sigma K (vO i : K)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
    refine Fintype.linearIndependent_iff.mp hvLI g ?_
    have := congrArg Φ hg
    simp only [map_sum, map_smul, map_zero, hvO_eq] at this
    exact this
  have hcov_det : |Matrix.det (fun i j => bLat i j)| =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(orderDiscr K O b : ℝ)| := by
    have hbLat_eq : (fun i j => bLat i j) = Matrix.of (fun i j => Φ (sigma K (b i : K)) j) := by
      ext i j; simp [bLat, Matrix.of_apply]
    rw [hbLat_eq]
    exact (order_covolume_both K O hInt b).2
  rw [hcov_det] at hprod_le
  have hΦ_apply : ∀ z c, Φ z (eF c) = σe z c := fun z c => by
    simp [Φ, sigmaCoordEquiv, σe, eF, LinearEquiv.piCongrLeft, Equiv.piCongrLeft'_apply]
  have hsq_ge : ∀ i : Fin n, (1 / 2 : ℝ) ≤ ‖v i‖ ^ 2 := by
    intro i
    have hne : (vO i : K) ≠ 0 := by
      intro h0
      have : v i = 0 := by rw [← hvO_eq i, h0, sigma_zero, map_zero]
      exact hvLI.ne_zero i this
    obtain ⟨_, c, hc⟩ := shortest_vector K O hInt (vO i : K) (vO i).2 hne
    have hle : |sigmaCoord K (vO i : K) c| ≤ ‖v i‖ := by
      have hcoord : sigmaCoord K (vO i : K) c = v i (eF c) := by
        rw [← hvO_eq i, hΦ_apply]; rfl
      rw [hcoord]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (v i) (eF c)
    have h1 : 1 / Real.sqrt 2 ≤ ‖v i‖ := hc.trans hle
    have h1sq : (1 / Real.sqrt 2) ^ 2 ≤ ‖v i‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hprod_sq : ∏ i : Fin n, ‖v i‖ ^ 2 ≤ (2 : ℝ)⁻¹ ^ (2 * nrComplexPlaces K) * |(orderDiscr K O b : ℝ)| := by
    rw [Finset.prod_pow]
    have hsq := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => norm_nonneg _) hprod_le 2
    rw [mul_pow, ← pow_mul, mul_comm (nrComplexPlaces K) 2, Real.sq_sqrt (abs_nonneg _)] at hsq
    exact hsq
  have hsum_sq := sum_le_of_prod_le n (fun i => ‖v i‖ ^ 2)
    ((2 : ℝ)⁻¹ ^ (2 * nrComplexPlaces K) * |(orderDiscr K O b : ℝ)|) hn_pos hsq_ge hprod_sq
  have hnorm_l2 : ∀ i : Fin n, ‖sigma K (vO i : K)‖ ^ 2 ≤ (n : ℝ) * ‖v i‖ ^ 2 := by
    intro i
    have h1 : ‖sigma K (vO i : K)‖ ^ 2 = ∑ c : Fin n, (v i c) ^ 2 := by
      have hiso : ‖sigma K (vO i : K)‖ = ‖σe (sigma K (vO i : K))‖ := (σe.norm_map _).symm
      rw [hiso, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv eF _ _ fun c => ?_
      rw [Real.norm_eq_abs, sq_abs, ← hvO_eq i, hΦ_apply]
    rw [h1]
    calc ∑ c : Fin n, (v i c) ^ 2
        ≤ ∑ _ : Fin n, ‖v i‖ ^ 2 := Finset.sum_le_sum fun c _ => by
          have hc : |v i c| ≤ ‖v i‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v i) c
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (v i c)) hc 2
      _ = (n : ℝ) * ‖v i‖ ^ 2 := by simp
  obtain ⟨α, hα, hbab1, hbab2⟩ := babai_order K O vO hvO_li x
  refine ⟨α, hα, ?_⟩
  have htot_sq : ‖x - sigma K α‖ ^ 2 ≤
      (1 / 4 : ℝ) * ((n : ℝ) * (((n - 1 : ℕ) : ℝ) / 2 +
        (2 : ℝ) ^ (n - 1) * (2 : ℝ)⁻¹ ^ (2 * nrComplexPlaces K) * |(orderDiscr K O b : ℝ)|)) := by
    have h1 := hbab1.trans hbab2
    have h2 : ∑ i : Fin n, ‖sigma K (vO i : K)‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hnorm_l2 i
    have h3 : (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 ≤
        (n : ℝ) * (((n - 1 : ℕ) : ℝ) / 2 +
          (2 : ℝ) ^ (n - 1) * ((2 : ℝ)⁻¹ ^ (2 * nrComplexPlaces K) * |(orderDiscr K O b : ℝ)|)) :=
      mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
    linarith
  unfold discrCoverBound
  have hnonneg : 0 ≤ (n : ℝ) * (((n - 1 : ℕ) : ℝ) / 2 +
      (2 : ℝ) ^ (n - 1) * (2 : ℝ)⁻¹ ^ (2 * nrComplexPlaces K) * |(orderDiscr K O b : ℝ)|) := by
    positivity
  have hrhs_sq : ((1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * (((n - 1 : ℕ) : ℝ) / 2 +
      (2 : ℝ) ^ (n - 1) * (2 : ℝ)⁻¹ ^ (2 * nrComplexPlaces K) * |(orderDiscr K O b : ℝ)|))) ^ 2 =
      (1 / 4 : ℝ) * ((n : ℝ) * (((n - 1 : ℕ) : ℝ) / 2 +
        (2 : ℝ) ^ (n - 1) * (2 : ℝ)⁻¹ ^ (2 * nrComplexPlaces K) * |(orderDiscr K O b : ℝ)|)) := by
    rw [mul_pow, Real.sq_sqrt hnonneg]; ring
  nlinarith [norm_nonneg (x - sigma K α), Real.sqrt_nonneg ((n : ℝ) * (((n - 1 : ℕ) : ℝ) / 2 +
    (2 : ℝ) ^ (n - 1) * (2 : ℝ)⁻¹ ^ (2 * nrComplexPlaces K) * |(orderDiscr K O b : ℝ)|))]

private lemma discr_bound_OK (K : Type) [Field K] [NumberField K] (x : euclidean.mixedSpace K) :
    ∃ α : 𝓞 K, ‖x - sigma K (α : K)‖ ≤
      discrCoverBound (finrank ℚ K) (nrComplexPlaces K) |(NumberField.discr K : ℝ)| := by
  let O : Subring K := (integralClosure ℤ K).toSubring
  have hInt : ∀ α ∈ O, IsIntegral ℤ α := fun _ h => h
  let eIdx : Fin (finrank ℚ K) ≃ Free.ChooseBasisIndex ℤ (𝓞 K) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (RingOfIntegers.basis K)]
      exact (RingOfIntegers.rank K).symm)
  let bO : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex eIdx.symm
  let eO : (𝓞 K) ≃ₗ[ℤ] O :=
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun a => ⟨a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b : Basis (Fin (finrank ℚ K)) ℤ O := bO.map eO
  have hdisc : orderDiscr K O b = NumberField.discr K := by
    rw [← NumberField.discr_eq_discr K bO]
    unfold orderDiscr Algebra.discr
    congr 1
  obtain ⟨α, hα, hle⟩ := discr_bound_order K O hInt b x
  rw [hdisc] at hle
  exact ⟨⟨α, hα⟩, hle⟩

private lemma sharpness_rat :
    discrCoverBound (finrank ℚ ℚ) (nrComplexPlaces ℚ) |(NumberField.discr ℚ : ℝ)| = 1 / 2 := by
  have hfin : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hcplx : nrComplexPlaces ℚ = 0 := by
    unfold nrComplexPlaces
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨w, hw⟩ => ?_⟩
    have hr : InfinitePlace.IsReal w := by
      refine InfinitePlace.isReal_iff.mpr ?_
      have heq : w.embedding = algebraMap ℚ ℂ := Subsingleton.elim _ _
      rw [heq]
      ext x; simp
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr hw) hr
  have hdisc : NumberField.discr ℚ = 1 := NumberField.discr_rat
  unfold discrCoverBound
  rw [hfin, hcplx, hdisc]
  norm_num

end OMA.P_mo_81073_c2

theorem OMA.solution : type_of% @OMA.S_mo_81073_c2.main :=
  ⟨@OMA.P_mo_81073_c2.parent_rounding,
   fun K _ _ O hInt =>
     ⟨OMA.P_mo_81073_c2.voronoi_iff K O hInt,
      OMA.P_mo_81073_c2.babai_order K O⟩,
   OMA.P_mo_81073_c2.shortest_vector,
   OMA.P_mo_81073_c2.order_covolume,
   OMA.P_mo_81073_c2.cubeMinkowskiSecond_proof,
   OMA.P_mo_81073_c2.discr_bound_order,
   OMA.P_mo_81073_c2.discr_bound_OK,
   OMA.P_mo_81073_c2.sharpness_rat⟩
