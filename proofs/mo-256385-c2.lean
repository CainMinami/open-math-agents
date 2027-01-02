import OMAStatements.S_mo_256385_c2

open Matrix hiding gram
open Polynomial OMA.S_mo_256385_c2
open scoped Pointwise

namespace GapProof
variable {m n : ℕ}

/- 所有根均负时，逐个乘上线性因子可保持常数项为正、各项系数非负。 -/
private lemma prod_sign (f : Fin n → ℝ) (hf : ∀ i, f i < 0) (s : Finset (Fin n)) :
    let p := ∏ i ∈ s, (X - C (f i))
    0 < p.coeff 0 ∧ ∀ k, 0 ≤ p.coeff k := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    constructor
    · simp
    · intro k
      split <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm, mul_sub]
    dsimp only
    constructor
    · rw [coeff_sub, coeff_mul_X_zero, coeff_mul_C]
      exact sub_pos.mpr (mul_neg_of_pos_of_neg ih.1 (hf i))
    · intro k
      rw [coeff_sub, coeff_mul_C]
      apply sub_nonneg.mpr
      apply le_trans (mul_nonpos_of_nonneg_of_nonpos (ih.2 k) (hf i).le)
      cases k with
      | zero => simp
      | succ k => rw [coeff_mul_X]; exact ih.2 k

private lemma test_iff {M : Rect n n} (h : M.IsHermitian) :
    coeffTest M ↔ ∃ x ∈ spectrum ℝ M, 0 ≤ x := by
  constructor
  · intro ht
    by_contra! hn
    have hs := prod_sign h.eigenvalues (fun i => hn _ (h.eigenvalues_mem_spectrum_real i))
      Finset.univ
    unfold coeffTest at ht
    rw [h.charpoly_eq] at ht
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rcases ht with ht | ⟨i, _, hi⟩
    · exact hs.1.not_ge ht
    · exact (hs.2 i).not_gt hi
  · rintro ⟨x, hx, hx0⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hx
    by_contra! ht
    unfold coeffTest at ht
    push Not at ht
    have hp : 0 < M.charpoly.eval x := by
      rw [eval_eq_sum, Polynomial.sum_def]
      apply Finset.sum_pos'
      · exact fun i hi => mul_nonneg (ht.2 i hi) (pow_nonneg hx0 _)
      · exact ⟨0, mem_support_iff.mpr ht.1.ne', by simpa using ht.1⟩
    exact hp.ne' hx

private lemma refine_bound (P : ℝ → Prop) (x : ℝ) (h : ∀ t, x ≤ t ↔ P t)
    (k : ℕ) (l r : ℝ) (hl : l ≤ x) (hr : x ≤ r) :
    bisect P l r k ∈ Set.Icc x (x + (r - l) / 2^k) := by
  induction k generalizing l r with
  | zero =>
    rw [bisect, Set.mem_Icc, pow_zero, div_one]
    exact ⟨hr, by linarith⟩
  | succ k ih =>
    rw [bisect]
    split
    next ht =>
      have e : (r - l) / 2^(k+1) = ((l+r)/2 - l) / 2^k := by rw [pow_succ]; ring
      rw [e]
      exact ih l _ hl ((h _).mpr ht)
    next ht =>
      have e : (r - l) / 2^(k+1) = (r - (l+r)/2) / 2^k := by rw [pow_succ]; ring
      rw [e]
      exact ih _ r (le_of_not_ge (mt (h _).mp ht)) hr

private lemma scalarHerm (t : ℝ) : (t • (1 : Rect n n)).IsHermitian :=
  isHermitian_one.smul (by simp [IsSelfAdjoint])

private lemma endpoints [NeZero n] {M : Rect n n} (h : M.IsHermitian) :
    low M ∈ spectrum ℝ M ∧ high M ∈ spectrum ℝ M := by
  have ne : (spectrum ℝ M).Nonempty := ⟨_, h.eigenvalues_mem_spectrum_real 0⟩
  exact ⟨ne.csInf_mem finite_real_spectrum, ne.csSup_mem finite_real_spectrum⟩

private lemma spectrumBounds {M : Rect n n} {x : ℝ} (hx : x ∈ spectrum ℝ M) :
    low M ≤ x ∧ x ≤ high M :=
  ⟨csInf_le finite_real_spectrum.bddBelow hx, le_csSup finite_real_spectrum.bddAbove hx⟩

private lemma tests [NeZero n] {M : Rect n n} (h : M.IsHermitian) (t : ℝ) :
    (low M ≤ t ↔ coeffTest (t • (1 : Rect n n) - M)) ∧
    (t ≤ high M ↔ coeffTest (M - t • (1 : Rect n n))) := by
  rw [test_iff ((scalarHerm t).sub h), test_iff (h.sub (scalarHerm t)),
    ← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq, ← spectrum.sub_singleton_eq]
  constructor
  · constructor
    · exact fun ht => ⟨_, Set.mem_sub.mpr ⟨_, rfl, _, (endpoints h).1, rfl⟩, sub_nonneg.mpr ht⟩
    · rintro ⟨x, hx, hx0⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hx
      obtain rfl : a = t := ha
      exact (spectrumBounds hb).1.trans (sub_nonneg.mp hx0)
  · constructor
    · exact fun ht => ⟨_, Set.mem_sub.mpr ⟨_, (endpoints h).2, _, rfl, rfl⟩, sub_nonneg.mpr ht⟩
    · rintro ⟨x, hx, hx0⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hx
      obtain rfl : b = t := hb
      exact (sub_nonneg.mp hx0).trans (spectrumBounds ha).2

private lemma rayleigh {M : Rect n n} (h : M.IsHermitian) (v : Fin n → ℝ) :
    low M * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧
    v ⬝ᵥ (M *ᵥ v) ≤ high M * (v ⬝ᵥ v) := by
  have aux {B : Rect n n} (hb : B.IsHermitian) (hs : ∀ x ∈ spectrum ℝ B, 0 ≤ x) :
      B.PosSemidef := hb.posSemidef_iff_eigenvalues_nonneg.mpr fun i =>
        hs _ (hb.eigenvalues_mem_spectrum_real i)
  have hl : (M - low M • (1 : Rect n n)).PosSemidef := by
    apply aux (h.sub (scalarHerm _))
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hx
    obtain rfl : b = low M := hb
    exact sub_nonneg.mpr (spectrumBounds ha).1
  have hu : (high M • (1 : Rect n n) - M).PosSemidef := by
    apply aux ((scalarHerm _).sub h)
    rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.singleton_sub_eq]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hx
    obtain rfl : a = high M := ha
    exact sub_nonneg.mpr (spectrumBounds hb).2
  simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] using
    And.intro (hl.dotProduct_mulVec_nonneg v) (hu.dotProduct_mulVec_nonneg v)

private lemma attained {M : Rect n n} (h : M.IsHermitian) {t : ℝ} (ht : t ∈ spectrum ℝ M) :
    ∃ v : Fin n → ℝ, 0 < v ⬝ᵥ v ∧ v ⬝ᵥ (M *ᵥ v) = t * (v ⬝ᵥ v) ∧ M *ᵥ v = t • v := by
  rw [h.spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, rfl⟩ := ht
  refine ⟨⇑(h.eigenvectorBasis i), ?_, ?_, h.mulVec_eigenvectorBasis i⟩
  · have hn := (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
    simpa using (dotProduct_star_self_pos_iff.mpr hn)
  · rw [h.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]

private lemma weightedHerm (A : Rect m n) (d : Fin m → ℝ) : (weighted A d).IsHermitian := by
  simpa [weighted] using isHermitian_conjTranspose_mul_mul A (isHermitian_diagonal d)

private lemma quad (A : Rect m n) (d : Fin m → ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (weighted A d *ᵥ v) = ∑ i, d i * (A *ᵥ v) i ^ 2 := by
  rw [weighted, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

private lemma gramQuad (A : Rect m n) (v : Fin n → ℝ) :
    v ⬝ᵥ (gram A *ᵥ v) = ∑ i, (A *ᵥ v) i ^ 2 := by
  rw [gram, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

private lemma weightBounds (d : Fin m → ℝ) (i : Fin m) :
    minWeight d ≤ d i ∧ d i ≤ maxWeight d :=
  ⟨csInf_le (Set.finite_range d).bddBelow (Set.mem_range_self i),
    le_csSup (Set.finite_range d).bddAbove (Set.mem_range_self i)⟩

private lemma comparison (A : Rect m n) (d : Fin m → ℝ) (v : Fin n → ℝ) :
    minWeight d * (v ⬝ᵥ (gram A *ᵥ v)) ≤ v ⬝ᵥ (weighted A d *ᵥ v) ∧
    v ⬝ᵥ (weighted A d *ᵥ v) ≤ maxWeight d * (v ⬝ᵥ (gram A *ᵥ v)) := by
  rw [quad, gramQuad, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (weightBounds d i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (weightBounds d i).2 (sq_nonneg _)

private lemma estimates [NeZero m] [NeZero n] (A : Rect m n) (d : Fin m → ℝ)
    (hg : (gram A).PosDef) (hd : ∀ i, 0 < d i) :
    minWeight d * low (gram A) ≤ low (weighted A d) ∧
    low (weighted A d) ≤ maxWeight d * low (gram A) ∧
    minWeight d * high (gram A) ≤ high (weighted A d) ∧
    high (weighted A d) ≤ maxWeight d * high (gram A) := by
  have h := hg.isHermitian
  have w := weightedHerm A d
  have a : 0 ≤ minWeight d := le_csInf (Set.range_nonempty d) (by
    rintro _ ⟨i, rfl⟩; exact (hd i).le)
  have b : 0 ≤ maxWeight d := (hd 0).le.trans (weightBounds d 0).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨v, hv, he, _⟩ := attained w (endpoints w).1
    apply le_of_mul_le_mul_right _ hv
    rw [mul_assoc, ← he]
    exact (mul_le_mul_of_nonneg_left (rayleigh h v).1 a).trans (comparison A d v).1
  · obtain ⟨v, hv, he, _⟩ := attained h (endpoints h).1
    apply le_of_mul_le_mul_right _ hv
    rw [mul_assoc, ← he]
    exact (rayleigh w v).1.trans (comparison A d v).2
  · obtain ⟨v, hv, he, _⟩ := attained h (endpoints h).2
    apply le_of_mul_le_mul_right _ hv
    rw [mul_assoc, ← he]
    exact (comparison A d v).1.trans (rayleigh w v).2
  · obtain ⟨v, hv, he, _⟩ := attained w (endpoints w).2
    apply le_of_mul_le_mul_right _ hv
    rw [mul_assoc, ← he]
    exact (comparison A d v).2.trans (mul_le_mul_of_nonneg_left (rayleigh h v).2 b)

/- 用两列构造非零向量，使权重为 1 的那一行对二次型没有贡献。 -/
private lemma cancelRow [NeZero n] (hn : 2 ≤ n) (A : Rect m n) (r : Fin m) :
    ∃ v : Fin n → ℝ, 0 < v ⬝ᵥ v ∧ (A *ᵥ v) r = 0 := by
  let j : Fin n := ⟨1, by omega⟩
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff]
  have aux (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
    simpa using dotProduct_star_self_pos_iff.mpr hv
  by_cases h : A r 0 = 0
  · refine ⟨Pi.single 0 1, aux _ ?_, ?_⟩
    · intro hv
      simpa using congrFun hv 0
    · simp [mulVec, dotProduct, Pi.single_apply, h]
  · let v : Fin n → ℝ := Pi.single j (A r 0) - Pi.single 0 (A r j)
    refine ⟨v, aux _ ?_, ?_⟩
    · intro hv
      exact h (by simpa [v, hj] using congrFun hv j)
    · dsimp [v]
      rw [mulVec_sub]
      simp [mul_comm]

private lemma spikeQuad (A : Rect m n) (r : Fin m) (ε : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ (weighted A (spike r ε) *ᵥ v) =
      ε * (v ⬝ᵥ (gram A *ᵥ v)) + (1 - ε) * (A *ᵥ v) r ^ 2 := by
  rw [quad, gramQuad, Finset.mul_sum]
  have e : ∀ i, spike r ε i * (A *ᵥ v) i ^ 2 =
      ε * (A *ᵥ v) i ^ 2 + (if i = r then (1 - ε) * (A *ᵥ v) r ^ 2 else 0) := by
    intro i
    by_cases hi : i = r
    · subst i; simp [spike]; ring
    · simp [spike, hi]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp

private lemma oneLow (M : Rect 1 1) : low M = M 0 0 := by
  have hm : M = diagonal (fun _ => M 0 0) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, diagonal_apply_eq]
  unfold low
  conv_lhs => rw [hm, spectrum_diagonal]
  simp

private lemma oneSpike (A : Rect m 1) (r : Fin m) (ε : ℝ) :
    low (weighted A (spike r ε)) = ε * low (gram A) + (1 - ε) * A r 0 ^ 2 := by
  rw [oneLow, oneLow]
  simpa [dotProduct, mulVec] using spikeQuad A r ε (fun _ => 1)

private lemma rowErrors (A : Rect m n) (d : Fin m → ℝ) (v : Fin n → ℝ) :
    rowError A d (minWeight d) v =
      v ⬝ᵥ (weighted A d *ᵥ v) - minWeight d * (v ⬝ᵥ (gram A *ᵥ v)) ∧
    rowError A d (maxWeight d) v =
      maxWeight d * (v ⬝ᵥ (gram A *ᵥ v)) - v ⬝ᵥ (weighted A d *ᵥ v) := by
  rw [gramQuad, quad, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    rw [abs_of_nonneg (sub_nonneg.mpr (weightBounds d i).1), sub_mul]
  · apply Finset.sum_congr rfl
    intro i _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (weightBounds d i).2), sub_mul]

private lemma rowZero (A : Rect m n) (d : Fin m → ℝ) (w : ℝ) (v : Fin n → ℝ) :
    rowError A d w v = 0 ↔ ∀ i, d i ≠ w → (A *ᵥ v) i = 0 := by
  unfold rowError
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, abs_eq_zero, sub_eq_zero, sq_eq_zero_iff]
  exact forall_congr' fun i => or_iff_not_imp_left

private lemma align_of_zero (A : Rect m n) (d : Fin m → ℝ) (w t : ℝ) (hw : 0 < w)
    (v : Fin n → ℝ) (hv : 0 < v ⬝ᵥ v) (he : weighted A d *ᵥ v = (w*t) • v)
    (hz : rowError A d w v = 0) : aligned A d t w := by
  have hs := (rowZero A d w v).mp hz
  refine ⟨v, by intro e; simp [e] at hv, ?_, hs⟩
  have hwv : diagonal d *ᵥ (A *ᵥ v) = w • (A *ᵥ v) := by
    ext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : d i = w
    · rw [hi]
    · rw [hs i hi, mul_zero, mul_zero]
  rw [weighted, ← mulVec_mulVec, ← mulVec_mulVec, hwv, mulVec_smul, mulVec_mulVec,
    mul_smul] at he
  exact (smul_right_injective _ hw.ne') he

private lemma minSpike (hm : 2 ≤ m) (r : Fin m) (ε : ℝ) (he : ε < 1) :
    minWeight (spike r ε) = ε := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨i, hi⟩ := exists_ne r
  apply le_antisymm
  · simpa [spike, hi] using (weightBounds (spike r ε) i).1
  · apply le_csInf ⟨_, Set.mem_range_self r⟩
    rintro _ ⟨j, rfl⟩
    unfold spike
    split <;> simp [he.le]

end GapProof

open GapProof

theorem OMA.solution : type_of% @OMA.S_mo_256385_c2.main := by
  constructor
  · intro m n _ _ A d _ hg hd _
    obtain ⟨hl, hl', hu', hu⟩ := estimates A d hg (fun i => (hd i).1)
    have hL : lowerGap A d = low (weighted A d) - minWeight d * low (gram A) :=
      abs_of_nonneg (sub_nonneg.mpr hl)
    have hU : upperGap A d = maxWeight d * high (gram A) - high (weighted A d) := by
      rw [upperGap, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu)]
    have lpos : 0 < minWeight d := by
      obtain ⟨i, hi⟩ := (Set.range_nonempty d).csInf_mem (Set.finite_range d)
      rw [minWeight, ← hi]
      exact (hd i).1
    have upos := (hd 0).1.trans_le (weightBounds d 0).2
    have hw := weightedHerm A d
    have bounds : ∀ v : Fin n → ℝ, v ≠ 0 →
        (gram A *ᵥ v = low (gram A) • v →
          lowerGap A d ≤ rowError A d (minWeight d) v / (v ⬝ᵥ v)) ∧
        (gram A *ᵥ v = high (gram A) • v →
          upperGap A d ≤ rowError A d (maxWeight d) v / (v ⬝ᵥ v)) := by
      intro v hv
      have hp : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.mpr hv
      constructor
      · intro he
        rw [le_div_iff₀ hp, (rowErrors A d v).1, he, dotProduct_smul, smul_eq_mul,
          hL, sub_mul, mul_assoc]
        exact sub_le_sub (rayleigh hw v).1 le_rfl
      · intro he
        rw [le_div_iff₀ hp, (rowErrors A d v).2, he, dotProduct_smul, smul_eq_mul,
          hU, sub_mul, mul_assoc]
        exact sub_le_sub_left (rayleigh hw v).2 _
    have both : ∀ b : ℝ, (lowerGap A d ≤ b ↔ lowerTest A d b) ∧
        (upperGap A d ≤ b ↔ upperTest A d b) := by
      intro b
      rw [lowerTest, upperTest, ← (tests hw _).1, ← (tests hw _).2, hL, hU]
      constructor <;> constructor <;> intro <;> linarith
    refine ⟨?_, ?_, bounds, both, ?_⟩
    · constructor
      · intro hz
        have e : low (weighted A d) = minWeight d * low (gram A) :=
          sub_eq_zero.mp (hL.symm.trans hz)
        obtain ⟨v, hv, he, ev⟩ := attained hw (endpoints hw).1
        rw [e] at he ev
        apply align_of_zero A d _ _ lpos v hv ev
        rw [(rowErrors A d v).1, sub_eq_zero]
        apply le_antisymm _ (comparison A d v).1
        rw [he, mul_assoc]
        exact mul_le_mul_of_nonneg_left (rayleigh hg.isHermitian v).1 lpos.le
      · rintro ⟨v, hv, ev, hs⟩
        have h := (bounds v hv).1 ev
        rw [(rowZero A d _ _).mpr hs, zero_div] at h
        exact le_antisymm h (abs_nonneg _)
    · constructor
      · intro hz
        have e : high (weighted A d) = maxWeight d * high (gram A) :=
          (sub_eq_zero.mp (hU.symm.trans hz)).symm
        obtain ⟨v, hv, he, ev⟩ := attained hw (endpoints hw).2
        rw [e] at he ev
        apply align_of_zero A d _ _ upos v hv ev
        rw [(rowErrors A d v).2, sub_eq_zero]
        apply le_antisymm _ (comparison A d v).2
        rw [he, mul_assoc]
        exact mul_le_mul_of_nonneg_left (rayleigh hg.isHermitian v).2 upos.le
      · rintro ⟨v, hv, ev, hs⟩
        have h := (bounds v hv).2 ev
        rw [(rowZero A d _ _).mpr hs, zero_div] at h
        exact le_antisymm h (abs_nonneg _)
    · intro k
      have hlb : lowerGap A d ≤ (maxWeight d - minWeight d) * low (gram A) := by
        rw [hL, sub_mul]
        exact sub_le_sub hl' le_rfl
      have hub : upperGap A d ≤ (maxWeight d - minWeight d) * high (gram A) := by
        rw [hU, sub_mul]
        exact sub_le_sub_left hu' _
      constructor
      · simpa only [sub_zero] using
          refine_bound _ _ (fun b => (both b).1) k 0 _ (abs_nonneg _) hlb
      · simpa only [sub_zero] using
          refine_bound _ _ (fun b => (both b).2) k 0 _ (abs_nonneg _) hub
  · intro m n _ hm A r ε _ hg hε he
    have : NeZero m := ⟨by omega⟩
    have hd : ∀ i, 0 < spike r ε i := by
      intro i
      unfold spike
      split <;> positivity
    have hl := (estimates A (spike r ε) hg hd).1
    rw [lowerGap, abs_of_nonneg (sub_nonneg.mpr hl), minSpike hm r ε he]
    constructor
    · intro hn
      obtain ⟨v, hv, hr⟩ := cancelRow hn A r
      have hw := (rayleigh (weightedHerm A (spike r ε)) v).1
      rw [spikeQuad, hr, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hw
      rw [mul_sub]
      refine sub_le_sub ?_ le_rfl
      apply le_of_mul_le_mul_right _ hv
      rw [mul_assoc]
      exact hw.trans (mul_le_mul_of_nonneg_left (rayleigh hg.isHermitian v).2 hε.le)
    · intro hn
      subst n
      rw [oneSpike]
      ring
