import OMAStatements.S_mo_243756_c2

open Matrix MeasureTheory Filter Topology OMA.S_mo_243756_c2
open scoped ENNReal

namespace RayBounds
variable {p : ℕ} {S D : Mat p} {t : ℝ}

private lemma denom (hd : D.PosDef) {x : Fin p → ℝ} (hx : x ≠ 0) :
    0 < (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
  have h : D *ᵥ x ≠ 0 := by
    intro he
    have hp := hd.dotProduct_mulVec_pos hx
    rw [he, dotProduct_zero] at hp
    exact (lt_irrefl _) hp
  simpa using (PosDef.one : (1 : Mat p).PosDef).dotProduct_mulVec_pos h

private lemma changeVar {T : Mat p} (hu : IsUnit (S + T).det) :
    contracts S T ↔ ∀ x : Fin p → ℝ,
      (S *ᵥ x) ⬝ᵥ (S *ᵥ x) ≤ ((S + T) *ᵥ x) ⬝ᵥ ((S + T) *ᵥ x) := by
  unfold contracts
  constructor
  · intro h x
    have e := h ((S + T) *ᵥ x)
    dsimp only at e
    rwa [← mulVec_mulVec, mulVec_mulVec x, nonsing_inv_mul _ hu, one_mulVec] at e
  · intro h y
    have e := h ((S + T)⁻¹ *ᵥ y)
    rwa [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec] at e

lemma scale (hs : S.PosSemidef) (hd : D.PosDef) (ht : 0 < t) :
    contracts S (t • D) ↔ cutoff S D ≤ ENNReal.ofReal t := by
  have hp : (S + t • D).PosDef := by
    rw [add_comm]
    exact (hd.smul ht).add_posSemidef hs
  rw [changeVar (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), cutoff, iSup_le_iff]
  apply forall_congr'
  intro x
  rw [ENNReal.ofReal_le_ofReal_iff ht.le]
  by_cases hx : x = 0
  · simp [hx, OMA.S_mo_243756_c2.slope, ht.le]
  rw [OMA.S_mo_243756_c2.slope, div_le_iff₀ (denom hd hx),
    add_mulVec, smul_mulVec, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (D *ᵥ x) (S *ᵥ x)]
  conv_rhs => rw [← mul_le_mul_iff_right₀ ht]
  constructor <;> intro h <;> linarith only [h]

lemma strictBound {A B : Mat p} (ha : A.PosDef) (hb : B.PosDef) :
    (A ^ 2 + A * B + B * A).PosDef ↔
    ∀ x : Fin p → ℝ, x ≠ 0 → OMA.S_mo_243756_c2.slope B A x < 1 := by
  have herm : (A ^ 2 + A * B + B * A).IsHermitian := by
    unfold IsHermitian
    rw [pow_two, conjTranspose_add, conjTranspose_add, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_mul, ha.isHermitian.eq, hb.isHermitian.eq]
    abel
  have symm (M : Mat p) (hm : M.PosDef) (x : Fin p → ℝ) : x ᵥ* M = M *ᵥ x := by
    have e := hm.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial] at e
    exact (congrArg (fun N => x ᵥ* N) e.symm).trans (vecMul_transpose M x)
  rw [posDef_iff_dotProduct_mulVec, and_iff_right herm]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [OMA.S_mo_243756_c2.slope, div_lt_iff₀ (denom ha hx), pow_two, add_mulVec, add_mulVec,
    dotProduct_add, dotProduct_add]
  simp only [star_trivial, ← mulVec_mulVec, dotProduct_mulVec x, symm A ha, symm B hb,
    dotProduct_comm (A *ᵥ x) (B *ᵥ x)]
  constructor <;> intro h <;> linarith only [h]

private lemma tail {n : ℕ} (D : Mat p) (ε : ℝ≥0∞) (ht : 0 < t) :
    law n p {X | ENNReal.ofReal t < cutoff (cov X) D} ≤ ε ↔
      quantile n D ε ≤ ENNReal.ofReal t := by
  rw [quantile, sSup_le_iff]
  constructor
  · intro h r hr
    by_contra! e
    exact (not_lt_of_ge (le_trans (measure_mono (fun X hx => lt_trans e hx)) h)) hr
  · intro h
    obtain ⟨u, hu, hgt, hlim⟩ := exists_seq_strictAnti_tendsto t
    let E := fun i => {X : Samples n p | ENNReal.ofReal (u i) < cutoff (cov X) D}
    have mono : Monotone E := by
      intro i j hij X hx
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hu.antitone hij)) hx
    have eq : {X : Samples n p | ENNReal.ofReal t < cutoff (cov X) D} = ⋃ i, E i := by
      ext X
      rw [Set.mem_iUnion]
      constructor
      · intro hx
        exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).eventually
          (gt_mem_nhds hx)).exists
      · rintro ⟨i, hi⟩
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hgt i).le) hi
    rw [eq]
    apply le_of_tendsto (tendsto_measure_iUnion_atTop mono)
    exact Eventually.of_forall fun i => le_of_not_gt fun hi =>
      (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (ht.trans (hgt i))).mpr (hgt i)))
        (h _ hi)

lemma sample {n : ℕ} (hd : D.PosDef) (ht : 0 < t) (ε : ℝ≥0∞) :
    law n p {X | ¬ contracts (cov X) (t • D)} ≤ ε ↔
      quantile n D ε ≤ ENNReal.ofReal t := by
  have hs (X : Samples n p) : (cov X).PosSemidef :=
    (posSemidef_conjTranspose_mul_self (Matrix.of X)).smul
      (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  simp_rw [scale (hs _) hd ht, not_le]
  exact tail D ε ht
end RayBounds

theorem OMA.solution : type_of% @OMA.S_mo_243756_c2.main := by
  refine ⟨fun _ _ _ => RayBounds.scale, fun _ _ => RayBounds.strictBound, ?_⟩
  intro n p c D t _ _ _ _ hd ht
  rw [ENNReal.tendsto_nhds_zero]
  exact forall_congr' fun ε => forall_congr' fun _ =>
    eventually_congr (Eventually.of_forall fun k => RayBounds.sample (hd k) (ht k) ε)
