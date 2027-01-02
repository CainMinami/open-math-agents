import OMAStatements.S_mo_495692_c2

/-! The regularization argument below is adapted from the original proof of mo-495692.
 Geometric mean of two complex positive semidefinite matrices.

For positive definite `A`, write `S = A^{1/2}` and `G = S (S⁻¹ B S⁻¹)^{1/2} S`. Then
`G A⁻¹ G = B`, `G` is the only positive semidefinite solution of this Riccati equation, and by the
Schur complement and operator monotonicity of the square root, `G` is the greatest Hermitian `X`
with `[[A, X], [X, B]] ≥ 0` (Ando).

For positive semidefinite `A, B` put `G ε = (A + εI) # (B + εI)`. Ando's sets grow with `ε`, so
`G ε` is monotone, and `0 ≤ G ε ≤ G 1` for `ε ≤ 1`. This interval is compact. Every cluster point
of `G ε` as `ε → 0⁺` lies in Ando's set of `(A, B)` and dominates it, so it is its greatest
element; hence the cluster point is unique and `G ε` converges to it.
-/

section

open Matrix Filter Topology OMA.S_mo_495692_c2
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

variable {m : ℕ} {A B S X : Matrix (Fin m) (Fin m) ℂ}

noncomputable def gm495 (A B : Matrix (Fin m) (Fin m) ℂ) :=
  CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A

lemma sqrt_pd (hA : A.PosDef) : (CFC.sqrt A).PosDef :=
  isStrictlyPositive_iff_posDef.mp hA.isStrictlyPositive.sqrt

lemma inv_eq (hA : A.PosDef) : A⁻¹ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

lemma conj_pd (hS : S.PosDef) (hX : X.PosDef) : (S * X * S).PosDef := by
  simpa only [hS.isHermitian.eq] using
    hX.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hS.isUnit)

lemma gm_nonneg : 0 ≤ gm495 A B :=
  conjugate_nonneg_of_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)

lemma gm_riccati (hA : A.PosDef) (hB : 0 ≤ B) : gm495 A B * A⁻¹ * gm495 A B = B := by
  have hS := sqrt_pd hA
  let _ := hS.isUnit.invertible
  have hR := CFC.sqrt_mul_sqrt_self _ (hS.inv.isHermitian.isSelfAdjoint.conjugate_nonneg hB)
  unfold gm495
  rw [inv_eq hA]
  set S := CFC.sqrt A
  set R := CFC.sqrt (S⁻¹ * B * S⁻¹)
  calc _ = S * (R * R) * S := by simp [mul_assoc]
    _ = B := by simp [hR, mul_assoc]

lemma gm_max (hA : A.PosDef) (hX : X ∈ AndoSet A B) : X ≤ gm495 A B := by
  have hS := sqrt_pd hA
  let _ := hS.isUnit.invertible
  let _ := hA.isUnit.invertible
  have hSi := hS.inv.isHermitian.isSelfAdjoint
  have hle := (Matrix.PosDef.fromBlocks₁₁ X B hA).mp (by rw [hX.1.eq]; exact hX.2)
  rw [hX.1.eq, ← le_iff, inv_eq hA] at hle
  have hc := hSi.conjugate_le_conjugate hle
  unfold gm495
  set S := CFC.sqrt A
  set Y := S⁻¹ * X * S⁻¹ with hY
  have hYs : IsSelfAdjoint Y := hX.1.isSelfAdjoint.conjugate_self hSi
  rw [show S⁻¹ * (X * (S⁻¹ * S⁻¹) * X) * S⁻¹ = star Y * Y by
    rw [hYs.star_eq]; simp only [Y, mul_assoc]] at hc
  have h2 : Y ≤ CFC.abs Y := by
    rw [← sub_nonneg, CFC.abs_sub_self Y]
    exact nsmul_nonneg (CFC.negPart_nonneg Y) 2
  simpa [hY, mul_assoc] using
    hS.isHermitian.isSelfAdjoint.conjugate_le_conjugate (h2.trans (CFC.sqrt_le_sqrt _ _ hc))

lemma gm_unique (hA : A.PosDef) (hX : 0 ≤ X) (h : X * A⁻¹ * X = B) : X = gm495 A B := by
  have hS := sqrt_pd hA
  let _ := hS.isUnit.invertible
  have hY := hS.inv.isHermitian.isSelfAdjoint.conjugate_nonneg hX
  unfold gm495
  rw [inv_eq hA] at h
  set S := CFC.sqrt A
  rw [show S⁻¹ * B * S⁻¹ = (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹) by simp [← h, mul_assoc],
    CFC.sqrt_mul_self _ hY]
  simp [mul_assoc]

lemma gm_mem (hA : A.PosDef) (hB : 0 ≤ B) : gm495 A B ∈ AndoSet A B := by
  let _ := hA.isUnit.invertible
  have hH : (gm495 A B)ᴴ = gm495 A B := IsSelfAdjoint.of_nonneg gm_nonneg
  refine ⟨hH, ?_⟩
  simpa only [hH] using (Matrix.PosDef.fromBlocks₁₁ (gm495 A B) B hA).mpr
    (by simpa only [hH, gm_riccati hA hB, sub_self] using PosSemidef.zero)

lemma shift_mem (h : X ∈ AndoSet A B) {t : ℂ} (ht : 0 ≤ t) :
    X ∈ AndoSet (A + t • 1) (B + t • 1) := by
  refine ⟨h.1, ?_⟩
  convert h.2.add (PosSemidef.one.smul ht) using 1
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]; simp

lemma shift_pd (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) : (A + (ε : ℂ) • 1).PosDef :=
  .posSemidef_add hA (PosDef.one.smul (Complex.zero_lt_real.mpr hε))

lemma regularized (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ G ∈ AndoSet A B, (∀ X ∈ AndoSet A B, X ≤ G) ∧
      Tendsto (fun ε : ℝ => gm495 (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1)) (𝓝[>] 0) (𝓝 G) := by
  let g0 (ε : ℝ) := gm495 (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1)
  have F1 (ε : ℝ) (hε : 0 < ε) := gm_mem (shift_pd hA hε) (shift_pd hB hε).posSemidef.nonneg
  have Fmono (δ ε : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε) : g0 δ ≤ g0 ε :=
    gm_max (shift_pd hA (hδ.trans_le hδε)) (by
      simpa only [add_assoc, ← add_smul, add_sub_cancel] using
        shift_mem (F1 δ hδ) (sub_nonneg.mpr (Complex.real_le_real.mpr hδε)))
  have := FiniteDimensional.proper_rclike ℂ (Matrix (Fin m) (Fin m) ℂ)
  have hKc : IsCompact (Set.Icc 0 (g0 1)) :=
    (isCompact_closedBall 0 ‖g0 1‖).of_isClosed_subset isClosed_Icc fun M hM =>
      mem_closedBall_zero_iff.mpr (CStarAlgebra.norm_le_norm_of_nonneg_of_le hM.1 hM.2)
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g0 ε ∈ Set.Icc 0 (g0 1) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    exact ⟨gm_nonneg, Fmono ε 1 hε.1 hε.2⟩
  have hcl (N) (hN : MapClusterPt N (𝓝[>] (0 : ℝ)) g0) :
      N ∈ AndoSet A B ∧ ∀ X ∈ AndoSet A B, X ≤ N := by
    have hNh := (nonneg_iff_posSemidef.mp (isClosed_Icc.mem_of_mapClusterPt hN hmem).1).isHermitian
    obtain ⟨U, hU, hT⟩ := mapClusterPt_iff_ultrafilter.mp hN
    have hpos := eventually_mem_nhdsWithin.filter_mono hU
    refine ⟨⟨hNh, ?_⟩, fun X hX => isClosed_Ici.mem_of_tendsto hT ?_⟩
    · have hf : Continuous fun p : ℝ × Matrix (Fin m) (Fin m) ℂ =>
          fromBlocks (A + (p.1 : ℂ) • 1) p.2 p.2 (B + (p.1 : ℂ) • 1) := by fun_prop
      have := isClosed_Ici.mem_of_tendsto ((hf.tendsto (0, N)).comp
        ((tendsto_id'.mpr (hU.trans nhdsWithin_le_nhds)).prodMk_nhds hT))
        (hpos.mono fun ε hε => (F1 ε hε).2.nonneg)
      exact nonneg_iff_posSemidef.mp (by simpa using this)
    · filter_upwards [hpos] with ε hε
      exact gm_max (shift_pd hA hε) (shift_mem hX (Complex.zero_le_real.mpr hε.le))
  obtain ⟨G, -, hG⟩ := hKc.exists_mapClusterPt (tendsto_principal.mpr hmem)
  have ⟨h1, h2⟩ := hcl G hG
  exact ⟨G, h1, h2, hKc.tendsto_nhds_of_unique_mapClusterPt hmem fun N _ hN =>
    le_antisymm (h2 N (hcl N hN).1) ((hcl N hN).2 G h1)⟩

lemma gm_sq (hA : A.PosDef) (hB : 0 ≤ B) (hc : Commute A B) : gm495 A B * gm495 A B = A * B := by
  let _ := hA.isUnit.invertible
  have h := hc.mul_nonneg hA.posSemidef.nonneg hB
  have hs : Commute (CFC.sqrt (A * B)) A :=
    ((Commute.refl A).mul_left hc.symm).cfcₙ_nnreal NNReal.sqrt
  rw [← gm_unique hA (CFC.sqrt_nonneg (A * B)) (B := B), CFC.sqrt_mul_sqrt_self _ h]
  rw [← invOf_eq_nonsing_inv, hs.invOf_right.eq, mul_assoc, CFC.sqrt_mul_sqrt_self _ h,
    invOf_mul_cancel_left]

lemma commuting_max (hA : A.PosSemidef) (hB : B.PosSemidef) (hc : Commute A B) :
    CFC.sqrt (A * B) ∈ AndoSet A B ∧ ∀ X ∈ AndoSet A B, X ≤ CFC.sqrt (A * B) := by
  obtain ⟨G, hG, hmax, ht⟩ := regularized hA hB
  have hf : Continuous fun ε : ℝ => (A + (ε : ℂ) • 1) * (B + (ε : ℂ) • 1) := by fun_prop
  rw [CFC.sqrt_unique (b := G) ?_ (isClosed_Ici.mem_of_tendsto ht (.of_forall fun _ => gm_nonneg))]
  · exact ⟨hG, hmax⟩
  refine tendsto_nhds_unique (ht.mul ht) (((hf.tendsto' 0 _ (by simp)).mono_left
    nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun ε hε => (gm_sq (shift_pd hA hε)
      (shift_pd hB hε).posSemidef.nonneg ?_).symm))
  exact (hc.add_left ((Commute.one_left _).smul_left _)).add_right
    ((Commute.one_right _).smul_right _)

lemma spectral_scale (R : Matrix (Fin m) (Fin m) ℂ) (hR : IsSelfAdjoint R) :
    scale R * unscale R = 1 ∧
    let P := unscale R * (R * R) * unscale R
    P * P = P := by
  have cont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ R) := finite_real_spectrum.continuousOn f
  unfold scale unscale
  rw [show R * R = cfc (fun x : ℝ => x * x) R by
    rw [cfc_mul (fun x : ℝ => x) (fun x => x) R, cfc_id' ℝ R hR]]
  simp only [← cfc_mul _ _ R (cont _) (cont _), ← cfc_const_one ℝ R hR]
  constructor <;> exact cfc_congr fun x _ => by by_cases h : x = 0 <;> simp [h]

lemma projection_commute (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : (A + B) * (A + B) = A + B) : Commute A B := by
  have h := IsStarProjection.mul_right_and_mul_left_of_nonneg_of_le
    ⟨hp, .of_nonneg (add_nonneg hA hB)⟩ hA (le_add_of_nonneg_right hB)
  simpa using (show Commute A (A + B) from h.1.trans h.2.symm).sub_right (.refl A)

lemma transfer (hS : IsSelfAdjoint S) (h : X ∈ AndoSet A B) :
    S * X * S ∈ AndoSet (S * A * S) (S * B * S) :=
  ⟨h.1.isSelfAdjoint.conjugate_self hS, by
    simpa [fromBlocks_conjTranspose, fromBlocks_multiply, show Sᴴ = S from hS] using
      h.2.conjTranspose_mul_mul_same (fromBlocks S 0 0 S)⟩

theorem OMA.solution : type_of% @OMA.S_mo_495692_c2.main := by
  intro m A B hA hB
  let R := CFC.sqrt (A + B)
  let U := unscale R
  let T := scale R
  let C := U * A * U
  let D := U * B * U
  have hU : IsSelfAdjoint U := cfc_predicate _ R
  have hT : IsSelfAdjoint T := cfc_predicate _ R
  have hC : 0 ≤ C := hU.conjugate_nonneg hA.nonneg
  have hD : 0 ≤ D := hU.conjugate_nonneg hB.nonneg
  obtain ⟨htu, hp⟩ := spectral_scale R (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _))
  have hc : Commute C D := projection_commute hC hD (by
    rwa [show C + D = U * (R * R) * U by
      rw [CFC.sqrt_mul_sqrt_self _ (hA.add hB).nonneg, mul_add, add_mul]])
  obtain ⟨hm, hle⟩ := commuting_max hC.posSemidef hD.posSemidef hc
  have undo (Y : Matrix (Fin m) (Fin m) ℂ) : T * (U * Y * U) * T = Y := by
    rw [← mul_assoc, ← mul_assoc, show T * U = 1 from htu, one_mul, mul_assoc,
      show U * T = 1 from mul_eq_one_comm.mp htu, mul_one]
  have hmem : exactMean A B ∈ AndoSet A B := by
    have hh := transfer hT hm
    rwa [show T * C * T = A from undo A, show T * D * T = B from undo B] at hh
  obtain ⟨G, hG, hmax, ht⟩ := regularized hA hB
  obtain rfl : G = exactMean A B := le_antisymm (by
    have hl := hT.conjugate_le_conjugate (hle _ (transfer hU hG))
    rwa [undo] at hl) (hmax _ hmem)
  exact ⟨hmem, fun X hX => Matrix.le_iff.mp (hmax X hX),
    fun ε hε => ⟨_, conj_pd (sqrt_pd (shift_pd hA hε))
      (sqrt_pd (conj_pd (sqrt_pd (shift_pd hA hε)).inv (shift_pd hB hε))),
      gm_riccati (shift_pd hA hε) (shift_pd hB hε).posSemidef.nonneg⟩,
    fun g hg => ht.congr' (eventually_nhdsWithin_of_forall fun ε hε =>
      (gm_unique (shift_pd hA hε) (hg ε hε).1.posSemidef.nonneg (hg ε hε).2).symm)⟩

end
