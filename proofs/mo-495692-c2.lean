import OMAStatements.S_mo_495692_c2

/-! The regularization argument below is adapted from the original proof of mo-495692.
 Geometric mean of two complex positive semidefinite matrices.

For positive definite `A`, write `S = A^{1/2}` and `G = S (S⁻¹ B S⁻¹)^{1/2} S`. Then
`G A⁻¹ G = B`, `G` is the only positive definite solution of this Riccati equation, and by the
Schur complement and operator monotonicity of the square root, `G` is the greatest Hermitian `X`
with `[[A, X], [X, B]] ≥ 0` (Ando).

For positive semidefinite `A, B` put `G ε = (A + εI) # (B + εI)`. Ando's sets grow with `ε`, so
`G ε` is monotone, and `0 ≤ G ε ≤ G 1` for `ε ≤ 1`. This interval is compact. Every cluster point
of `G ε` as `ε → 0⁺` lies in Ando's set of `(A, B)` and dominates it, so it is its greatest
element; hence the cluster point is unique and `G ε` converges to it.
-/

section

open Matrix Filter Topology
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

lemma gm_nonneg (hA : A.PosDef) : 0 ≤ gm495 A B :=
  (sqrt_pd hA).isHermitian.isSelfAdjoint.conjugate_nonneg (CFC.sqrt_nonneg _)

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

lemma gm_max (hA : A.PosDef) (hX : X.IsHermitian) (h : (fromBlocks A X X B).PosSemidef) :
    X ≤ gm495 A B := by
  have hS := sqrt_pd hA
  let _ := hS.isUnit.invertible
  let _ := hA.isUnit.invertible
  have hSi := hS.inv.isHermitian.isSelfAdjoint
  have hle := (Matrix.PosDef.fromBlocks₁₁ X B hA).mp (by rwa [hX.eq])
  rw [hX.eq, ← le_iff, inv_eq hA] at hle
  have hc := hSi.conjugate_le_conjugate hle
  unfold gm495
  set S := CFC.sqrt A
  set Y := S⁻¹ * X * S⁻¹ with hY
  have hYs : IsSelfAdjoint Y := by simpa only [hSi.star_eq] using hX.isSelfAdjoint.conjugate S⁻¹
  rw [show S⁻¹ * (X * (S⁻¹ * S⁻¹) * X) * S⁻¹ = star Y * Y by
    rw [hYs.star_eq]; simp only [Y, mul_assoc]] at hc
  have h2 : Y ≤ CFC.abs Y := by
    rw [← sub_nonneg, CFC.abs_sub_self Y]
    exact nsmul_nonneg (CFC.negPart_nonneg Y) 2
  simpa [hY, mul_assoc] using
    hS.isHermitian.isSelfAdjoint.conjugate_le_conjugate (h2.trans (CFC.sqrt_le_sqrt _ _ hc))

lemma gm_unique (hA : A.PosDef) (hX : X.PosDef) (h : X * A⁻¹ * X = B) : X = gm495 A B := by
  have hS := sqrt_pd hA
  let _ := hS.isUnit.invertible
  have hY := hS.inv.isHermitian.isSelfAdjoint.conjugate_nonneg hX.posSemidef.nonneg
  unfold gm495
  rw [inv_eq hA] at h
  set S := CFC.sqrt A
  rw [show S⁻¹ * B * S⁻¹ = (S⁻¹ * X * S⁻¹) * (S⁻¹ * X * S⁻¹) by simp [← h, mul_assoc],
    CFC.sqrt_mul_self _ hY]
  simp [mul_assoc]

lemma gm_mem (hA : A.PosDef) (hB : 0 ≤ B) :
    (fromBlocks A (gm495 A B) (gm495 A B) B).PosSemidef := by
  let _ := hA.isUnit.invertible
  have hH : (gm495 A B)ᴴ = gm495 A B := IsSelfAdjoint.of_nonneg (gm_nonneg hA)
  simpa only [hH] using (Matrix.PosDef.fromBlocks₁₁ (gm495 A B) B hA).mpr
    (by simpa only [hH, gm_riccati hA hB, sub_self] using PosSemidef.zero)

lemma shift_psd (h : (fromBlocks A X X B).PosSemidef) {t : ℂ} (ht : 0 ≤ t) :
    (fromBlocks (A + t • 1) X X (B + t • 1)).PosSemidef := by
  convert h.add (PosSemidef.one.smul ht) using 1
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add]; simp

open OMA.S_mo_495692_c2

lemma regularized :
    ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) (_ : A.PosSemidef) (_ : B.PosSemidef),
      ∃ G : Matrix (Fin m) (Fin m) ℂ,
      G ∈ AndoSet A B ∧ (∀ X ∈ AndoSet A B, X ≤ G) ∧
      (∀ ε : ℝ, 0 < ε → ∃ X, IsPDGeomMean (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) X) ∧
      ∀ g : ℝ → Matrix (Fin m) (Fin m) ℂ,
        (∀ ε : ℝ, 0 < ε → IsPDGeomMean (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1) (g ε)) →
        Tendsto g (𝓝[>] 0) (𝓝 G) := by
  intro m A B hA hB
  have hp {C : Matrix (Fin m) (Fin m) ℂ} (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
      (C + (ε : ℂ) • 1).PosDef :=
    .posSemidef_add hC (PosDef.one.smul (Complex.zero_lt_real.mpr hε))
  let g0 (ε : ℝ) := gm495 (A + (ε : ℂ) • 1) (B + (ε : ℂ) • 1)
  have F1 (ε : ℝ) (hε : 0 < ε) := gm_mem (hp hA hε) (hp hB hε).posSemidef.nonneg
  have Fherm (ε : ℝ) (hε : 0 < ε) : (g0 ε).IsHermitian :=
    IsSelfAdjoint.of_nonneg (gm_nonneg (hp hA hε))
  have Fmono (δ ε : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε) : g0 δ ≤ g0 ε :=
    gm_max (hp hA (hδ.trans_le hδε)) (Fherm δ hδ) (by
      simpa only [add_assoc, ← add_smul, add_sub_cancel] using
        shift_psd (F1 δ hδ) (sub_nonneg.mpr (Complex.real_le_real.mpr hδε)))
  have := FiniteDimensional.proper_rclike ℂ (Matrix (Fin m) (Fin m) ℂ)
  have hKc : IsCompact (Set.Icc 0 (g0 1)) :=
    (isCompact_closedBall 0 ‖g0 1‖).of_isClosed_subset isClosed_Icc fun M hM =>
      mem_closedBall_zero_iff.mpr (CStarAlgebra.norm_le_norm_of_nonneg_of_le hM.1 hM.2)
  have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g0 ε ∈ Set.Icc 0 (g0 1) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    exact ⟨gm_nonneg (hp hA hε.1), Fmono ε 1 hε.1 hε.2⟩
  have hcl (N) (hN : MapClusterPt N (𝓝[>] (0 : ℝ)) g0) :
      N ∈ OMA.S_mo_495692_c2.AndoSet A B ∧ ∀ X ∈ OMA.S_mo_495692_c2.AndoSet A B, X ≤ N := by
    have hNh := (nonneg_iff_posSemidef.mp (isClosed_Icc.mem_of_mapClusterPt hN hmem).1).isHermitian
    obtain ⟨U, hU, hT⟩ := mapClusterPt_iff_ultrafilter.mp hN
    have hpos := eventually_mem_nhdsWithin.filter_mono hU
    refine ⟨⟨hNh, ?_⟩, fun X hX => isClosed_Ici.mem_of_tendsto hT ?_⟩
    · have hf : Continuous fun p : ℝ × Matrix (Fin m) (Fin m) ℂ =>
          fromBlocks (A + (p.1 : ℂ) • 1) p.2 p.2 (B + (p.1 : ℂ) • 1) := by fun_prop
      have := isClosed_Ici.mem_of_tendsto ((hf.tendsto (0, N)).comp
        ((tendsto_id'.mpr (hU.trans nhdsWithin_le_nhds)).prodMk_nhds hT))
        (hpos.mono fun ε hε => (F1 ε hε).nonneg)
      exact nonneg_iff_posSemidef.mp (by simpa using this)
    · filter_upwards [hpos] with ε hε
      exact gm_max (hp hA hε) hX.1 (shift_psd hX.2 (Complex.zero_le_real.mpr (le_of_lt hε)))
  obtain ⟨G, -, hG⟩ := hKc.exists_mapClusterPt (tendsto_principal.mpr hmem)
  have ⟨h1, h2⟩ := hcl G hG
  refine ⟨G, h1, h2, fun ε hε => ⟨g0 ε, conj_pd (sqrt_pd (hp hA hε))
      (sqrt_pd (conj_pd (sqrt_pd (hp hA hε)).inv (hp hB hε))),
    gm_riccati (hp hA hε) (hp hB hε).posSemidef.nonneg⟩, fun g hg => ?_⟩
  exact (hKc.tendsto_nhds_of_unique_mapClusterPt hmem fun N _ hN =>
    le_antisymm (h2 N (hcl N hN).1) ((hcl N hN).2 G h1)).congr'
    (eventually_nhdsWithin_of_forall fun ε hε =>
      (gm_unique (hp hA hε) (hg ε hε).1 (hg ε hε).2).symm)

lemma square_pd (hA : A.PosDef) (hX : X.PosDef)
    (he : X * A⁻¹ * X = B) (hc : Commute A B) : X * X = A * B := by
  have hS := sqrt_pd hA
  let _ := hS.isUnit.invertible
  let _ := hA.isUnit.invertible
  have hs : Commute A (CFC.sqrt A) := ((Commute.refl A).cfcₙ_nnreal NNReal.sqrt).symm
  have hi : Commute A (CFC.sqrt A)⁻¹ := by
    change A * _ = _ * A
    calc
      _ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * A) * (CFC.sqrt A)⁻¹ := by simp
      _ = _ := by rw [hs.eq.symm]; simp [mul_assoc]
  have hx : Commute A X := by
    rw [gm_unique hA hX he]
    exact (hs.mul_right (((hi.mul_right hc).mul_right hi).symm.cfcₙ_nnreal NNReal.sqrt).symm).mul_right hs
  calc
    _ = A * (X * A⁻¹ * X) := by rw [← mul_assoc, ← mul_assoc, hx.eq]; simp [mul_assoc]
    _ = _ := by rw [he]

lemma commuting_max (hA : A.PosSemidef) (hB : B.PosSemidef) (hc : Commute A B) :
    CFC.sqrt (A * B) ∈ AndoSet A B ∧ ∀ X ∈ AndoSet A B, X ≤ CFC.sqrt (A * B) := by
  obtain ⟨G, hG, hmax, hex, ht⟩ := regularized m A B hA hB
  choose! g hg using hex
  have hlim := ht g hg
  have hn : 0 ≤ G := isClosed_Ici.mem_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun ε hε => (hg ε hε).1.posSemidef.nonneg)
  have hf : Continuous fun ε : ℝ => (A + (ε : ℂ) • 1) * (B + (ε : ℂ) • 1) := by fun_prop
  have hsq : G * G = A * B := by
    have hh := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hh
    refine tendsto_nhds_unique (hlim.mul hlim) (hh.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    symm
    refine square_pd (.posSemidef_add hA (PosDef.one.smul (Complex.zero_lt_real.mpr hε)))
      (hg ε hε).1 (hg ε hε).2 ?_
    exact (hc.add_left ((Commute.one_left _).smul_left _)).add_right
      ((Commute.one_right _).smul_right _)
  rw [← hsq, CFC.sqrt_mul_self _ hn]
  exact ⟨hG, hmax⟩

lemma spectral_scale (R : Matrix (Fin m) (Fin m) ℂ) (hR : IsSelfAdjoint R) :
    scale R * unscale R = 1 ∧ unscale R * scale R = 1 ∧
    let P := unscale R * (R * R) * unscale R
    P * P = P := by
  have cont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hi : scale R * unscale R = 1 := by
    unfold scale unscale
    rw [← cfc_mul _ _ _ (cont _) (cont _), ← cfc_const_one ℝ R hR]
    apply cfc_congr
    intro x _
    by_cases h : x = 0 <;> simp [h]
  refine ⟨hi, (cfc_commute_cfc _ _ R).eq.trans hi, ?_⟩
  dsimp only [unscale]
  have he : R * R = cfc (fun x : ℝ => x * x) R := by
    rw [cfc_mul (fun x : ℝ => x) (fun x => x) R, cfc_id' ℝ R hR]
  rw [he, ← cfc_mul _ _ _ (cont _) (cont _), ← cfc_mul _ _ _ (cont _) (cont _),
    ← cfc_mul _ _ _ (cont _) (cont _)]
  apply cfc_congr
  intro x _
  by_cases h : x = 0
  · simp [h]
  · simp only [if_neg h]; field_simp

lemma projection_commute (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : (A + B) * (A + B) = A + B) : Commute A B := by
  let P := A + B
  let Q := 1 - P
  have hQ : IsSelfAdjoint Q := (IsSelfAdjoint.of_nonneg (show (0 : Matrix (Fin m) (Fin m) ℂ) ≤ 1 from zero_le_one)).sub (IsSelfAdjoint.of_nonneg (add_nonneg hA hB))
  have he : P * Q = 0 := by rw [show Q = 1 - P from rfl, mul_sub, mul_one, show P * P = P from hp, sub_self]
  have hz : Q * A * Q = 0 := by
    apply le_antisymm _ (hQ.conjugate_nonneg hA)
    have hl : A ≤ P := le_add_of_nonneg_right hB
    simpa only [mul_assoc, he, mul_zero] using hQ.conjugate_le_conjugate hl
  have hs : (CFC.sqrt A)ᴴ = CFC.sqrt A := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have h0 : CFC.sqrt A * Q = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, show Qᴴ = Q from hQ, hs, mul_assoc, ← mul_assoc (CFC.sqrt A),
      CFC.sqrt_mul_sqrt_self _ hA, ← mul_assoc, hz]
  have ha : A * Q = 0 := by
    calc
      _ = CFC.sqrt A * CFC.sqrt A * Q := by rw [CFC.sqrt_mul_sqrt_self _ hA]
      _ = 0 := by rw [mul_assoc, h0, mul_zero]
  have hb := congrArg star ha
  rw [star_mul, hQ.star_eq, (IsSelfAdjoint.of_nonneg hA).star_eq, star_zero] at hb
  change A * B = B * A
  dsimp [Q, P] at ha hb
  have hab := ha.trans hb.symm
  rw [mul_sub, sub_mul, mul_one, one_mul, mul_add, add_mul] at hab
  simpa only [sub_right_inj, add_right_inj] using hab

lemma transfer (hS : IsSelfAdjoint S) (h : X ∈ AndoSet A B) :
    S * X * S ∈ AndoSet (S * A * S) (S * B * S) := by
  constructor
  · change IsSelfAdjoint (S * X * S)
    simpa only [hS.star_eq] using h.1.isSelfAdjoint.conjugate S
  · simpa only [fromBlocks_conjTranspose, show Sᴴ = S from hS, conjTranspose_zero,
      fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add] using
      h.2.conjTranspose_mul_mul_same (fromBlocks S 0 0 S)

theorem OMA.solution : type_of% @OMA.S_mo_495692_c2.main := by
  intro m A B hA hB
  let R := CFC.sqrt (A + B)
  let U := unscale R
  let T := scale R
  let C := U * A * U
  let D := U * B * U
  have hU : IsSelfAdjoint U := cfc_predicate (fun x : ℝ => if x = 0 then 1 else x⁻¹) R
  have hT : IsSelfAdjoint T := cfc_predicate (fun x : ℝ => if x = 0 then 1 else x) R
  have hC : 0 ≤ C := hU.conjugate_nonneg hA.nonneg
  have hD : 0 ≤ D := hU.conjugate_nonneg hB.nonneg
  obtain ⟨htu, hut, hp⟩ := spectral_scale R (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _))
  have hsum : C + D = U * (R * R) * U := by
    rw [show R * R = A + B from CFC.sqrt_mul_sqrt_self _ (hA.add hB).nonneg,
      mul_add, add_mul]
  have hc : Commute C D := projection_commute hC hD (by rw [hsum]; exact hp)
  obtain ⟨hm, hle⟩ := commuting_max (nonneg_iff_posSemidef.mp hC) (nonneg_iff_posSemidef.mp hD) hc
  have undo (Y : Matrix (Fin m) (Fin m) ℂ) : T * (U * Y * U) * T = Y := by
    rw [← mul_assoc, ← mul_assoc, show T * U = 1 from htu, one_mul, mul_assoc,
      show U * T = 1 from hut, mul_one]
  have hmem : exactMean A B ∈ AndoSet A B := by
    have hh := transfer hT hm
    rw [show T * C * T = A from undo A, show T * D * T = B from undo B] at hh
    exact hh
  obtain ⟨G, hG, hmax, hex, ht⟩ := regularized m A B hA hB
  have heq : G = exactMean A B := by
    apply le_antisymm _ (hmax _ hmem)
    have hl := hT.conjugate_le_conjugate (hle _ (transfer hU hG))
    rw [undo] at hl
    exact hl
  subst G
  exact ⟨hmem, fun X hX => Matrix.le_iff.mp (hmax X hX), hex, ht⟩

end
