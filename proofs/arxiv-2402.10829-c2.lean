import OMAStatements.S_arxiv_2402_10829_c2

namespace Palgebra.Mod1
open scoped NNReal Polynomial TensorProduct WithZero
open Module
open Finset hiding smul_def
def TotallyRamified (R L : Type) [CommRing R] [Field L] [Algebra R L] : Prop :=
 ∀ x : L, IsIntegral R x → ∃ a : R, x - algebraMap R L a = 0 ∨ ¬ IsIntegral R (x - algebraMap R L a)⁻¹
def IsTotallyRamifiedMaximal (R K A L : Type) [CommRing R] [Field K] [Ring A] [Algebra K A] [Field L] [Algebra K L] [Algebra R L] : Prop :=
 Nonempty (L →ₐ[K] A) ∧ FiniteDimensional K L ∧ finrank K L ^ 2 = finrank K A ∧ TotallyRamified R L
section PartA
open Polynomial IsLocalRing
open Algebra (smul_def)
open IsDiscreteValuationRing (exists_irreducible)
open Ideal (mem_span_singleton span_singleton_pow)
open IsScalarTower (algebraMap_apply)
open IntermediateField (adjoin)
open Real (rpow_intCast)
variable (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
private noncomputable def dvrNF (x : K) : ℝ :=
 (WithZeroMulInt.toNNReal (e := (2 : ℝ≥0)) (by norm_num) ((IsDiscreteValuationRing.maximalIdeal R).valuation K x) : ℝ)
private lemma dvrNF_add (x y : K) : dvrNF R K (x + y) ≤ max (dvrNF R K x) (dvrNF R K y) := by
 unfold dvrNF; rw [← NNReal.coe_max, NNReal.coe_le_coe]
 have hm := (WithZeroMulInt.toNNReal_strictMono (e := (2 : ℝ≥0)) (by norm_num)).monotone
 exact (hm (Valuation.map_add _ x y)).trans_eq hm.map_max
private lemma dvrNF_unif {π : R} (hπ : Irreducible π) : dvrNF R K (algebraMap R K π) = (2 : ℝ)⁻¹ := by
 unfold dvrNF
 rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_singleton (IsDiscreteValuationRing.maximalIdeal R) hπ.ne_zero hπ.maximalIdeal_eq]
 have hne : (WithZero.exp (-1 : ℤ) : ℤᵐ⁰) ≠ 0 := WithZero.exp_ne_zero
 rw [WithZeroMulInt.toNNReal_neg_apply (by norm_num) hne,
  show (WithZero.unzero hne).toAdd = (-1 : ℤ) from congrArg Multiplicative.toAdd (WithZero.coe_inj.mp ((WithZero.coe_unzero hne).trans (WithZero.exp_eq_coe_ofAdd (-1)))),
  zpow_neg_one]; norm_num
noncomputable abbrev dvrNormedField (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] : NontriviallyNormedField K :=
 { (inferInstance : Field K) with
  norm := dvrNF R K, dist := fun x y => dvrNF R K (x - y), dist_self := fun _ => by simp [dvrNF]
  dist_comm := fun _ _ => by unfold dvrNF; rw [← neg_sub, Valuation.map_neg]
  dist_triangle := fun x y z => by rw [show x - z = (x - y) + (y - z) by ring]; exact (dvrNF_add R K _ _).trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  eq_of_dist_eq_zero := fun h => by simpa [dvrNF, sub_eq_zero] using h
  dist_eq := fun x y => by unfold dvrNF; rw [show -x + y = -(x - y) by ring, Valuation.map_neg]
  norm_mul := fun _ _ => by simp [dvrNF, map_mul], edist_dist := fun _ _ => by rw [ENNReal.ofReal_eq_coe_nnreal]
  non_trivial := by
   obtain ⟨π, hπ⟩ := exists_irreducible R; refine ⟨(algebraMap R K π)⁻¹, ?_⟩
   have h0 : algebraMap R K π ≠ 0 := fun h => hπ.ne_zero (IsFractionRing.injective R K (by simpa using h))
   have h1 : dvrNF R K ((algebraMap R K π)⁻¹) * dvrNF R K (algebraMap R K π) = 1 := by
    have : dvrNF R K ((algebraMap R K π)⁻¹ * algebraMap R K π) = 1 := by rw [inv_mul_cancel₀ h0]; simp [dvrNF]
    simpa [dvrNF, map_mul] using this
   rw [dvrNF_unif R K hπ] at h1; change (1 : ℝ) < dvrNF R K ((algebraMap R K π)⁻¹); linarith }
private noncomputable abbrev nf := dvrNormedField R K
theorem dvrNorm_isNonarchimedean : IsNonarchimedean (@norm K (dvrNormedField R K).toNorm) := dvrNF_add R K
private lemma dvrU : @IsUltrametricDist K (nf R K).toDist := by
 let : NontriviallyNormedField K := nf R K
 exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (dvrNorm_isNonarchimedean R K)
private lemma dvrLe1 (x : K) : @norm K (nf R K).toNorm x ≤ 1 ↔ ∃ a : R, algebraMap R K a = x := by
 change dvrNF R K x ≤ 1 ↔ _; unfold dvrNF
 rw [show (1 : ℝ) = ((1 : ℝ≥0) : ℝ) by rfl, NNReal.coe_le_coe, WithZeroMulInt.toNNReal_le_one_iff (e := (2 : ℝ≥0)) (by norm_num)]
 exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one, fun ⟨a, ha⟩ => ha ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _⟩
theorem dvrNorm_uniformizer {π : R} (hπ : Irreducible π) : @norm K (dvrNormedField R K).toNorm (algebraMap R K π) = (2 : ℝ)⁻¹ := dvrNF_unif R K hπ
theorem dvrNorm_eq_zpow {x : K} (hx : x ≠ 0) : ∃ k : ℤ, @norm K (dvrNormedField R K).toNorm x = (2 : ℝ) ^ k := by
 change ∃ k : ℤ, dvrNF R K x = (2 : ℝ) ^ k; unfold dvrNF
 have hv : (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≠ 0 := by rwa [ne_eq, Valuation.zero_iff]
 exact ⟨(WithZero.unzero hv).toAdd, by rw [WithZeroMulInt.toNNReal_neg_apply (by norm_num) hv]; simp⟩
theorem dvrNorm_completeSpace [IsAdicComplete (maximalIdeal R) R] : @CompleteSpace K (dvrNormedField R K).toUniformSpace := by
 let : NontriviallyNormedField K := nf R K; let f := algebraMap R K
 obtain ⟨π, hπ⟩ := exists_irreducible R; have hπn : ‖f π‖ = (2 : ℝ)⁻¹ := dvrNF_unif R K hπ
 have hπ0 : f π ≠ 0 := fun h => hπ.ne_zero (IsFractionRing.injective R K (by simpa [f] using h))
 refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
 obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
 let S := (range (N₀ + 1)).image (fun i => ‖u i‖)
 have h0S : ‖u 0‖ ∈ S := mem_image.mpr ⟨0, mem_range.mpr (Nat.zero_lt_succ N₀), rfl⟩
 let M := max (S.sup' ⟨‖u 0‖, h0S⟩ id) (‖u N₀‖ + 1)
 have hM : ∀ n, ‖u n‖ ≤ M := fun n => by
  by_cases hn : n ≤ N₀
  · exact (le_sup' (s := S) id (mem_image.mpr ⟨n, mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)).trans (le_max_left _ _)
  · have hd : ‖u n - u N₀‖ < 1 := by simpa [dist_eq_norm] using hN₀ n (le_of_not_ge hn) N₀ le_rfl
    have ht : ‖u n‖ ≤ ‖u n - u N₀‖ + ‖u N₀‖ := by simpa [sub_add_cancel] using norm_add_le (u n - u N₀) (u N₀)
    exact le_trans (by linarith) (le_max_right _ _)
 obtain ⟨k, hk⟩ : ∃ k : ℕ, M ≤ (2 : ℝ) ^ k := by obtain ⟨k, hk⟩ := exists_nat_gt M; exact ⟨k, hk.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))⟩
 choose a ha using fun n => (dvrLe1 R K (f π ^ k * u n)).mp (by
  change ‖f π ^ k * u n‖ ≤ 1; rw [norm_mul, norm_pow, hπn, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]; exact (hM n).trans hk)
 choose N hN using fun m : ℕ => show ∃ N, ∀ i j, N ≤ i → N ≤ j → ‖f (a i - a j)‖ ≤ (2 : ℝ)⁻¹ ^ m by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((2 : ℝ)⁻¹ ^ m) (by positivity); refine ⟨N, fun i j hi hj => ?_⟩
  have hd : ‖u i - u j‖ < (2 : ℝ)⁻¹ ^ m := by simpa [dist_eq_norm] using hN i hi j hj
  rw [show f (a i - a j) = f π ^ k * (u i - u j) by rw [map_sub, ha, ha, ← mul_sub], norm_mul, norm_pow, hπn]
  have : ((2 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith [norm_nonneg (u i - u j)]
 let φ : ℕ → ℕ := Nat.rec (N 0) (fun m p => max (p + 1) (N (m + 1)))
 have hφs : StrictMono φ := strictMono_nat_of_lt_succ fun m => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
 have hφg : ∀ m, N m ≤ φ m := fun m => by cases m with | zero => exact le_rfl | succ m => exact le_max_right _ _
 have hmod : ∀ {m n : ℕ}, m ≤ n → a (φ m) ≡ a (φ n) [SMOD (maximalIdeal R ^ m • (⊤ : Submodule R R))] := fun {m n} hmn => by
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
  change a (φ m) - a (φ n) ∈ maximalIdeal R ^ m; rw [hπ.maximalIdeal_eq, span_singleton_pow, mem_span_singleton]
  obtain ⟨q, hq⟩ := (dvrLe1 R K (f (a (φ m) - a (φ n)) / f π ^ m)).mp (by rw [norm_div, norm_pow, hπn]; exact (div_le_one (by positivity)).mpr (hN m _ _ (hφg m) ((hφg m).trans (hφs.monotone hmn))))
  exact ⟨q, IsFractionRing.injective R K (by rw [map_mul, map_pow, hq, mul_div_cancel₀ _ (pow_ne_zero m hπ0)])⟩
 obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal R) R) hmod
 refine ⟨(f π)⁻¹ ^ k * f L, tendsto_nhds_of_cauchySeq_of_subseq hu hφs.tendsto_atTop ?_⟩
 rw [Metric.tendsto_atTop]; intro ε hε
 obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp (show Filter.Tendsto (fun m : ℕ => (2 : ℝ) ^ k * ((2 : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul ((2 : ℝ) ^ k))) ε hε
 refine ⟨M₀, fun m hm => ?_⟩
 obtain ⟨q, hq⟩ := mem_span_singleton.mp (by
  have h1 := hL m; rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id] at h1
  change a (φ m) - L ∈ maximalIdeal R ^ m at h1; rwa [hπ.maximalIdeal_eq, span_singleton_pow] at h1 : a (φ m) - L ∈ Ideal.span {π ^ m})
 rw [dist_eq_norm]; dsimp only [Function.comp_apply]
 rw [show u (φ m) - (f π)⁻¹ ^ k * f L = (f π)⁻¹ ^ k * f (a (φ m) - L) by rw [map_sub, mul_sub, ha (φ m), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ0, one_pow, one_mul],
  norm_mul, norm_pow, norm_inv, hπn, inv_inv, hq, map_mul, map_pow, norm_mul, norm_pow, hπn]
 have hlt := hM₀ m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
 nlinarith [mul_le_mul_of_nonneg_left ((dvrLe1 R K (f q)).mpr ⟨q, rfl⟩) (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m), (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
section AlgebraicExtension
variable [IsAdicComplete (maximalIdeal R) R]
variable {L : Type} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
omit [IsAdicComplete (maximalIdeal R) R] in
private lemma intIffSN [Algebra.IsAlgebraic K L] (x : L) :
 IsIntegral R x ↔ @spectralNorm K (nf R K).toNormedField L _ _ x ≤ 1 := by
 let : NontriviallyNormedField K := nf R K
 have hmon : (minpoly K x).Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
 change IsIntegral R x ↔ spectralNorm K L x ≤ 1; rw [spectralNorm, spectralValue_le_one_iff hmon]
 constructor
 · intro hx n; have hmp := minpoly.isIntegrallyClosed_eq_field_fractions K L hx
   simp only [Algebra.algebraMap_self, RingHom.id_apply] at hmp; rw [hmp, coeff_map]; exact (dvrLe1 R K _).mpr ⟨(minpoly R x).coeff n, rfl⟩
 · intro hc; choose c hce using fun n => (dvrLe1 R K _).mp (hc n)
   let d := (minpoly K x).natDegree; let P : R[X] := (∑ i ∈ range d, C (c i) * X ^ i) + X ^ d
   have hPm : P.map (algebraMap R K) = minpoly K x := by
    ext n; simp only [P, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hn : n < d
    · rw [if_neg (ne_of_lt hn), add_zero, sum_eq_single n]
      · simp [hce n]
      · intro b _ hbn; simp [Ne.symm hbn]
      · intro h; exact absurd (mem_range.mpr hn) h
    · rw [sum_eq_zero, zero_add]
      · by_cases hnd : n = d
        · rw [if_pos hnd, hnd, hmon.coeff_natDegree]
        · rw [if_neg hnd, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hnd))]
      · intro b hb; simp [ne_of_gt (lt_of_lt_of_le (mem_range.mp hb) (le_of_not_gt hn))]
   have hPmon : P.Monic := IsFractionRing.injective R K (by
    have h := congrArg leadingCoeff hPm; rwa [leadingCoeff_map_of_injective (IsFractionRing.injective R K), hmon.leadingCoeff, ← map_one (algebraMap R K)] at h)
   exact ⟨P, hPmon, by change aeval x P = 0; rw [← aeval_map_algebraMap K, hPm]; exact minpoly.aeval K x⟩
private lemma trIffSN [Algebra.IsAlgebraic K L] :
 TotallyRamified R L ↔ ∀ x : L, @spectralNorm K (nf R K).toNormedField L _ _ x ≤ 1 →
  ∃ a : R, @spectralNorm K (nf R K).toNormedField L _ _ (x - algebraMap R L a) < 1 := by
 let : NontriviallyNormedField K := nf R K
 have := dvrNorm_completeSpace R K; have := dvrU R K
 let : NormedField L := spectralNorm.normedField K L
 change TotallyRamified R L ↔ ∀ x : L, ‖x‖ ≤ 1 → ∃ a : R, ‖x - algebraMap R L a‖ < 1
 constructor
 · intro htr x hx; obtain ⟨a, ha⟩ := htr x ((intIffSN R K x).mpr hx); refine ⟨a, ?_⟩
   rcases ha with h0 | hni
   · rw [h0, norm_zero]; norm_num
   · rw [intIffSN R K, not_le] at hni; change (1 : ℝ) < ‖(x - algebraMap R L a)⁻¹‖ at hni
     rw [norm_inv] at hni; exact (one_lt_inv₀ (norm_pos_iff.mpr fun h0 => by rw [h0, norm_zero, inv_zero] at hni; linarith)).mp hni
 · intro h x hx; obtain ⟨a, ha⟩ := h x ((intIffSN R K x).mp hx); refine ⟨a, ?_⟩
   by_cases h0 : x - algebraMap R L a = 0
   · exact Or.inl h0
   · refine Or.inr ?_; rw [intIffSN R K, not_le]; change (1 : ℝ) < ‖(x - algebraMap R L a)⁻¹‖; rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr ha
omit [Algebra R L] [IsScalarTower R K L] in
private lemma snPowNorm [FiniteDimensional K L] (x : L) :
 @spectralNorm K (nf R K).toNormedField L _ _ x ^ finrank K L = @norm K (nf R K).toNorm (Algebra.norm K x) := by
 let : NontriviallyNormedField K := nf R K
 have := dvrNorm_completeSpace R K; have := dvrU R K
 have hxi : IsIntegral K x := Algebra.IsIntegral.isIntegral x; have hdp : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hxi
 have h1 : spectralNorm K L x ^ (minpoly K x).natDegree = ‖(minpoly K x).coeff 0‖ := by
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K L x, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (by positivity), Real.rpow_one]
 let pb := adjoin.powerBasis hxi
 have hmg : minpoly K pb.gen = minpoly K x :=
  (minpoly.algebraMap_eq (algebraMap (adjoin K ({x} : Set L)) L).injective pb.gen).symm.trans (congrArg (minpoly K) (IntermediateField.AdjoinSimple.algebraMap_gen K x))
 have hne : Algebra.norm K x = ((-1 : K) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0) ^ finrank (adjoin K ({x} : Set L)) L := by
  rw [Algebra.norm_eq_norm_adjoin K x]; change (Algebra.norm K pb.gen) ^ _ = _; rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hmg]; simp [pb, adjoin.powerBasis_dim]
 change spectralNorm K L x ^ finrank K L = ‖Algebra.norm K x‖
 rw [show finrank K L = (minpoly K x).natDegree * finrank (adjoin K ({x} : Set L)) L by rw [← adjoin.finrank hxi, finrank_mul_finrank],
  pow_mul, h1, hne, norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
private lemma zpow2_inj {a b : ℤ} (h : (2 : ℝ) ^ a = (2 : ℝ) ^ b) : a = b := by
 have h1 : (2 : ℝ) ^ (a : ℝ) = (2 : ℝ) ^ (b : ℝ) := by simpa [rpow_intCast] using h
 exact_mod_cast (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp h1
private lemma zpow2_lt {a b : ℤ} : (2 : ℝ) ^ a < (2 : ℝ) ^ b ↔ a < b := by
 rw [← rpow_intCast, ← rpow_intCast, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]; exact Int.cast_lt
private lemma exUnifTR [FiniteDimensional K L] (htr : TotallyRamified R L) {π : R} (hπ : Irreducible π) :
 ∃ u : L, u ≠ 0 ∧ @spectralNorm K (nf R K).toNormedField L _ _ u ^ finrank K L = @norm K (nf R K).toNorm (algebraMap R K π) := by
 classical
 let : NontriviallyNormedField K := nf R K
 have := dvrNorm_completeSpace R K; have := dvrU R K
 let : NormedField L := spectralNorm.normedField K L
 let f := algebraMap R K; let g := algebraMap R L; set n := finrank K L; have hnp : 0 < n := finrank_pos
 have hπn : ‖f π‖ = (2 : ℝ)⁻¹ := dvrNF_unif R K hπ
 have hπ0 : f π ≠ 0 := fun h => hπ.ne_zero (IsFractionRing.injective R K (by simpa [f] using h))
 have hLe : ∀ c : K, ‖algebraMap K L c‖ = ‖c‖ := spectralNorm_extends
 let S : Set ℤ := {k : ℤ | ∃ x : L, x ≠ 0 ∧ ‖x‖ ^ n = (2 : ℝ) ^ k}
 have hSa : ∀ {a b : ℤ}, a ∈ S → b ∈ S → a + b ∈ S := by rintro a b ⟨x, hx, hxn⟩ ⟨y, hy, hyn⟩; exact ⟨x * y, mul_ne_zero hx hy, by rw [norm_mul, mul_pow, hxn, hyn, zpow_add₀ (by norm_num)]⟩
 have hSn : ∀ {a : ℤ}, a ∈ S → -a ∈ S := by rintro a ⟨x, hx, hxn⟩; exact ⟨x⁻¹, inv_ne_zero hx, by rw [norm_inv, inv_pow, hxn, zpow_neg]⟩
 have hnm : (n : ℤ) ∈ S := by
  have : -(n : ℤ) ∈ S := ⟨g π, by rw [show g π = algebraMap K L (f π) from algebraMap_apply R K L π]; exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hπ0,
   by rw [show g π = algebraMap K L (f π) from algebraMap_apply R K L π, hLe, hπn, inv_pow, ← zpow_natCast, ← zpow_neg]⟩
  simpa using hSn this
 have hex : ∃ m : ℕ, 0 < m ∧ (m : ℤ) ∈ S := ⟨n, hnp, hnm⟩
 let d : ℕ := Nat.find hex; have hdp : 0 < d := (Nat.find_spec hex).1; have hdm : (d : ℤ) ∈ S := (Nat.find_spec hex).2
 have hdd : ∀ k : ℤ, k ∈ S → (d : ℤ) ∣ k := fun k hk => by
  have hSz : ∀ (c : ℤ) {a : ℤ}, a ∈ S → c * a ∈ S := fun c => by
   induction c using Int.induction_on with
   | zero => intro _ _; exact ⟨1, one_ne_zero, by simp⟩
   | succ _ ih => intro a ha; rw [add_mul, one_mul]; exact hSa (ih ha) ha
   | pred _ ih => intro a ha; rw [sub_mul, one_mul, sub_eq_add_neg]; exact hSa (ih ha) (hSn ha)
  have hrm : k % (d : ℤ) ∈ S := by rw [show k % (d : ℤ) = k + (-(k / (d : ℤ))) * (d : ℤ) by linarith [Int.mul_ediv_add_emod k (d : ℤ)]]; exact hSa hk (hSz _ hdm)
  have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by positivity); have hlt : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k (by positivity)
  refine Int.dvd_of_emod_eq_zero ?_; by_contra hne
  exact Nat.find_min hex (by omega : (k % (d : ℤ)).toNat < d) ⟨by omega, by rwa [Int.toNat_of_nonneg hnn]⟩
 have hdn : d ∣ n := Int.natCast_dvd_natCast.mp (hdd n hnm)
 let e : ℕ := n / d; have hed : e * d = n := Nat.div_mul_cancel hdn; have hep : 0 < e := Nat.div_pos (Nat.le_of_dvd hnp hdn) hdp
 obtain ⟨u, hu0, hun⟩ := hSn hdm
 have hue : ‖u‖ ^ e = (2 : ℝ)⁻¹ := (pow_left_inj₀ (by positivity) (by norm_num) hdp.ne').mp (by rw [← pow_mul, hed, hun, inv_pow, ← zpow_natCast, ← zpow_neg])
 let ρ : ℝ := ‖u‖; have hρp : 0 < ρ := norm_pos_iff.mpr hu0
 have hρ1 : ρ < 1 := by by_contra hge; push Not at hge; linarith [one_le_pow₀ (n := e) hge, hue]
 let V : Submodule K L := Submodule.span K (Set.range (fun i : Fin e => u ^ (i : ℕ)))
 have hnz : ∀ y : L, y ≠ 0 → ∃ k : ℤ, ‖y‖ ^ n = (2 : ℝ) ^ k := fun y hy => by
  change ∃ k : ℤ, @spectralNorm K (nf R K).toNormedField L _ _ y ^ n = (2 : ℝ) ^ k
  rw [snPowNorm R K y]; exact dvrNorm_eq_zpow R K ((Algebra.norm_ne_zero_iff (R := K)).mpr hy)
 have happ : ∀ y : L, ∃ v ∈ V, ‖y - v‖ ≤ ρ * ‖y‖ := fun y => by
  by_cases hy : y = 0
  · exact ⟨0, V.zero_mem, by simp [hy]⟩
  obtain ⟨k, hk⟩ := hnz y hy; obtain ⟨q, hq⟩ := hdd k ⟨y, hy, hk⟩
  let a : ℤ := (-q) / (e : ℤ); let r : ℕ := ((-q) % (e : ℤ)).toNat
  have h1 : 0 ≤ (-q) % (e : ℤ) := Int.emod_nonneg _ (by positivity); have h2 : (-q) % (e : ℤ) < (e : ℤ) := Int.emod_lt_of_pos _ (by positivity)
  have hqar : q = -(e : ℤ) * a - (r : ℤ) := by linarith [Int.mul_ediv_add_emod (-q) (e : ℤ), Int.toNat_of_nonneg h1]
  let c : K := (f π) ^ a; let w₀ : L := c • u ^ r
  have hw0 : w₀ ≠ 0 := by dsimp only [w₀]; rw [smul_def]; exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (zpow_ne_zero a hπ0)) (pow_ne_zero r hu0)
  have hwn : ‖w₀‖ = ‖y‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hnp.ne').mp <| by
   rw [hk, hq, hqar, show ‖w₀‖ = ‖c‖ * ‖u‖ ^ r by dsimp only [w₀]; rw [smul_def, norm_mul, hLe, norm_pow],
    show ‖c‖ = (2 : ℝ) ^ (-a) by simp [c, hπn, zpow_neg], mul_pow, ← pow_mul, mul_comm r n, pow_mul, hun,
    ← zpow_natCast ((2 : ℝ) ^ (-a)), ← zpow_mul, ← zpow_natCast ((2 : ℝ) ^ (-(d : ℤ))), ← zpow_mul, ← zpow_add₀ (by norm_num)]
   congr 1
   have : (e : ℤ) * (d : ℤ) = (n : ℤ) := by exact_mod_cast hed
   rw [← this]; ring
  let z : L := y / w₀
  obtain ⟨t, ht⟩ := (trIffSN R K).mp htr z (by change ‖z‖ ≤ 1; rw [norm_div, hwn, div_self (norm_pos_iff.mpr hy).ne'])
  change ‖z - g t‖ < 1 at ht
  have htl : ‖z - g t‖ ≤ ρ := by
   by_cases hzt : z - g t = 0
   · rw [hzt, norm_zero]; exact hρp.le
   obtain ⟨k', hk'⟩ := hnz _ hzt; obtain ⟨q', hq'⟩ := hdd k' ⟨_, hzt, hk'⟩
   have hk'n : k' < 0 := zpow2_lt.mp (by rw [zpow_zero, ← hk']; exact pow_lt_one₀ (norm_nonneg _) ht hnp.ne')
   have : q' ≤ -1 := by nlinarith
   have hk'l : k' ≤ -(d : ℤ) := by nlinarith
   refine le_of_pow_le_pow_left₀ hnp.ne' hρp.le ?_
   rw [hk', hun, ← rpow_intCast, ← rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hk'l)
  refine ⟨(c * f t) • u ^ r, V.smul_mem _ (Submodule.subset_span ⟨⟨r, by omega⟩, rfl⟩), ?_⟩
  rw [show y - (c * f t) • u ^ r = w₀ * (z - g t) by rw [mul_sub, mul_div_cancel₀ _ hw0, mul_smul, smul_def (f t), ← algebraMap_apply R K L, mul_comm w₀ (g t)]; simp [w₀, g, smul_def, mul_left_comm],
   norm_mul, hwn, mul_comm]; exact mul_le_mul_of_nonneg_right htl (norm_nonneg _)
 have hVt : V = ⊤ := by
  let : NormedSpace K L := spectralNorm.normedSpace K L
  have hVc : IsClosed (V : Set L) := Submodule.closed_of_finiteDimensional V
  rw [eq_top_iff]; intro x _; rw [← SetLike.mem_coe, ← hVc.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hseq : ∀ k : ℕ, ∃ v ∈ V, ‖x - v‖ ≤ ρ ^ k * ‖x‖ := fun k => by
   induction k with | zero => exact ⟨0, V.zero_mem, by simp⟩ | succ k ih =>
    obtain ⟨v, hv, hvn⟩ := ih; obtain ⟨v', hv', hv'n⟩ := happ (x - v)
    exact ⟨v + v', V.add_mem hv hv', by rw [show x - (v + v') = (x - v) - v' by ring]; exact hv'n.trans ((mul_le_mul_of_nonneg_left hvn hρp.le).trans_eq (by ring))⟩
  by_cases hx0 : x = 0
  · exact ⟨0, V.zero_mem, by simpa [hx0] using hε⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (norm_pos_iff.mpr hx0)) hρ1
  obtain ⟨v, hv, hvn⟩ := hseq k
  exact ⟨v, hv, by rw [dist_eq_norm]; exact hvn.trans_lt ((lt_div_iff₀ (norm_pos_iff.mpr hx0)).mp hk)⟩
 have hle : n ≤ e := by
  have h1 := finrank_span_le_card (R := K) (Set.range (fun i : Fin e => u ^ (i : ℕ))); rw [Set.toFinset_card] at h1
  have h2 : finrank K V ≤ e := by simpa [V] using h1.trans (Fintype.card_range_le _)
  rwa [hVt, finrank_top] at h2
 refine ⟨u, hu0, ?_⟩; change ‖u‖ ^ n = ‖f π‖; rw [← le_antisymm (Nat.div_le_self n d) hle, hue, hπn]
private lemma trOfCop [FiniteDimensional K L] {n N : ℕ} (hn : finrank K L = n) (hcop : Nat.Coprime N n)
 {θ : L} (hθ : θ ≠ 0) {π : R} (hπ : Irreducible π)
 (hval : @spectralNorm K (nf R K).toNormedField L _ _ θ ^ n = @norm K (nf R K).toNorm (algebraMap R K π) ^ N) : TotallyRamified R L := by
 let : NontriviallyNormedField K := nf R K
 have := dvrNorm_completeSpace R K; have := dvrU R K
 let : NormedField L := spectralNorm.normedField K L
 let f := algebraMap R K; let g := algebraMap R L; have hnp : 0 < n := hn ▸ finrank_pos
 have hπn : ‖f π‖ = (2 : ℝ)⁻¹ := dvrNF_unif R K hπ
 have hπ0 : f π ≠ 0 := fun h => hπ.ne_zero (IsFractionRing.injective R K (by simpa [f] using h))
 have hLe : ∀ c : K, ‖algebraMap K L c‖ = ‖c‖ := spectralNorm_extends
 have hna : IsNonarchimedean (norm : L → ℝ) := isNonarchimedean_spectralNorm
 have hmn : ∀ x y : L, ‖y‖ < ‖x‖ → ‖x + y‖ = ‖x‖ := fun x y h => le_antisymm ((hna x y).trans (max_le le_rfl h.le))
  (by have h1 := hna (x + y) (-y); rw [add_neg_cancel_right, norm_neg] at h1; exact le_of_not_gt fun hl => not_lt_of_ge h1 (max_lt hl h))
 have hbez : (N : ℤ) * Nat.gcdA N n + (n : ℤ) * Nat.gcdB N n = 1 := by have h := Nat.gcd_eq_gcd_ab N n; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
 let a := Nat.gcdA N n; let b := Nat.gcdB N n; let u : L := θ ^ a * (g π) ^ b
 have hπL0 : g π ≠ 0 := by rw [show g π = algebraMap K L (f π) from algebraMap_apply R K L π]; exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hπ0
 have hu0 : u ≠ 0 := mul_ne_zero (zpow_ne_zero a hθ) (zpow_ne_zero b hπL0)
 have hun : ‖u‖ ^ n = (2 : ℝ)⁻¹ := by
  rw [show ‖u‖ = ‖θ‖ ^ a * ((2 : ℝ)⁻¹) ^ b by rw [norm_mul, norm_zpow, norm_zpow, show g π = algebraMap K L (f π) from algebraMap_apply R K L π, hLe, hπn],
   mul_pow, ← zpow_natCast (_ ^ a), ← zpow_mul, mul_comm a (n : ℤ), zpow_mul, zpow_natCast]
  change (@spectralNorm K (nf R K).toNormedField L _ _ θ ^ n) ^ a * (((2 : ℝ)⁻¹) ^ b) ^ n = (2 : ℝ)⁻¹
  rw [hval, hπn, ← zpow_natCast ((2 : ℝ)⁻¹), ← zpow_mul, ← zpow_natCast (((2 : ℝ)⁻¹) ^ b), ← zpow_mul, ← zpow_add₀ (by norm_num), show (N : ℤ) * a + b * (n : ℤ) = 1 by linarith [hbez], zpow_one]
 rw [trIffSN R K]; intro x hx; change ‖x‖ ≤ 1 at hx; by_contra hnot; push Not at hnot
 have hsub1 : ∀ r : R, ‖x - g r‖ = 1 := fun r => le_antisymm
  ((by rw [sub_eq_add_neg]; exact (hna x (-g r)).trans_eq (by rw [norm_neg]) : ‖x - g r‖ ≤ max ‖x‖ ‖g r‖).trans
   (max_le hx (by rw [show g r = algebraMap K L (f r) from algebraMap_apply R K L r, hLe]; exact (dvrLe1 R K _).mpr ⟨r, rfl⟩))) (hnot r)
 have hlin : ∀ c0 c1 : K, ‖c0 • (1 : L) + c1 • x‖ = max ‖c0‖ ‖c1‖ := fun c0 c1 => by
  by_cases hc1 : c1 = 0
  · simp [hc1, smul_def, hLe]
  · by_cases hlt : ‖c1‖ < ‖c0‖
    · have h2 : ‖c1 • x‖ < ‖c0 • (1 : L)‖ := by rw [smul_def c0, mul_one, hLe, smul_def c1, norm_mul, hLe]; exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt hlt
      rw [hmn _ _ h2, max_eq_left hlt.le, smul_def, mul_one, hLe]
    · push Not at hlt
      obtain ⟨r, hr⟩ := (dvrLe1 R K (-c0 / c1)).mp (by change ‖-c0 / c1‖ ≤ 1; rw [norm_div, norm_neg]; exact (div_le_one (norm_pos_iff.mpr hc1)).mpr hlt)
      have hc0 : c0 = -(c1 * f r) := by have := congrArg (· * c1) hr; simp only [div_mul_cancel₀ _ hc1] at this; rw [mul_comm, this, neg_neg]
      rw [show c0 • (1 : L) + c1 • x = algebraMap K L c1 * (x - g r) by rw [hc0, smul_def, mul_one, smul_def, map_neg, map_mul, show algebraMap K L (f r) = g r from (algebraMap_apply R K L r).symm]; ring,
       norm_mul, hLe, hsub1 r, mul_one, max_eq_right hlt]
 let v : Fin (n + 1) → L := Fin.snoc (fun i : Fin n => u ^ (i : ℕ)) x
 have hvi : LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]; intro q hq
  let cs := @Fin.castSucc n; let fl := Fin.last n
  let t : Fin n → L := fun i => if (i : ℕ) = 0 then q (cs i) • (1 : L) + q fl • x else q (cs i) • u ^ (i : ℕ)
  have hsum : ∑ i : Fin n, t i = 0 := by
   let i0 : Fin n := ⟨0, hnp⟩
   have hsp : ∑ j : Fin (n + 1), q j • v j = (∑ i : Fin n, q (cs i) • u ^ (i : ℕ)) + q fl • x := by rw [Fin.sum_univ_castSucc]; simp [v, cs, fl]
   rw [← hq, hsp, ← add_sum_erase _ _ (mem_univ i0), ← add_sum_erase _ (fun i : Fin n => q (cs i) • u ^ (i : ℕ)) (mem_univ i0),
    show ∑ i ∈ univ.erase i0, t i = ∑ i ∈ univ.erase i0, q (cs i) • u ^ (i : ℕ) from sum_congr rfl fun i hi => by simp [t, show (i : ℕ) ≠ 0 from fun h => (mem_erase.mp hi).1 (Fin.ext h)]]
   simp only [t, i0, ↓reduceIte, pow_zero]; abel
  have hcp : ∀ c : K, c ≠ 0 → ∃ k : ℤ, ‖c‖ ^ n = (2 : ℝ) ^ ((n : ℤ) * k) := fun c hc => by
   obtain ⟨k, hk⟩ := dvrNorm_eq_zpow R K hc; change ‖c‖ = (2 : ℝ) ^ k at hk; exact ⟨k, by rw [hk, ← zpow_natCast ((2 : ℝ) ^ k), ← zpow_mul, mul_comm]⟩
  have htv : ∀ i : Fin n, t i ≠ 0 → ∃ k : ℤ, ‖t i‖ ^ n = (2 : ℝ) ^ ((n : ℤ) * k - (i : ℤ)) := fun i hti => by
   by_cases h0 : (i : ℕ) = 0
   · simp only [t, if_pos h0] at hti ⊢; rw [hlin]
     have hnm : max ‖q (cs i)‖ ‖q fl‖ ≠ 0 := fun hz => hti (norm_eq_zero.mp (by rw [hlin, hz]))
     have hp : ∀ c : K, max ‖q (cs i)‖ ‖q fl‖ = ‖c‖ → ∃ k : ℤ, max ‖q (cs i)‖ ‖q fl‖ ^ n = (2 : ℝ) ^ ((n : ℤ) * k - (i : ℤ)) := fun c hm => by
      rw [hm]; obtain ⟨k, hk⟩ := hcp c fun h => hnm (by rw [hm, h, norm_zero]); exact ⟨k, by rw [hk, h0]; simp⟩
     rcases max_choice ‖q (cs i)‖ ‖q fl‖ with hm | hm; exact hp _ hm; exact hp _ hm
   · simp only [t, if_neg h0] at hti ⊢; obtain ⟨k, hk⟩ := hcp (q (cs i)) fun h => hti (by simp [h])
     exact ⟨k, by rw [smul_def, norm_mul, hLe, norm_pow, mul_pow, hk, ← pow_mul, mul_comm (i : ℕ) n, pow_mul, hun, inv_pow, ← zpow_natCast (2 : ℝ), ← zpow_neg, ← zpow_add₀ (by norm_num), sub_eq_add_neg]⟩
  have htz : ∀ i : Fin n, t i = 0 := by
   by_contra hall; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
   obtain ⟨m, _, hmm⟩ := exists_max_image univ (fun i : Fin n => ‖t i‖) ⟨i₀, mem_univ i₀⟩
   have htm0 : t m ≠ 0 := fun hm0 => (not_le_of_gt (norm_pos_iff.mpr hi₀)) (by have := hmm i₀ (mem_univ i₀); rwa [hm0, norm_zero] at this)
   have hms : ∀ j : Fin n, j ≠ m → ‖t j‖ < ‖t m‖ := fun j hjm => lt_of_le_of_ne (hmm j (mem_univ j)) fun heq => by
    have hjn : t j ≠ 0 := fun hj0 => (norm_pos_iff.mpr htm0).ne' (by rw [← heq, hj0, norm_zero])
    obtain ⟨kj, hkj⟩ := htv j hjn; obtain ⟨km, hkm⟩ := htv m htm0
    have hexp := zpow2_inj (show (2 : ℝ) ^ ((n : ℤ) * kj - (j : ℤ)) = (2 : ℝ) ^ ((n : ℤ) * km - (m : ℤ)) by rw [← hkj, ← hkm, heq])
    have hlm : (m : ℤ) < (n : ℤ) := by exact_mod_cast m.isLt
    have hlj : (j : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
    have hkeq : km = kj := by nlinarith [Nat.cast_nonneg (α := ℤ) (m : ℕ), Nat.cast_nonneg (α := ℤ) (j : ℕ)]
    rw [hkeq] at hexp; exact hjm (Fin.ext (by exact_mod_cast (show (j : ℤ) = (m : ℤ) by linarith)))
   have hrl : ‖∑ j ∈ univ.erase m, t j‖ < ‖t m‖ := by
    have : Nonempty (Fin n) := ⟨⟨0, hnp⟩⟩
    by_cases hemp : (univ.erase m : Finset (Fin n)).Nonempty
    · obtain ⟨j, hj, hle⟩ := IsNonarchimedean.finset_image_add norm_zero norm_nonneg hna t (univ.erase m); exact hle.trans_lt (hms j (mem_erase.mp (hj hemp)).1)
    · rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty, norm_zero]; exact norm_pos_iff.mpr htm0
   have htot : ‖∑ i : Fin n, t i‖ = ‖t m‖ := by rw [← add_sum_erase _ _ (mem_univ m)]; exact hmn _ _ hrl
   rw [hsum, norm_zero] at htot; exact (norm_pos_iff.mpr htm0).ne' htot.symm
  have h00 : q (cs ⟨0, hnp⟩) = 0 ∧ q fl = 0 := by
   have h0 := htz ⟨0, hnp⟩; simp only [t, ↓reduceIte] at h0
   have hm : max ‖q (cs ⟨0, hnp⟩)‖ ‖q fl‖ = 0 := by rw [← hlin, h0, norm_zero]
   exact ⟨norm_eq_zero.mp (le_antisymm (hm ▸ le_max_left _ _) (norm_nonneg _)), norm_eq_zero.mp (le_antisymm (hm ▸ le_max_right _ _) (norm_nonneg _))⟩
  intro j; refine Fin.lastCases h00.2 (fun i => ?_) j
  by_cases hi0 : (i : ℕ) = 0
  · rw [show i = ⟨0, hnp⟩ from Fin.ext hi0]; exact h00.1
  · have h0 := htz i; simp only [t, if_neg hi0] at h0; exact (smul_eq_zero.mp h0).resolve_right (pow_ne_zero _ hu0)
 have : n + 1 ≤ finrank K L := by simpa using hvi.fintype_card_le_finrank
 omega
theorem finrank_and_totallyRamified_of_coprime_val [FiniteDimensional K L]
 {p m N : ℕ} [Fact p.Prime] (hle : finrank K L ≤ p ^ m) (hN : ¬ p ∣ N) {θ : L} (hθ : θ ≠ 0) {π : R} (hπ : Irreducible π)
 (hval : @spectralNorm K (dvrNormedField R K).toNormedField L _ _ θ ^ (p ^ m) = @norm K (dvrNormedField R K).toNorm (algebraMap R K π) ^ N) :
 finrank K L = p ^ m ∧ TotallyRamified R L := by
 let : NontriviallyNormedField K := nf R K
 have := dvrNorm_completeSpace R K; have := dvrU R K
 set n := finrank K L
 obtain ⟨k, hk⟩ : ∃ k : ℤ, spectralNorm K L θ ^ n = (2 : ℝ) ^ k := by rw [snPowNorm R K θ]; exact dvrNorm_eq_zpow R K ((Algebra.norm_ne_zero_iff (R := K)).mpr hθ)
 have hpow : (2 : ℝ) ^ (k * ((p ^ m : ℕ) : ℤ)) = (2 : ℝ) ^ (-((N * n : ℕ) : ℤ)) := by
  calc (2 : ℝ) ^ (k * ((p ^ m : ℕ) : ℤ)) = ((2 : ℝ) ^ k) ^ (p ^ m) := by rw [← zpow_natCast ((2 : ℝ) ^ k), ← zpow_mul]
   _ = (spectralNorm K L θ ^ n) ^ (p ^ m) := by rw [hk]
   _ = (spectralNorm K L θ ^ (p ^ m)) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
   _ = (((2 : ℝ)⁻¹) ^ N) ^ n := by rw [hval, dvrNorm_uniformizer R K hπ]
   _ = (2 : ℝ) ^ (-((N * n : ℕ) : ℤ)) := by rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg]
 have hcop : Nat.Coprime (p ^ m) N := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN).pow_left m
 have hneq : n = p ^ m := le_antisymm hle (Nat.le_of_dvd finrank_pos (hcop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp ⟨-k, by linarith [zpow2_inj hpow]⟩)))
 exact ⟨hneq, trOfCop R K hneq hcop.symm hθ hπ hval⟩
theorem totallyRamified_purelyInseparable_exists_gen [FiniteDimensional K L]
 {p m : ℕ} [Fact p.Prime] [CharP K p] (hdeg : finrank K L = p ^ m) (htr : TotallyRamified R L) (hpi : IsPurelyInseparable K L) :
 ∃ (y : L) (b : K), b ≠ 0 ∧ y ^ (p ^ m) = algebraMap K L b ∧
  (∀ π : R, Irreducible π → @norm K (dvrNormedField R K).toNorm b = @norm K (dvrNormedField R K).toNorm (algebraMap R K π)) ∧
  adjoin K ({y} : Set L) = ⊤ := by
 let : NontriviallyNormedField K := nf R K
 have := dvrNorm_completeSpace R K; have := dvrU R K; have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
 obtain ⟨π₀, hπ₀⟩ := exists_irreducible R; obtain ⟨y, hy0, hy_val⟩ := exUnifTR R K htr hπ₀; rw [hdeg] at hy_val
 let E := adjoin K ({y} : Set L)
 let : Algebra R E := Algebra.compHom E (algebraMap R K); have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
 let yE : E := IntermediateField.AdjoinSimple.gen K y
 have hEeq : finrank K E = p ^ m := (finrank_and_totallyRamified_of_coprime_val R K (L := E) (hdeg ▸ Submodule.finrank_le E.toSubmodule)
  (Fact.out : p.Prime).not_dvd_one (fun h : yE = 0 => hy0 (by simpa [yE] using congrArg (algebraMap E L) h)) hπ₀
  (by change spectralNorm K E yE ^ (p ^ m) = ‖algebraMap R K π₀‖ ^ 1; rw [pow_one, spectralNorm.eq_of_tower (L := L) yE]; exact hy_val)).1
 have hEt : E = ⊤ := by have hs : E.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (hEeq.trans hdeg.symm); ext z; simp only [IntermediateField.mem_top, iff_true]; exact (hs ▸ Submodule.mem_top : z ∈ E.toSubmodule)
 obtain ⟨k, b, hmp⟩ := (isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C K p).mp hpi y
 have hpk : p ^ k = p ^ m := by rw [← natDegree_X_pow_sub_C (R := K) (n := p ^ k) (r := b), ← hmp, ← adjoin.finrank (Algebra.IsIntegral.isIntegral y)]; exact hEeq
 have hypm : y ^ (p ^ m) = algebraMap K L b := by have ha := minpoly.aeval K y; rw [hmp, hpk, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at ha; exact ha
 have hbn : ‖b‖ = ‖algebraMap R K π₀‖ := by let : NormedField L := spectralNorm.normedField K L; rw [← spectralNorm_extends (L := L) b, ← hypm]; change ‖y ^ (p ^ m)‖ = _; rw [norm_pow]; exact hy_val
 exact ⟨y, b, fun hb => by rw [hb, norm_zero, dvrNorm_uniformizer R K hπ₀] at hbn; norm_num at hbn, hypm,
  fun π hπ => by change ‖b‖ = ‖algebraMap R K π‖; rw [hbn, dvrNorm_uniformizer R K hπ₀, dvrNorm_uniformizer R K hπ], hEt⟩
end AlgebraicExtension
end PartA
section PartB
open MulOpposite (op unop unop_one unop_op unop_mul unop_zero unop_add opLinearEquiv)
open Subalgebra (center centralizer mem_center_iff mem_centralizer_iff mem_toSubmodule)
open Algebra (algebraMap_eq_smul_one smul_def IsCentral)
open Matrix (single mulVec smul_mulVec reindexAlgEquiv map_apply one_apply mul_apply of_apply diagonal_apply)
open TensorProduct (induction_on tmul_add tmul_zero tmul_sum smul_tmul smul_tmul' zero_tmul add_tmul)
open IsSimpleRing (isIsotypic)
open Submodule (mem_bot mem_top finiteDimensional_of_le)
open LinearMap (congr_fun injective_iff_surjective_of_finrank_eq_finrank)
open FaithfulSMul (algebraMap_injective)
open Algebra.TensorProduct (includeLeft includeRight includeLeft_injective includeRight_injective includeLeft_apply includeRight_apply tmul_mul_tmul one_def basis basis_apply basis_repr_tmul lift lift_tmul comm congr)
private abbrev Mat (r : ℕ) (A : Type) := Matrix (Fin r) (Fin r) A
set_option maxHeartbeats 800000 in
theorem isSimpleRing_tensorProduct (K A B : Type) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] [IsSimpleRing A] [IsCentral K A] [IsSimpleRing B] :
 IsSimpleRing (A ⊗[K] B) := by
 classical
 have : Nontrivial (A ⊗[K] B) := ⟨⟨0, 1, fun h => zero_ne_one (includeLeft_injective (R := K) (S := K) (A := A) (B := B) (algebraMap_injective K B) (by simpa [one_def] using h))⟩⟩
 let ℬ := Free.chooseBasis K B; let bA := basis A ℬ; let ce := bA.repr
 have hcl : ∀ (p : A) (x : A ⊗[K] B) j, ce ((p ⊗ₜ[K] (1 : B)) * x) j = p * ce x j := fun p x j => by
  have hsm : (p ⊗ₜ[K] (1 : B)) * x = p • x := by
   induction x using induction_on with
   | zero => simp
   | tmul a b => rw [tmul_mul_tmul, one_mul, smul_tmul', smul_eq_mul]
   | add _ _ hx hy => rw [mul_add, smul_add, hx, hy]
  rw [hsm, ce.map_smul, Finsupp.smul_apply, smul_eq_mul]
 have hcr : ∀ (q : A) (x : A ⊗[K] B) j, ce (x * (q ⊗ₜ[K] (1 : B))) j = ce x j * q := fun q x j => by
  induction x using induction_on with
  | zero => simp
  | tmul a b =>
    rw [tmul_mul_tmul, mul_one]; change (basis A ℬ).repr ((a * q) ⊗ₜ[K] b) j = (basis A ℬ).repr (a ⊗ₜ[K] b) j * q
    rw [basis_repr_tmul, basis_repr_tmul]; simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, mul_assoc, Algebra.commutes]
  | add _ _ hx hy => simp [add_mul, map_add, hx, hy]
 rw [isSimpleRing_iff_isTwoSided_imp]; refine ⟨inferInstance, fun I ⟨hIr⟩ => ?_⟩
 by_cases hI : I = ⊥
 · exact Or.inl hI
 refine Or.inr ?_; rw [Ideal.eq_top_iff_one]
 have hex : ∃ k : ℕ, ∃ x : A ⊗[K] B, x ∈ I ∧ x ≠ 0 ∧ (ce x).support.card = k := by obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI; exact ⟨_, x, hxI, hx0, rfl⟩
 obtain ⟨x, hxI, hx0, hcard⟩ := Nat.find_spec hex
 obtain ⟨i₀, hi₀⟩ : (ce x).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hc => hx0 (ce.injective (by simpa using hc))
 let J : Ideal A :=
  { carrier := {r : A | ∃ y ∈ I, ce y i₀ = r ∧ (ce y).support ⊆ (ce x).support}, zero_mem' := ⟨0, I.zero_mem, by simp, by simp⟩
    add_mem' := by rintro _ _ ⟨y₁, h₁, rfl, s₁⟩ ⟨y₂, h₂, rfl, s₂⟩; exact ⟨y₁ + y₂, I.add_mem h₁ h₂, by simp, by rw [map_add]; exact Finsupp.support_add.trans (union_subset s₁ s₂)⟩
    smul_mem' := by rintro p _ ⟨y, hy, rfl, hs⟩; exact ⟨(p ⊗ₜ[K] (1 : B)) * y, I.mul_mem_left _ hy, hcl p y i₀, fun j hj => by rw [Finsupp.mem_support_iff, hcl] at hj; exact hs (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hj))⟩ }
 have hJt : J.IsTwoSided := ⟨by rintro _ q ⟨y, hy, rfl, hs⟩; exact ⟨y * (q ⊗ₜ[K] (1 : B)), hIr _ hy, hcr q y i₀, fun j hj => by rw [Finsupp.mem_support_iff, hcr] at hj; exact hs (Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hj))⟩⟩
 have hJtop : J = ⊤ := ((isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing A›).2 J hJt).resolve_left fun hb =>
  Finsupp.mem_support_iff.mp hi₀ (by have h : ce x i₀ ∈ J := ⟨x, hxI, rfl, Subset.refl _⟩; rwa [hb, mem_bot] at h)
 obtain ⟨y, hyI, hyi0, hys⟩ : (1 : A) ∈ J := hJtop ▸ mem_top
 have hy0 : y ≠ 0 := fun h => one_ne_zero (by rw [h, map_zero, Finsupp.zero_apply] at hyi0; exact hyi0.symm)
 have hyc : ∀ j, ce y j ∈ center K A := fun j => mem_center_iff.mpr fun a => by
  let z : A ⊗[K] B := (a ⊗ₜ[K] (1 : B)) * y - y * (a ⊗ₜ[K] (1 : B))
  have hzc : ∀ l, ce z l = a * ce y l - ce y l * a := fun l => by simp [z, map_sub, hcl, hcr]
  have hzs : (ce z).support ⊆ (ce x).support.erase i₀ := fun l hl => mem_erase.mpr
   ⟨fun h => Finsupp.mem_support_iff.mp hl (by rw [h, hzc, hyi0, mul_one, one_mul, sub_self]),
    by rw [Finsupp.mem_support_iff, hzc] at hl; exact hys (Finsupp.mem_support_iff.mpr fun h0 => hl (by simp [h0]))⟩
  have hz0 : z = 0 := by by_contra h; exact Nat.find_min hex ((card_le_card hzs).trans_lt ((card_erase_lt_of_mem hi₀).trans_eq hcard)) ⟨z, I.sub_mem (I.mul_mem_left _ hyI) (hIr _ hyI), h, rfl⟩
  have := hzc j; rw [hz0, map_zero, Finsupp.zero_apply, eq_comm, sub_eq_zero] at this; exact this
 choose c hc using fun j => (IsCentral.mem_center_iff K).mp (hyc j)
 let b : B := (ce y).support.sum (fun j => c j • ℬ j)
 have hyeq : y = (1 : A) ⊗ₜ[K] b := by
  have h := (bA.linearCombination_repr y).symm; rw [Finsupp.linearCombination_apply] at h; rw [h, Finsupp.sum, tmul_sum]
  exact sum_congr rfl fun j _ => by rw [basis_apply, smul_tmul', smul_eq_mul, mul_one, hc j, algebraMap_eq_smul_one, smul_tmul]
 have hb0 : b ≠ 0 := fun hb => hy0 (by rw [hyeq, hb, tmul_zero])
 let JB : Ideal B :=
  { carrier := {b' : B | (1 : A) ⊗ₜ[K] b' ∈ I}, zero_mem' := by simp [I.zero_mem]
    add_mem' := fun h1 h2 => by show (1 : A) ⊗ₜ[K] (_ + _) ∈ I; rw [tmul_add]; exact I.add_mem h1 h2
    smul_mem' := fun r x' hx' => by show (1 : A) ⊗ₜ[K] (r * x') ∈ I; rw [show (1 : A) ⊗ₜ[K] (r * x') = ((1 : A) ⊗ₜ[K] r) * ((1 : A) ⊗ₜ[K] x') by simp]; exact I.mul_mem_left _ hx' }
 have hJBt : JB.IsTwoSided := ⟨fun {x'} r hx' => by show (1 : A) ⊗ₜ[K] (x' * r) ∈ I; rw [show (1 : A) ⊗ₜ[K] (x' * r) = ((1 : A) ⊗ₜ[K] x') * ((1 : A) ⊗ₜ[K] r) by simp]; exact hIr _ hx'⟩
 have hJBtop : JB = ⊤ := ((isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing B›).2 JB hJBt).resolve_left fun hb =>
  hb0 (by have h : b ∈ JB := show (1 : A) ⊗ₜ[K] b ∈ I from hyeq ▸ hyI; rwa [hb, mem_bot] at h)
 have h1JB : (1 : B) ∈ JB := hJBtop ▸ mem_top
 change (1 : A) ⊗ₜ[K] (1 : B) ∈ I at h1JB; rwa [← one_def] at h1JB
private lemma simpTR (K A B : Type) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] [IsSimpleRing A] [IsCentral K A] [IsSimpleRing B] :
 IsSimpleRing (B ⊗[K] A) := IsSimpleRing.of_ringEquiv (comm K A B).toRingEquiv (isSimpleRing_tensorProduct K A B)
theorem isCentral_tensorProduct (K A B : Type) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] [IsCentral K A] [IsCentral K B] :
 IsCentral K (A ⊗[K] B) := by
 by_cases hA : Subsingleton A
 · constructor; intro z hzc; clear hzc
   have hz0 : z = 0 := by induction z using induction_on with | zero => rfl | tmul a _ => rw [hA.elim a 0, zero_tmul] | add _ _ hu hv => rw [hu, hv, add_zero]
   rw [hz0]; exact zero_mem _
 · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA; constructor; intro z hz
   have hL : z ∈ centralizer K ((includeLeft : A →ₐ[K] A ⊗[K] B).range : Set (A ⊗[K] B)) := by rw [mem_centralizer_iff]; exact fun y _ => mem_center_iff.mp hz y
   rw [Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct K A B] at hL; obtain ⟨w, rfl⟩ := hL
   have hw : ∀ u : (center K A) ⊗[K] B, ∃ b : B, Algebra.TensorProduct.map (center K A).val (AlgHom.id K B) u = includeRight b := fun u => by
    induction u using induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b => obtain ⟨k, hk⟩ := (IsCentral.mem_center_iff K).mp a.2; exact ⟨k • b, by simp [hk, algebraMap_eq_smul_one, smul_tmul]⟩
    | add _ _ hu hv => obtain ⟨b₁, h₁⟩ := hu; obtain ⟨b₂, h₂⟩ := hv; exact ⟨b₁ + b₂, by rw [map_add, h₁, h₂, map_add]⟩
   obtain ⟨b, hb⟩ := hw w; let m := Algebra.TensorProduct.map (center K A).val (AlgHom.id K B)
   change m w ∈ center K (A ⊗[K] B) at hz; change m w ∈ ⊥; rw [hb] at hz ⊢
   obtain ⟨k, hk⟩ := (IsCentral.mem_center_iff K).mp (mem_center_iff.mpr fun b' =>
    includeRight_injective (R := K) (A := A) (B := B) (algebraMap_injective K A) (by simpa [← map_mul] using mem_center_iff.mp hz (includeRight b')) : b ∈ center K B)
   rw [hk]; exact ⟨k, by simp⟩
theorem isCentral_baseChange (K E A : Type) [Field K] [Field E] [Algebra K E] [Ring A] [Algebra K A] [IsCentral K A] :
 IsCentral E (E ⊗[K] A) := by
 constructor; intro z hz
 have hR : z ∈ centralizer K ((includeRight : A →ₐ[K] E ⊗[K] A).range : Set (E ⊗[K] A)) := by rw [mem_centralizer_iff]; exact fun y _ => mem_center_iff.mp hz y
 rw [Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct K E A] at hR; obtain ⟨w, rfl⟩ := hR
 have hw : ∀ u : E ⊗[K] (center K A), ∃ e : E, Algebra.TensorProduct.map (AlgHom.id K E) (center K A).val u = algebraMap E (E ⊗[K] A) e := fun u => by
  induction u using induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul e a => obtain ⟨k, hk⟩ := (IsCentral.mem_center_iff K).mp a.2; exact ⟨k • e, by change e ⊗ₜ[K] (a : A) = (k • e) ⊗ₜ[K] (1 : A); rw [hk, algebraMap_eq_smul_one, TensorProduct.tmul_smul, smul_tmul']⟩
  | add _ _ hu hv => obtain ⟨e₁, h₁⟩ := hu; obtain ⟨e₂, h₂⟩ := hv; exact ⟨e₁ + e₂, by rw [map_add, h₁, h₂, map_add]⟩
 obtain ⟨e, he⟩ := hw w; change Algebra.TensorProduct.map (AlgHom.id K E) (center K A).val w ∈ ⊥; rw [he]; exact Algebra.mem_bot.mpr ⟨e, rfl⟩
section MatH
variable (K A B : Type) [CommSemiring K] [Semiring A] [Semiring B] [Algebra K A] [Algebra K B]
private noncomputable def mmEq (r s : ℕ) : Mat r (Mat s A) ≃ₐ[K] Mat (r * s) A :=
 ({ toFun := fun M p q => M p.1 q.1 p.2 q.2, invFun := fun N i i' j j' => N (i, j) (i', j'), left_inv := fun _ => rfl, right_inv := fun _ => rfl
    map_mul' := fun M N => by ext ⟨i, j⟩ ⟨i', j'⟩; change (∑ k : Fin r, M i k * N k i') j j' = ∑ p : Fin r × Fin s, M i p.1 j p.2 * N p.1 i' p.2 j'; rw [Fintype.sum_prod_type, Matrix.sum_apply]; exact sum_congr rfl fun _ _ => mul_apply
    map_add' := fun _ _ => rfl
    commutes' := fun c => by
     ext ⟨i, j⟩ ⟨i', j'⟩; simp only [algebraMap_eq_smul_one, Matrix.smul_apply, one_apply, Prod.mk.injEq]
     by_cases hi : i = i'
     · subst hi; by_cases hj : j = j'
       · subst hj; simp
       · simp [hj]
     · simp [hi] } : Mat r (Mat s A) ≃ₐ[K] Matrix (Fin r × Fin s) (Fin r × Fin s) A).trans (reindexAlgEquiv K A finProdFinEquiv)
private noncomputable def mtHomL (r : ℕ) : Mat r A ⊗[K] B →ₐ[K] Mat r (A ⊗[K] B) :=
 let fL : Mat r A →ₐ[K] Mat r (A ⊗[K] B) :=
  { toFun := fun M => M.map (includeLeft (R := K) (S := K) (A := A) (B := B))
    map_one' := by ext i j; simp only [map_apply, one_apply]; split_ifs; exact one_def.symm; simp
    map_mul' := fun _ _ => by ext i j; simp [mul_apply, map_sum, map_mul]
    map_zero' := by ext i j; simp, map_add' := fun _ _ => by ext i j; simp [add_tmul]
    commutes' := fun _ => by ext i j; simp only [map_apply, algebraMap_eq_smul_one, Matrix.smul_apply, one_apply]; split_ifs; rw [includeLeft_apply, ← smul_tmul', ← one_def]; simp }
 lift fL ((Matrix.scalarAlgHom (Fin r) K).comp (includeRight (R := K) (A := A) (B := B))) fun M b => by
  rw [commute_iff_eq]; ext i j; simp [fL, mul_apply, diagonal_apply, tmul_mul_tmul]
private lemma mtHomL_t (r : ℕ) (M : Mat r A) (b : B) (i j : Fin r) : (mtHomL K A B r (M ⊗ₜ[K] b)) i j = M i j ⊗ₜ[K] b := by
 have h1 : mtHomL K A B r (M ⊗ₜ[K] b) = M.map (includeLeft (R := K) (S := K) (A := A) (B := B)) * Matrix.scalar (Fin r) ((1 : A) ⊗ₜ[K] b) := by dsimp only [mtHomL]; exact lift_tmul _ _ _ M b
 rw [h1]; simp [mul_apply, diagonal_apply, tmul_mul_tmul]
private noncomputable def mtEqL (r : ℕ) : Mat r A ⊗[K] B ≃ₐ[K] Mat r (A ⊗[K] B) :=
 let fwd := mtHomL K A B r
 let invS (i j : Fin r) : A →ₗ[K] Mat r A :=
  { toFun := single i j, map_add' := fun _ _ => by ext; simp only [Matrix.add_apply, single, of_apply]; split_ifs <;> simp
    map_smul' := fun _ _ => by ext; simp only [Matrix.smul_apply, single, of_apply, RingHom.id_apply]; split_ifs <;> simp }
 let invF : Mat r (A ⊗[K] B) → Mat r A ⊗[K] B := fun M => ∑ i : Fin r, ∑ j : Fin r, TensorProduct.map (invS i j) LinearMap.id (M i j)
 { fwd with
   invFun := invF
   left_inv := fun x => by
    change invF (fwd x) = x
    induction x using induction_on with
    | zero => simp [invF]
    | tmul M b =>
      dsimp only [invF]
      have hM : M = ∑ i, ∑ j, single i j (M i j) := by ext; simp [Matrix.sum_apply, single, ite_and]
      have ht : ∀ i j, TensorProduct.map (invS i j) LinearMap.id ((fwd (M ⊗ₜ[K] b)) i j) = single i j (M i j) ⊗ₜ[K] b := fun _ _ => by rw [mtHomL_t]; simp [invS]
      simp_rw [ht, ← TensorProduct.sum_tmul, ← hM]
    | add _ _ hx hy => rw [map_add, show ∀ P Q, invF (P + Q) = invF P + invF Q from fun _ _ => by simp [invF, map_add, sum_add_distrib], hx, hy]
   right_inv := fun M => by
    change fwd (invF M) = M; ext i j; dsimp only [invF]; simp only [map_sum, Matrix.sum_apply]
    have ht : ∀ i' j', (fwd (TensorProduct.map (invS i' j') LinearMap.id (M i' j'))) i j = if i' = i ∧ j' = j then M i' j' else 0 := fun i' j' => by
     induction M i' j' using induction_on with
     | zero => simp
     | tmul _ _ => simp only [TensorProduct.map_tmul, LinearMap.id_apply, invS, LinearMap.coe_mk, AddHom.coe_mk, fwd, mtHomL_t]; by_cases h : i' = i ∧ j' = j <;> simp [h, single]
     | add _ _ hu hv => rw [map_add, map_add, Matrix.add_apply, hu, hv]; split_ifs <;> simp
    simp_rw [ht]; simp [ite_and] }
private noncomputable def mtEqR (r : ℕ) : A ⊗[K] Mat r B ≃ₐ[K] Mat r (A ⊗[K] B) :=
 ((comm K A (Mat r B)).trans (mtEqL K B A r)).trans ((comm K B A).mapMatrix)
end MatH
private noncomputable def bcMatEq (K E A : Type) [CommSemiring K] [CommSemiring E] [Algebra K E] [Semiring A] [Algebra K A] (r : ℕ) :
 E ⊗[K] Mat r A ≃ₐ[E] Mat r (E ⊗[K] A) :=
 let eK := mtEqR K E A r
 { eK with
   commutes' := fun e => by
    ext i j; change (eK (e ⊗ₜ[K] (1 : Mat r A))) i j = _
    rw [show (eK (e ⊗ₜ[K] (1 : Mat r A))) i j = e ⊗ₜ[K] (1 : Mat r A) i j by simp [eK, mtEqR, mtEqL, mtHomL_t]]
    simp only [algebraMap_eq_smul_one, Matrix.smul_apply, one_apply]
    split_ifs
    · change e ⊗ₜ[K] (1 : A) = e • (1 : E ⊗[K] A); rw [one_def, smul_tmul', smul_eq_mul, mul_one]
    · simp }
def BrauerEquiv (K A B : Type) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] : Prop :=
 ∃ (r s : ℕ), 0 < r ∧ 0 < s ∧ Nonempty (Matrix (Fin r) (Fin r) A ≃ₐ[K] Matrix (Fin s) (Fin s) B)
theorem brauerEquiv_refl (K A : Type) [Field K] [Ring A] [Algebra K A] : BrauerEquiv K A A := ⟨1, 1, one_pos, one_pos, ⟨AlgEquiv.refl⟩⟩
theorem brauerEquiv_symm {K A B : Type} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B] (h : BrauerEquiv K A B) : BrauerEquiv K B A := by
 obtain ⟨r, s, hr, hs, ⟨e⟩⟩ := h; exact ⟨s, r, hs, hr, ⟨e.symm⟩⟩
theorem brauerEquiv_trans {K A B C : Type} [Field K] [Ring A] [Ring B] [Ring C] [Algebra K A] [Algebra K B] [Algebra K C]
 (h1 : BrauerEquiv K A B) (h2 : BrauerEquiv K B C) : BrauerEquiv K A C := by
 obtain ⟨r, s, hr, hs, ⟨e1⟩⟩ := h1; obtain ⟨t, u, ht, hu, ⟨e2⟩⟩ := h2
 exact ⟨t * r, s * u, Nat.mul_pos ht hr, Nat.mul_pos hs hu,
  ⟨((((((mmEq K A t r).symm.trans e1.mapMatrix).trans (((mmEq K B t s).trans (reindexAlgEquiv K B (finCongr (Nat.mul_comm t s)))).trans (mmEq K B s t).symm)).trans e2.mapMatrix).trans (mmEq K C s u)))⟩⟩
theorem brauerEquiv_tensor {K A A' B B' : Type} [Field K] [Ring A] [Ring A'] [Ring B] [Ring B']
 [Algebra K A] [Algebra K A'] [Algebra K B] [Algebra K B'] (hA : BrauerEquiv K A A') (hB : BrauerEquiv K B B') : BrauerEquiv K (A ⊗[K] B) (A' ⊗[K] B') := by
 obtain ⟨r₁, s₁, hr₁, hs₁, ⟨eA⟩⟩ := hA; obtain ⟨r₂, s₂, hr₂, hs₂, ⟨eB⟩⟩ := hB
 exact ⟨r₁ * r₂, s₁ * s₂, Nat.mul_pos hr₁ hr₂, Nat.mul_pos hs₁ hs₂,
  ⟨(((((mmEq K (A ⊗[K] B) r₁ r₂).symm.trans (mtEqR K A B r₂).symm.mapMatrix).trans (mtEqL K A (Mat r₂ B) r₁).symm).trans (congr eA eB)).trans
   (((mtEqL K A' (Mat s₂ B') s₁).trans (mtEqR K A' B' s₂).mapMatrix).trans (mmEq K (A' ⊗[K] B') s₁ s₂)))⟩⟩
theorem brauerEquiv_baseChange {K E A B : Type} [Field K] [Field E] [Algebra K E] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
 (h : BrauerEquiv K A B) : BrauerEquiv E (E ⊗[K] A) (E ⊗[K] B) := by
 obtain ⟨r, s, hr, hs, ⟨e⟩⟩ := h
 exact ⟨r, s, hr, hs, ⟨((bcMatEq K E A r).symm.trans (congr (AlgEquiv.refl : E ≃ₐ[E] E) e)).trans (bcMatEq K E B s)⟩⟩
theorem brauerEquiv_matrix_left (K A : Type) [Field K] [Ring A] [Algebra K A] (r : ℕ) (hr : 0 < r) : BrauerEquiv K (Matrix (Fin r) (Fin r) A) A :=
 ⟨1, r, one_pos, hr, ⟨(mmEq K A 1 r).trans (reindexAlgEquiv K A (finCongr (one_mul r)))⟩⟩
section SimpleH
variable (K R : Type) [Field K] [Ring R] [Algebra K R] [FiniteDimensional K R]
include K
private lemma artOfFd : IsArtinianRing R := by rw [isArtinianRing_iff]; exact isArtinian_of_tower K inferInstance
private lemma simpModEq [IsSimpleRing R] (S₁ S₂ : Type) [AddCommGroup S₁] [Module R S₁] [IsSimpleModule R S₁]
 [AddCommGroup S₂] [Module R S₂] [IsSimpleModule R S₂] : Nonempty (S₁ ≃ₗ[R] S₂) := by
 have := artOfFd K R
 have ⟨I₁, ⟨e₁⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R S₁
 have ⟨I₂, ⟨e₂⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R S₂
 have := IsSimpleModule.congr e₁.symm; have := IsSimpleModule.congr e₂.symm
 have ⟨e₁₂⟩ := isIsotypic R R I₂ I₁; exact ⟨(e₁.trans e₁₂).trans e₂.symm⟩
private lemma finSimpEq [IsSimpleRing R] (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S]
 (M : Type) [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M] [FiniteDimensional K M] : ∃ k : ℕ, Nonempty (M ≃ₗ[R] Fin k → S) := by
 have := artOfFd K R; have := Module.Finite.of_restrictScalars_finite K R M
 have h : IsIsotypicOfType R M S := fun m _ => simpModEq K R m S; exact h.linearEquiv_fun
private lemma linEqFin [IsSimpleRing R] (M N : Type) [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M] [FiniteDimensional K M]
 [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower K R N] [FiniteDimensional K N] (hdim : finrank K M = finrank K N) : Nonempty (M ≃ₗ[R] N) := by
 have := artOfFd K R; obtain ⟨_, _, S, hS, _⟩ := (isIsotypic R R).linearEquiv_fun
 have := hS; have := finiteDimensional_of_le (le_top : S.restrictScalars K ≤ ⊤)
 obtain ⟨k, ⟨eM⟩⟩ := finSimpEq K R S M; obtain ⟨l, ⟨eN⟩⟩ := finSimpEq K R S N
 have hSp : 0 < finrank K S := by have := IsSimpleModule.nontrivial R S; exact finrank_pos
 have hk : finrank K M = k * finrank K S := by rw [(eM.restrictScalars K).finrank_eq, finrank_pi_fintype]; simp
 have hl : finrank K N = l * finrank K S := by rw [(eN.restrictScalars K).finrank_eq, finrank_pi_fintype]; simp
 have hkl : k = l := Nat.eq_of_mul_eq_mul_right hSp (by rw [← hk, ← hl, hdim]); subst hkl; exact ⟨eM.trans eN.symm⟩
private lemma frEndMul [IsSimpleRing R] (M C : Type) [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M] [FiniteDimensional K M]
 [Ring C] [Algebra K C] (eC : C ≃ₐ[K] End R M) : finrank K R * finrank K C = finrank K M ^ 2 := by
 have := artOfFd K R; obtain ⟨k, _, S, hS, ⟨eR⟩⟩ := (isIsotypic R R).linearEquiv_fun
 have := hS; have := finiteDimensional_of_le (le_top : S.restrictScalars K ≤ ⊤)
 obtain ⟨m, ⟨eM⟩⟩ := finSimpEq K R S M; let D := End R S
 have hER : End R R ≃ₐ[K] Mat k D := (eR.conjAlgEquiv K).trans (endVecAlgEquivMatrixEnd ..)
 have hEM : End R M ≃ₐ[K] Mat m D := (eM.conjAlgEquiv K).trans (endVecAlgEquivMatrixEnd ..)
 have hRe : End R R ≃ₐ[K] Rᵐᵒᵖ := (AlgEquiv.moduleEndSelf K).symm
 have := Module.Free.of_divisionRing K D
 have := Module.Finite.of_injective ({ toFun := fun φ => φ.restrictScalars K, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : D →ₗ[K] End K S) fun _ _ h => LinearMap.ext fun x => congr_fun h x
 have hdm : ∀ t : ℕ, finrank K (Mat t D) = t ^ 2 * finrank K D := fun t => by rw [finrank_matrix, Fintype.card_fin]; ring
 have hR1 : finrank K R = k * finrank K S := by rw [(eR.restrictScalars K).finrank_eq, finrank_pi_fintype]; simp
 have hR2 : finrank K R = k ^ 2 * finrank K D := by rw [← (opLinearEquiv K (M := R)).symm.finrank_eq, (hRe.symm.trans hER).toLinearEquiv.finrank_eq, hdm]
 have hM : finrank K M = m * finrank K S := by rw [(eM.restrictScalars K).finrank_eq, finrank_pi_fintype]; simp
 have hC : finrank K C = m ^ 2 * finrank K D := by rw [(eC.trans hEM).toLinearEquiv.finrank_eq, hdm]
 have hS := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne k)) (by rw [← hR1, hR2]; ring : k * finrank K S = k * (k * finrank K D))
 calc finrank K R * finrank K C = (k ^ 2 * finrank K D) * (m ^ 2 * finrank K D) := by rw [hR2, hC]
  _ = (m * (k * finrank K D)) ^ 2 := by ring
  _ = (m * finrank K S) ^ 2 := by rw [← hS]
  _ = finrank K M ^ 2 := by rw [← hM]
end SimpleH
private lemma simpMatVec (D : Type) [DivisionRing D] (n : ℕ) [NeZero n] : IsSimpleModule (Mat n D) (Fin n → D) := by
 rw [isSimpleModule_iff]; refine ⟨fun N => ?_⟩
 by_cases hb : N = ⊥
 · exact Or.inl hb
 refine Or.inr (eq_top_iff.mpr fun w _ => ?_)
 obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
 obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, v i ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
 let mat : Mat n D := fun i j => if j = i₀ then w i * (v i₀)⁻¹ else 0
 exact (by ext i; change (mat.mulVec v) i = w i; simp [mat, mulVec, dotProduct, mul_assoc, inv_mul_cancel₀ hi₀] : mat • v = w) ▸ N.smul_mem mat hvN
theorem isMatrix_of_brauerEquiv_self (K A : Type) [Field K] [Ring A] [Algebra K A] [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A]
 {n : ℕ} (hdim : finrank K A = n ^ 2) (hbr : BrauerEquiv K A K) : Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
 have := artOfFd K A; obtain ⟨d, _, D, _, _, _, ⟨eA⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
 obtain ⟨r, s, hr, hs, ⟨eB⟩⟩ := hbr
 let e : Mat (r * d) D ≃ₐ[K] Mat s K := ((mmEq K D r d).symm.trans eA.symm.mapMatrix).trans eB
 have hrdp := Nat.mul_pos hr (Nat.pos_of_ne_zero (NeZero.ne d)); have : NeZero (r * d) := ⟨hrdp.ne'⟩; have : NeZero s := ⟨hs.ne'⟩
 have hdm : (r * d) ^ 2 * finrank K D = s ^ 2 := by
  have h1 := e.toLinearEquiv.finrank_eq; simp only [finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at h1
  linarith [show r * d * (r * d) * finrank K D = (r * d) ^ 2 * finrank K D by ring, show s * s = s ^ 2 by ring]
 let M₁ := Mat (r * d) D; let M₂ := Mat s K; let V₁ := Fin (r * d) → D; let V₂ := Fin s → K
 have hV1 := simpMatVec D (r * d); have := simpMatVec K s
 let : Module M₂ V₁ := Module.compHom V₁ e.symm.toAlgHom.toRingHom
 have : IsSimpleModule M₂ V₁ := by
  rw [isSimpleModule_iff]; refine ⟨fun N => ?_⟩
  let N' : Submodule M₁ V₁ :=
   { carrier := N, add_mem' := N.add_mem', zero_mem' := N.zero_mem'
     smul_mem' := fun m x hx => by have hm := N.smul_mem (e m) hx; change e.symm (e m) • x ∈ N at hm; rwa [e.symm_apply_apply] at hm }
  have := (isSimpleModule_iff M₁ V₁).mp hV1
  rcases eq_bot_or_eq_top N' with hb | ht
  · exact Or.inl (by ext x; simpa [N'] using SetLike.ext_iff.mp hb x)
  · exact Or.inr (by ext x; simpa [N'] using SetLike.ext_iff.mp ht x)
 have : IsScalarTower K M₂ V₁ := ⟨fun c m v => by show (e.symm (c • m)) • v = c • ((e.symm m) • v); rw [map_smul, smul_assoc]⟩
 have ⟨φ⟩ := simpModEq K M₂ V₁ V₂
 have hdV : (r * d) * finrank K D = s := by simpa [V₁, V₂, finrank_pi_fintype, finrank_self] using (φ.restrictScalars K).finrank_eq
 have hD1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hrdp 2) finrank_pos)
  (by calc (r * d) ^ 2 * finrank K D * finrank K D = ((r * d) * finrank K D) ^ 2 := by ring
       _ = s ^ 2 := by rw [hdV]
       _ = (r * d) ^ 2 * finrank K D * 1 := by rw [mul_one, hdm])
 have eDK := AlgEquiv.ofBijective (Algebra.ofId K D) ⟨algebraMap_injective K D,
  (injective_iff_surjective_of_finrank_eq_finrank (f := (Algebra.ofId K D).toLinearMap) (by rw [finrank_self, hD1])).mp (algebraMap_injective K D)⟩
 have eAK : A ≃ₐ[K] Mat d K := eA.trans eDK.symm.mapMatrix
 have hdn : d = n := by
  have h1 := eAK.toLinearEquiv.finrank_eq; simp only [hdim, finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at h1
  exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp (by linarith [show d * d = d ^ 2 by ring] : d ^ 2 = n ^ 2)
 exact ⟨eAK.trans (reindexAlgEquiv K K (finCongr hdn))⟩
private noncomputable def tOpHom (K A : Type) [Field K] [Ring A] [Algebra K A] : A ⊗[K] Aᵐᵒᵖ →ₐ[K] End K A :=
 let fR : Aᵐᵒᵖ →ₐ[K] End K A :=
  { toFun := fun a => LinearMap.mulRight K (unop a), map_one' := by ext; simp, map_mul' := fun _ _ => by ext; simp [mul_assoc]
    map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp [mul_add], commutes' := fun _ => by ext; simp [smul_def, Algebra.commutes] }
 lift (Algebra.lmul K A) fR fun _ _ => by rw [commute_iff_eq]; ext; simp [fR, mul_assoc]
private noncomputable def tOpEq (K A : Type) [Field K] [Ring A] [Algebra K A] [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A] : A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] End K A := by
 let Φ := tOpHom K A; have := isSimpleRing_tensorProduct K A Aᵐᵒᵖ
 have : Nontrivial (End K A) := ⟨⟨0, 1, fun h => by simpa using congr_fun h (1 : A)⟩⟩
 have hi : Function.Injective Φ := RingHom.injective Φ.toRingHom
 have hf : finrank K (A ⊗[K] Aᵐᵒᵖ) = finrank K (End K A) := by rw [finrank_tensorProduct, finrank_linearMap, (opLinearEquiv K (M := A)).symm.finrank_eq]
 exact AlgEquiv.ofBijective Φ ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap) hf).mp hi⟩
private noncomputable def bAct {K A B : Type} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
 [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A] (f : B →ₐ[K] A) : B ⊗[K] Aᵐᵒᵖ →ₐ[K] End K A :=
 (tOpEq K A).toAlgHom.comp (Algebra.TensorProduct.map f (AlgHom.id K Aᵐᵒᵖ))
private lemma bAct_t {K A B : Type} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
 [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A] (f : B →ₐ[K] A) (b : B) (a' : Aᵐᵒᵖ) (x : A) : bAct f (b ⊗ₜ[K] a') x = f b * x * unop a' := by
 have h1 : tOpHom K A (f b ⊗ₜ[K] a') = Algebra.lmul K A (f b) * LinearMap.mulRight K (unop a') := by dsimp only [tOpHom]; exact lift_tmul _ _ _ (f b) a'
 dsimp only [bAct]; rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
 change (tOpHom K A (f b ⊗ₜ[K] a')) x = _; rw [h1]; simp [mul_assoc]
private structure MCopy (A : Type) where val : A
theorem skolemNoether (K A B : Type) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
 [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A] [IsSimpleRing B] [FiniteDimensional K B]
 (f g : B →ₐ[K] A) : ∃ u : Aˣ, ∀ b : B, g b = (u : A) * f b * (↑u⁻¹ : A) := by
 let R := B ⊗[K] Aᵐᵒᵖ; have := simpTR K Aᵐᵒᵖ B
 have : FiniteDimensional K R := inferInstance; let f' := bAct f; let g' := bAct g
 let eC : MCopy A ≃ A := ⟨MCopy.val, MCopy.mk, fun _ => rfl, fun _ => rfl⟩
 let : AddCommGroup (MCopy A) := eC.addCommGroup; let : Module K (MCopy A) := eC.module K
 let eCK : MCopy A ≃ₗ[K] A := { eC with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
 have := Module.Finite.equiv eCK.symm; let : Module R A := Module.compHom A f'.toRingHom
 let : Module R (MCopy A) :=
  { smul := fun r x => MCopy.mk (g' r x.val), one_smul := fun ⟨_⟩ => congrArg MCopy.mk (by simp)
    mul_smul := fun _ _ ⟨_⟩ => congrArg MCopy.mk (by rw [map_mul]; rfl), smul_zero := fun r => by change MCopy.mk (g' r 0) = MCopy.mk 0; simp
    smul_add := fun r ⟨x⟩ ⟨y⟩ => congrArg MCopy.mk (map_add (g' r) x y), add_smul := fun _ _ ⟨_⟩ => congrArg MCopy.mk (by rw [map_add]; rfl)
    zero_smul := fun ⟨_⟩ => congrArg MCopy.mk (by simp) }
 have : IsScalarTower K R A := ⟨fun c r x => by change (f' (c • r)) x = c • (f' r x); rw [map_smul, LinearMap.smul_apply]⟩
 have : IsScalarTower K R (MCopy A) := ⟨fun c r ⟨x⟩ => by change MCopy.mk ((g' (c • r)) x) = MCopy.mk (c • (g' r x)); rw [map_smul, LinearMap.smul_apply]⟩
 obtain ⟨φ⟩ := linEqFin K R A (MCopy A) eCK.symm.finrank_eq
 let uE : A ≃ₗ[K] A :=
  { toEquiv := φ.toEquiv.trans eC, map_add' := fun x y => congrArg MCopy.val (φ.map_add x y)
    map_smul' := fun c x => by change (φ (c • x)).val = c • (φ x).val; rw [← algebraMap_smul R c x, φ.map_smul]; exact congrArg MCopy.val (algebraMap_smul R c (φ x)) }
 have hR : ∀ x a, uE (x * a) = uE x * a := fun x a => by have h := congrArg MCopy.val (φ.map_smul ((1 : B) ⊗ₜ[K] op a) x); change uE (f' _ x) = g' _ (uE x) at h; simpa [f', g', bAct_t] using h
 have hRi : ∀ x a, uE.symm (x * a) = uE.symm x * a := fun x a => by have h := φ.symm.map_smul ((1 : B) ⊗ₜ[K] op a) (MCopy.mk x); change uE.symm (g' _ x) = f' _ (uE.symm x) at h; simpa [f', g', bAct_t] using h
 let w := uE 1; let w' := uE.symm 1
 have hu : ∀ x, uE x = w * x := fun x => by simpa [w] using hR 1 x
 have hui : ∀ x, uE.symm x = w' * x := fun x => by simpa [w'] using hRi 1 x
 have hww' : w * w' = 1 := by rw [← hu w', show w' = uE.symm 1 from rfl, uE.apply_symm_apply]
 have hw'w : w' * w = 1 := by rw [← hui w, show w = uE 1 from rfl, uE.symm_apply_apply]
 refine ⟨⟨w, w', hww', hw'w⟩, fun b => ?_⟩
 have hL := congrArg MCopy.val (φ.map_smul (b ⊗ₜ[K] (1 : Aᵐᵒᵖ)) (1 : A)); change uE (f' _ 1) = g' _ (uE 1) at hL
 rw [bAct_t, bAct_t, unop_one, mul_one, mul_one, mul_one, hu (f b), show uE 1 = w from rfl] at hL
 calc g b = (g b * w) * w' := by rw [mul_assoc, hww', mul_one]
  _ = w * f b * w' := by rw [← hL]
private lemma frMulCent (K A B : Type) [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
 [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A] [IsSimpleRing B] [FiniteDimensional K B]
 (f : B →ₐ[K] A) : finrank K B * finrank K (centralizer K (Set.range f : Set A)) = finrank K A := by
 let R := B ⊗[K] Aᵐᵒᵖ; have := simpTR K Aᵐᵒᵖ B
 have : FiniteDimensional K R := inferInstance; let act := bAct f; let : Module R A := Module.compHom A act.toRingHom
 have : IsScalarTower K R A := ⟨fun c r x => by change (act (c • r)) x = c • (act r x); rw [map_smul, LinearMap.smul_apply]⟩
 let C := centralizer K (Set.range f : Set A)
 let eC : C ≃ₐ[K] End R A :=
  { toFun := fun c =>
     { toFun := fun x => (c : A) * x, map_add' := fun _ _ => mul_add _ _ _
       map_smul' := fun r x => by
        induction r using induction_on with
        | zero => change (c : A) * (act 0 x) = act 0 ((c : A) * x); simp
        | tmul b a' => change (c : A) * (act (b ⊗ₜ[K] a') x) = act (b ⊗ₜ[K] a') ((c : A) * x); rw [bAct_t, bAct_t, ← mul_assoc, ← mul_assoc, ← c.2 (f b) ⟨b, rfl⟩]; simp only [mul_assoc]
        | add r₁ r₂ h₁ h₂ => change (c : A) * (act (r₁ + r₂) x) = act (r₁ + r₂) ((c : A) * x); rw [map_add, LinearMap.add_apply, LinearMap.add_apply, mul_add]; exact congrArg₂ (· + ·) h₁ h₂ }
    map_mul' := fun c₁ c₂ => by ext x; change ((c₁ * c₂ : C) : A) * x = (c₁ : A) * ((c₂ : A) * x); simp [mul_assoc]
    map_add' := fun _ _ => by ext; simp [add_mul]
    commutes' := fun k => by ext x; change algebraMap K A k * x = (algebraMap K (End R A) k) x; rw [algebraMap_eq_smul_one (R := K) (A := End R A), LinearMap.smul_apply, End.one_apply, smul_def]
    invFun := fun φ => ⟨φ 1, by
     rw [mem_centralizer_iff]; rintro _ ⟨b, rfl⟩
     have h1 := φ.map_smul (b ⊗ₜ[K] (1 : Aᵐᵒᵖ)) (1 : A); have h2 := φ.map_smul ((1 : B) ⊗ₜ[K] op (f b)) (1 : A)
     change φ (act _ 1) = act _ (φ 1) at h1 h2; simp only [act, bAct_t, unop_one, unop_op, map_one, one_mul, mul_one] at h1 h2; exact h1.symm.trans h2⟩
    left_inv := fun _ => by ext; simp
    right_inv := fun φ => by ext x; have h := φ.map_smul ((1 : B) ⊗ₜ[K] op x) (1 : A); change φ (act _ 1) = act _ (φ 1) at h; simpa [act, bAct_t] using h.symm }
 have hmain := frEndMul K R A C eC
 have hRBA : finrank K R = finrank K B * finrank K A := by rw [finrank_tensorProduct, (opLinearEquiv K (M := A)).symm.finrank_eq]
 exact Nat.eq_of_mul_eq_mul_left finrank_pos (by calc finrank K A * (finrank K B * finrank K C) = (finrank K B * finrank K A) * finrank K C := by ring
  _ = finrank K R * finrank K C := by rw [← hRBA]
  _ = finrank K A * finrank K A := hmain.trans (sq _))
theorem centralizer_eq_self_of_maximal_subfield (K A L : Type) [Field K] [Ring A] [Field L] [Algebra K A] [Algebra K L]
 [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A] [FiniteDimensional K L]
 (f : L →ₐ[K] A) (hdim : finrank K L ^ 2 = finrank K A) : ∀ a : A, (∀ x : L, f x * a = a * f x) → ∃ x : L, f x = a := by
 let C := centralizer K (Set.range f : Set A)
 have hCd : finrank K C = finrank K L := Nat.eq_of_mul_eq_mul_left finrank_pos ((frMulCent K A L f).trans (hdim.symm.trans (sq _)))
 have hle : f.range.toSubmodule ≤ C.toSubmodule := by rintro _ ⟨x, rfl⟩; rw [mem_toSubmodule, mem_centralizer_iff]; rintro _ ⟨y, rfl⟩; change f y * f x = f x * f y; rw [← map_mul, ← map_mul, mul_comm]
 have hrd : finrank K f.range.toSubmodule = finrank K C.toSubmodule := by change finrank K (LinearMap.range f.toLinearMap) = finrank K C; rw [← (LinearEquiv.ofInjective f.toLinearMap (RingHom.injective f.toRingHom)).finrank_eq, hCd]
 have heq := Submodule.eq_of_le_of_finrank_eq hle hrd
 intro a ha; have haC : a ∈ C.toSubmodule := by rw [mem_toSubmodule, mem_centralizer_iff]; rintro _ ⟨x, rfl⟩; exact ha x
 rwa [← heq] at haC
theorem embed_of_splits (K A E : Type) [Field K] [Ring A] [Field E] [Algebra K A] [Algebra K E]
 [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A] [FiniteDimensional K E]
 {n : ℕ} (hA : finrank K A = n ^ 2) (hE : finrank K E = n) (hsplit : BrauerEquiv E (E ⊗[K] A) E) : Nonempty (E →ₐ[K] A) := by
 have := simpTR K A E
 have := isCentral_baseChange K E A
 let b := Free.chooseBasis K A; have := Module.Finite.of_basis (basis E b)
 have hEAd : finrank E (E ⊗[K] A) = n ^ 2 := by rw [finrank_eq_card_basis (basis E b), ← finrank_eq_card_basis b, hA]
 obtain ⟨e⟩ := isMatrix_of_brauerEquiv_self E (E ⊗[K] A) hEAd hsplit
 let V := Fin n → E; let actA : A →ₐ[K] Mat n E := (e.toAlgHom.restrictScalars K).comp (includeRight (R := K) (A := E) (B := A))
 let : Module A V := Module.compHom V actA.toRingHom
 have : IsScalarTower K A V := ⟨fun c a v => by change (actA (c • a)).mulVec v = c • ((actA a).mulVec v); rw [map_smul, smul_mulVec]⟩
 have hVd : finrank K V = finrank K A := by rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hE, hA]; ring
 obtain ⟨φ⟩ := linEqFin K A V A hVd
 let ψV : E →ₐ[K] End A V :=
  { toFun := fun x =>
     { toFun := fun v => x • v, map_add' := smul_add x
       map_smul' := fun a v => by change x • ((actA a).mulVec v) = (actA a).mulVec (x • v); ext i; simp only [Pi.smul_apply, mulVec, dotProduct, smul_eq_mul, mul_sum]; exact sum_congr rfl fun j _ => by change x * (actA a i j * v j) = actA a i j * (x * v j); ring }
    map_one' := by ext v i; exact one_smul E (v i)
    map_mul' := fun x y => by ext v i; exact mul_smul x y (v i)
    map_zero' := by ext v i; exact zero_smul E (v i)
    map_add' := fun x y => by ext v i; exact add_smul x y (v i)
    commutes' := fun c => by ext v i; show (algebraMap K E c) • v i = ((algebraMap K (End A V)) c) v i; rw [algebraMap_eq_smul_one (R := K) (A := End A V), LinearMap.smul_apply, End.one_apply, Pi.smul_apply, algebraMap_smul] }
 let ψO : E →ₐ[K] Aᵐᵒᵖ := ((AlgEquiv.moduleEndSelf K).symm.toAlgHom.comp (φ.conjAlgEquiv K).toAlgHom).comp ψV
 exact ⟨{ toFun := fun x => unop (ψO x), map_one' := by rw [map_one, unop_one]
          map_mul' := fun x y => by rw [mul_comm x y, map_mul, unop_mul]
          map_zero' := by rw [map_zero, unop_zero], map_add' := fun x y => by rw [map_add, unop_add], commutes' := fun c => by rw [ψO.commutes]; rfl }⟩
theorem splits_of_embed (K A E : Type) [Field K] [Ring A] [Field E] [Algebra K A] [Algebra K E]
 [IsSimpleRing A] [IsCentral K A] [FiniteDimensional K A] [FiniteDimensional K E]
 {n : ℕ} (hA : finrank K A = n ^ 2) (hE : finrank K E = n) (hemb : Nonempty (E →ₐ[K] A)) : Nonempty (E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E) := by
 obtain ⟨f⟩ := hemb
 let : Module E A :=
  { smul := fun e a => a * f e, one_smul := fun a => by change a * f 1 = a; rw [map_one, mul_one]
    mul_smul := fun e₁ e₂ a => by change a * f (e₁ * e₂) = (a * f e₂) * f e₁; rw [mul_comm e₁ e₂, map_mul, mul_assoc]
    smul_zero := fun _ => zero_mul _, smul_add := fun _ _ _ => add_mul _ _ _
    add_smul := fun e₁ e₂ a => by change a * f (e₁ + e₂) = a * f e₁ + a * f e₂; rw [map_add, mul_add]
    zero_smul := fun a => by change a * f 0 = 0; rw [map_zero, mul_zero] }
 have : IsScalarTower K E A := ⟨fun c e a => by change a * f (c • e) = c • (a * f e); rw [map_smul, mul_smul_comm]⟩
 have := Module.Finite.of_restrictScalars_finite K E A
 have hAEd : finrank E A = n := by have hm := finrank_mul_finrank K E A; rw [hE, hA] at hm; exact Nat.eq_of_mul_eq_mul_left (hE ▸ finrank_pos) (by linarith [show n ^ 2 = n * n by ring])
 let fL : E →ₐ[K] End E A := (Algebra.ofId E (End E A)).restrictScalars K
 let fR : A →ₐ[K] End E A :=
  { toFun := fun a => { toFun := fun x => a * x, map_add' := mul_add a, map_smul' := fun e x => by change a * (x * f e) = (a * x) * f e; rw [mul_assoc] }
    map_one' := by ext; simp, map_mul' := fun _ _ => by ext; simp [mul_assoc], map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp [add_mul]
    commutes' := fun c => by ext x; show algebraMap K A c * x = ((algebraMap K (End E A)) c) x; rw [IsScalarTower.algebraMap_apply K E (End E A)]; change algebraMap K A c * x = x * f (algebraMap K E c); rw [f.commutes, Algebra.commutes] }
 let ΨK : E ⊗[K] A →ₐ[K] End E A := lift fL fR fun e a => by ext x; show (a * x) * f e = a * (x * f e); rw [mul_assoc]
 let Ψ : E ⊗[K] A →ₐ[E] End E A :=
  { ΨK with
    commutes' := fun e => by have h1 : ΨK (e ⊗ₜ[K] (1 : A)) = fL e * fR 1 := lift_tmul fL fR _ e 1; show ΨK (e ⊗ₜ[K] (1 : A)) = algebraMap E (End E A) e; rw [h1, map_one, mul_one]; rfl }
 have := simpTR K A E
 have : Nontrivial (End E A) := ⟨⟨0, 1, fun h => by simpa using congr_fun h (1 : A)⟩⟩
 have hi : Function.Injective Ψ := RingHom.injective Ψ.toRingHom
 have hEAd : finrank E (E ⊗[K] A) = finrank E (End E A) := by let b := Free.chooseBasis K A; rw [finrank_eq_card_basis (basis E b), ← finrank_eq_card_basis b, hA, finrank_linearMap, hAEd]; ring
 exact ⟨(AlgEquiv.ofBijective Ψ ⟨hi, (injective_iff_surjective_of_finrank_eq_finrank (f := Ψ.toLinearMap) hEAd).mp hi⟩).trans (LinearMap.toMatrixAlgEquiv (finBasisOfFinrankEq E A hAEd))⟩
end PartB
section PartC
open Polynomial
open Algebra (smul_def)
open IsDiscreteValuationRing (exists_irreducible)
open AdjoinRoot (powerBasis powerBasis_dim powerBasis_gen)
open AlgEquiv (mul_apply one_apply)
theorem forward_direction (p : ℕ) [Fact p.Prime] (R K A : Type) [CommRing R] [IsDomain R]
 [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
 [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p] [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
 (m : ℕ) (hdim : finrank K A = (p ^ m) ^ 2)
 (h : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
   IsTotallyRamifiedMaximal R K A L ∧ IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L)) :
 ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
   IsTotallyRamifiedMaximal R K A L ∧ IsPurelyInseparable K L := by
 let : NontriviallyNormedField K := nf R K
 have := dvrNorm_completeSpace R K; have := dvrU R K; have : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
 by_cases hm0 : m = 0
 · subst hm0
   refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ⟨⟨Algebra.ofId K A⟩, inferInstance, by simp [hdim], fun x hx => ?_⟩, isPurelyInseparable_self K⟩
   obtain ⟨a, ha⟩ := (dvrLe1 R K x).mp (by rw [intIffSN R K x] at hx; change spectralNorm K K x ≤ 1 at hx; rwa [show x = algebraMap K K x from rfl, spectralNorm_extends] at hx)
   exact ⟨a, Or.inl (sub_eq_zero.mpr ha.symm)⟩
 obtain ⟨L, _, _, _, _, ⟨⟨f⟩, _, hLdim, hLtr⟩, _, _⟩ := h
 let N := p ^ m; let iA := algebraMap K A
 have hdegL : finrank K L = N := (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp (hLdim.trans hdim)
 have hpmp : 0 < N := pow_pos (Fact.out : p.Prime).pos m
 obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
 have hordσ : orderOf σ = N := by have ht : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun x _ => hσ x; rw [← hdegL, ← IsGalois.card_aut_eq_finrank, ← Subgroup.card_top, ← ht, Nat.card_zpowers]
 obtain ⟨y, hy⟩ := skolemNoether K A L f (f.comp σ.toAlgHom)
 have hyc : ∀ x : L, (y : A) * f x = f (σ x) * (y : A) := fun x => by have hx := hy x; simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hx; simpa [mul_assoc] using congrArg (· * (y : A)) hx.symm
 have hypc : ∀ (k : ℕ) (x : L), (y : A) ^ k * f x = f ((σ ^ k) x) * (y : A) ^ k := fun k => by
  induction k with | zero => intro _; simp | succ k ih => intro x; rw [pow_succ', mul_assoc, ih x, ← mul_assoc, hyc _, mul_assoc, ← pow_succ']; congr 2; rw [pow_succ', mul_apply]
 have hσpm : σ ^ N = 1 := by rw [← hordσ, pow_orderOf_eq_one]
 obtain ⟨b₀, hb₀⟩ := centralizer_eq_self_of_maximal_subfield K A L f hLdim ((y : A) ^ N) (fun x => by have h1 := hypc N x; rw [hσpm, one_apply] at h1; exact h1.symm)
 have hb0σ : σ b₀ = b₀ := RingHom.injective f.toRingHom <| by have h3 : f (σ b₀) * (y : A) = f b₀ * (y : A) := (hyc b₀).symm.trans (by rw [hb₀, ← pow_succ', ← pow_succ]); simpa [mul_assoc] using congrArg (· * (↑y⁻¹ : A)) h3
 have hb0f : ∀ τ : L ≃ₐ[K] L, τ b₀ = b₀ := fun τ => by
  obtain ⟨n, rfl⟩ := hσ τ; change (σ ^ n) b₀ = b₀
  induction n using Int.induction_on with | zero => simp | succ _ ih => rw [zpow_add_one, mul_apply, hb0σ, ih] | pred _ ih => rw [zpow_sub_one, mul_apply, show σ⁻¹ b₀ = b₀ from σ.injective (by simp [hb0σ]), ih]
 obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp (by rw [← IsGalois.fixedField_top (F := K) (E := L), IntermediateField.mem_fixedField_iff]; exact fun τ _ => hb0f τ : b₀ ∈ (⊥ : IntermediateField K L))
 have hypm : (y : A) ^ N = iA b := by rw [← hb₀, ← hb, f.commutes]
 have hb0 : b ≠ 0 := fun h0 => not_isUnit_zero (by have hu := y.isUnit.pow N; rwa [hypm, h0, map_zero] at hu)
 obtain ⟨π, hπ⟩ := exists_irreducible R; have hπn : ‖algebraMap R K π‖ = (2 : ℝ)⁻¹ := dvrNF_unif R K hπ
 obtain ⟨kb, hkb⟩ := dvrNorm_eq_zpow R K hb0; change ‖b‖ = (2 : ℝ) ^ kb at hkb
 have hex : ∃ (z : A) (b' : K) (k' : ℤ), b' ≠ 0 ∧ z ^ N = iA b' ∧ ‖b'‖ = (2 : ℝ) ^ k' ∧ ¬ ((p : ℤ) ∣ k') := by
  by_cases hdiv : (p : ℤ) ∣ kb
  · obtain ⟨u, _, huv⟩ := exUnifTR R K hLtr hπ; rw [hdegL] at huv; let z : A := f u * (y : A)
    have hzp : ∀ j : ℕ, z ^ j = f (∏ i ∈ range j, (σ ^ i) u) * (y : A) ^ j := fun j => by
     induction j with | zero => simp | succ j ih => rw [pow_succ, ih, mul_assoc, ← mul_assoc ((y : A) ^ j) (f u) (y : A), hypc j u, mul_assoc, ← mul_assoc (f _) (f _), ← map_mul, ← prod_range_succ, ← pow_succ]
    have hpn : ∏ i ∈ range N, (σ ^ i) u = algebraMap K L (Algebra.norm K u) := by
     rw [Algebra.norm_eq_prod_automorphisms K u]
     refine prod_bij (fun i _ => σ ^ i) (fun _ _ => mem_univ _) (fun _ h1 _ h2 e => pow_injOn_Iio_orderOf (hordσ ▸ mem_range.mp h1) (hordσ ▸ mem_range.mp h2) e) (fun τ _ => ?_) (fun _ _ => rfl)
     obtain ⟨t, rfl⟩ := hσ τ; let M : ℤ := (N : ℕ); have hz : (0 : ℤ) < M := Nat.cast_pos.mpr hpmp
     let r : ℕ := (t % M).toNat; have h1 := Int.emod_nonneg t hz.ne'; have h2 := Int.emod_lt_of_pos t hz
     refine ⟨r, mem_range.mpr (by omega), ?_⟩
     dsimp only; rw [show t = M * (t / M) + (r : ℤ) by rw [Int.toNat_of_nonneg h1]; exact (Int.mul_ediv_add_emod t M).symm, zpow_add, zpow_mul, zpow_natCast, hσpm, one_zpow, one_mul, zpow_natCast]
    let b' : K := Algebra.norm K u * b
    have hnu : ‖Algebra.norm K u‖ = (2 : ℝ)⁻¹ := by change @norm K (nf R K).toNorm (Algebra.norm K u) = (2 : ℝ)⁻¹; rw [← snPowNorm R K u, hdegL, huv, hπn]
    have hb'n : ‖b'‖ = (2 : ℝ) ^ (kb - 1) := by rw [norm_mul, hnu, hkb, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]; congr 1; ring
    have hb'0 : b' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hb'n; linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (kb - 1))]
    have hnd : ¬ ((p : ℤ) ∣ (kb - 1)) := fun h1 => (Fact.out : p.Prime).not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hdiv h1 : (p : ℤ) ∣ (1 : ℤ)))
    exact ⟨z, b', kb - 1, hb'0, by rw [hzp N, hpn, hypm, f.commutes, ← map_mul], hb'n, hnd⟩
  · exact ⟨(y : A), b, kb, hb0, hypm, hkb, hdiv⟩
 obtain ⟨z, b', k', hb'0, hzpm, hb'n, hk'nd⟩ := hex
 let P : K[X] := X ^ N - C b'; have hPm : P.Monic := monic_X_pow_sub_C b' hpmp.ne'; have hPd : P.natDegree = N := natDegree_X_pow_sub_C
 obtain ⟨Q, hQirr, hQdvd⟩ := WfDvdMonoid.exists_irreducible_factor (fun hu => hpmp.ne' (hPd ▸ natDegree_eq_zero_of_isUnit hu)) hPm.ne_zero
 let : Fact (Irreducible Q) := ⟨hQirr⟩; let E : Type := AdjoinRoot Q; let θ : E := AdjoinRoot.root Q; let iE := algebraMap K E
 have hEf := Module.Finite.of_basis (powerBasis hQirr.ne_zero).basis
 have hEd : finrank K E = Q.natDegree := by simpa [powerBasis_dim] using (powerBasis hQirr.ne_zero).finrank
 have hEle : finrank K E ≤ N := by rw [hEd, ← hPd]; exact natDegree_le_of_dvd hQdvd hPm.ne_zero
 have hθr : θ ^ N = iE b' := by
  obtain ⟨R', hR'⟩ := hQdvd
  have hP0 : aeval θ P = 0 := by rw [hR', map_mul, (AdjoinRoot.aeval_eq Q).trans AdjoinRoot.mk_self, zero_mul]
  simpa [P, iE, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using hP0
 have hθ0 : θ ≠ 0 := fun h0 => hb'0 (iE.injective (by rw [h0, zero_pow hpmp.ne'] at hθr; simpa using hθr.symm))
 let : NormedField E := spectralNorm.normedField K E
 have hθv : ‖θ‖ ^ N = (2 : ℝ) ^ k' := by rw [← norm_pow, hθr]; exact (spectralNorm_extends b').trans hb'n
 have hNnd : ¬ p ∣ k'.natAbs := fun hd => hk'nd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
 have hEtr : finrank K E = N ∧ TotallyRamified R E := by
  by_cases hk0 : k' ≤ 0
  · exact finrank_and_totallyRamified_of_coprime_val R K (L := E) hEle hNnd hθ0 hπ (by change ‖θ‖ ^ N = ‖algebraMap R K π‖ ^ k'.natAbs; rw [hθv, hπn, inv_pow, ← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos hk0, neg_neg])
  · push Not at hk0; exact finrank_and_totallyRamified_of_coprime_val R K (L := E) hEle hNnd (inv_ne_zero hθ0) hπ (by change ‖θ⁻¹‖ ^ N = ‖algebraMap R K π‖ ^ k'.natAbs; rw [norm_inv, inv_pow, hθv, ← zpow_neg, hπn, inv_pow, ← zpow_natCast, ← zpow_neg, Int.natAbs_of_nonneg hk0.le])
 have hzQ : aeval z Q = 0 := by
  obtain ⟨R', hR'⟩ := hQdvd; have hR'0 := right_ne_zero_of_mul (hR' ▸ hPm.ne_zero)
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (show R'.natDegree = 0 by have h := natDegree_mul hQirr.ne_zero hR'0; rw [← hR', ← hEd, hEtr.1, hPd] at h; omega)
  have hc0 : c ≠ 0 := fun h0 => hR'0 (by rw [← hc, h0, map_zero])
  have hP0 : aeval z P = 0 := by simp [P, iA, map_sub, map_pow, aeval_X, aeval_C, hzpm]
  rw [hR', ← hc, map_mul, aeval_C] at hP0; simpa [iA, mul_assoc, ← map_mul, mul_inv_cancel₀ hc0] using congrArg (· * iA c⁻¹) hP0
 let emb : E →ₐ[K] A :=
  { Ideal.Quotient.lift (Ideal.span {Q}) (aeval z).toRingHom (fun q hq => by obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq; change aeval z (Q * r) = 0; rw [map_mul, hzQ, zero_mul]) with
    commutes' := fun c => by change Ideal.Quotient.lift (Ideal.span {Q}) (aeval z).toRingHom _ (Ideal.Quotient.mk (Ideal.span {Q}) (C c)) = iA c; rw [Ideal.Quotient.lift_mk]; exact aeval_C z c }
 have hEpi : IsPurelyInseparable K E := by
  have := charP_of_injective_algebraMap iE.injective p; have : ExpChar E p := ExpChar.prime (Fact.out : p.Prime)
  rw [isPurelyInseparable_iff_pow_mem K p]; intro w; refine ⟨m, ?_⟩; let pb := powerBasis hQirr.ne_zero
  rw [show w = ∑ i : Fin pb.dim, pb.basis.repr w i • θ ^ (i : ℕ) by simpa [pb, powerBasis_gen] using (pb.basis.sum_repr w).symm, sum_pow_char_pow (R := E) p m]
  have ht : ∀ i : Fin pb.dim, (pb.basis.repr w i • θ ^ (i : ℕ)) ^ (p ^ m) = iE ((pb.basis.repr w i) ^ (p ^ m) * b' ^ (i : ℕ)) := fun i => by
   rw [smul_def, mul_pow, ← map_pow iE, ← pow_mul, mul_comm (i : ℕ) (p ^ m), pow_mul, hθr, ← map_pow iE, ← map_mul]
  simp_rw [ht, ← map_sum]; exact ⟨_, rfl⟩
 exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ⟨⟨emb⟩, hEf, by rw [hEtr.1, hdim], hEtr.2⟩, hEpi⟩
end PartC
end Palgebra.Mod1

namespace Palgebra.Mod2
open MvPolynomial Polynomial Finset
open TruncatedWittVector (coeff_out coeff_mk zmodEquivTrunc coeff_zero card_zmod commutes_symm')
open WittVector (verschiebung verschiebung_coeff_zero verschiebung_coeff_succ peval)
open Submodule (subset_span span_induction)
private abbrev TWV := TruncatedWittVector
private abbrev MvP := MvPolynomial
private abbrev AC := AlgebraicClosure
private abbrev LS := LaurentSeries
private abbrev IFd := IntermediateField
private abbrev WV := WittVector
private abbrev HS := HahnSeries
private abbrev PS := PowerSeries
private abbrev FD := FiniteDimensional
private abbrev NNF := NontriviallyNormedField
private abbrev IUD := IsUltrametricDist
private abbrev iSub := IntermediateField.subset_adjoin
private abbrev mTA {α : Type*} := Multiplicative.toAdd (α := α)
private abbrev wMk := TruncatedWittVector.mk
private abbrev fInj {α β : Sort*} (f : α → β) := Function.Injective f
private abbrev eZ {p : ℕ} {R : Type*} [NonAssocSemiring R] (f g : ZMod p →+* R) : f = g := RingHom.ext_zmod f g
private abbrev sNN {K L : Type*} [NormedField K] [Field L] [Algebra K L] (x : L) := spectralNorm_nonneg (K := K) x
private abbrev aIA {K L : Type*} [CommRing K] [Ring L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) := Algebra.IsAlgebraic.isAlgebraic (R := K) x
private abbrev aII {K L : Type*} [CommRing K] [Ring L] [Algebra K L] [Algebra.IsIntegral K L] (x : L) := Algebra.IsIntegral.isIntegral (R := K) x
private abbrev zc (p : ℕ) (R : Type*) [Ring R] [CharP R p] := ZMod.castHom (dvd_refl p) R
private abbrev twE {p m : ℕ} {R : Type*} {x y : TWV p m R} (h : ∀ i, x.coeff i = y.coeff i) : x = y := TruncatedWittVector.ext h
private abbrev twCT {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {m n : ℕ} (h : n ≤ m) (i : Fin n) (x : TWV p m R) := TruncatedWittVector.coeff_truncate h i x
private abbrev nSN {K L : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x y : L) := isNonarchimedean_spectralNorm (K := K) x y
private abbrev iAF {F E : Type*} [Field F] [Field E] [Algebra F E] {x : E} (hx : IsIntegral F x) := IntermediateField.adjoin.finrank hx
private abbrev sNe {K L : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : K) := spectralNorm_extends (L := L) x
private abbrev sN0 {K L : Type*} [NormedField K] [Field L] [Algebra K L] := spectralNorm_zero (K := K) (L := L)
private abbrev sN1 {K L : Type*} [NormedField K] [Field L] [Algebra K L] := spectralNorm_one (K := K) (L := L)
private abbrev sNn {K L : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] {x : L} (hx : IsAlgebraic K x) := spectralNorm_neg hx
private abbrev aCS {S M ι : Type*} [AddCommMonoid M] [SetLike S M] [AddSubmonoidClass S M] {s : S} (f : ι → s) (t : Finset ι) := AddSubmonoidClass.coe_finsetSum f t
section TruncatedWitt
variable (p m : ℕ) [hp : Fact p.Prime]
noncomputable def wittMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    TWV p m R →+* TWV p m S :=
  RingHom.liftOfRightInverse (WittVector.truncate m) TruncatedWittVector.out
    TruncatedWittVector.truncateFun_out
    ⟨(WittVector.truncate m).comp (WittVector.map f), by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, hx i hi, map_zero]⟩
@[simp]
theorem wM_tr {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : WV p R) :
    wittMap p m f (WittVector.truncate m x) = WittVector.truncate m (WittVector.map f x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
@[simp]
theorem wittMap_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : TWV p m R) (i : Fin m) : (wittMap p m f x).coeff i = f (x.coeff i) := by
 obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p m R x; rw [wM_tr, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.coeff_truncate]
theorem wM_ca {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T) (f : R →+* S) (x : TWV p m R) : wittMap p m g (wittMap p m f x) = wittMap p m (g.comp f) x := by
 ext i; simp [wittMap_coeff]
theorem wM_ij {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} (hf : fInj f) : fInj (wittMap p m f) := by
 intro x y h; ext i; have hi := congr_arg (fun z : TWV p m S => z.coeff i) h; simp only [wittMap_coeff] at hi; exact hf hi
theorem wM_t {n : ℕ} (h : m ≤ n) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : TWV p n R) : TruncatedWittVector.truncate h (wittMap p n f x) = wittMap p m f (TruncatedWittVector.truncate h x) := by
 ext i; simp [wittMap_coeff]
noncomputable def wittFrob (R : Type*) [CommRing R] [CharP R p] :
    TWV p m R →+* TWV p m R :=
  wittMap p m (frobenius R p)
@[simp]
theorem wittFrob_coeff (R : Type*) [CommRing R] [CharP R p] (x : TWV p m R) (i : Fin m) : (wittFrob p m R x).coeff i = (x.coeff i) ^ p := by
 rw [wittFrob, wittMap_coeff, frobenius_def]
theorem wittMap_wittFrob {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p] (f : R →+* S) (x : TWV p m R) : wittMap p m f (wittFrob p m R x) = wittFrob p m S (wittMap p m f x) := by
 ext i; simp [wittFrob_coeff, wittMap_coeff]
@[simp]
theorem wF_z (a : TWV p m (ZMod p)) : wittFrob p m (ZMod p) a = a := by
 ext i; rw [wittFrob_coeff, ZMod.pow_card]
theorem wF_t {n : ℕ} (h : m ≤ n) (R : Type*) [CommRing R] [CharP R p] (x : TWV p n R) : TruncatedWittVector.truncate h (wittFrob p n R x) = wittFrob p m R (TruncatedWittVector.truncate h x) := by
 ext i; simp [wittFrob_coeff]
noncomputable def wittV (R : Type*) [CommRing R] :
    TWV p m R →+ TWV p (m + 1) R where
  toFun x := WittVector.truncate (m + 1) (verschiebung x.out)
  map_zero' := by
    ext i
    rw [WittVector.coeff_truncate, coeff_zero]
    cases i using Fin.cases with
    | zero => exact verschiebung_coeff_zero _
    | succ j =>
      rw [Fin.val_succ, verschiebung_coeff_succ, coeff_out,
        coeff_zero]
  map_add' x y := by
    ext i
    rw [WittVector.coeff_truncate]
    have hadd : (WittVector.truncate (m + 1) (verschiebung x.out) +
        WittVector.truncate (m + 1) (verschiebung y.out)).coeff i =
        (verschiebung x.out + verschiebung y.out).coeff i := by
      rw [← map_add, WittVector.coeff_truncate]
    rw [hadd, ← map_add]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero, verschiebung_coeff_zero, verschiebung_coeff_zero]
    | succ j =>
      rw [Fin.val_succ, verschiebung_coeff_succ, verschiebung_coeff_succ,
        coeff_out]
      change (WittVector.truncate m (x.out + y.out)).coeff j = (x.out + y.out).coeff j
      rw [WittVector.coeff_truncate]
@[simp]
theorem wittV_coeff_zero (R : Type*) [CommRing R] (x : TWV p m R) : (wittV p m R x).coeff 0 = 0 := by
 change (WittVector.truncate (m + 1) (verschiebung x.out)).coeff 0 = 0; rw [WittVector.coeff_truncate, Fin.val_zero, verschiebung_coeff_zero]
@[simp]
theorem wittV_coeff_succ (R : Type*) [CommRing R] (x : TWV p m R) (i : Fin m) : (wittV p m R x).coeff i.succ = x.coeff i := by
 change (WittVector.truncate (m + 1) (verschiebung x.out)).coeff i.succ = x.coeff i; rw [WittVector.coeff_truncate, Fin.val_succ, verschiebung_coeff_succ, coeff_out]
theorem wittMap_wittV {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : TWV p m R) : wittMap p (m + 1) f (wittV p m R x) = wittV p m S (wittMap p m f x) := by
 ext i
 cases i using Fin.cases with
 | zero => simp [wittMap_coeff, wittV_coeff_zero]
 | succ j => simp [wittMap_coeff, wittV_coeff_succ]
theorem wittFrob_wittV (R : Type*) [CommRing R] [CharP R p] (x : TWV p m R) :
    wittFrob p (m + 1) R (wittV p m R x) = wittV p m R (wittFrob p m R x) :=
  wittMap_wittV p m (frobenius R p) x
theorem wittV_one_charP (R : Type*) [CommRing R] [CharP R p] : wittV p m R 1 = (p : TWV p (m + 1) R) := by
 ext i; have q0 : (p : TWV p (m + 1) R) = WittVector.truncate (m + 1) (p : WV p R) := (by rw [map_natCast]); rw [q0, WittVector.coeff_truncate, WittVector.coeff_p]
 cases i using Fin.cases with
 | zero => simp [wittV_coeff_zero]
 | succ j =>
  rw [wittV_coeff_succ, Fin.val_succ]
  by_cases hj : j.val = 0
  · have hj1 : j.val + 1 = 1 := by omega
    simp only [hj1, ↓reduceIte]; change (WittVector.truncate m (1 : WV p R)).coeff j = 1; rw [WittVector.coeff_truncate, hj, WittVector.one_coeff_zero]
  · have hne : j.val + 1 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]; change (WittVector.truncate m (1 : WV p R)).coeff j = 0; rw [WittVector.coeff_truncate, WittVector.one_coeff_eq_of_pos _ _ _ (Nat.pos_of_ne_zero hj)]
noncomputable def wittTeich (R : Type*) [CommRing R] (a : R) : TWV p m R :=
  WittVector.truncate m (WittVector.teichmuller p a)
@[simp]
theorem wittTeich_coeff_zero (R : Type*) [CommRing R] (hm : 0 < m) (a : R) : (wittTeich p m R a).coeff ⟨0, hm⟩ = a := by
 rw [wittTeich, WittVector.coeff_truncate, WittVector.teichmuller_coeff_zero]
@[simp]
theorem wittTeich_coeff_pos (R : Type*) [CommRing R] (a : R) (i : Fin m) (hi : 0 < i.val) : (wittTeich p m R a).coeff i = 0 := by
 rw [wittTeich, WittVector.coeff_truncate, WittVector.teichmuller_coeff_pos p a i.val hi]
theorem wittTeich_mul (R : Type*) [CommRing R] (a b : R) : wittTeich p m R (a * b) = wittTeich p m R a * wittTeich p m R b := by
 rw [wittTeich, map_mul, map_mul, wittTeich, wittTeich]
theorem wittMap_wittTeich {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) : wittMap p m f (wittTeich p m R a) = wittTeich p m S (f a) := by
 rw [wittTeich, wM_tr, WittVector.map_teichmuller, wittTeich]
theorem pp_zm {K : Type*} [Field K] [CharP K p] (x : K) : x ^ p = x ↔ ∃ c : ZMod p, zc p K c = x := by
 classical
 refine ⟨fun hx => ?_, fun ⟨c, hc⟩ => by rw [← hc, ← map_pow, ZMod.pow_card]⟩; let f : ZMod p → K := zc p K; let P : K[X] := Polynomial.X ^ p - Polynomial.X; have hlt : (Polynomial.X : K[X]).natDegree < (Polynomial.X ^ p : K[X]).natDegree := (by rw [natDegree_X, natDegree_X_pow]; exact hp.out.one_lt); have hdeg : P.natDegree = p := (by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]); have q0 : P ≠ 0 := fun h0 => hp.out.ne_zero (by rw [← hdeg, h0, Polynomial.natDegree_zero]); let S : Finset K := univ.image f
 have hle : S.val ≤ P.roots := (Multiset.le_iff_subset S.nodup).mpr fun y hy => by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy; rw [Polynomial.mem_roots q0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]; dsimp only [f]; rw [← map_pow, ZMod.pow_card, sub_self]
 have heq : S.val = P.roots := Multiset.eq_of_le_of_card_le hle (by
  have h1 := (Polynomial.card_roots' P).trans_eq hdeg; have h2 : S.card = p := (by rw [Finset.card_image_of_injective _ (RingHom.injective (zc p K)), card_univ, ZMod.card]); rw [Finset.card_def] at h2; omega)
 have hx_r : x ∈ P.roots := (Polynomial.mem_roots q0).mpr (by simp [P, hx]); rw [← heq] at hx_r; have hx_S : x ∈ S := hx_r; obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx_S; exact ⟨c, rfl⟩
theorem wittFrob_eq_self_iff {K : Type*} [Field K] [CharP K p] (x : TruncatedWittVector p m K) : wittFrob p m K x = x ↔ ∃ a : TruncatedWittVector p m (ZMod p), wittMap p m (ZMod.castHom (dvd_refl p) K) a = x := by
 constructor
 · intro hx; have q0 : ∀ i : Fin m, ∃ c : ZMod p, zc p K c = x.coeff i := (by intro i; rw [← pp_zm p]; have hi := congr_arg (fun z : TWV p m K => z.coeff i) hx; simpa [wittFrob_coeff] using hi); choose c hc using q0; refine ⟨wMk p c, ?_⟩; ext i; rw [wittMap_coeff, coeff_mk]; exact hc i
 · rintro ⟨a, rfl⟩; rw [← wittMap_wittFrob, wF_z]
noncomputable def wAP (n : ℕ) : MvP (Fin 2 × ℕ) ℤ :=
  WittVector.wittAdd p n - MvPolynomial.X (0, n) - MvPolynomial.X (1, n)
noncomputable def wSP (n : ℕ) : MvP (Fin 2 × ℕ) ℤ :=
  WittVector.wittSub p n - MvPolynomial.X (0, n) + MvPolynomial.X (1, n)
omit hp in
private theorem rWP_t (b : Fin 2) (n : ℕ) : MvPolynomial.rename (fun i : ℕ => (b, i)) (wittPolynomial p ℚ n) - MvPolynomial.C ((p : ℚ) ^ n) * MvPolynomial.X (b, n) = ∑ i ∈ range n, MvPolynomial.C ((p : ℚ) ^ i) * MvPolynomial.X (b, i) ^ p ^ (n - i) := by
 rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, sum_range_succ]; simp only [map_mul, rename_C, map_pow, rename_X, Nat.sub_self, pow_zero, pow_one, map_pow]; rw [add_sub_cancel_right]
private theorem wBP_v (s : ℤ) (n : ℕ) : (wittStructureInt p (MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1 : MvP (Fin 2) ℤ) n - MvPolynomial.X (0, n) - MvPolynomial.C s * MvPolynomial.X (1, n)).vars ⊆ univ ×ˢ range n := by
 have hinj : fInj (Int.castRingHom ℚ) := Int.cast_injective; rw [← vars_map_of_injective _ hinj]; let S0 : MvP (Fin 2 × ℕ) ℚ := ∑ i ∈ range n, MvPolynomial.C ((p : ℚ) ^ i) * MvPolynomial.X ((0 : Fin 2), i) ^ p ^ (n - i); let S1 : MvP (Fin 2 × ℕ) ℚ := ∑ i ∈ range n, MvPolynomial.C ((p : ℚ) ^ i) * MvPolynomial.X ((1 : Fin 2), i) ^ p ^ (n - i); let φQ : MvP (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.C (s : ℚ) * MvPolynomial.X 1; let SW : MvP (Fin 2 × ℕ) ℚ := ∑ i ∈ range n, MvPolynomial.C ((p : ℚ) ^ i) * wittStructureRat p φQ i ^ p ^ (n - i)
 have hmap : MvPolynomial.map (Int.castRingHom ℚ) (wittStructureInt p (MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1 : MvP (Fin 2) ℤ) n - MvPolynomial.X (0, n) - MvPolynomial.C s * MvPolynomial.X (1, n)) = MvPolynomial.C (1 / (p : ℚ) ^ n) * (S0 + MvPolynomial.C (s : ℚ) * S1 - SW) := by
  rw [map_sub, map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.map_X, map_wittStructureInt,
   show MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1 : MvP (Fin 2) ℤ) = φQ from by simp [φQ], wittStructureRat_rec]
  simp only [φQ, map_add, map_mul, bind₁_C_right, bind₁_X_right]; rw [eq_add_of_sub_eq (rWP_t p 0 n), eq_add_of_sub_eq (rWP_t p 1 n)]; have hmul : (MvPolynomial.C (1 / (p : ℚ) ^ n) : MvP (Fin 2 × ℕ) ℚ) * MvPolynomial.C ((p : ℚ) ^ n) = 1 := (by rw [← map_mul, one_div_mul_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), map_one])
  have hrew : MvPolynomial.C (1 / (p : ℚ) ^ n) * ((S0 + MvPolynomial.C ((p : ℚ) ^ n) * MvPolynomial.X (0, n)) + MvPolynomial.C (s : ℚ) * (S1 + MvPolynomial.C ((p : ℚ) ^ n) * MvPolynomial.X (1, n)) - SW) - MvPolynomial.X (0, n) - MvPolynomial.C (s : ℚ) * MvPolynomial.X (1, n) = MvPolynomial.C (1 / (p : ℚ) ^ n) * (S0 + MvPolynomial.C (s : ℚ) * S1 - SW) + (MvPolynomial.C (1 / (p : ℚ) ^ n) * MvPolynomial.C ((p : ℚ) ^ n)) * MvPolynomial.X (0, n) + (MvPolynomial.C (1 / (p : ℚ) ^ n) * MvPolynomial.C ((p : ℚ) ^ n)) * (MvPolynomial.C (s : ℚ) * MvPolynomial.X (1, n)) - MvPolynomial.X (0, n) - MvPolynomial.C (s : ℚ) * MvPolynomial.X (1, n) := (by ring); dsimp only [S0, S1, SW, φQ] at hrew ⊢; simp only [Int.coe_castRingHom]; rw [hrew, hmul]; ring
 rw [hmap]; intro v hv; have hv1 := vars_mul _ _ hv; rw [vars_C, empty_union, sub_eq_add_neg] at hv1; have hv2 := vars_add_subset _ _ hv1; rw [vars_neg] at hv2
 have hSb : ∀ (b : Fin 2), v ∈ (∑ i ∈ range n, MvPolynomial.C ((p : ℚ) ^ i) * MvPolynomial.X (b, i) ^ p ^ (n - i)).vars → v ∈ univ ×ˢ range n := fun b hvb => by
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp (vars_sum_subset _ _ hvb); have h6 := vars_mul _ _ hvi; rw [vars_C, empty_union] at h6; have h7 := vars_pow _ _ h6; rw [vars_X, mem_singleton] at h7; rw [h7]; exact mem_product.mpr ⟨mem_univ _, hi⟩
 rcases mem_union.mp hv2 with hv3 | hv3
 · rcases mem_union.mp (vars_add_subset _ _ hv3) with hv5 | hv5
   · exact hSb 0 hv5
   · have h5 := vars_mul _ _ hv5; rw [vars_C, empty_union] at h5; exact hSb 1 h5
 · obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp (vars_sum_subset _ _ hv3); have h6 := vars_mul _ _ hvi; rw [vars_C, empty_union] at h6; have h8 := wittStructureRat_vars p _ i (vars_pow _ _ h6); rw [mem_product] at h8 ⊢; rw [mem_range] at hi h8 ⊢; exact ⟨mem_univ _, by omega⟩
theorem wAP_v (n : ℕ) : (wAP p n).vars ⊆ univ ×ˢ range n := by
 simpa only [wAP, WittVector.wittAdd, map_one, one_mul] using wBP_v p 1 n
theorem wSP_v (n : ℕ) : (wSP p n).vars ⊆ univ ×ˢ range n := by
 have h := wBP_v p (-1) n; have h1 : (MvPolynomial.X 0 + MvPolynomial.C (-1 : ℤ) * MvPolynomial.X 1 : MvP (Fin 2) ℤ) = MvPolynomial.X 0 - MvPolynomial.X 1 := (by simp [sub_eq_add_neg]); have h2 : (WittVector.wittSub p n - MvPolynomial.X (0, n) - MvPolynomial.C (-1 : ℤ) * MvPolynomial.X (1, n)) = wSP p n := (by simp [wSP, sub_eq_add_neg]); rw [h1, ← WittVector.wittSub, h2] at h; exact h
theorem wAdd_c {R : Type*} [CommRing R] (x y : TWV p m R) (i : Fin m) : (x + y).coeff i = x.coeff i + y.coeff i + peval (wAP p i.val) ![x.out.coeff, y.out.coeff] := by
 have h1 : (x + y).coeff i = (x.out + y.out).coeff i.val := (by change (WittVector.truncateFun m (x.out + y.out)).coeff i = _; rw [WittVector.coeff_truncateFun]); rw [h1, WittVector.add_coeff]; simp only [peval, wAP, map_sub, MvPolynomial.aeval_X, Function.uncurry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_out]; ring
theorem wSub_c {R : Type*} [CommRing R] (x y : TWV p m R) (i : Fin m) : (x - y).coeff i = x.coeff i - y.coeff i + peval (wSP p i.val) ![x.out.coeff, y.out.coeff] := by
 have h1 : (x - y).coeff i = (x.out - y.out).coeff i.val := (by change (WittVector.truncateFun m (x.out - y.out)).coeff i = _; rw [WittVector.coeff_truncateFun]); rw [h1, WittVector.sub_coeff]; simp only [peval, wSP, map_add, map_sub, MvPolynomial.aeval_X, Function.uncurry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_out]; ring
theorem wAdd_cg {R : Type*} [CommRing R] {x₁ x₂ y₁ y₂ : TWV p m R} {i : Fin m} (hx : ∀ j : Fin m, j < i → x₁.coeff j = x₂.coeff j) (hy : ∀ j : Fin m, j < i → y₁.coeff j = y₂.coeff j) : peval (wAP p i.val) ![x₁.out.coeff, y₁.out.coeff] = peval (wAP p i.val) ![x₂.out.coeff, y₂.out.coeff] := by
 simp only [peval, MvPolynomial.aeval_eq_eval₂Hom]; apply eval₂Hom_congr' rfl _ rfl; rintro ⟨b, k⟩ hbk -; have hmem := wAP_v p i.val hbk; rw [mem_product, mem_range] at hmem; have q0 : k < m := lt_trans hmem.2 i.isLt; fin_cases b
 · change x₁.out.coeff (⟨k, q0⟩ : Fin m).val = x₂.out.coeff (⟨k, q0⟩ : Fin m).val; rw [coeff_out, coeff_out]; exact hx ⟨k, q0⟩ (Fin.mk_lt_mk.mpr hmem.2)
 · change y₁.out.coeff (⟨k, q0⟩ : Fin m).val = y₂.out.coeff (⟨k, q0⟩ : Fin m).val; rw [coeff_out, coeff_out]; exact hy ⟨k, q0⟩ (Fin.mk_lt_mk.mpr hmem.2)
theorem wSub_cg {R : Type*} [CommRing R] {x₁ x₂ y₁ y₂ : TWV p m R} {i : Fin m} (hx : ∀ j : Fin m, j < i → x₁.coeff j = x₂.coeff j) (hy : ∀ j : Fin m, j < i → y₁.coeff j = y₂.coeff j) : peval (wSP p i.val) ![x₁.out.coeff, y₁.out.coeff] = peval (wSP p i.val) ![x₂.out.coeff, y₂.out.coeff] := by
 simp only [peval, MvPolynomial.aeval_eq_eval₂Hom]; apply eval₂Hom_congr' rfl _ rfl; rintro ⟨b, k⟩ hbk -; have hmem := wSP_v p i.val hbk; rw [mem_product, mem_range] at hmem; have q0 : k < m := lt_trans hmem.2 i.isLt; fin_cases b
 · change x₁.out.coeff (⟨k, q0⟩ : Fin m).val = x₂.out.coeff (⟨k, q0⟩ : Fin m).val; rw [coeff_out, coeff_out]; exact hx ⟨k, q0⟩ (Fin.mk_lt_mk.mpr hmem.2)
 · change y₁.out.coeff (⟨k, q0⟩ : Fin m).val = y₂.out.coeff (⟨k, q0⟩ : Fin m).val; rw [coeff_out, coeff_out]; exact hy ⟨k, q0⟩ (Fin.mk_lt_mk.mpr hmem.2)
def padZero {R : Type*} [Zero R] (x : TWV p m R) :
    TWV p (m + 1) R :=
  wMk p (Fin.snoc (fun i => x.coeff i) 0)
omit hp in
@[simp]
theorem pZ_cs {R : Type*} [Zero R] (x : TWV p m R) (i : Fin m) : (padZero p m x).coeff i.castSucc = x.coeff i := by
 rw [padZero, coeff_mk, Fin.snoc_castSucc]
omit hp in
@[simp]
theorem pZ_l {R : Type*} [Zero R] (x : TWV p m R) : (padZero p m x).coeff (Fin.last m) = 0 := by
 rw [padZero, coeff_mk, Fin.snoc_last]
theorem wittAdd_coeff_last_padZero {R : Type*} [CommRing R] (x y : TWV p (m + 1) R) : (x + y).coeff (Fin.last m) = x.coeff (Fin.last m) + (padZero p m (TruncatedWittVector.truncate (Nat.le_succ m) x) + y).coeff (Fin.last m) := by
 rw [wAdd_c, wAdd_c, pZ_l, zero_add]
 have q0 : peval (wAP p (Fin.last m).val) ![x.out.coeff, y.out.coeff] = peval (wAP p (Fin.last m).val) ![(padZero p m (TruncatedWittVector.truncate (Nat.le_succ m) x)).out.coeff, y.out.coeff] := by
  apply wAdd_cg
  · intro j hj
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ hj).elim
    | cast k =>
     rw [pZ_cs, twCT]; rfl
  · intro j _; rfl
 rw [q0]; ring
theorem wF_sl {R : Type*} [CommRing R] [CharP R p] (x : TWV p (m + 1) R) : (wittFrob p (m + 1) R x - x).coeff (Fin.last m) = (x.coeff (Fin.last m)) ^ p - x.coeff (Fin.last m) + (wittFrob p (m + 1) R (padZero p m (TruncatedWittVector.truncate (Nat.le_succ m) x)) - padZero p m (TruncatedWittVector.truncate (Nat.le_succ m) x)).coeff (Fin.last m) := by
 set x0 := padZero p m (TruncatedWittVector.truncate (Nat.le_succ m) x); rw [wSub_c, wSub_c, wittFrob_coeff, wittFrob_coeff, pZ_l, zero_pow hp.out.ne_zero, sub_self, zero_add]
 have q0 : peval (wSP p (Fin.last m).val) ![(wittFrob p (m + 1) R x).out.coeff, x.out.coeff] = peval (wSP p (Fin.last m).val) ![(wittFrob p (m + 1) R x0).out.coeff, x0.out.coeff] := by
  apply wSub_cg
  · intro j hj
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ hj).elim
    | cast k =>
     rw [wittFrob_coeff, wittFrob_coeff]; simp only [x0, pZ_cs, twCT]; rfl
  · intro j hj
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ hj).elim
    | cast k =>
     simp only [x0, pZ_cs, twCT]; rfl
 rw [q0]
end TruncatedWitt
section ASWExtension
variable (p : ℕ) [hp : Fact p.Prime]
private theorem asw_md {R : Type*} [CommRing R] [Nontrivial R] (c : R) : (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : R[X]).Monic ∧ (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : R[X]).natDegree = p := by
 have hlt : (Polynomial.X + Polynomial.C c : R[X]).natDegree < (Polynomial.X ^ p : R[X]).natDegree := (by rw [natDegree_X_pow]; exact lt_of_le_of_lt ((Polynomial.natDegree_add_le _ _).trans (by simp [natDegree_X, natDegree_C])) hp.out.one_lt); have hP : (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : R[X]) = Polynomial.X ^ p - (Polynomial.X + Polynomial.C c) := (by ring); rw [hP]; exact ⟨(monic_X_pow p).sub_of_left (degree_lt_degree hlt), by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]⟩
theorem ex_asw {K : Type*} [Field K] [CharP K p] (m : ℕ) (ω : TWV p m K) : ∃ x : TWV p m (AC K), wittFrob p m (AC K) x - x = wittMap p m (algebraMap K (AC K)) ω := by
 induction m with
 | zero => exact ⟨0, twE fun i => Fin.elim0 i⟩
 | succ m ih =>
  obtain ⟨x', hx'⟩ := ih (TruncatedWittVector.truncate (Nat.le_succ m) ω); let x0 := padZero p m x'; let c := algebraMap K (AC K) (ω.coeff (Fin.last m)) - (wittFrob p (m + 1) (AC K) x0 - x0).coeff (Fin.last m); obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : Polynomial (AC K)) fun h0 => hp.out.ne_zero ((asw_md p c).2 ▸ natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)); have q0 : r ^ p - r = c := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr); let x := wMk p (Fin.snoc (fun i => x'.coeff i) r)
  have q1 : TruncatedWittVector.truncate (Nat.le_succ m) x = x' := twE fun i => by
   rw [twCT]; change Fin.snoc (α := fun _ => AC K) (fun j => x'.coeff j) r i.castSucc = x'.coeff i; rw [Fin.snoc_castSucc]
  refine ⟨x, twE fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => rw [wF_sl, q1, show x.coeff (Fin.last m) = r from by simp [x], q0]; dsimp [c, x0]; rw [wittMap_coeff]; ring
  | cast j =>
   rw [show (wittFrob p (m + 1) (AC K) x - x).coeff j.castSucc = (TruncatedWittVector.truncate (Nat.le_succ m) (wittFrob p (m + 1) (AC K) x - x)).coeff j from by rw [twCT]; rfl, map_sub, wF_t, q1, hx', wittMap_coeff, twCT, wittMap_coeff]; rfl
omit hp in
private theorem asw_s {E : Type*} [Field E] [CharP E p] (c : E) : (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : E[X]).Separable := by
 rw [Separable, show Polynomial.derivative (Polynomial.X ^ p - Polynomial.X - Polynomial.C c : E[X]) = -1 from by simp [derivative_X_pow, CharP.cast_eq_zero]]; exact ⟨0, -1, by ring⟩
theorem asw_p {K : Type*} [Field K] [CharP K p] (m : ℕ)
    (ω : TWV p m K) (x : TWV p m (AC K))
    (hx : wittFrob p m (AC K) x - x = wittMap p m (algebraMap K (AC K)) ω) :
    let E := IntermediateField.adjoin K (Set.range (fun i : Fin m => x.coeff i))
    FD K E ∧ Module.finrank K E ≤ p ^ m ∧ Algebra.IsSeparable K E := by
 induction m with
 | zero =>
  dsimp only; rw [show IntermediateField.adjoin K (Set.range (fun i : Fin 0 => x.coeff i)) = ⊥ from by rw [Set.range_eq_empty, IntermediateField.adjoin_empty]]; exact ⟨inferInstance, by simp [IntermediateField.finrank_bot], inferInstance⟩
 | succ m ih =>
  let x' := TruncatedWittVector.truncate (Nat.le_succ m) x; let ω' := TruncatedWittVector.truncate (Nat.le_succ m) ω; obtain ⟨hfin', hrank', hsep'⟩ := ih ω' x' (by rw [← wF_t, ← map_sub, hx, wM_t]); let E' := IntermediateField.adjoin K (Set.range fun i : Fin m => x'.coeff i); let E := IntermediateField.adjoin K (Set.range fun i : Fin (m + 1) => x.coeff i); have q0 : E' ≤ E := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact iSub K _ ⟨i.castSucc, by dsimp [x']; rw [twCT]; rfl⟩); let r := x.coeff (Fin.last m)
  have q1 : E = IntermediateField.adjoin K (↑E' ∪ {r}) := le_antisymm (IntermediateField.adjoin_le_iff.mpr (by
   rintro _ ⟨i, rfl⟩; cases i using Fin.lastCases with
   | last => exact iSub K _ (Or.inr rfl)
   | cast j => exact iSub K _ (Or.inl (iSub K _ ⟨j, by dsimp [x']; rw [twCT]; rfl⟩)))) (IntermediateField.adjoin_le_iff.mpr fun y hy => hy.elim (fun h => q0 h) (fun h => h ▸ iSub K _ ⟨Fin.last m, rfl⟩))
  let x0E' : TWV p (m + 1) E' := padZero p m (wMk p fun i => ⟨x'.coeff i, iSub K _ ⟨i, rfl⟩⟩); have q2 : wittMap p (m + 1) E'.val.toRingHom x0E' = padZero p m x' := twE fun i => by cases i using Fin.lastCases with | last => simp [x0E', wittMap_coeff] | cast j => simp [x0E', wittMap_coeff]
  let cE' : E' := algebraMap K E' (ω.coeff (Fin.last m)) - (wittFrob p (m + 1) E' x0E' - x0E').coeff (Fin.last m); have q3 : r ^ p - r = (cE' : AC K) := (by have q4 := congr_arg (fun z : TWV p (m + 1) (AC K) => z.coeff (Fin.last m)) hx; rw [wF_sl, wittMap_coeff] at q4; have hmv : (wittFrob p (m + 1) (AC K) (padZero p m x') - padZero p m x').coeff (Fin.last m) = E'.val ((wittFrob p (m + 1) E' x0E' - x0E').coeff (Fin.last m)) := (by rw [← q2, ← wittMap_wittFrob, ← map_sub, wittMap_coeff]; rfl); rw [show (cE' : AC K) = algebraMap K (AC K) (ω.coeff (Fin.last m)) - (wittFrob p (m + 1) (AC K) (padZero p m x') - padZero p m x').coeff (Fin.last m) from by rw [hmv]; change E'.val cE' = _; simp [cE']]; exact eq_sub_of_add_eq q4)
  let P : E'[X] := Polynomial.X ^ p - Polynomial.X - Polynomial.C cE'; obtain ⟨hP_m, hP_d⟩ := asw_md p cE'; have q5 : Polynomial.aeval r P = 0 := (by simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; change r ^ p - r - (cE' : AC K) = 0; rw [q3, sub_self]); have q6 : IsIntegral E' r := ⟨P, hP_m, q5⟩; let E_ext := IntermediateField.adjoin E' ({r} : Set (AC K)); have q7 : FD E' E_ext := IntermediateField.adjoin.finiteDimensional q6; have q8 : Module.finrank E' E_ext ≤ p := (by rw [iAF q6]; exact (natDegree_le_of_dvd (minpoly.dvd E' r q5) hP_m.ne_zero).trans_eq hP_d); have q9 : Algebra.IsSeparable E' E_ext := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E' (AC K)).mpr ((asw_s p cE').of_dvd (minpoly.dvd E' r q5))
  let e_eq : E ≃ₐ[K] E_ext :=
   { toFun := fun y => ⟨y.1, (IntermediateField.adjoin_le_iff.mpr fun z hz => hz.elim (fun hz => IntermediateField.algebraMap_mem E_ext ⟨z, hz⟩) (fun h => h ▸ iSub E' {r} (Set.mem_singleton r)) : IntermediateField.adjoin K (↑E' ∪ {r}) ≤ E_ext.restrictScalars K) (q1 ▸ y.2)⟩
     invFun := fun y => ⟨y.1, (IntermediateField.adjoin_le_iff.mpr fun z hz => hz ▸ iSub K _ ⟨Fin.last m, rfl⟩ : E_ext ≤ IntermediateField.extendScalars q0) y.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl
     map_add' := fun _ _ => rfl
     commutes' := fun _ => rfl }
  have _ : FD K E_ext := FiniteDimensional.trans K E' E_ext; have _ : Algebra.IsSeparable K E_ext := Algebra.IsSeparable.trans K E' E_ext; exact ⟨e_eq.symm.toLinearEquiv.finiteDimensional, by rw [e_eq.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank K E' E_ext, pow_succ]; exact Nat.mul_le_mul hrank' q8, Algebra.IsSeparable.of_algHom K E_ext e_eq.toAlgHom⟩
theorem asw_g {K : Type*} [Field K] [CharP K p] (m : ℕ)
    (ω : TWV p m K) (x : TWV p m (AC K))
    (hx : wittFrob p m (AC K) x - x = wittMap p m (algebraMap K (AC K)) ω) :
    let E := IntermediateField.adjoin K (Set.range (fun i : Fin m => x.coeff i))
    let xE : TWV p m E := wMk p (fun i => ⟨x.coeff i, iSub K _ ⟨i, rfl⟩⟩)
    IsGalois K E ∧ IsCyclic (E ≃ₐ[K] E) ∧
      ∃ ψ : (E ≃ₐ[K] E) →* Multiplicative (TWV p m (ZMod p)),
        fInj ψ ∧
        ∀ σ : E ≃ₐ[K] E, wittMap p m (zc p E) (mTA (ψ σ)) = wittMap p m σ.toRingHom xE - xE := by
 dsimp only; set E := IntermediateField.adjoin K (Set.range (fun i : Fin m => x.coeff i)); obtain ⟨hfin, -, hsep⟩ := asw_p p m ω x hx; have : FD K E := hfin; have : Algebra.IsSeparable K E := hsep; let xE : TWV p m E := wMk p (fun i => ⟨x.coeff i, iSub K _ ⟨i, rfl⟩⟩); have q0 : wittMap p m E.val.toRingHom xE = x := twE fun i => by simp [xE, wittMap_coeff]
 have hxE : wittFrob p m E xE - xE = wittMap p m (algebraMap K E) ω := wM_ij p m (f := E.val.toRingHom) Subtype.val_injective (by rw [map_sub, wittMap_wittFrob, q0, hx, wM_ca]; rfl)
 have q1 : Normal K E := IntermediateField.normal_iff_forall_fieldRange_le.mpr fun f => by
  have q2 : wittFrob p m (AC K) (wittMap p m f.toRingHom xE - x) = wittMap p m f.toRingHom xE - x := (by have h1 : wittFrob p m (AC K) (wittMap p m f.toRingHom xE) - wittMap p m f.toRingHom xE = wittMap p m (algebraMap K (AC K)) ω := (by rw [← wittMap_wittFrob, ← map_sub, hxE, wM_ca, (RingHom.ext fun k => f.commutes k : f.toRingHom.comp (algebraMap K E) = algebraMap K (AC K))]); rw [map_sub, ← sub_eq_zero]; have hre : wittFrob p m (AC K) (wittMap p m f.toRingHom xE) - wittFrob p m (AC K) x - (wittMap p m f.toRingHom xE - x) = (wittFrob p m (AC K) (wittMap p m f.toRingHom xE) - wittMap p m f.toRingHom xE) - (wittFrob p m (AC K) x - x) := (by ring); rw [hre, h1, hx, sub_self]); obtain ⟨a, ha⟩ := (wittFrob_eq_self_iff p m _).mp q2; have q3 : wittMap p m f.toRingHom xE = x + wittMap p m (zc p (AC K)) a := (by rw [ha]; ring)
  let S' : IFd K (AC K) :=
   { carrier := { y | ∃ hz : y ∈ E, f ⟨y, hz⟩ ∈ E }
     mul_mem' := by rintro y₁ y₂ ⟨h₁, f₁⟩ ⟨h₂, f₂⟩; exact ⟨E.mul_mem h₁ h₂, by change f (⟨y₁, h₁⟩ * ⟨y₂, h₂⟩) ∈ E; rw [map_mul]; exact E.mul_mem f₁ f₂⟩
     one_mem' := ⟨E.one_mem, by change f 1 ∈ E; rw [map_one]; exact E.one_mem⟩
     add_mem' := by rintro y₁ y₂ ⟨h₁, f₁⟩ ⟨h₂, f₂⟩; exact ⟨E.add_mem h₁ h₂, by change f (⟨y₁, h₁⟩ + ⟨y₂, h₂⟩) ∈ E; rw [map_add]; exact E.add_mem f₁ f₂⟩
     zero_mem' := ⟨E.zero_mem, by change f 0 ∈ E; rw [map_zero]; exact E.zero_mem⟩
     inv_mem' := by rintro y ⟨h, hf⟩; exact ⟨E.inv_mem h, by change f (⟨y, h⟩⁻¹) ∈ E; rw [map_inv₀]; exact E.inv_mem hf⟩
     algebraMap_mem' := fun k => ⟨E.algebraMap_mem k, by change f (algebraMap K E k) ∈ E; rw [f.commutes]; exact E.algebraMap_mem k⟩ }
  have q4 : E ≤ S' := IntermediateField.adjoin_le_iff.mpr (by
   rintro _ ⟨i, rfl⟩; refine ⟨iSub K _ ⟨i, rfl⟩, ?_⟩; rw [show f ⟨x.coeff i, iSub K _ ⟨i, rfl⟩⟩ = (wittMap p m f.toRingHom xE).coeff i from by rw [wittMap_coeff]; rfl, q3, show wittMap p m (zc p (AC K)) a = wittMap p m E.val.toRingHom (wittMap p m (zc p E) a) from by rw [wM_ca]; congr 2; exact eZ _ _, ← q0, ← map_add, wittMap_coeff]; exact ((xE + wittMap p m (zc p E) a).coeff i).2)
  rintro _ ⟨z, rfl⟩; exact (q4 z.2).2
 have : IsGalois K E := IsGalois.mk
 have q5 : ∀ σ : E ≃ₐ[K] E, ∃ a, wittMap p m (zc p E) a = wittMap p m σ.toRingHom xE - xE := fun σ => by
  rw [← wittFrob_eq_self_iff]; have h1 : wittFrob p m E (wittMap p m σ.toRingHom xE) - wittMap p m σ.toRingHom xE = wittMap p m (algebraMap K E) ω := (by rw [← wittMap_wittFrob, ← map_sub, hxE, wM_ca, (RingHom.ext fun k => σ.commutes k : σ.toRingHom.comp (algebraMap K E) = algebraMap K E)]); rw [map_sub, ← sub_eq_zero]; have hre : wittFrob p m E (wittMap p m σ.toRingHom xE) - wittFrob p m E xE - (wittMap p m σ.toRingHom xE - xE) = (wittFrob p m E (wittMap p m σ.toRingHom xE) - wittMap p m σ.toRingHom xE) - (wittFrob p m E xE - xE) := (by ring); rw [hre, h1, hxE, sub_self]
 choose φ hφ using q5; have q6 := wM_ij p m (RingHom.injective (zc p E))
 let ψ : (E ≃ₐ[K] E) →* Multiplicative (TWV p m (ZMod p)) :=
  { toFun := fun σ => Multiplicative.ofAdd (φ σ)
    map_one' := congr_arg Multiplicative.ofAdd (q6 (by rw [hφ 1, map_zero, show wittMap p m (1 : E ≃ₐ[K] E).toRingHom xE = xE from by ext i; simp [wittMap_coeff], sub_self]))
    map_mul' := fun σ τ => congr_arg Multiplicative.ofAdd (q6 (by
     rw [map_add, toAdd_ofAdd, toAdd_ofAdd, hφ (σ * τ), hφ σ, hφ τ]
     have q7 : wittMap p m (σ * τ).toRingHom xE = wittMap p m σ.toRingHom (wittMap p m τ.toRingHom xE) := by ext i; simp [wittMap_coeff]
     have hfix : wittMap p m σ.toRingHom (wittMap p m τ.toRingHom xE) - wittMap p m σ.toRingHom xE = wittMap p m τ.toRingHom xE - xE := by
      rw [← map_sub, ← hφ τ, wM_ca, eZ (σ.toRingHom.comp (zc p E)) (zc p E)]
     rw [q7]; linear_combination hfix)) }
 have hψ_inj : fInj ψ := fun σ τ hst => by
  have hwx : wittMap p m σ.toRingHom xE = wittMap p m τ.toRingHom xE := sub_left_injective (by have h := hφ σ; rw [Multiplicative.ofAdd.injective hst, hφ τ] at h; exact h.symm); ext z
  let S' : IFd K (AC K) :=
   { carrier := { y | ∃ hz : y ∈ E, (σ ⟨y, hz⟩ : AC K) = τ ⟨y, hz⟩ }
     mul_mem' := by rintro y₁ y₂ ⟨h₁, e₁⟩ ⟨h₂, e₂⟩; exact ⟨E.mul_mem h₁ h₂, by change ((σ (⟨y₁, h₁⟩ * ⟨y₂, h₂⟩) : E) : AC K) = ((τ (⟨y₁, h₁⟩ * ⟨y₂, h₂⟩) : E) : AC K); rw [map_mul, map_mul, IntermediateField.coe_mul, IntermediateField.coe_mul, e₁, e₂]⟩
     one_mem' := ⟨E.one_mem, by change ((σ 1 : E) : AC K) = ((τ 1 : E) : AC K); simp⟩
     add_mem' := by rintro y₁ y₂ ⟨h₁, e₁⟩ ⟨h₂, e₂⟩; exact ⟨E.add_mem h₁ h₂, by change ((σ (⟨y₁, h₁⟩ + ⟨y₂, h₂⟩) : E) : AC K) = ((τ (⟨y₁, h₁⟩ + ⟨y₂, h₂⟩) : E) : AC K); rw [map_add, map_add, IntermediateField.coe_add, IntermediateField.coe_add, e₁, e₂]⟩
     zero_mem' := ⟨E.zero_mem, by change ((σ 0 : E) : AC K) = ((τ 0 : E) : AC K); simp⟩
     inv_mem' := by rintro y ⟨h, e⟩; exact ⟨E.inv_mem h, by change ((σ (⟨y, h⟩⁻¹) : E) : AC K) = ((τ (⟨y, h⟩⁻¹) : E) : AC K); rw [map_inv₀, map_inv₀, IntermediateField.coe_inv, IntermediateField.coe_inv, e]⟩
     algebraMap_mem' := fun k => ⟨E.algebraMap_mem k, by change ((σ (algebraMap K E k) : E) : AC K) = ((τ (algebraMap K E k) : E) : AC K); rw [σ.commutes, τ.commutes]⟩ }
  have q4 : E ≤ S' := IntermediateField.adjoin_le_iff.mpr (by
   rintro _ ⟨i, rfl⟩; refine ⟨iSub K _ ⟨i, rfl⟩, ?_⟩; simpa [wittMap_coeff, xE] using congr_arg (fun w : TWV p m E => E.val (w.coeff i)) hwx)
  exact (q4 z.2).2
 let q8 := AddEquiv.toMultiplicative (zmodEquivTrunc p m).toAddEquiv.symm; have : IsCyclic (Multiplicative (ZMod (p ^ m))) := ⟨⟨Multiplicative.ofAdd (1 : ZMod (p ^ m)), fun y => ⟨((mTA y).val : ℤ), by change Multiplicative.ofAdd (((mTA y).val : ℤ) • (1 : ZMod (p ^ m))) = y; simp⟩⟩⟩; exact ⟨inferInstance, isCyclic_of_injective (q8.toMonoidHom.comp ψ) (q8.injective.comp hψ_inj), ψ, hψ_inj, hφ⟩
end ASWExtension
section UniversalPoly
variable (p : ℕ) [hp : Fact p.Prime]
theorem sz_p (k : ℕ) (hk : k < p) : (∑ c : ZMod p, c ^ k) = if k = p - 1 then (-1 : ZMod p) else 0 := by
 have hp2 := hp.out.two_le
 by_cases hkp : k = p - 1
 · subst hkp; rw [if_pos rfl, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add, sum_congr rfl fun c hc => ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hc), sum_const, Finset.card_erase_of_mem (mem_univ 0), card_univ, ZMod.card, nsmul_eq_mul, mul_one]; exact eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), ZMod.natCast_self])
 · rw [if_neg hkp]; by_cases hk0 : k = 0; · subst hk0; simp [ZMod.card]
   · have hlt : (1 : (ZMod p)[X]).natDegree < (Polynomial.X ^ k : (ZMod p)[X]).natDegree := by rw [Polynomial.natDegree_one, natDegree_X_pow]; omega
     have hdeg : (Polynomial.X ^ k - 1 : (ZMod p)[X]).natDegree = k := (by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]); have hne : (Polynomial.X ^ k - 1 : (ZMod p)[X]) ≠ 0 := fun h0 => hk0 (by rw [← hdeg, h0, Polynomial.natDegree_zero]); have hcl : ((Polynomial.X ^ k - 1 : (ZMod p)[X]).roots.toFinset).card < ((univ : Finset (ZMod p)).erase 0).card := ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)).trans_lt (by rw [Finset.card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]; omega); obtain ⟨g, hgm, hgn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcl; have hgk : g ^ k ≠ 1 := fun h1 => hgn (by rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]; simp [Polynomial.IsRoot, h1]); have hmul : g ^ k * ∑ c : ZMod p, c ^ k = ∑ c : ZMod p, c ^ k := (by rw [mul_sum, sum_congr rfl fun c _ => (mul_pow g c k).symm]; exact Equiv.sum_comp (Equiv.mulLeft₀ g (Finset.ne_of_mem_erase hgm)) _)
     exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hmul, sub_self])).resolve_left (sub_ne_zero.mpr hgk)
theorem sz_a {A : Type*} [CommRing A] [CharP A p] (y : A) : (∑ c : ZMod p, (y + zc p A c) ^ (p - 1)) = -1 := by
 have hp1 : 1 ≤ p := hp.out.one_le; have hexp : ∀ c : ZMod p, (y + zc p A c) ^ (p - 1) = ∑ k ∈ range p, y ^ k * (zc p A c) ^ (p - 1 - k) * ((p - 1).choose k : A) := (by intro c; rw [add_pow]; have q0 : p - 1 + 1 = p := Nat.sub_add_cancel hp1; rw [q0]); rw [sum_congr rfl (fun c _ => hexp c), sum_comm]
 have q1 : ∀ k ∈ range p, (∑ c : ZMod p, y ^ k * (zc p A c) ^ (p - 1 - k) * ((p - 1).choose k : A)) = if k = 0 then (-1 : A) else 0 := by
  intro k hk; rw [mem_range] at hk
  have hfac : (∑ c : ZMod p, y ^ k * (zc p A c) ^ (p - 1 - k) * ((p - 1).choose k : A)) = y ^ k * ((p - 1).choose k : A) * zc p A (∑ c : ZMod p, c ^ (p - 1 - k)) := by
   rw [map_sum, mul_sum]
   refine sum_congr rfl fun c _ => ?_
   rw [map_pow]; ring
  rw [hfac, sz_p p (p - 1 - k) (by omega)]
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.sub_zero, ↓reduceIte, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, map_neg, map_one]
  · have hne : p - 1 - k ≠ p - 1 := by omega
    simp [hk0, hne]
 rw [sum_congr rfl q1, Finset.sum_ite_eq' (range p) 0, if_pos (mem_range.mpr hp.out.pos)]
noncomputable def vVec (m : ℕ) (A : Type*) [CommRing A] :
    TWV p m (MvP (Fin m) A) :=
  wMk p (fun i => MvPolynomial.X i)
noncomputable def wVec (m : ℕ) (A : Type*) [CommRing A] [CharP A p] :
    TWV p m (MvP (Fin m) A) :=
  wittFrob p m (MvP (Fin m) A) (vVec p m A) - vVec p m A
noncomputable def wSub (m : ℕ) (A : Type*) [CommRing A] [CharP A p] :
    Subalgebra A (MvP (Fin m) A) :=
  Algebra.adjoin A (Set.range (fun i : Fin m => (wVec p m A).coeff i))
noncomputable def wS (m : ℕ) (A : Type*) [CommRing A] [CharP A p]
    (a : TWV p m (ZMod p)) :
    MvP (Fin m) A →ₐ[A] MvP (Fin m) A :=
  MvPolynomial.aeval (fun i : Fin m =>
    (vVec p m A +
      wittMap p m (MvPolynomial.C.comp (zc p A)) a).coeff i)
theorem wS_X (m : ℕ) (A : Type*) [CommRing A] [CharP A p] (a : TWV p m (ZMod p)) (i : Fin m) : wS p m A a (MvPolynomial.X i) = (vVec p m A + wittMap p m (MvPolynomial.C.comp (zc p A)) a).coeff i := by
 simp [wS]
theorem wS_v (m : ℕ) (A : Type*) [CommRing A] [CharP A p] (a : TWV p m (ZMod p)) : wittMap p m (wS p m A a).toRingHom (vVec p m A) = vVec p m A + wittMap p m (MvPolynomial.C.comp (zc p A)) a := by
 apply twE; intro i; rw [wittMap_coeff]; exact wS_X p m A a i
theorem wS_c (m : ℕ) (A : Type*) [CommRing A] [CharP A p] (a b : TWV p m (ZMod p)) : (wS p m A a).comp (wS p m A b) = wS p m A (a + b) := by
 apply MvPolynomial.algHom_ext; intro i; rw [AlgHom.comp_apply, wS_X, wS_X]; have h1 : (wS p m A a) ((vVec p m A + wittMap p m (MvPolynomial.C.comp (zc p A)) b).coeff i) = (wittMap p m (wS p m A a).toRingHom (vVec p m A + wittMap p m (MvPolynomial.C.comp (zc p A)) b)).coeff i := (by rw [wittMap_coeff]; rfl); rw [h1, map_add, wS_v, wM_ca]; have hhom : (wS p m A a).toRingHom.comp (MvPolynomial.C.comp (zc p A)) = MvPolynomial.C.comp (zc p A) := eZ _ _; rw [hhom, add_assoc, ← map_add]
theorem wS_0 (m : ℕ) (A : Type*) [CommRing A] [CharP A p] : wS p m A 0 = AlgHom.id A (MvP (Fin m) A) := by
 apply MvPolynomial.algHom_ext; intro i; rw [wS_X, map_zero, add_zero, AlgHom.id_apply]; rfl
noncomputable def wSE (m : ℕ) (A : Type*) [CommRing A] [CharP A p]
    (a : TWV p m (ZMod p)) :
    MvP (Fin m) A ≃ₐ[A] MvP (Fin m) A :=
  AlgEquiv.ofAlgHom (wS p m A a) (wS p m A (-a))
    (by rw [wS_c, add_neg_cancel, wS_0])
    (by rw [wS_c, neg_add_cancel, wS_0])
theorem wS_w (m : ℕ) (A : Type*) [CommRing A] [CharP A p] (a : TWV p m (ZMod p)) : wittMap p m (wS p m A a).toRingHom (wVec p m A) = wVec p m A := by
 rw [wVec, map_sub, wittMap_wittFrob, wS_v, map_add]; have hfa : wittFrob p m (MvP (Fin m) A) (wittMap p m (MvPolynomial.C.comp (zc p A)) a) = wittMap p m (MvPolynomial.C.comp (zc p A)) a := (by rw [← wittMap_wittFrob, wF_z]); rw [hfa]; ring
theorem wS_m (m : ℕ) (A : Type*) [CommRing A] [CharP A p] (a : TWV p m (ZMod p)) {f : MvP (Fin m) A} (hf : f ∈ wSub p m A) : wS p m A a f = f := by
 have hle : wSub p m A ≤ AlgHom.equalizer (wS p m A a) (AlgHom.id A _) := (by rw [wSub, Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; change wS p m A a ((wVec p m A).coeff i) = (wVec p m A).coeff i; have hi := congr_arg (fun z : TWV p m (MvP (Fin m) A) => z.coeff i) (wS_w p m A a); simpa [wittMap_coeff] using hi); exact hle hf
noncomputable def tEl (m : ℕ) : MvP (Fin m) (ZMod p) :=
  (-1 : MvP (Fin m) (ZMod p)) ^ m * ∏ i : Fin m, (MvPolynomial.X i) ^ (p - 1)
theorem sum_wS (m : ℕ) : (∑ a : TWV p m (ZMod p), wS p m (ZMod p) a (tEl p m)) = 1 := by
 induction m with
 | zero =>
  have hsub : Subsingleton (TWV p 0 (ZMod p)) := ⟨fun _ _ => twE fun i => Fin.elim0 i⟩; rw [sum_eq_single 0 (fun b _ hb => (hb (Subsingleton.elim b 0)).elim) (fun h => (h (mem_univ 0)).elim), wS_0, AlgHom.id_apply, tEl]; simp
 | succ m ih =>
  let sp : TWV p (m + 1) (ZMod p) ≃ TWV p m (ZMod p) × ZMod p :=
   { toFun := fun a => (TruncatedWittVector.truncate (Nat.le_succ m) a, a.coeff (Fin.last m))
     invFun := fun ac => wMk p (Fin.snoc (fun i => ac.1.coeff i) ac.2)
     left_inv := fun a => twE fun i => by cases i using Fin.lastCases with | last => simp [Fin.snoc_last] | cast j => rw [coeff_mk, Fin.snoc_castSucc, twCT]; rfl
     right_inv := fun ⟨a', c⟩ => Prod.ext (twE fun i => by rw [twCT, coeff_mk]; change Fin.snoc (α := fun _ => ZMod p) (fun j => a'.coeff j) c i.castSucc = a'.coeff i; rw [Fin.snoc_castSucc]) (by simp [Fin.snoc_last]) }
  rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type]; let inc : MvP (Fin m) (ZMod p) →ₐ[ZMod p] MvP (Fin (m + 1)) (ZMod p) := MvPolynomial.rename Fin.castSucc
  have q0 : ∀ a', (∑ c : ZMod p, wS p (m + 1) (ZMod p) (sp.symm (a', c)) (tEl p (m + 1))) = inc (wS p m (ZMod p) a' (tEl p m)) := fun a' => by
   let a0 := padZero p m a'; let base := (vVec p (m + 1) (ZMod p) + wittMap p (m + 1) (MvPolynomial.C.comp (zc p (ZMod p))) a0).coeff (Fin.last m)
   have q1 : ∀ c (i : Fin m), wS p (m + 1) (ZMod p) (sp.symm (a', c)) (MvPolynomial.X i.castSucc) = inc (wS p m (ZMod p) a' (MvPolynomial.X i)) := fun c i => by
    rw [wS_X, wS_X]; have h1 : (vVec p (m + 1) (ZMod p) + wittMap p (m + 1) (MvPolynomial.C.comp (zc p (ZMod p))) (sp.symm (a', c))).coeff i.castSucc = (TruncatedWittVector.truncate (Nat.le_succ m) (vVec p (m + 1) (ZMod p) + wittMap p (m + 1) (MvPolynomial.C.comp (zc p (ZMod p))) (sp.symm (a', c)))).coeff i := (by rw [twCT]; rfl)
    rw [h1, map_add, wM_t,
     show TruncatedWittVector.truncate (Nat.le_succ m) (sp.symm (a', c)) = a' from twE fun j => by rw [twCT]; change Fin.snoc (α := fun _ => ZMod p) (fun k => a'.coeff k) c j.castSucc = a'.coeff j; rw [Fin.snoc_castSucc],
     show TruncatedWittVector.truncate (Nat.le_succ m) (vVec p (m + 1) (ZMod p)) = wittMap p m inc.toRingHom (vVec p m (ZMod p)) from twE fun j => by rw [twCT, wittMap_coeff]; simp [vVec, inc]; rfl,
     show wittMap p m (MvPolynomial.C.comp (zc p (ZMod p))) a' = wittMap p m inc.toRingHom (wittMap p m (MvPolynomial.C.comp (zc p (ZMod p))) a') from by rw [wM_ca, eZ (inc.toRingHom.comp _) _], ← map_add, wittMap_coeff]; rfl
   have q2 : ∀ c, wS p (m + 1) (ZMod p) (sp.symm (a', c)) (MvPolynomial.X (Fin.last m)) = base + zc p (MvP (Fin (m + 1)) (ZMod p)) c := fun c => by
    rw [wS_X]; dsimp only [base]; rw [wAdd_c, wAdd_c]; have q3 : peval (wAP p (Fin.last m).val) ![(vVec p (m + 1) (ZMod p)).out.coeff, (wittMap p (m + 1) (MvPolynomial.C.comp (zc p (ZMod p))) (sp.symm (a', c))).out.coeff] = peval (wAP p (Fin.last m).val) ![(vVec p (m + 1) (ZMod p)).out.coeff, (wittMap p (m + 1) (MvPolynomial.C.comp (zc p (ZMod p))) a0).out.coeff] := wAdd_cg p (m + 1) (fun _ _ => rfl) fun j hj => by cases j using Fin.lastCases with | last => exact (lt_irrefl _ hj).elim | cast k => rw [wittMap_coeff, wittMap_coeff]; congr 1; change Fin.snoc (α := fun _ => ZMod p) (fun t => a'.coeff t) c k.castSucc = (padZero p m a').coeff k.castSucc; rw [Fin.snoc_castSucc, pZ_cs]
    rw [q3, show (wittMap p (m + 1) ((MvPolynomial.C (σ := Fin (m + 1))).comp (zc p (ZMod p))) a0).coeff (Fin.last m) = 0 from by rw [wittMap_coeff, pZ_l, map_zero],
     show (wittMap p (m + 1) (MvPolynomial.C.comp (zc p (ZMod p))) (sp.symm (a', c))).coeff (Fin.last m) = zc p (MvP (Fin (m + 1)) (ZMod p)) c from by rw [wittMap_coeff, show (sp.symm (a', c)).coeff (Fin.last m) = c from by simp [sp]]; exact congrFun (congrArg DFunLike.coe (eZ _ _)) c]; ring
   have q4 : ∀ c, wS p (m + 1) (ZMod p) (sp.symm (a', c)) (tEl p (m + 1)) = (-1 : MvP (Fin (m + 1)) (ZMod p)) * inc (wS p m (ZMod p) a' (tEl p m)) * (base + zc p (MvP (Fin (m + 1)) (ZMod p)) c) ^ (p - 1) := fun c => by
    rw [tEl, map_mul, map_pow, map_neg, map_one, map_prod, Fin.prod_univ_castSucc]; simp only [map_pow]; rw [q2 c]; rw [show (∏ i : Fin m, wS p (m + 1) (ZMod p) (sp.symm (a', c)) (MvPolynomial.X i.castSucc) ^ (p - 1)) = inc (wS p m (ZMod p) a' (∏ i : Fin m, (MvPolynomial.X i) ^ (p - 1))) from by rw [map_prod, map_prod]; exact prod_congr rfl fun i _ => by rw [map_pow, map_pow, q1 c i]]; rw [tEl, map_mul, map_pow, map_neg, map_one, map_mul, map_pow, map_neg, map_one, pow_succ]; ring
   rw [sum_congr rfl fun c _ => q4 c, ← mul_sum, sz_a p base]; ring
  rw [sum_congr rfl fun a' _ => q0 a', ← map_sum, ih, map_one]
noncomputable def fL (m : ℕ) (A : Type*) [CommRing A] :
    MvP (Fin (m + 1)) A ≃ₐ[A] Polynomial (MvP (Fin m) A) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Fin.snoc (α := fun _ => Polynomial (MvP (Fin m) A))
      (fun i : Fin m => Polynomial.C (MvPolynomial.X i)) Polynomial.X))
    (Polynomial.eval₂AlgHom (MvPolynomial.rename Fin.castSucc) (MvPolynomial.X (Fin.last m))
      (fun _ => Commute.all _ _))
    (by
      apply AlgHom.coe_ringHom_injective
      apply Polynomial.ringHom_ext'
      · apply MvPolynomial.ringHom_ext'
        · ext a; simp
        · intro i; simp
      · simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      cases i using Fin.lastCases with
      | last => simp
      | cast j => simp)
@[simp]
theorem fL_cs (m : ℕ) (A : Type*) [CommRing A] (i : Fin m) : fL m A (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
 simp [fL]
@[simp]
theorem fL_l (m : ℕ) (A : Type*) [CommRing A] : fL m A (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
 simp [fL]
@[simp]
theorem fL_r (m : ℕ) (A : Type*) [CommRing A] (f : MvP (Fin m) A) : fL m A (MvPolynomial.rename Fin.castSucc f) = Polynomial.C f := by
 have h : (fL m A).toAlgHom.comp (MvPolynomial.rename Fin.castSucc) = (Polynomial.CAlgHom : MvP (Fin m) A →ₐ[A] Polynomial (MvP (Fin m) A)) := (by apply MvPolynomial.algHom_ext; intro i; simp); exact congr_arg (fun φ => φ f) h
private theorem cc_t {R : Type*} [CommRing R] {p : ℕ} (hp_pos : 0 < p) {q : R[X]} (hq_m : q.Monic) (hq_d : q.natDegree = p) (f : R[X]) : (f.comp q).coeff (f.natDegree * p) = f.leadingCoeff := by
 rw [congr_arg (fun g => g.comp q) (as_sum_range_C_mul_X_pow f), Polynomial.sum_comp, finsetSum_coeff, sum_eq_single f.natDegree]
 · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul, show (q ^ f.natDegree).coeff (f.natDegree * p) = 1 from by rw [← show (q ^ f.natDegree).natDegree = f.natDegree * p from by rw [hq_m.natDegree_pow, hq_d], ← Polynomial.leadingCoeff, (hq_m.pow _).leadingCoeff], mul_one, Polynomial.leadingCoeff]
 · intro i hi hne; rw [mem_range] at hi; rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]; refine coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact Polynomial.natDegree_pow_le.trans_eq (by rw [hq_d]))).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hp_pos))
 · exact fun h => (h (mem_range.mpr (Nat.lt_succ_self _))).elim
private theorem pc_0 {R : Type*} [CommRing R] {p : ℕ} (hp_pos : 0 < p) {q : R[X]} (hq_m : q.Monic) (hq_d : q.natDegree = p) (H : Fin p → R[X]) (hsum : (∑ k : Fin p, (H k).comp q * Polynomial.X ^ (k : ℕ)) = 0) : ∀ k, H k = 0 := by
 classical
 by_contra hne; push Not at hne; let S := univ.filter fun k : Fin p => H k ≠ 0; let dk : Fin p → ℕ := fun k => (H k).natDegree * p + k.1; obtain ⟨k₀, hk₀m, hk₀M⟩ := exists_max_image S dk (by obtain ⟨k, hk⟩ := hne; exact ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩); set D := dk k₀; have hc0 : (∑ k : Fin p, (H k).comp q * Polynomial.X ^ (k : ℕ)).coeff D = 0 := (by rw [hsum, Polynomial.coeff_zero])
 rw [finsetSum_coeff, sum_eq_single k₀ (fun k _ hkk₀ => by
  by_cases hk0 : H k = 0; · simp [hk0]
  · have q0 : dk k ≠ D := fun heq => hkk₀ (Fin.ext (by have hm := congr_arg (· % p) heq; dsimp [D, dk] at hm; rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k₀.2] at hm)); exact coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_mul_le.trans (add_le_add (Polynomial.natDegree_comp_le.trans_eq (by rw [hq_d])) (Polynomial.natDegree_X_pow_le k.1))).trans_lt (lt_of_le_of_ne (hk₀M k (mem_filter.mpr ⟨mem_univ k, hk0⟩)) q0))) (fun h => (h (mem_univ k₀)).elim), Polynomial.coeff_mul_X_pow', if_pos (Nat.le_add_left _ _), show D - k₀.1 = (H k₀).natDegree * p from Nat.add_sub_cancel _ _, cc_t hp_pos hq_m hq_d] at hc0
 exact (Polynomial.leadingCoeff_ne_zero.mpr (mem_filter.mp hk₀m).2) hc0
private theorem pm_s {A R ι : Type*} [CommRing A] [CommRing R] [Algebra A R] [Fintype ι] (B : Subalgebra A R) (b : Module.Basis ι B R) {p : ℕ} (hp_pos : 0 < p) (q : R[X]) (hq_m : q.Monic) (hq_d : q.natDegree = p) :
    let Bq : Subalgebra A R[X] := Algebra.adjoin A (Set.range (fun x : B => Polynomial.C (x : R)) ∪ {q})
    let vec : ι × Fin p → R[X] := fun ik => Polynomial.C (b ik.1) * Polynomial.X ^ (ik.2 : ℕ)
    LinearIndependent Bq vec ∧ ⊤ ≤ Submodule.span Bq (Set.range vec) := by
 classical
 dsimp only; let Bq : Subalgebra A R[X] := Algebra.adjoin A (Set.range (fun x : B => Polynomial.C (x : R)) ∪ {q}); let vec : ι × Fin p → R[X] := fun ik => Polynomial.C (b ik.1) * Polynomial.X ^ (ik.2 : ℕ)
 have q0 : ⊤ ≤ Submodule.span Bq (Set.range vec) := fun g _ => by
  have haux : ∀ d (g : R[X]), g.natDegree = d → g ∈ Submodule.span Bq (Set.range vec) := fun d => by
   induction d using Nat.strong_induction_on with
   | h d ih =>
    intro g hdeg
    by_cases hg0 : g = 0
    · subst hg0; exact Submodule.zero_mem _
    have hdiv := Polynomial.modByMonic_add_div g q; rw [← hdiv]; apply Submodule.add_mem
    · have q1 : g %ₘ q ≠ 0 → (g %ₘ q).natDegree < p := fun h => hq_d ▸ Polynomial.natDegree_modByMonic_lt g hq_m (fun h1 => by rw [h1, Polynomial.natDegree_one] at hq_d; omega)
      have hrem : g %ₘ q = ∑ k : Fin p, Polynomial.C ((g %ₘ q).coeff k.1) * Polynomial.X ^ (k : ℕ) := Polynomial.ext fun n => by
       rw [finsetSum_coeff]; by_cases hn : n < p
       · rw [sum_eq_single ⟨n, hn⟩ (fun k _ hkn => by rw [Polynomial.coeff_C_mul_X_pow, if_neg fun h => hkn (Fin.ext h.symm)]) (fun h => (h (mem_univ _)).elim)]; simp
       · rw [sum_eq_zero fun k _ => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]]; exact if h0 : g %ₘ q = 0 then by simp [h0] else coeff_eq_zero_of_natDegree_lt (by have := q1 h0; omega)
      rw [hrem]; refine Submodule.sum_mem _ fun k _ => ?_
      rw [show (g %ₘ q).coeff k.1 = ∑ i : ι, ((b.repr ((g %ₘ q).coeff k.1) i : B) : R) * b i from by simpa [Algebra.smul_def] using (b.sum_repr _).symm, map_sum, sum_mul]; refine Submodule.sum_mem _ fun i _ => ?_; rw [map_mul, mul_assoc]; exact Submodule.smul_mem _ (⟨Polynomial.C ((b.repr _ i : B) : R), Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)⟩ : Bq) (subset_span ⟨(i, k), rfl⟩)
    · by_cases hq0 : g /ₘ q = 0
      · rw [hq0, mul_zero]; exact Submodule.zero_mem _
      have hmd : (q * (g /ₘ q)).natDegree = p + (g /ₘ q).natDegree := hq_d ▸ hq_m.natDegree_mul' hq0; have q1 : (g %ₘ q).natDegree < (q * (g /ₘ q)).natDegree := if h0 : g %ₘ q = 0 then by rw [h0, Polynomial.natDegree_zero, hmd]; omega else by have := Polynomial.natDegree_modByMonic_lt g hq_m (fun h1 => by rw [h1, Polynomial.natDegree_one] at hq_d; omega); omega
      have hg_d : g.natDegree = (q * (g /ₘ q)).natDegree := (by conv_lhs => rw [← hdiv]; rw [natDegree_add_eq_right_of_natDegree_lt q1]); exact Submodule.smul_mem _ (⟨q, Algebra.subset_adjoin (Or.inr rfl)⟩ : Bq) (ih _ (by omega) _ rfl)
  exact haux g.natDegree g rfl
 have hli : LinearIndependent Bq vec := by
  let φ : Polynomial B →ₐ[A] R[X] := Polynomial.eval₂AlgHom (Polynomial.CAlgHom.comp B.val) q fun _ => Commute.all _ _; have q2 : Bq ≤ φ.range := Algebra.adjoin_le_iff.mpr fun y hy => hy.elim (fun ⟨x, hx⟩ => ⟨Polynomial.C x, by simp [φ, hx]⟩) (fun h => ⟨Polynomial.X, by simp [φ, Set.mem_singleton_iff.mp h]⟩); have hφ_eq : ∀ h : Polynomial B, φ h = (h.map B.val.toRingHom).comp q := fun h => by rw [Polynomial.comp, Polynomial.eval₂_map]; rfl
  rw [linearIndependent_iff']; intro s c hsum ik hik; choose h hh using fun x => show ∃ h : Polynomial B, φ h = (c x : R[X]) from q2 (c x).2; let si := s.image Prod.fst; let H : Fin p → R[X] := fun k => ∑ i ∈ si, ((if (i, k) ∈ s then h (i, k) else 0).map B.val.toRingHom) * Polynomial.C (b i)
  have hH0 : ∀ k, H k = 0 := pc_0 hp_pos hq_m hq_d H (by
   have h1 : (∑ k : Fin p, (H k).comp q * Polynomial.X ^ (k : ℕ)) = ∑ k : Fin p, ∑ i ∈ si, if (i, k) ∈ s then (c (i, k) : R[X]) * vec (i, k) else 0 := sum_congr rfl fun k _ => by
    dsimp only [H]; rw [Polynomial.sum_comp, sum_mul]; refine sum_congr rfl fun i _ => ?_; rw [Polynomial.mul_comp, Polynomial.C_comp]; split_ifs with hm
    · rw [← hφ_eq, hh (i, k)]; dsimp [vec]; ring
    · simp
   have q3 : (∑ x ∈ (univ : Finset (Fin p)) ×ˢ si, if (x.2, x.1) ∈ s then (c (x.2, x.1) : R[X]) * vec (x.2, x.1) else 0) = ∑ x ∈ s, (c x : R[X]) * vec x := (by rw [← Finset.sum_filter]; exact sum_nbij (fun x => (x.2, x.1)) (fun x hx => (mem_filter.mp hx).2) (fun _ _ _ _ hxy => Prod.ext (congr_arg Prod.snd hxy) (congr_arg Prod.fst hxy)) (fun x hx => ⟨(x.2, x.1), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ x.2, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩, hx⟩, rfl⟩) fun _ _ => rfl); rw [h1, ← Finset.sum_product', q3]; simpa [Algebra.smul_def] using hsum)
  have hhk0 : h ik = 0 := Polynomial.ext fun d => by
   have hc : (H ik.2).coeff d = 0 := (by rw [hH0 ik.2, Polynomial.coeff_zero]); dsimp only [H] at hc; rw [finsetSum_coeff] at hc; have hc' : (∑ i ∈ si, (if (i, ik.2) ∈ s then h (i, ik.2) else 0).coeff d • b i) = 0 := (by rw [← hc]; exact sum_congr rfl fun i _ => by rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]; rfl); simpa [hik] using (linearIndependent_iff'.mp b.linearIndependent) si _ hc' ik.1 (Finset.mem_image.mpr ⟨ik, hik, rfl⟩)
  exact Subtype.ext (by rw [← hh ik, hhk0, map_zero]; rfl)
 exact ⟨hli, q0⟩
noncomputable def wMn (m : ℕ) (A : Type*) [CommRing A] (d : Fin m → Fin p) : MvP (Fin m) A :=
  ∏ i : Fin m, (MvPolynomial.X i : MvP (Fin m) A) ^ (d i : ℕ)
theorem wM_sp (m : ℕ) (A : Type*) [CommRing A] [CharP A p] : LinearIndependent (wSub p m A) (wMn p m A) ∧ ⊤ ≤ Submodule.span (wSub p m A) (Set.range (wMn p m A)) := by
 induction m with
 | zero =>
  have htop : wSub p 0 A = ⊤ := eq_top_iff.mpr fun f _ => by
   have hf : f = MvPolynomial.C (MvPolynomial.constantCoeff f) := (by ext d; rw [Subsingleton.elim d 0, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_C]; simp); rw [hf]; exact Subalgebra.algebraMap_mem _ _
  refine ⟨linearIndependent_iff'.mpr fun s c hsum d hd => Subtype.ext (by
   have hs : s = {d} := Finset.ext fun x => ⟨fun _ => mem_singleton.mpr (Subsingleton.elim x d), fun h => mem_singleton.mp h ▸ hd⟩
   simpa [hs, wMn, Algebra.smul_def] using hsum), fun f _ => by
   have h1 : (⟨f, htop ▸ trivial⟩ : wSub p 0 A) • wMn p 0 A Fin.elim0 = f := (by simp [wMn, Algebra.smul_def]); rw [← h1]; exact Submodule.smul_mem _ _ (subset_span ⟨Fin.elim0, rfl⟩)⟩
 | succ m ih =>
  let b_ih := Module.Basis.mk ih.1 ih.2; let e := fL m A; let R := MvP (Fin m) A; have : Nontrivial A := CharP.nontrivial_of_char_ne_one hp.out.ne_one; have : Nontrivial R := inferInstance; let B := wSub p m A; let q : R[X] := e ((wVec p (m + 1) A).coeff (Fin.last m)); let x0 := padZero p m (TruncatedWittVector.truncate (Nat.le_succ m) (vVec p (m + 1) A)); let r : R := (wittFrob p (m + 1) R (padZero p m (vVec p m A)) - padZero p m (vVec p m A)).coeff (Fin.last m)
  have hr : q = Polynomial.X ^ p - Polynomial.X - Polynomial.C (-r) := by
   have hx0 : padZero p m (TruncatedWittVector.truncate (Nat.le_succ m) (vVec p (m + 1) A)) = wittMap p (m + 1) (MvPolynomial.rename Fin.castSucc).toRingHom (padZero p m (vVec p m A)) := twE fun i => by
    cases i using Fin.lastCases with | last => simp [wittMap_coeff] | cast j => rw [wittMap_coeff, pZ_cs, pZ_cs, twCT]; simp [vVec]; rfl
   have h1 : q = Polynomial.X ^ p - Polynomial.X + Polynomial.C r := (by dsimp only [q, wVec]; rw [wF_sl p m (vVec p (m + 1) A), map_add, map_sub, map_pow, hx0, ← wittMap_wittFrob, ← map_sub, wittMap_coeff, vVec, coeff_mk, fL_l]; exact congr_arg _ (fL_r m A r)); rw [h1, map_neg]; ring
  obtain ⟨hq_m, hq_d⟩ := hr ▸ asw_md p (-r); let Bq : Subalgebra A R[X] := Algebra.adjoin A (Set.range (fun x : B => Polynomial.C (x : R)) ∪ {q}); obtain ⟨hstep_li, hstep_span⟩ := pm_s B b_ih hp.out.pos q hq_m hq_d; let q0 : Module.Basis ((Fin m → Fin p) × Fin p) Bq R[X] := Module.Basis.mk hstep_li hstep_span
  have q1 : ∀ i : Fin m, e ((wVec p (m + 1) A).coeff i.castSucc) = Polynomial.C ((wVec p m A).coeff i) := fun i => by
   have hv : TruncatedWittVector.truncate (Nat.le_succ m) (vVec p (m + 1) A) = wittMap p m (MvPolynomial.rename Fin.castSucc).toRingHom (vVec p m A) := twE fun j => by rw [twCT, wittMap_coeff]; simp [vVec]; rfl
   rw [show (wVec p (m + 1) A).coeff i.castSucc = (TruncatedWittVector.truncate (Nat.le_succ m) (wVec p (m + 1) A)).coeff i from by rw [twCT]; rfl, wVec, map_sub, wF_t, hv, ← wittMap_wittFrob, ← map_sub, wittMap_coeff]; exact fL_r m A _
  have q2 : (wSub p (m + 1) A).map e.toAlgHom = Bq := le_antisymm (Subalgebra.map_le.mpr (Algebra.adjoin_le_iff.mpr (by
   rintro _ ⟨i, rfl⟩; change e ((wVec p (m + 1) A).coeff i) ∈ Bq; cases i using Fin.lastCases with
   | last => exact Algebra.subset_adjoin (Or.inr rfl)
   | cast j => rw [q1 j]; exact Algebra.subset_adjoin (Or.inl ⟨⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩)))) (Algebra.adjoin_le_iff.mpr (by
   rintro y (⟨⟨x, hx⟩, rfl⟩ | rfl)
   · have hle : B ≤ (wSub p (m + 1) A).comap (MvPolynomial.rename Fin.castSucc) := Algebra.adjoin_le_iff.mpr (by
      rintro _ ⟨j, rfl⟩; change MvPolynomial.rename Fin.castSucc ((wVec p m A).coeff j) ∈ wSub p (m + 1) A; rw [show MvPolynomial.rename Fin.castSucc ((wVec p m A).coeff j) = (wVec p (m + 1) A).coeff j.castSucc from e.injective (by rw [fL_r, q1])]; exact Algebra.subset_adjoin ⟨j.castSucc, rfl⟩)
     exact ⟨_, hle hx, fL_r m A x⟩
   · exact ⟨_, Algebra.subset_adjoin ⟨Fin.last m, rfl⟩, rfl⟩))
  let eB : wSub p (m + 1) A ≃+* Bq :=
   { toFun := fun x => ⟨e x.1, q2 ▸ ⟨x.1, x.2, rfl⟩⟩
     invFun := fun y => ⟨e.symm y.1, by have hy : y.1 ∈ (wSub p (m + 1) A).map e.toAlgHom := q2.symm ▸ y.2; obtain ⟨z, hz, hze⟩ := hy; rw [← hze]; change e.symm (e z) ∈ _; rwa [e.symm_apply_apply]⟩
     left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
     right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
     map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
     map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
  let q3 : (Fin (m + 1) → Fin p) ≃ (Fin m → Fin p) × Fin p :=
   { toFun := fun d => (fun i => d i.castSucc, d (Fin.last m))
     invFun := fun dk => Fin.snoc dk.1 dk.2
     left_inv := fun d => funext fun i => by cases i using Fin.lastCases with | last => simp [Fin.snoc_last] | cast j => simp [Fin.snoc_castSucc]
     right_inv := fun ⟨d', k⟩ => Prod.ext (funext fun i => by simp [Fin.snoc_castSucc]) (by simp [Fin.snoc_last]) }
  have q4 : ∀ d, e (wMn p (m + 1) A d) = q0 (q3 d) := fun d => by
   rw [wMn, Fin.prod_univ_castSucc, map_mul, map_prod, map_pow, fL_l, show q0 (q3 d) = Polynomial.C (wMn p m A (fun i => d i.castSucc)) * Polynomial.X ^ (d (Fin.last m) : ℕ) from by simp [q0, b_ih, q3], wMn, map_prod]; congr 1; exact prod_congr rfl fun i _ => by rw [map_pow, map_pow, fL_cs]
  refine ⟨linearIndependent_iff'.mpr fun s c hsum d hd => ?_, fun f _ => ?_⟩
  · have hsum' : (∑ x ∈ s.image q3, eB (c (q3.symm x)) • q0 x) = 0 := by
     rw [Finset.sum_image (fun a _ b _ h => q3.injective h), show (∑ x ∈ s, eB (c (q3.symm (q3 x))) • q0 (q3 x)) = e (∑ x ∈ s, c x • wMn p (m + 1) A x) from by
      rw [map_sum]; exact sum_congr rfl fun x _ => by rw [q3.symm_apply_apply, ← q4 x]; exact (map_mul e (c x).1 _).symm, hsum, map_zero]
    have hli := (linearIndependent_iff'.mp q0.linearIndependent) (s.image q3) (fun x => eB (c (q3.symm x))) hsum' (q3 d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩); rw [q3.symm_apply_apply] at hli; exact (map_eq_zero_iff eB eB.injective).mp hli
  · have hf' : f = ∑ x, eB.symm (q0.repr (e f) x) • wMn p (m + 1) A (q3.symm x) := e.injective (by
     rw [map_sum]; conv_lhs => rw [← q0.sum_repr (e f)]
     refine sum_congr rfl fun x _ => ?_; symm; change e ((eB.symm (q0.repr (e f) x)).1 * _) = (q0.repr (e f) x).1 * _; rw [map_mul, q4, q3.apply_symm_apply]; have h1 : e (eB.symm (q0.repr (e f) x)).1 = (q0.repr (e f) x).1 := congr_arg Subtype.val (eB.apply_symm_apply _); rw [h1])
    rw [hf']; exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (subset_span ⟨q3.symm x, rfl⟩)
noncomputable def wB (m : ℕ) (A : Type*) [CommRing A] [CharP A p] : Module.Basis (Fin m → Fin p) (wSub p m A) (MvP (Fin m) A) :=
  Module.Basis.mk (wM_sp p m A).1 (wM_sp p m A).2
theorem wB_a (m : ℕ) (A : Type*) [CommRing A] [CharP A p] (d : Fin m → Fin p) :
    wB p m A d = ∏ i : Fin m, (MvPolynomial.X i : MvP (Fin m) A) ^ (d i : ℕ) := by rw [wB, Module.Basis.coe_mk, wMn]
private theorem sf_e {K : Type*} [Field K] (E₁ E₂ : Subfield K) (hle : E₁ ≤ E₂) [FD E₁ K] [FD E₂ K] (h : Module.finrank E₁ K ≤ Module.finrank E₂ K) : E₁ = E₂ := by
 let _ : Algebra E₁ E₂ := (Subfield.inclusion hle).toAlgebra; have _ : IsScalarTower E₁ E₂ K := IsScalarTower.of_algebraMap_eq fun _ => rfl; have _ : FD E₁ E₂ := FiniteDimensional.left E₁ E₂ K; have q0 : Module.finrank E₁ E₂ = 1 := (by nlinarith [Module.finrank_mul_finrank E₁ E₂ K, Module.finrank_pos (R := E₁) (M := E₂), Module.finrank_pos (R := E₂) (M := K)])
 refine le_antisymm hle fun x hx => ?_
 have h1 : LinearMap.range (Algebra.linearMap E₁ E₂) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj (RingHom.injective _), Module.finrank_self, q0]); obtain ⟨⟨z, hz⟩, hzx⟩ := show (⟨x, hx⟩ : E₂) ∈ LinearMap.range (Algebra.linearMap E₁ E₂) from h1.symm ▸ Submodule.mem_top; have heq : z = x := congr_arg Subtype.val hzx; rwa [← heq]
private theorem sf_f {G K : Type*} [Group G] [Fintype G] [Field K] [MulSemiringAction G K] [FaithfulSMul G K] (E₁ : Subfield K) (hle : E₁ ≤ FixedPoints.subfield G K) [FD E₁ K] (h : Module.finrank E₁ K ≤ Fintype.card G) : E₁ = FixedPoints.subfield G K := by
 have hfix : Module.finrank (FixedPoints.subfield G K) K = Fintype.card G := FixedPoints.finrank_eq_card G K; have _ : FD (FixedPoints.subfield G K) K := FiniteDimensional.of_finrank_pos (by rw [hfix]; exact Fintype.card_pos); exact sf_e E₁ _ hle (h.trans_eq hfix.symm)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem wS_fx (m : ℕ) (F : Type*) [Field F] [CharP F p] (P : MvP (Fin m) F) (hP : ∀ a : TWV p m (ZMod p), wS p m F a P = P) : P ∈ wSub p m F := by
 classical
 let R := MvP (Fin m) F; let B := wSub p m F; let G := Multiplicative (TWV p m (ZMod p)); let K₀ := FractionRing R; let ιR : R →+* K₀ := algebraMap R K₀; have hιR_inj := IsFractionRing.injective R K₀; let q0 : G → (K₀ →+* K₀) := fun g => IsFractionRing.lift (g := ιR.comp (wSE p m F (mTA g)).toRingHom) (hιR_inj.comp (wSE p m F _).injective); have q1 : ∀ g r, q0 g (ιR r) = ιR (wS p m F (mTA g) r) := fun g r => IsFractionRing.lift_algebraMap _ r
 let hMSA : MulSemiringAction G K₀ :=
  { smul := fun g z => q0 g z
    one_smul := fun z => by obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z; dsimp only at hzs; change q0 1 z = z; rw [← hzs, IsFractionRing.mk'_eq_div, map_div₀, q1, q1]; change ιR (wS p m F 0 r) / ιR (wS p m F 0 s) = _; rw [wS_0, AlgHom.id_apply, AlgHom.id_apply]
    mul_smul := fun g h z => by
     obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z; dsimp only at hzs
     change q0 (g * h) z = q0 g (q0 h z)
     rw [← hzs, IsFractionRing.mk'_eq_div, map_div₀, map_div₀, map_div₀, q1, q1, q1, q1, q1, q1]
     have hc : ∀ x, wS p m F (mTA (g * h)) x = wS p m F (mTA g) (wS p m F (mTA h) x) := fun x => by change wS p m F (mTA g + mTA h) x = _; rw [← wS_c]; rfl
     rw [hc r, hc s]
    smul_zero := fun g => map_zero (q0 g)
    smul_add := fun g x y => map_add (q0 g) x y
    smul_one := fun g => map_one (q0 g)
    smul_mul := fun g x y => map_mul (q0 g) x y }
 have q2 : FaithfulSMul G K₀ := ⟨fun {g₁ g₂} h => by
  have hv : vVec p m F + wittMap p m (MvPolynomial.C.comp (zc p F)) (mTA g₁) = vVec p m F + wittMap p m (MvPolynomial.C.comp (zc p F)) (mTA g₂) := twE fun i => by rw [← wS_X, ← wS_X]; apply hιR_inj; have hi := h (ιR (MvPolynomial.X i)); change q0 g₁ _ = q0 g₂ _ at hi; rwa [q1, q1] at hi
  exact Multiplicative.toAdd.injective (wM_ij p m (fun _ _ hab => RingHom.injective (zc p F) (C_injective (Fin m) F hab)) (add_left_cancel hv))⟩
 let K_B : Subfield K₀ :=
  { carrier := { z | ∃ r s : B, (s : R) ≠ 0 ∧ z = ιR r / ιR s }
    mul_mem' := by rintro _ _ ⟨r₁, s₁, hs₁, rfl⟩ ⟨r₂, s₂, hs₂, rfl⟩; exact ⟨r₁ * r₂, s₁ * s₂, mul_ne_zero hs₁ hs₂, by simp [div_mul_div_comm]⟩
    one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
    add_mem' := by
     rintro _ _ ⟨r₁, s₁, hs₁, rfl⟩ ⟨r₂, s₂, hs₂, rfl⟩
     have h1 : ιR s₁ ≠ 0 := fun h => hs₁ (hιR_inj (h.trans (map_zero ιR).symm))
     have h2 : ιR s₂ ≠ 0 := fun h => hs₂ (hιR_inj (h.trans (map_zero ιR).symm))
     exact ⟨r₁ * s₂ + r₂ * s₁, s₁ * s₂, mul_ne_zero hs₁ hs₂, by simp [div_add_div _ _ h1 h2]; ring⟩
    zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
    neg_mem' := by rintro _ ⟨r, s, hs, rfl⟩; exact ⟨-r, s, hs, by simp [neg_div]⟩
    inv_mem' := by rintro _ ⟨r, s, hs, rfl⟩; exact if hr : (r : R) = 0 then ⟨0, 1, one_ne_zero, by simp [hr]⟩ else ⟨s, r, hr, by rw [inv_div]⟩ }
 have q3 : K_B ≤ FixedPoints.subfield G K₀ := (by rintro _ ⟨r, s, _, rfl⟩ g; change q0 g (ιR r / ιR s) = _; rw [map_div₀, q1, q1, wS_m p m F _ r.2, wS_m p m F _ s.2]); let b := wB p m F; let S_span : Submodule K_B K₀ := Submodule.span K_B (Set.range fun d => ιR (b d))
 have q4 : ∀ f : R, ιR f ∈ S_span := fun f => by
  rw [← b.sum_repr f, map_sum]; exact Submodule.sum_mem _ fun d _ => by
   rw [show ιR (b.repr f d • b d) = (⟨ιR (b.repr f d), ⟨b.repr f d, 1, one_ne_zero, by simp⟩⟩ : K_B) • ιR (b d) from map_mul ιR _ _]; exact Submodule.smul_mem _ _ (subset_span ⟨d, rfl⟩)
 have q5 : ∀ x ∈ S_span, ∀ y ∈ S_span, x * y ∈ S_span := fun x hx => span_induction (by
  rintro _ ⟨d₁, rfl⟩ y hy; refine span_induction (by rintro _ ⟨d₂, rfl⟩; rw [← map_mul]; exact q4 _) (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun c u _ hu => by rw [show ιR (b d₁) * (c • u) = c • (ιR (b d₁) * u) from by change _ * ((c : K₀) * _) = (c : K₀) * _; ring]; exact Submodule.smul_mem _ _ hu) hy) (fun _ _ => by simp) (fun _ _ _ _ hu hv y hy => by rw [add_mul]; exact Submodule.add_mem _ (hu y hy) (hv y hy)) (fun c u _ hu y hy => by rw [show (c • u) * y = c • (u * y) from by change ((c : K₀) * _) * _ = (c : K₀) * _; ring]; exact Submodule.smul_mem _ _ (hu y hy)) hx
 have q6 : FD K_B S_span := FiniteDimensional.span_of_finite K_B (Set.finite_range _)
 have q7 : S_span = ⊤ := eq_top_iff.mpr fun z _ => by
  obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z; dsimp only at hzs; rw [← hzs, IsFractionRing.mk'_eq_div, div_eq_mul_inv]; apply q5 _ (q4 r); have hs0 : ιR s ≠ 0 := fun h => nonZeroDivisors.ne_zero s.2 (hιR_inj (h.trans (map_zero ιR).symm)); let mulS : S_span →ₗ[K_B] S_span := { toFun := fun x => ⟨ιR s * x.1, q5 _ (q4 s) _ x.2⟩, map_add' := fun _ _ => Subtype.ext (mul_add _ _ _), map_smul' := fun c x => Subtype.ext (by change _ * ((c : K₀) * _) = (c : K₀) * _; ring) }; obtain ⟨⟨inv_s, hinv_m⟩, hinv_e⟩ := LinearMap.surjective_of_injective (fun x y hxy => Subtype.ext (mul_left_cancel₀ hs0 (congr_arg Subtype.val hxy)) : fInj mulS) ⟨1, by simpa [map_one] using q4 1⟩; rwa [inv_eq_of_mul_eq_one_right (congr_arg Subtype.val hinv_e)]
 have q8 : FD K_B K₀ := (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ S_span q7.symm)).symm.finiteDimensional; have q9 : Module.finrank K_B K₀ ≤ p ^ m := (by rw [show Module.finrank K_B K₀ = Module.finrank K_B S_span from by rw [q7, finrank_top]]; have h1 : (Set.range fun d : Fin m → Fin p => ιR (b d)).toFinset.card ≤ p ^ m := (by rw [Set.toFinset_range]; exact card_image_le.trans (by simp [Fintype.card_pi])); exact (finrank_span_le_card _).trans h1); have qa : K_B = FixedPoints.subfield G K₀ := @sf_f G K₀ _ _ _ hMSA q2 K_B q3 q8 (q9.trans_eq (by rw [Fintype.card_congr mTA, card_zmod])); obtain ⟨r, s, hs, hdiv⟩ := qa ▸ (show ιR P ∈ FixedPoints.subfield G K₀ from fun g => by change q0 g (ιR P) = _; rw [q1, hP]); have hsP : (s : R) * P = (r : R) := hιR_inj (by rw [map_mul, hdiv, mul_div_cancel₀ _ (fun h => hs (hιR_inj (h.trans (map_zero ιR).symm)))]); have qb : b 0 = 1 := (by rw [wB_a]; simp)
 have qc : ∀ d, d ≠ 0 → b.repr P d = 0 := fun d hd => by
  have hcd : (b.repr (s • P)) d = (b.repr (r • b 0)) d := (by rw [show s • P = r • b 0 from by change (s : R) * P = (r : R) * b 0; rw [qb, mul_one, hsP]]); rw [map_smul, map_smul, b.repr_self] at hcd; simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, if_neg hd.symm, mul_zero] at hcd; exact (mul_eq_zero.mp hcd).resolve_left fun h => hs (congr_arg Subtype.val h)
 have qd : P = (b.repr P 0 : R) := by
  conv_lhs => rw [← b.sum_repr P]
  rw [sum_eq_single 0 (fun d _ hd => by rw [qc d hd, zero_smul]) (fun h => (h (mem_univ 0)).elim), qb]; change (b.repr P 0 : R) * 1 = _; rw [mul_one]
 rw [qd]; exact (b.repr P 0).2
end UniversalPoly
section UniversalRamified
theorem m_zc (p : ℕ) {R S : Type*} [Ring R] [Ring S] [CharP R p] [CharP S p]
    (f : R →+* S) (c : ZMod p) :
    f (zc p R c) = zc p S c :=
  congrFun (congrArg DFunLike.coe
    (eZ (f.comp (zc p R)) (zc p S))) c
variable (p : ℕ) [hp : Fact p.Prime]
theorem lCP : CharP (LS (ZMod p)) p :=
  (RingHom.charP_iff_charP (HahnSeries.C (Γ := ℤ) (R := ZMod p)) p).mp inferInstance
private theorem t2e (k : ℤ) : (WithZeroMulInt.toNNReal (e := (2 : NNReal)) (by norm_num) (WithZero.exp k) : ℝ) = (2 : ℝ) ^ k := by
 have hne : (WithZero.exp k : WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.coe_ne_zero; rw [WithZeroMulInt.toNNReal_neg_apply (e := (2 : NNReal)) (by norm_num) hne]; simp [WithZero.exp]
noncomputable abbrev lRO :
    Valuation.RankOne (Valued.v : Valuation (LS (ZMod p)) (WithZero (Multiplicative ℤ))) where
  hom' := (WithZeroMulInt.toNNReal (e := (2 : NNReal)) (by norm_num)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (e := (2 : NNReal)) (by norm_num)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨HahnSeries.single (1 : ℤ) (1 : ZMod p), ?_, ?_⟩
    · rw [LaurentSeries.valuation_single_zpow]
      exact WithZero.coe_ne_zero
    · rw [LaurentSeries.valuation_single_zpow]
      intro h
      have h1 : (-1 : ℤ) = 0 := WithZero.exp_injective (h.trans WithZero.exp_zero.symm)
      omega
noncomputable abbrev lNF : NormedField (LS (ZMod p)) :=
  @Valued.toNormedField (LS (ZMod p)) _ _ _ _ (lRO p)
theorem lNe (f : LS (ZMod p)) : @Norm.norm (LS (ZMod p)) (lNF p).toNorm f = (WithZeroMulInt.toNNReal (e := (2 : NNReal)) (by norm_num) (Valued.v f) : ℝ) := by
 change (WithZeroMulInt.toNNReal (e := (2 : NNReal)) (by norm_num) (MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict f)) : ℝ) = _; congr 2; rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]; rfl
noncomputable abbrev lNN :
    NNF (LS (ZMod p)) :=
  { lNF p with
    non_trivial := by
      refine ⟨HahnSeries.single (-1 : ℤ) (1 : ZMod p), ?_⟩
      rw [lNe, LaurentSeries.valuation_single_zpow, neg_neg, t2e]
      norm_num }
theorem lUD :
    @IUD (LS (ZMod p)) (lNN p).toDist :=
  @Valued.instIsUltrametricDist (LS (ZMod p)) _ (WithZero (Multiplicative ℤ)) _ _
    (lRO p)
theorem lNs (s : ℤ) : @Norm.norm (LS (ZMod p)) (lNN p).toNorm (HahnSeries.single s (1 : ZMod p)) = (2 : ℝ) ^ (-s) := by
 change @Norm.norm (LS (ZMod p)) (lNF p).toNorm _ = _; rw [lNe, LaurentSeries.valuation_single_zpow, t2e]
theorem lNl (D : ℤ) (f : LS (ZMod p)) : @Norm.norm (LS (ZMod p)) (lNN p).toNorm f ≤ (2 : ℝ) ^ (-D) ↔ ∀ n : ℤ, n < D → f.coeff n = 0 := by
 change @Norm.norm (LS (ZMod p)) (lNF p).toNorm f ≤ _ ↔ _; rw [← LaurentSeries.valuation_le_iff_coeff_lt_eq_zero, lNe, ← t2e (-D), NNReal.coe_le_coe]; exact (WithZeroMulInt.toNNReal_strictMono (e := (2 : NNReal)) (by norm_num)).le_iff_le
theorem lNz (f : LS (ZMod p)) (hf : f ≠ 0) : ∃ k : ℤ, @Norm.norm (LS (ZMod p)) (lNN p).toNorm f = (2 : ℝ) ^ k := by
 change ∃ k : ℤ, @Norm.norm (LS (ZMod p)) (lNF p).toNorm f = (2 : ℝ) ^ k; rw [lNe]; have hv0 : Valued.v f ≠ 0 := (by intro h0; exact hf ((Valuation.zero_iff _).mp h0)); refine ⟨(WithZero.unzero hv0).toAdd, ?_⟩; rw [WithZeroMulInt.toNNReal_neg_apply _ hv0]; simp
theorem lrd (f : LS (ZMod p)) (hf : @Norm.norm (LS (ZMod p)) (lNN p).toNorm f ≤ 1) : ∃ c : ZMod p, @Norm.norm (LS (ZMod p)) (lNN p).toNorm (f - HahnSeries.C c) ≤ (2 : ℝ) ^ (-1 : ℤ) := by
 refine ⟨f.coeff 0, ?_⟩; rw [lNl p 1]; have hf0 : ∀ n : ℤ, n < 0 → f.coeff n = 0 := (by have hf' : @Norm.norm (LS (ZMod p)) (lNN p).toNorm f ≤ (2 : ℝ) ^ (-(0 : ℤ)) := (by simpa using hf); exact (lNl p 0 f).mp hf'); intro n hn; rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single]
 by_cases hn0 : n = 0
 · subst hn0; simp
 · rw [hf0 n (by omega), if_neg hn0, sub_zero]
theorem uNr {K : Type*} [NormedField K] [IUD K] {x y : K} (h : ‖x‖ < ‖y‖) : ‖x + y‖ = ‖y‖ := by
 rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h)]; exact max_eq_right h.le
theorem sNl {K L : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] {x y : L} (h : spectralNorm K L y < spectralNorm K L x) : spectralNorm K L (x + y) = spectralNorm K L x := by
 let _ : NormedField L := spectralNorm.normedField K L; have _ : IUD L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (isNonarchimedean_spectralNorm (K := K) (L := L)); have h1 : ‖y + x‖ = ‖x‖ := uNr h; rw [add_comm] at h1; exact h1
theorem sNs {K L ι : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (s : Finset ι) (f : ι → L) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, spectralNorm K L (f i) ≤ C) : spectralNorm K L (∑ i ∈ s, f i) ≤ C := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa [sN0] using hC
 | insert a s ha ih =>
  rw [sum_insert ha]; exact (nSN _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))
theorem sNm {K L : Type*} [NNF K] [CompleteSpace K]
    [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x y : L) :
    spectralNorm K L (x * y) = spectralNorm K L x * spectralNorm K L y :=
  spectralAlgNorm_mul x y
theorem sNp {K L : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) (n : ℕ) : spectralNorm K L (x ^ n) = spectralNorm K L x ^ n := by
 induction n with
 | zero => simp [sN1]
 | succ n ih => rw [pow_succ, pow_succ, sNm, ih]
theorem sNi {K L : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) : spectralNorm K L x⁻¹ = (spectralNorm K L x)⁻¹ := by
 by_cases hx : x = 0
 · subst hx; simp [sN0]
 · have hmul : spectralNorm K L x * spectralNorm K L x⁻¹ = 1 := by
    rw [← sNm, mul_inv_cancel₀ hx, sN1]
   exact eq_inv_of_mul_eq_one_right hmul
theorem sNd {K L : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x y : L) : spectralNorm K L (x / y) = spectralNorm K L x / spectralNorm K L y := by
 rw [div_eq_mul_inv, sNm, sNi, div_eq_mul_inv]
private theorem spp {R : Type*} [CommRing R] [CharP R p] (k : ℕ) (u v : R) : (u - v) ^ (p ^ k) = u ^ (p ^ k) - v ^ (p ^ k) := by
 induction k with
 | zero => simp
 | succ k ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul]
private theorem zmk (m : ℕ) (hm : 0 < m) (H : AddSubgroup (ZMod (p ^ m))) (hH : H ≠ ⊤) (x : ZMod (p ^ m)) (hx : x ∈ H) : ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x = 0 := by
 by_contra hne
 have q0 : ¬ p ∣ x.val := by
  intro hdvd; apply hne
  have q1 : ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) x = (x.val : ZMod p) := by
   conv_lhs => rw [← ZMod.natCast_zmod_val x]
   rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p hm.ne')]
  rw [q1, ZMod.natCast_eq_zero_iff]; exact hdvd
 have hcop : Nat.Coprime x.val (p ^ m) := (hp.out.coprime_iff_not_dvd.mpr q0).symm.pow_right m; have q2 : IsUnit x := (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime x.val (p ^ m)).mpr hcop); obtain ⟨u, hu⟩ := q2; have h1 : (1 : ZMod (p ^ m)) ∈ H := (by have hmul : ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)).val • x = 1 := (by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, ← hu, Units.inv_mul]); rw [← hmul]; exact H.nsmul_mem hx _); apply hH; rw [eq_top_iff]; intro y _; have hy : y.val • (1 : ZMod (p ^ m)) = y := (by simp); rw [← hy]; exact H.nsmul_mem h1 _
private theorem zm_n1 {K : Type*} [NormedField K] [CharP K p] (c : ZMod p) (hc : c ≠ 0) : ‖zc p K c‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_ne_zero_of_lt hp.out.one_lt)).mp (by rw [← norm_pow, ← map_pow, ZMod.pow_card_sub_one_eq_one hc, map_one, norm_one])
private theorem zm_s1 {K L : Type*} [NNF K] [CompleteSpace K] [IUD K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [CharP L p] (c : ZMod p) : spectralNorm K L (zc p L c) ≤ 1 := by
 by_cases hc : c = 0
 · rw [hc, map_zero, sN0]; exact zero_le_one
 · exact le_of_eq ((pow_eq_one_iff_of_nonneg (sNN _) (Nat.sub_ne_zero_of_lt hp.out.one_lt)).mp (by rw [← sNp, ← map_pow, ZMod.pow_card_sub_one_eq_one hc, map_one, sN1]))
private theorem zc_hC (c : ZMod p) : have _ : CharP (LS (ZMod p)) p := lCP p; zc p (LS (ZMod p)) c = HahnSeries.C c := by
 have _ : CharP (LS (ZMod p)) p := lCP p; simpa [zc, ZMod.castHom_apply] using (m_zc p (HahnSeries.C (Γ := ℤ) (R := ZMod p)) c).symm
private theorem zmk0 (m : ℕ) (hm : 0 < m) (H : AddSubgroup (ZMod (p ^ m))) (hH : H ≠ ⊤) (v : TWV p m (ZMod p)) (hv : (zmodEquivTrunc p m).symm v ∈ H) : v.coeff ⟨0, hm⟩ = 0 := by
 have hker := zmk p m hm H hH _ hv; have htr : TruncatedWittVector.truncate (Nat.succ_le_of_lt hm) v = 0 := (by apply (zmodEquivTrunc p 1).symm.injective; rw [map_zero, commutes_symm']; apply (ZMod.ringEquivCongr (pow_one p)).injective; rw [map_zero]; have hh : (ZMod.ringEquivCongr (pow_one p)).toRingHom.comp (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_of_lt hm)) (ZMod (p ^ 1))) = ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p) := eZ _ _; exact (congrFun (congrArg DFunLike.coe hh) _).trans hker); have := congr_arg (fun z : TWV p 1 (ZMod p) => z.coeff ⟨0, Nat.zero_lt_one⟩) htr; rwa [twCT, coeff_zero] at this
set_option maxHeartbeats 400000 in
private theorem lrt (m : ℕ) (hm : 0 < m)
    (E₁ : Type*) [Field E₁] [Algebra (LS (ZMod p)) E₁]
    [FD (LS (ZMod p)) E₁] [IsGalois (LS (ZMod p)) E₁]
    (hrank : Module.finrank (LS (ZMod p)) E₁ = p ^ m)
    (ψ : (E₁ ≃ₐ[LS (ZMod p)] E₁) →* Multiplicative (TWV p m (ZMod p)))
    (hψ_inj : fInj ψ) (u₀ : E₁)
    (hu₀_norm_pow : let _ := lNN p; spectralNorm (LS (ZMod p)) E₁ u₀ ^ p = 2)
    (hu₀_fix : ∀ σ : E₁ ≃ₐ[LS (ZMod p)] E₁, (mTA (ψ σ)).coeff ⟨0, hm⟩ = 0 → σ u₀ = u₀) :
    let _ := lNN p
    have _ : CharP (LS (ZMod p)) p := lCP p
    have _ : CharP E₁ p := charP_of_injective_algebraMap (algebraMap (LS (ZMod p)) E₁).injective p
    ∀ x : E₁, spectralNorm (LS (ZMod p)) E₁ x ≤ 1 →
      ∃ c : ZMod p, spectralNorm (LS (ZMod p)) E₁ (x - zc p E₁ c) < 1 := by
 classical
 let _ : NNF (LS (ZMod p)) := lNN p; have _ : IUD (LS (ZMod p)) := lUD p; have _ : CompleteSpace (LS (ZMod p)) := LaurentSeries.instLaurentSeriesComplete; have _ : CharP (LS (ZMod p)) p := lCP p; have _ : CharP E₁ p := charP_of_injective_algebraMap (algebraMap (LS (ZMod p)) E₁).injective p; let F₀ := LS (ZMod p)
 let 𝒪 : Subring E₁ :=
  { carrier := { y | spectralNorm F₀ E₁ y ≤ 1 }
    mul_mem' := fun ha hb => by show spectralNorm F₀ E₁ _ ≤ 1; rw [sNm]; exact mul_le_one₀ ha (sNN _) hb
    one_mem' := by show spectralNorm F₀ E₁ 1 ≤ 1; rw [sN1]
    add_mem' := fun ha hb => (nSN _ _).trans (max_le ha hb)
    zero_mem' := by show spectralNorm F₀ E₁ 0 ≤ 1; rw [sN0]; exact zero_le_one
    neg_mem' := fun ha => by show spectralNorm F₀ E₁ (-_) ≤ 1; rwa [sNn (aIA _)] }
 let 𝔪 : Ideal 𝒪 :=
  { carrier := { y | spectralNorm F₀ E₁ y.1 < 1 }
    add_mem' := fun ha hb => (nSN _ _).trans_lt (max_lt ha hb)
    zero_mem' := by show spectralNorm F₀ E₁ 0 < 1; rw [sN0]; exact zero_lt_one
    smul_mem' := fun r {y} hy => by show spectralNorm F₀ E₁ (r.1 * y.1) < 1; rw [sNm]; exact mul_lt_one_of_nonneg_of_lt_one_right r.2 (sNN _) hy }
 have h𝔪_max : 𝔪.IsMaximal := Ideal.isMaximal_iff.mpr ⟨fun h1 => by have : spectralNorm F₀ E₁ (1 : E₁) < 1 := h1; rw [sN1] at this; exact lt_irrefl 1 this, fun J y _ hy_not hyJ => by
  have hy1 : spectralNorm F₀ E₁ y.1 = 1 := le_antisymm y.2 (not_lt.mp hy_not); have hy0 : y.1 ≠ 0 := fun h0 => by rw [h0, sN0] at hy1; norm_num at hy1
  have h1 : (⟨y.1⁻¹, by show spectralNorm F₀ E₁ _ ≤ 1; rw [sNi, hy1, inv_one]⟩ : 𝒪) * y = 1 := Subtype.ext (inv_mul_cancel₀ hy0); rw [← h1]; exact J.mul_mem_left _ hyJ⟩
 let κ := 𝒪 ⧸ 𝔪; let _ : Field κ := Ideal.Quotient.field 𝔪; have _ : CharP 𝒪 p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (Subtype.ext (CharP.cast_eq_zero E₁ p)); have _ : CharP κ p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by rw [← map_natCast (Ideal.Quotient.mk 𝔪), CharP.cast_eq_zero 𝒪 p, map_zero]); let _ : Algebra (ZMod p) κ := ZMod.algebra κ p
 have q0 : ∀ {n : ℕ} (v : Fin n → 𝒪), LinearIndependent (ZMod p) (fun i => Ideal.Quotient.mk 𝔪 (v i)) → ∀ g : Fin n → F₀, (∃ i, g i ≠ 0) → ∃ j : Fin n, g j ≠ 0 ∧ spectralNorm F₀ E₁ (∑ i, g i • (v i).1) = ‖g j‖ := fun {n} v hv g hne => by
  let S := univ.filter fun i : Fin n => g i ≠ 0; obtain ⟨j, hjS, hjM⟩ := exists_max_image S (fun i => ‖g i‖) (by obtain ⟨i, hi⟩ := hne; exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩); have hgj : g j ≠ 0 := (mem_filter.mp hjS).2; have hgjP : 0 < ‖g j‖ := norm_pos_iff.mpr hgj; have hrl : ∀ i, ‖g i / g j‖ ≤ 1 := fun i => if hi : g i = 0 then by simp [hi] else by rw [norm_div, div_le_one hgjP]; exact hjM i (mem_filter.mpr ⟨mem_univ i, hi⟩)
  have q1 : (∑ i, g i • (v i).1) / algebraMap F₀ E₁ (g j) = ∑ i, algebraMap F₀ E₁ (g i / g j) * (v i).1 := (by rw [div_eq_mul_inv, sum_mul]; exact sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_div₀, div_eq_mul_inv]; ring); have hle1 : spectralNorm F₀ E₁ ((∑ i, g i • (v i).1) / algebraMap F₀ E₁ (g j)) ≤ 1 := (by rw [q1]; exact sNs univ _ zero_le_one fun i _ => by rw [sNm, sNe]; exact mul_le_one₀ (hrl i) (sNN _) (v i).2)
  have q2 : ¬ spectralNorm F₀ E₁ ((∑ i, g i • (v i).1) / algebraMap F₀ E₁ (g j)) < 1 := fun hlt => by
   choose c hc using fun i => show ∃ c : ZMod p, ‖g i / g j - zc p F₀ c‖ ≤ (2 : ℝ) ^ (-1 : ℤ) from by obtain ⟨c, hc⟩ := lrd p (g i / g j) (hrl i); exact ⟨c, by rwa [zc_hC p c]⟩
   have hcj : c j = 1 := (by have h1 := hc j; rw [div_self hgj] at h1; by_contra hne1; have hu := zm_n1 p (K := F₀) (1 - c j) (sub_ne_zero.mpr (Ne.symm hne1)); rw [map_sub, map_one] at hu; rw [hu] at h1; norm_num at h1)
   have hsm : spectralNorm F₀ E₁ (∑ i, zc p E₁ (c i) * (v i).1) < 1 := by
    rw [show (∑ i, zc p E₁ (c i) * (v i).1) = (∑ i, g i • (v i).1) / algebraMap F₀ E₁ (g j) - ∑ i, algebraMap F₀ E₁ (g i / g j - zc p F₀ (c i)) * (v i).1 from by
     rw [q1, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by rw [map_sub, sub_mul, m_zc p (algebraMap F₀ E₁) (c i)]; ring, sub_eq_add_neg]
    refine (nSN _ _).trans_lt (max_lt hlt ?_); rw [sNn (aIA _)]; refine (sNs univ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℤ)) fun i _ => ?_).trans_lt (by norm_num); rw [sNm, sNe]; exact (mul_le_mul (hc i) (v i).2 (sNN _) (by norm_num)).trans_eq (mul_one _)
   have hκ0 : (∑ i, c i • Ideal.Quotient.mk 𝔪 (v i)) = 0 := (by have hm : (∑ i, zc p 𝒪 (c i) * v i) ∈ 𝔪 := (by show spectralNorm F₀ E₁ ((∑ i, zc p 𝒪 (c i) * v i : 𝒪) : E₁) < 1; rw [aCS, show (∑ i, ((zc p 𝒪 (c i) * v i : 𝒪) : E₁)) = ∑ i, zc p E₁ (c i) * (v i).1 from sum_congr rfl fun i _ => by rw [Subring.coe_mul]; change 𝒪.subtype _ * _ = _; rw [m_zc p 𝒪.subtype]]; exact hsm); have hmk0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hm; rw [map_sum] at hmk0; rw [← hmk0]; exact sum_congr rfl fun i _ => by rw [map_mul, Algebra.smul_def, congrFun (congrArg DFunLike.coe (eZ (algebraMap (ZMod p) κ) (zc p κ))) (c i), ← m_zc p (Ideal.Quotient.mk 𝔪) (c i)]); exact one_ne_zero (hcj ▸ Fintype.linearIndependent_iff.mp hv c hκ0 j)
  have heq1 : spectralNorm F₀ E₁ ((∑ i, g i • (v i).1) / algebraMap F₀ E₁ (g j)) = 1 := le_antisymm hle1 (not_lt.mp q2); rw [sNd, sNe, div_eq_one_iff_eq hgjP.ne'] at heq1; exact ⟨j, hgj, heq1⟩
 have q3 : ∀ {n : ℕ} (v : Fin n → 𝒪), LinearIndependent (ZMod p) (fun i => Ideal.Quotient.mk 𝔪 (v i)) → LinearIndependent F₀ (fun i => (v i).1) := fun v hv => Fintype.linearIndependent_iff.mpr fun g hsum => by
  by_contra hne; push Not at hne; obtain ⟨j, hgj, hnorm⟩ := q0 v hv g hne; rw [hsum, sN0] at hnorm; exact hgj (norm_eq_zero.mp hnorm.symm)
 let bκ := Module.Basis.ofVectorSpace (ZMod p) κ; let ικ := Module.Basis.ofVectorSpaceIndex (ZMod p) κ; have hικ_fin : Finite ικ := (by by_contra hinf; rw [not_finite_iff_infinite] at hinf; let emb : Fin (p ^ m + 1) ↪ ικ := (Fin.valEmbedding).trans (Infinite.natEmbedding ικ); choose lift hlift using fun i : Fin (p ^ m + 1) => Ideal.Quotient.mk_surjective (I := 𝔪) (bκ (emb i)); have hli : LinearIndependent F₀ (fun i => (lift i).1) := q3 lift (by rw [show (fun i => Ideal.Quotient.mk 𝔪 (lift i)) = (⇑bκ ∘ ⇑emb) from funext hlift]; exact bκ.linearIndependent.comp emb emb.injective); have hle : p ^ m + 1 ≤ Module.finrank F₀ E₁ := (by simpa using hli.fintype_card_le_finrank); rw [hrank] at hle; omega)
 let _ : Fintype ικ := Fintype.ofFinite ικ; let _ : Fintype κ := Fintype.ofEquiv (ικ → ZMod p) bκ.equivFun.toEquiv.symm; let q4 : ℕ := Fintype.card ικ; have q5 : 0 < q4 := (by by_contra h0; have hE : IsEmpty ικ := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp (not_lt.mp h0)); exact one_ne_zero (by rw [← bκ.sum_repr (1 : κ), @Fintype.sum_empty _ _ _ _ hE])); let q : ℕ := p ^ q4; have q6 : Fintype.card κ = q := (by rw [Fintype.card_congr bκ.equivFun.toEquiv, Fintype.card_fun, ZMod.card]); have q7 : ∀ z : κ, z ^ q = z := fun z => by rw [← q6]; convert FiniteField.pow_card z
 have q8 : 2 ≤ q := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos q5); dsimp only; intro x hx; by_contra hnot; push Not at hnot; let x_𝒪 : 𝒪 := ⟨x, hx⟩; let q9 : κ := Ideal.Quotient.mk 𝔪 x_𝒪
 have qa : ∀ c : ZMod p, algebraMap (ZMod p) κ c ≠ q9 := fun c hc => by
  have hm : x_𝒪 - zc p 𝒪 c ∈ 𝔪 := (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, m_zc p (Ideal.Quotient.mk 𝔪), congrFun (congrArg DFunLike.coe (eZ (zc p κ) (algebraMap (ZMod p) κ))) c, hc, sub_self]); have hlt : spectralNorm F₀ E₁ (x - zc p E₁ c) < 1 := (by rw [← show ((x_𝒪 - zc p 𝒪 c : 𝒪) : E₁) = x - zc p E₁ c from by rw [AddSubgroupClass.coe_sub]; change x - 𝒪.subtype _ = _; rw [m_zc p 𝒪.subtype]]; exact hm); linarith [hnot c]
 let _ : NormedField E₁ := spectralNorm.normedField F₀ E₁; have _ : IUD E₁ := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun u v => nSN u v; have _ : CompleteSpace E₁ := spectralNorm.completeSpace F₀ E₁; let a : ℕ → E₁ := fun n => x ^ (q ^ n)
 have qb : ∀ n : ℕ, a (n + 1) - a n = (x ^ q - x) ^ (q ^ n) := fun n => by
  dsimp only [a]; rw [pow_succ', pow_mul, show q ^ n = p ^ (q4 * n) from by dsimp [q]; rw [← pow_mul], spp p (q4 * n)]
 have qc : spectralNorm F₀ E₁ (x ^ q - x) < 1 := show x_𝒪 ^ q - x_𝒪 ∈ 𝔪 from by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, q7, sub_self]
 set r : ℝ := spectralNorm F₀ E₁ (x ^ q - x) with hr_def
 have qd : ∀ n : ℕ, ‖a (n + 1) - a n‖ ≤ r ^ n := fun n => by
  change spectralNorm F₀ E₁ (a (n + 1) - a n) ≤ r ^ n; rw [qb n, sNp, ← hr_def]; exact pow_le_pow_of_le_one (sNN _) qc.le (Nat.le_of_lt (Nat.lt_pow_self (by omega)))
 have qe : CauchySeq a := cauchySeq_of_le_geometric r 1 qc fun n => by rw [one_mul, dist_eq_norm, norm_sub_rev]; exact qd n
 obtain ⟨ζ, hζ_lim⟩ := cauchySeq_tendsto_of_complete qe; have hζ_pow : ζ ^ q = ζ := tendsto_nhds_unique ((continuous_pow q).continuousAt.tendsto.comp hζ_lim) (by convert hζ_lim.comp (Filter.tendsto_add_atTop_nat 1) using 1; funext n; change (x ^ q ^ n) ^ q = x ^ q ^ (n + 1); rw [pow_succ, pow_mul])
 have qf : ∀ n : ℕ, ‖a n - x‖ ≤ r := fun n => by
  induction n with
  | zero => simp [a]; exact sNN _
  | succ n ihn =>
   change spectralNorm F₀ E₁ (a (n + 1) - x) ≤ r; rw [show a (n + 1) - x = (a (n + 1) - a n) + (a n - x) from by ring]; refine (nSN _ _).trans (max_le ?_ ihn); rcases n with _ | n
   · rw [qb 0, pow_zero, pow_one, hr_def]
   · exact (qd (n + 1)).trans ((pow_le_pow_of_le_one (sNN _) qc.le (Nat.succ_le_succ (Nat.zero_le n))).trans_eq (pow_one r))
 have hζ_close : spectralNorm F₀ E₁ (ζ - x) ≤ r := le_of_tendsto ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hζ_lim) (Filter.Eventually.of_forall qf); have hζ_𝒪 : spectralNorm F₀ E₁ ζ ≤ 1 := (by rw [show ζ = (ζ - x) + x from by ring]; exact (nSN _ _).trans (max_le (hζ_close.trans qc.le) hx)); let ζ_𝒪 : 𝒪 := ⟨ζ, hζ_𝒪⟩; have hζ_mod : Ideal.Quotient.mk 𝔪 ζ_𝒪 = q9 := (by rw [eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; show spectralNorm F₀ E₁ (x - ζ) < 1; rw [← neg_sub, sNn (aIA _)]; exact hζ_close.trans_lt qc); have qg := Algebra.IsIntegral.isIntegral (R := ZMod p) q9; let P := minpoly (ZMod p) q9; have qh : P.Monic := minpoly.monic qg
 have qi : 2 ≤ P.natDegree := by
  have hpos : 0 < P.natDegree := minpoly.natDegree_pos qg; by_contra hlt2; have qj : P.natDegree = 1 := (by omega)
  have qk : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
   ext k; rcases k with _ | _ | k
   · simp
   · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]; have hlc : P.coeff 1 = P.leadingCoeff := (by rw [Polynomial.leadingCoeff, qj]); rw [coeff_X_one, hlc, qh.leadingCoeff]
   · rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_X, if_neg (by omega)]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  have haev : Polynomial.aeval q9 P = 0 := minpoly.aeval (ZMod p) q9; rw [qk, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev; exact qa (-P.coeff 0) (by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left haev).symm)
 have hP_eval_ζ : Polynomial.eval₂ (zc p E₁) ζ P = 0 := by
  let w : E₁ := Polynomial.eval₂ (zc p E₁) ζ P; have ql : w = 𝒪.subtype (Polynomial.eval₂ (zc p 𝒪) ζ_𝒪 P) := (by rw [Polynomial.hom_eval₂]; dsimp only [w]; rw [eZ (zc p E₁) (𝒪.subtype.comp (zc p 𝒪))]; rfl)
  have qm : spectralNorm F₀ E₁ w < 1 := show (⟨w, ql ▸ (Polynomial.eval₂ _ ζ_𝒪 P).2⟩ : 𝒪) ∈ 𝔪 from by
   rw [← Ideal.Quotient.eq_zero_iff_mem, show (⟨w, ql ▸ (Polynomial.eval₂ _ ζ_𝒪 P).2⟩ : 𝒪) = Polynomial.eval₂ (zc p 𝒪) ζ_𝒪 P from Subtype.ext ql, Polynomial.hom_eval₂, hζ_mod, eZ ((Ideal.Quotient.mk 𝔪).comp (zc p 𝒪)) (algebraMap (ZMod p) κ)]; exact minpoly.aeval (ZMod p) q9
  have qn : w ^ q = w := (by change (iterateFrobenius E₁ p q4) w = w; dsimp only [w]; rw [Polynomial.hom_eval₂]; change Polynomial.eval₂ _ (ζ ^ q) P = _; rw [hζ_pow]; congr 1; exact eZ _ _); by_contra hw0; have qo := pow_lt_self_of_lt_one₀ (spectralNorm_zero_lt hw0 (aIA w)) qm (by omega : 1 < q); rw [← sNp, qn] at qo; exact lt_irrefl _ qo
 let d := P.natDegree
 have qp : LinearIndependent (ZMod p) (fun i : Fin d => q9 ^ (i : ℕ)) := by
  let hpb := IntermediateField.adjoin.powerBasis qg; have hdim : hpb.dim = d := IntermediateField.adjoin.powerBasis_dim qg; rw [Fintype.linearIndependent_iff]; intro g hsum i
  have hsum' : (∑ j : Fin hpb.dim, g (Fin.cast hdim j) • hpb.basis j : IntermediateField.adjoin (ZMod p) ({q9} : Set κ)) = 0 := Subtype.ext (by
   rw [aCS, ZeroMemClass.coe_zero]; have ht : ∀ j : Fin hpb.dim, ((g (Fin.cast hdim j) • hpb.basis j : IntermediateField.adjoin (ZMod p) ({q9} : Set κ)) : κ) = g (Fin.cast hdim j) • q9 ^ (j : ℕ) := fun j => by simp [hpb, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen]
   simp_rw [ht]; rw [← hsum]; exact Fintype.sum_equiv (finCongr hdim) _ _ fun j => by simp)
  simpa using Fintype.linearIndependent_iff.mp hpb.basis.linearIndependent _ hsum' (Fin.cast hdim.symm i)
 have hli_ζ : LinearIndependent F₀ (fun i : Fin d => ζ ^ (i : ℕ)) := (by simpa [ζ_𝒪] using q3 (fun i : Fin d => ζ_𝒪 ^ (i : ℕ)) (by convert qp using 1; funext i; rw [map_pow, hζ_mod]))
 have hmin_ζ_eq : (minpoly F₀ ζ).natDegree = d := le_antisymm (by
  have haev : Polynomial.aeval ζ (P.map (zc p F₀)) = 0 := (by rw [Polynomial.aeval_def, Polynomial.eval₂_map, eZ ((algebraMap F₀ E₁).comp (zc p F₀)) (zc p E₁)]; exact hP_eval_ζ)
  exact (natDegree_le_of_dvd (minpoly.dvd F₀ ζ haev) (qh.map _).ne_zero).trans_eq (natDegree_map_eq_of_injective (RingHom.injective _) P)) (by
  rw [← iAF (Algebra.IsIntegral.isIntegral (R := F₀) ζ)]; have qq : LinearIndependent F₀ (fun i : Fin d => (⟨ζ ^ (i : ℕ), pow_mem (iSub F₀ {ζ} (Set.mem_singleton ζ)) (i : ℕ)⟩ : IntermediateField.adjoin F₀ ({ζ} : Set E₁))) := Fintype.linearIndependent_iff.mpr fun g hs => Fintype.linearIndependent_iff.mp hli_ζ g (by simpa [aCS] using congr_arg Subtype.val hs); simpa using qq.fintype_card_le_finrank)
 let Lζ : IFd F₀ E₁ := IntermediateField.adjoin F₀ ({ζ} : Set E₁)
 have hu₀_mem_Lζ : u₀ ∈ Lζ := by
  rw [← IsGalois.fixedField_fixingSubgroup Lζ]; intro ⟨σ, hσ⟩
  have qr : Lζ.fixingSubgroup ≠ ⊤ := fun htop => by
   have h1 : Module.finrank F₀ Lζ = 1 := (by rw [show Lζ = ⊥ from by rw [← IsGalois.fixedField_fixingSubgroup Lζ, htop, ← IsGalois.fixedField_fixingSubgroup (⊥ : IFd F₀ E₁)]; congr 1; symm; exact eq_top_iff.mpr fun τ _ ⟨y, hy⟩ => by obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hy; exact τ.commutes c, IntermediateField.finrank_bot]); rw [iAF (aII ζ), hmin_ζ_eq] at h1; omega
  let Hζ : AddSubgroup (ZMod (p ^ m)) :=
   { carrier := { z | ∃ τ ∈ Lζ.fixingSubgroup, (zmodEquivTrunc p m).symm (mTA (ψ τ)) = z }
     zero_mem' := ⟨1, Lζ.fixingSubgroup.one_mem, by simp⟩
     add_mem' := by rintro _ _ ⟨τ₁, h₁, rfl⟩ ⟨τ₂, h₂, rfl⟩; exact ⟨τ₁ * τ₂, Lζ.fixingSubgroup.mul_mem h₁ h₂, by rw [map_mul, toAdd_mul, map_add]⟩
     neg_mem' := by rintro _ ⟨τ, hτ, rfl⟩; exact ⟨τ⁻¹, Lζ.fixingSubgroup.inv_mem hτ, by rw [map_inv, toAdd_inv, map_neg]⟩ }
  have hHζ_ne : Hζ ≠ ⊤ := fun htop => qr (eq_top_iff.mpr fun τ _ => by
   obtain ⟨τ', hτ', heq⟩ := show (zmodEquivTrunc p m).symm (mTA (ψ τ)) ∈ Hζ from htop ▸ trivial; rwa [← hψ_inj (Multiplicative.toAdd.injective ((zmodEquivTrunc p m).symm.injective heq))])
  exact hu₀_fix σ (zmk0 p m hm Hζ hHζ_ne _ ⟨σ, hσ, rfl⟩)
 let hpb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F₀) ζ); have hdim : hpb.dim = d := (IntermediateField.adjoin.powerBasis_dim _).trans hmin_ζ_eq; let g : Fin d → F₀ := fun i => hpb.basis.repr ⟨u₀, hu₀_mem_Lζ⟩ (Fin.cast hdim.symm i); have hg : u₀ = ∑ i : Fin d, g i • ζ ^ (i : ℕ) := (by have hval := congr_arg Subtype.val (hpb.basis.sum_repr ⟨u₀, hu₀_mem_Lζ⟩); rw [aCS] at hval; change _ = u₀ at hval; rw [← hval]; exact (Fintype.sum_equiv (finCongr hdim.symm) _ _ fun i => by simp [g, hpb, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen]).symm)
 have qs : ∃ i, g i ≠ 0 := (by by_contra h0; push Not at h0; have hu0 : u₀ = 0 := (by rw [hg]; simp [h0]); dsimp only at hu₀_norm_pow; rw [hu0, sN0, zero_pow hp.out.ne_zero] at hu₀_norm_pow; norm_num at hu₀_norm_pow); obtain ⟨j, hgj, hu₀_norm⟩ := q0 (fun i : Fin d => ζ_𝒪 ^ (i : ℕ)) (by convert qp using 1; funext i; rw [map_pow, hζ_mod]) g qs; obtain ⟨k, hk⟩ := lNz p (g j) hgj; have hexp : k * (p : ℤ) = 1 := StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) (by rw [zpow_mul, zpow_natCast, ← hk, ← show spectralNorm F₀ E₁ u₀ = ‖g j‖ from by simpa [hg, ζ_𝒪] using hu₀_norm, hu₀_norm_pow]; norm_num); exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨k, by push_cast; linarith⟩)
private theorem lun (m : ℕ)
    (E₁ : Type*) [Field E₁] [Algebra (LS (ZMod p)) E₁]
    [FD (LS (ZMod p)) E₁] [IsGalois (LS (ZMod p)) E₁]
    (hrank : Module.finrank (LS (ZMod p)) E₁ = p ^ m)
    (hres_trivial : let _ := lNN p
      have _ : CharP (LS (ZMod p)) p := lCP p
      have _ : CharP E₁ p := charP_of_injective_algebraMap (algebraMap (LS (ZMod p)) E₁).injective p
      ∀ x : E₁, spectralNorm (LS (ZMod p)) E₁ x ≤ 1 →
        ∃ c : ZMod p, spectralNorm (LS (ZMod p)) E₁ (x - zc p E₁ c) < 1) :
    let _ := lNN p
    ∃ π : E₁, spectralNorm (LS (ZMod p)) E₁ π = (2 : ℝ) ^ (-(1 : ℝ) / (p ^ m : ℝ)) ∧
      ∀ σ : E₁ ≃ₐ[LS (ZMod p)] E₁, ∃ α : E₁, spectralNorm (LS (ZMod p)) E₁ α ≤ 1 ∧ σ π = π + π ^ 2 * α := by
 classical
 let _ : NNF (LS (ZMod p)) := lNN p; have _ : IUD (LS (ZMod p)) := lUD p; have _ : CompleteSpace (LS (ZMod p)) := LaurentSeries.instLaurentSeriesComplete; have _ : CharP (LS (ZMod p)) p := lCP p; have _ : CharP E₁ p := charP_of_injective_algebraMap (algebraMap (LS (ZMod p)) E₁).injective p; let F₀ := LS (ZMod p); let T : F₀ := HahnSeries.single (1 : ℤ) (1 : ZMod p); have q0 : ‖T‖ = (2 : ℝ) ^ (-1 : ℤ) := lNs p 1; have q1 : T ≠ 0 := fun h0 => by have h1 : (0 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) := (by rw [← norm_zero (E := F₀), ← h0, q0]); norm_num at h1
 have q2 : (p ^ m : ℝ) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
 have q3 : ∀ y : E₁, y ≠ 0 → ∃ k : ℤ, spectralNorm F₀ E₁ y = (2 : ℝ) ^ (-(k : ℝ) / (p ^ m : ℝ)) := fun y hy => by
  obtain ⟨q_div, hq_div⟩ : (minpoly F₀ y).natDegree ∣ p ^ m := ⟨Module.finrank (IntermediateField.adjoin F₀ ({y} : Set E₁)) E₁, by rw [← hrank, ← iAF (aII y), Module.finrank_mul_finrank F₀ (IntermediateField.adjoin F₀ ({y} : Set E₁)) E₁]⟩; have q4 := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := F₀) y)
  have q5 : (minpoly F₀ y).coeff 0 ≠ 0 := fun h0 => by
   obtain ⟨u, hu⟩ := X_dvd_iff.mpr h0; rcases (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := F₀) y)).isUnit_or_isUnit hu with hX | ⟨v, hv⟩
   · exact Polynomial.not_isUnit_X hX
   · have q6 := minpoly.aeval F₀ y; rw [hu, map_mul, Polynomial.aeval_X] at q6; exact hy ((mul_eq_zero.mp q6).resolve_right fun hz => zero_ne_one (by have h1 := congr_arg (Polynomial.aeval y) v.inv_mul; rwa [map_mul, map_one, hv, hz, mul_zero] at h1))
  obtain ⟨k₀, hk₀⟩ := lNz p ((minpoly F₀ y).coeff 0) q5; refine ⟨-(k₀ * (q_div : ℤ)), ?_⟩; rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := F₀) (L := E₁) y, hk₀, ← Real.rpow_intCast (2 : ℝ) k₀, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; have q7 : (p ^ m : ℝ) = ((minpoly F₀ y).natDegree : ℝ) * (q_div : ℝ) := by exact_mod_cast hq_div
  have hdne : ((minpoly F₀ y).natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q4.ne'; have hqne : (q_div : ℝ) ≠ 0 := fun h0 => q2 (by rw [q7, h0, mul_zero]); rw [q7]; push_cast; field_simp [hdne, hqne]
 let S_val : AddSubgroup ℤ :=
  { carrier := { k | ∃ y : E₁, y ≠ 0 ∧ spectralNorm F₀ E₁ y = (2 : ℝ) ^ (-(k : ℝ) / (p ^ m : ℝ)) }
    zero_mem' := ⟨1, one_ne_zero, by simp [sN1]⟩
    add_mem' := by rintro _ _ ⟨y₁, hy₁, h1⟩ ⟨y₂, hy₂, h2⟩; exact ⟨y₁ * y₂, mul_ne_zero hy₁ hy₂, by rw [sNm, h1, h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring⟩
    neg_mem' := by rintro _ ⟨y, hy, h1⟩; exact ⟨y⁻¹, inv_ne_zero hy, by rw [sNi, h1, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; push_cast; ring⟩ }
 have q8 : (p ^ m : ℤ) ∈ S_val := ⟨algebraMap F₀ E₁ T, (_root_.map_ne_zero _).mpr q1, by rw [sNe, q0, ← Real.rpow_intCast (2 : ℝ) (-1)]; congr 1; push_cast; field_simp [q2]⟩; have q9 : ∃ d : ℕ, 0 < d ∧ (d : ℤ) ∈ S_val := ⟨p ^ m, pow_pos hp.out.pos m, q8⟩; let qa := Nat.find q9; have qb : 0 < qa ∧ (qa : ℤ) ∈ S_val := Nat.find_spec q9
 have qc : ∀ k : ℤ, k ∈ S_val → (qa : ℤ) ∣ k := fun k hk => by
  have qd : k % (qa : ℤ) ∈ S_val := (by have hq := S_val.zsmul_mem qb.2 (k / (qa : ℤ)); rw [zsmul_eq_mul] at hq; rw [show k % (qa : ℤ) = k - (k / (qa : ℤ)) * (qa : ℤ) from by linarith [Int.mul_ediv_add_emod k (qa : ℤ)]]; exact S_val.sub_mem hk hq); have hnn := Int.emod_nonneg k (Nat.cast_ne_zero.mpr qb.1.ne'); have hlt := Int.emod_lt_of_pos k (Nat.cast_pos.mpr qb.1); by_contra hnotdvd; have hne0 : k % (qa : ℤ) ≠ 0 := fun h0 => hnotdvd (Int.dvd_of_emod_eq_zero h0); have hpos : 0 < (k % (qa : ℤ)).toNat := (by omega); have hge := Nat.find_min' q9 ⟨hpos, by rwa [Int.toNat_of_nonneg hnn]⟩; omega
 obtain ⟨π, hπ_ne, hπ_norm⟩ := qb.2; have hπ_pos := spectralNorm_zero_lt hπ_ne (Algebra.IsAlgebraic.isAlgebraic (R := F₀) π)
 have hlt_one_le_π : ∀ y : E₁, spectralNorm F₀ E₁ y < 1 → spectralNorm F₀ E₁ y ≤ spectralNorm F₀ E₁ π := fun y hy => by
  by_cases hy0 : y = 0
  · rw [hy0, sN0]; exact sNN π
  · obtain ⟨k, hk⟩ := q3 y hy0; have qe : 0 < k := (by by_contra hle; push Not at hle; linarith [show 1 ≤ spectralNorm F₀ E₁ y from by rw [hk]; exact Real.one_le_rpow (by norm_num) (div_nonneg (by exact_mod_cast Int.neg_nonneg_of_nonpos hle) (by positivity))]); have hdk : ((qa : ℤ) : ℝ) ≤ (k : ℝ) := (by exact_mod_cast Int.le_of_dvd qe (qc k ⟨y, hy0, hk⟩)); rw [hk, hπ_norm]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (by push_cast at hdk ⊢; linarith) (by positivity))
 let qf := p ^ m / qa; have qg : qa * qf = p ^ m := Nat.mul_div_cancel' (Int.natCast_dvd_natCast.mp (qc _ q8))
 have hπ_pow_e : spectralNorm F₀ E₁ (π ^ qf) = spectralNorm F₀ E₁ (algebraMap F₀ E₁ T) := by
  rw [sNp, hπ_norm, sNe, q0, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast (2 : ℝ) (-1)]; congr 1; have hmr : (qa : ℝ) * (qf : ℝ) = (p ^ m : ℝ) := by exact_mod_cast qg
  push_cast; field_simp [q2]; linarith
 have qh : ∀ y : E₁, spectralNorm F₀ E₁ y ≤ 1 → ∃ (c : Fin qf → ZMod p) (z : E₁), spectralNorm F₀ E₁ z ≤ 1 ∧ y = (∑ i : Fin qf, zc p E₁ (c i) * π ^ (i : ℕ)) + algebraMap F₀ E₁ T * z := by
  have qi : ∀ k : ℕ, ∀ y : E₁, spectralNorm F₀ E₁ y ≤ 1 → ∃ (c : Fin k → ZMod p) (z : E₁), spectralNorm F₀ E₁ z ≤ 1 ∧ y = (∑ i : Fin k, zc p E₁ (c i) * π ^ (i : ℕ)) + π ^ k * z := fun k => by
   induction k with
   | zero => exact fun y hy => ⟨Fin.elim0, y, hy, by simp⟩
   | succ k ih =>
    intro y hy; obtain ⟨c₀, hc₀⟩ := hres_trivial y hy; let y' := (y - zc p E₁ c₀) / π; obtain ⟨c', z, hz, hy'_eq⟩ := ih y' (by dsimp only [y']; rw [sNd, div_le_one hπ_pos]; exact hlt_one_le_π _ hc₀); refine ⟨Fin.cons c₀ c', z, hz, ?_⟩; rw [Fin.sum_univ_succ, show y = zc p E₁ c₀ + π * y' from by dsimp only [y']; rw [mul_div_cancel₀ _ hπ_ne]; ring, hy'_eq, mul_add, mul_sum]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.cons_zero, Fin.cons_succ, Fin.val_succ]; rw [show (∑ i : Fin k, π * (zc p E₁ (c' i) * π ^ (i : ℕ))) = ∑ i : Fin k, zc p E₁ (c' i) * π ^ ((i : ℕ) + 1) from sum_congr rfl fun i _ => by rw [pow_succ]; ring, ← mul_assoc, ← pow_succ']; ring
  intro y hy; obtain ⟨c, z₀, hz₀, qo⟩ := qi qf y hy; let qj := π ^ qf / algebraMap F₀ E₁ T; have qk : algebraMap F₀ E₁ T ≠ 0 := (_root_.map_ne_zero _).mpr q1; refine ⟨c, qj * z₀, by rw [sNm, show spectralNorm F₀ E₁ qj = 1 from by dsimp only [qj]; rw [sNd, hπ_pow_e, div_self (spectralNorm_zero_lt qk (aIA _)).ne'], one_mul]; exact hz₀, by rw [qo]; congr 1; dsimp only [qj]; rw [← mul_assoc, mul_div_cancel₀ _ qk]⟩
 have ql : ∀ y : E₁, spectralNorm F₀ E₁ y ≤ 1 → y ∈ Submodule.span F₀ (Set.range fun i : Fin qf => π ^ (i : ℕ)) := fun y hy => by
  choose nextC nextZ hnextZ hnextEq using qh; let qm : ℕ → { z : E₁ // spectralNorm F₀ E₁ z ≤ 1 } := Nat.rec ⟨y, hy⟩ fun _ cur => ⟨nextZ cur.1 cur.2, hnextZ cur.1 cur.2⟩; let cSeq : ℕ → Fin qf → ZMod p := fun k => nextC (qm k).1 (qm k).2
  have qn : ∀ n : ℕ, y = (∑ i : Fin qf, algebraMap F₀ E₁ (∑ k ∈ range n, zc p F₀ (cSeq k i) * T ^ k) * π ^ (i : ℕ)) + algebraMap F₀ E₁ (T ^ n) * (qm n).1 := fun n => by
   induction n with
   | zero => simp [qm]
   | succ n ihn =>
    rw [ihn]; change _ = _ + _ * nextZ (qm n).1 (qm n).2
    conv_lhs => rw [hnextEq (qm n).1 (qm n).2]
    rw [mul_add, mul_sum, ← add_assoc, pow_succ, map_mul, mul_assoc]; congr 1; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [sum_range_succ, map_add, add_mul, map_mul, map_pow, m_zc p (algebraMap F₀ E₁)]; dsimp only [cSeq]; ring
  let f : Fin qf → F₀ := fun i => ((PowerSeries.mk fun k => cSeq k i : PS (ZMod p)) : LS (ZMod p))
  have qo : y = ∑ i : Fin qf, algebraMap F₀ E₁ (f i) * π ^ (i : ℕ) := sub_eq_zero.mp (eq_zero_of_map_spectralNorm_eq_zero (le_antisymm (by
   by_contra hpos; push Not at hpos; obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (2 : ℝ)⁻¹ < 1)
   have qp : spectralNorm F₀ E₁ (y - ∑ i : Fin qf, algebraMap F₀ E₁ (f i) * π ^ (i : ℕ)) ≤ ((2 : ℝ)⁻¹) ^ n := by
    rw [show y - ∑ i, algebraMap F₀ E₁ (f i) * π ^ (i : ℕ) = algebraMap F₀ E₁ (T ^ n) * (qm n).1 + -(∑ i, algebraMap F₀ E₁ (f i - ∑ k ∈ range n, zc p F₀ (cSeq k i) * T ^ k) * π ^ (i : ℕ)) from by
     conv_lhs => rw [qn n]
     rw [show ∀ a b c : E₁, (a + b) - c = b + -(c - a) from fun _ _ _ => by ring]; congr 2; rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by rw [map_sub, sub_mul]]
    refine (nSN _ _).trans (max_le ?_ ?_)
    · rw [sNm, sNe, norm_pow, q0, show (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ)⁻¹ from by norm_num]; exact (mul_le_mul_of_nonneg_left (qm n).2 (by positivity)).trans_eq (mul_one _)
    · rw [sNn (aIA _)]
      refine sNs univ _ (by positivity) fun i _ => ?_
      rw [sNm, sNe, sNp]; have hπ_le1 : spectralNorm F₀ E₁ π ≤ 1 := (by rw [hπ_norm]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))
      have qq : ‖f i - ∑ k ∈ range n, zc p F₀ (cSeq k i) * T ^ k‖ ≤ ((2 : ℝ)⁻¹) ^ n := by
       rw [show ((2 : ℝ)⁻¹) ^ n = (2 : ℝ) ^ (-(n : ℤ)) from by rw [zpow_neg, zpow_natCast, inv_pow], lNl p n]; intro d hd; rw [HahnSeries.coeff_sub]; have hsc : (∑ k ∈ range n, zc p F₀ (cSeq k i) * T ^ k).coeff d = ∑ k ∈ range n, if d = (k : ℤ) then cSeq k i else 0 := (by rw [show (∑ k ∈ range n, zc p F₀ (cSeq k i) * T ^ k).coeff d = ∑ k ∈ range n, (zc p F₀ (cSeq k i) * T ^ k).coeff d from by induction (range n) using Finset.induction_on with | empty => simp | insert a s ha ihs => rw [sum_insert ha, sum_insert ha, HahnSeries.coeff_add, ihs]]; exact sum_congr rfl fun k _ => by dsimp only [T]; rw [zc_hC p, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single]; convert rfl); rw [hsc]
       by_cases hd0 : 0 ≤ d
       · obtain ⟨dn, rfl⟩ := Int.eq_ofNat_of_zero_le hd0; rw [show (f i).coeff (dn : ℤ) = cSeq dn i from by dsimp only [f]; rw [LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk], sum_eq_single dn (fun k _ hkd => if_neg (by omega)) (fun h => (h (mem_range.mpr (by omega))).elim)]; simp
       · have hf0 : (f i).coeff d = 0 := by
          apply LaurentSeries.coeff_zero_of_lt_valuation (ZMod p) (D := 0) _ (by omega); have hle1 : Valued.v (f i) ≤ (1 : WithZero (Multiplicative ℤ)) := (by dsimp only [f]; rw [LaurentSeries.valuation_def, ← LaurentSeries.coe_algebraMap]; exact (PowerSeries.idealX (ZMod p)).valuation_le_one _); simpa [WithZero.exp_zero] using hle1
         rw [hf0, sum_eq_zero fun k _ => if_neg (by omega), sub_self]
      exact (mul_le_mul qq (pow_le_one₀ (sNN _) hπ_le1) (pow_nonneg (sNN _) _) (by positivity)).trans_eq (mul_one _)
   exact not_lt.mpr qp hn) (sNN _)) (aIA _))
  rw [qo]; exact Submodule.sum_mem _ fun i _ => by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
 have qr : ⊤ ≤ Submodule.span F₀ (Set.range fun i : Fin qf => π ^ (i : ℕ)) := fun y _ => by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, spectralNorm F₀ E₁ (algebraMap F₀ E₁ (T ^ n) * y) ≤ 1 := by
   by_cases hy0 : y = 0
   · exact ⟨0, by simp [hy0, sN0]⟩
   · have hpos := spectralNorm_zero_lt hy0 (Algebra.IsAlgebraic.isAlgebraic (R := F₀) y); obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hpos) (by norm_num : (2 : ℝ)⁻¹ < 1); refine ⟨n, ?_⟩; rw [sNm, sNe, norm_pow, q0, show (2 : ℝ) ^ (-1 : ℤ) = (2 : ℝ)⁻¹ from by norm_num]; have hle := mul_le_mul_of_nonneg_right hn.le hpos.le; rwa [inv_mul_cancel₀ hpos.ne'] at hle
  rw [show y = (T ^ n)⁻¹ • (algebraMap F₀ E₁ (T ^ n) * y) from by rw [Algebra.smul_def, map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((_root_.map_ne_zero _).mpr (pow_ne_zero n q1)), one_mul]]; exact Submodule.smul_mem _ _ (ql _ hn)
 have qs : p ^ m ≤ qf := (by rw [← hrank, show Module.finrank F₀ E₁ = Module.finrank F₀ (Submodule.span F₀ (Set.range fun i : Fin qf => π ^ (i : ℕ))) from by rw [eq_top_iff.mpr qr, finrank_top]]; have h1 : (Set.range fun i : Fin qf => π ^ (i : ℕ)).toFinset.card ≤ qf := (by rw [Set.toFinset_range]; exact card_image_le.trans (by simp)); exact (finrank_span_le_card _).trans h1); have qt : qa = 1 := (by nlinarith [qb.1, pow_pos hp.out.pos m]); refine ⟨π, by rw [hπ_norm, qt]; simp, fun σ => ?_⟩; have qu : spectralNorm F₀ E₁ (σ π / π) = 1 := (by rw [sNd, ← spectralNorm_eq_of_equiv σ π, div_self hπ_pos.ne']); obtain ⟨c, hc⟩ := hres_trivial (σ π / π) qu.le
 have qv : ∀ k : ℕ, spectralNorm F₀ E₁ (((σ ^ k) π) / π - zc p E₁ (c ^ k)) < 1 := fun k => by
  induction k with
  | zero => simp [div_self hπ_ne, sN0]
  | succ k ihk =>
   rw [show ((σ ^ (k + 1)) π) / π - zc p E₁ (c ^ (k + 1)) = σ (((σ ^ k) π) / π - zc p E₁ (c ^ k)) * (σ π / π) + zc p E₁ (c ^ k) * (σ π / π - zc p E₁ c) from by
    have hfix : σ (zc p E₁ (c ^ k)) = zc p E₁ (c ^ k) := m_zc p σ.toRingHom (c ^ k); rw [map_sub, map_div₀, pow_succ c k, map_mul, hfix, show σ ((σ ^ k) π) = (σ ^ (k + 1)) π from by rw [pow_succ']; rfl]; have hσne : σ π ≠ 0 := (_root_.map_ne_zero σ).mpr hπ_ne; field_simp [hπ_ne, hσne]; ring]
   refine (nSN _ _).trans_lt (max_lt ?_ ?_)
   · rw [sNm, ← spectralNorm_eq_of_equiv σ, qu, mul_one]; exact ihk
   · rw [sNm]; exact mul_lt_one_of_nonneg_of_lt_one_right (zm_s1 p (c ^ k)) (sNN _) hc
 have hσ_pow_pm : σ ^ (p ^ m) = 1 := (by rw [← show Fintype.card (E₁ ≃ₐ[F₀] E₁) = p ^ m from by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F₀ E₁, hrank]]; exact pow_card_eq_one)
 have qw : c ^ (p ^ m) = c := by
  have hall : ∀ n : ℕ, c ^ (p ^ n) = c := fun n => by induction n with | zero => simp | succ k ihk => rw [pow_succ, pow_mul, ihk, ZMod.pow_card]
  exact hall m
 have qx : c = 1 := (by have hpm := qv (p ^ m); rw [hσ_pow_pm, AlgEquiv.one_apply, div_self hπ_ne, qw] at hpm; by_contra hne1; have h1 : spectralNorm F₀ E₁ (zc p E₁ (1 - c)) = 1 := (pow_eq_one_iff_of_nonneg (sNN _) (Nat.sub_ne_zero_of_lt hp.out.one_lt)).mp (by rw [← sNp, ← map_pow, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (Ne.symm hne1)), map_one, sN1]); rw [map_sub, map_one] at h1; linarith); rw [qx, map_one] at hc; refine ⟨(σ π - π) / π ^ 2, ?_, by field_simp [hπ_ne]; ring⟩; rw [show (σ π - π) / π ^ 2 = (σ π / π - 1) / π from by field_simp [hπ_ne], sNd, div_le_one hπ_pos]; exact hlt_one_le_π _ hc
theorem urm (m : ℕ) (hm : 0 < m) :
    let _ := lNN p
    let _ := lUD p
    have _ : CharP (LS (ZMod p)) p := lCP p
    let T_inv : LS (ZMod p) := HahnSeries.single (-1 : ℤ) (1 : ZMod p)
    ∃ (u : TWV p m (AC (LS (ZMod p)))),
      wittFrob p m _ u - u = wittMap p m (algebraMap (LS (ZMod p)) _) (wittTeich p m _ T_inv) ∧
      let E₁ := IntermediateField.adjoin (LS (ZMod p)) (Set.range (fun i : Fin m => u.coeff i))
      FD (LS (ZMod p)) E₁ ∧ Module.finrank (LS (ZMod p)) E₁ = p ^ m ∧ IsGalois (LS (ZMod p)) E₁ ∧
      ∃ (τ : TWV p m (ZMod p) → (E₁ ≃ₐ[LS (ZMod p)] E₁)),
        τ 0 = 1 ∧ (∀ a b, τ (a + b) = τ a * τ b) ∧
        (∀ a (i : Fin m), (τ a ⟨u.coeff i, iSub _ _ ⟨i, rfl⟩⟩ : AC _) = (u - wittMap p m (zc p _) a).coeff i) ∧
        ∃ (π : E₁) (α : TWV p m (ZMod p) → E₁),
          spectralNorm (LS (ZMod p)) E₁ π = (2 : ℝ) ^ (-(1 : ℝ) / (p ^ m : ℝ)) ∧
          ∀ a, spectralNorm (LS (ZMod p)) E₁ (α a) ≤ 1 ∧ τ a π = π + π ^ 2 * α a := by
 classical
 let _ : NNF (LS (ZMod p)) := lNN p; have _ : IUD (LS (ZMod p)) := lUD p; have _ : CompleteSpace (LS (ZMod p)) := LaurentSeries.instLaurentSeriesComplete; have _ : CharP (LS (ZMod p)) p := lCP p; let F₀ := LS (ZMod p); let T_inv : F₀ := HahnSeries.single (-1 : ℤ) (1 : ZMod p); have q0 : ‖T_inv‖ = 2 := (by simpa using lNs p (-1)); obtain ⟨u, hu⟩ := ex_asw p m (wittTeich p m F₀ T_inv); let E₁ := IntermediateField.adjoin F₀ (Set.range fun i : Fin m => u.coeff i); obtain ⟨hfin, -, -⟩ := asw_p p m (wittTeich p m F₀ T_inv) u hu; obtain ⟨hgal, -, ψ, hψ_inj, hψ_spec⟩ := asw_g p m (wittTeich p m F₀ T_inv) u hu; have _ : FD F₀ E₁ := hfin; have _ : IsGalois F₀ E₁ := hgal; let uE : TWV p m E₁ := wMk p fun i => ⟨u.coeff i, iSub F₀ _ ⟨i, rfl⟩⟩; let u₀ : E₁ := uE.coeff ⟨0, hm⟩; have q1 : wSP p 0 = 0 := (by rw [wSP, WittVector.wittSub_zero]; ring)
 have q2 : u₀ ^ p - u₀ = algebraMap F₀ E₁ T_inv := Subtype.ext (by
  have h0 := congr_arg (fun z : TWV p m (AC F₀) => z.coeff ⟨0, hm⟩) hu; rw [wSub_c, wittFrob_coeff, wittMap_coeff, wittTeich_coeff_zero, q1, peval, map_zero, add_zero] at h0; simpa [u₀, uE] using h0)
 have q3 : spectralNorm F₀ E₁ u₀ ^ p = 2 := (by have hgt1 : 1 < spectralNorm F₀ E₁ u₀ := (by by_contra hle; push Not at hle; have h1 : spectralNorm F₀ E₁ (u₀ ^ p - u₀) ≤ 1 := (by rw [sub_eq_add_neg]; exact (nSN _ _).trans (max_le (by rw [sNp]; exact pow_le_one₀ (sNN _) hle) (by rw [sNn (aIA _)]; exact hle))); rw [q2, sNe, q0] at h1; linarith); have hdom := sNl (by rw [sNn (aIA _), sNp]; exact lt_self_pow₀ hgt1 hp.out.one_lt : spectralNorm F₀ E₁ (-u₀) < spectralNorm F₀ E₁ (u₀ ^ p)); rw [← sub_eq_add_neg, q2, sNe, q0, sNp] at hdom; exact hdom.symm)
 have q4 : ∀ σ : E₁ ≃ₐ[F₀] E₁, (mTA (ψ σ)).coeff ⟨0, hm⟩ = 0 → σ u₀ = u₀ := fun σ h0 => by
  have q5 := congr_arg (fun z : TWV p m E₁ => z.coeff ⟨0, hm⟩) (hψ_spec σ); rw [wittMap_coeff, h0, map_zero, wSub_c, wittMap_coeff, q1, peval, map_zero, add_zero] at q5; exact sub_eq_zero.mp q5.symm
 have hψ_surj : Function.Surjective ψ := by
  let H : AddSubgroup (ZMod (p ^ m)) :=
   { carrier := { z | ∃ σ : E₁ ≃ₐ[F₀] E₁, (zmodEquivTrunc p m).symm (mTA (ψ σ)) = z }
     zero_mem' := ⟨1, by simp⟩
     add_mem' := by rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩; exact ⟨σ * τ, by rw [map_mul, toAdd_mul, map_add]⟩
     neg_mem' := by rintro _ ⟨σ, rfl⟩; exact ⟨σ⁻¹, by rw [map_inv, toAdd_inv, map_neg]⟩ }
  have q6 : H = ⊤ := by
   by_contra hne; have q7 : u₀ ∈ (⊥ : IFd F₀ E₁) := (by rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IFd F₀ E₁)]; intro ⟨σ, _⟩; exact q4 σ (zmk0 p m hm H hne _ ⟨σ, rfl⟩)); obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp q7; have h1 : ‖c‖ ^ p = 2 := (by rw [← spectralNorm_extends (L := E₁) c, hc, q3]); have hc0 : c ≠ 0 := fun h0 => by have h2 : (0 : ℝ) ^ p = 2 := (by rw [← norm_zero (E := F₀), ← h0, h1]); rw [zero_pow hp.out.ne_zero] at h2; norm_num at h2
   obtain ⟨k, hk⟩ := lNz p c hc0; have hexp : k * (p : ℤ) = 1 := StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) (by rw [zpow_mul, zpow_natCast, ← hk, h1]; norm_num); exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨k, by push_cast; linarith⟩)
  intro y; obtain ⟨σ, hσ⟩ := show (zmodEquivTrunc p m).symm (mTA y) ∈ H from q6 ▸ trivial; exact ⟨σ, Multiplicative.toAdd.injective ((zmodEquivTrunc p m).symm.injective hσ)⟩
 have q8 : Module.finrank F₀ E₁ = p ^ m := (by rw [← IsGalois.card_aut_eq_finrank F₀ E₁, Nat.card_eq_fintype_card, Fintype.card_of_bijective ⟨hψ_inj, hψ_surj⟩, Fintype.card_congr mTA]; exact card_zmod p m); let ψEquiv := MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩; let τ : TWV p m (ZMod p) → (E₁ ≃ₐ[F₀] E₁) := fun a => ψEquiv.symm (Multiplicative.ofAdd (-a))
 have hτ_u : ∀ a (i : Fin m), (τ a ⟨u.coeff i, iSub F₀ _ ⟨i, rfl⟩⟩ : AC F₀) = (u - wittMap p m (zc p (AC F₀)) a).coeff i := fun a i => by
  have h1 := hψ_spec (τ a); rw [show mTA (ψ (τ a)) = -a from by change mTA (ψEquiv (ψEquiv.symm _)) = _; simp, map_neg] at h1; have h2 : wittMap p m (τ a).toRingHom uE = uE - wittMap p m (zc p E₁) a := eq_sub_iff_add_eq.mpr (by rw [eq_add_of_sub_eq h1.symm]; ring); have h3 : wittMap p m E₁.val.toRingHom (wittMap p m (τ a).toRingHom uE) = u - wittMap p m (zc p (AC F₀)) a := (by rw [h2, map_sub, wM_ca, show wittMap p m E₁.val.toRingHom uE = u from twE fun j => by simp [uE, wittMap_coeff], eZ (E₁.val.toRingHom.comp (zc p E₁)) (zc p (AC F₀))]); simpa [wittMap_coeff, uE] using congr_arg (fun z : TWV p m (AC F₀) => z.coeff i) h3
 obtain ⟨π, hπ_norm, hπ_act⟩ := lun p m E₁ q8 (lrt p m hm E₁ q8 ψ hψ_inj u₀ q3 q4); choose α hα using fun a => hπ_act (τ a); exact ⟨u, hu, hfin, q8, hgal, τ, by simp [τ], fun a b => by change ψEquiv.symm (Multiplicative.ofAdd (-(a + b))) = ψEquiv.symm (Multiplicative.ofAdd (-a)) * ψEquiv.symm (Multiplicative.ofAdd (-b)); rw [neg_add, ofAdd_add, map_mul], hτ_u, π, α, hπ_norm, hα⟩
end UniversalRamified
section WildDomination
set_option maxHeartbeats 800000 in
private theorem thL (p m : ℕ) [hp : Fact p.Prime]
    (E₁ : Type) [Field E₁] [Algebra (LS (ZMod p)) E₁] [FD (LS (ZMod p)) E₁] [CharP E₁ p]
    (hrank : Module.finrank (LS (ZMod p)) E₁ = p ^ m) (uE : TWV p m E₁)
    (huE : have _ : CharP (LS (ZMod p)) p := lCP p
      wittFrob p m E₁ uE - uE = wittMap p m (algebraMap (LS (ZMod p)) E₁) (wittTeich p m (LS (ZMod p)) (HahnSeries.single (-1 : ℤ) (1 : ZMod p))))
    (huE_gen : Algebra.adjoin (LS (ZMod p)) (Set.range (fun i : Fin m => uE.coeff i)) = ⊤)
    (τ : TWV p m (ZMod p) → (E₁ ≃ₐ[LS (ZMod p)] E₁)) (hτ_add : ∀ a b, τ (a + b) = τ a * τ b)
    (hτ_u : ∀ a, wittMap p m (τ a).toRingHom uE = uE - wittMap p m (zc p E₁) a)
    (π : E₁) (α : TWV p m (ZMod p) → E₁) (hπ_act : ∀ a, τ a π = π + π ^ 2 * α a) :
    have _ : CharP (LS (ZMod p)) p := lCP p
    let ℛ := MvP (Fin m) E₁
    let B₀ : Subring ℛ := (wSub p m (LS (ZMod p))).toSubring.map (MvPolynomial.map (algebraMap (LS (ZMod p)) E₁))
    let xv : TWV p m ℛ := vVec p m E₁ + wittMap p m MvPolynomial.C uE
    let θ : ℛ := ∑ a, MvPolynomial.map (zc p E₁) (wS p m (ZMod p) a (tEl p m)) * MvPolynomial.C (τ a π)
    θ ∈ Subring.closure ((B₀ : Set ℛ) ∪ Set.range (fun i : Fin m => xv.coeff i)) ∧
      θ = MvPolynomial.C π + MvPolynomial.C (π ^ 2) * ∑ a, MvPolynomial.map (zc p E₁) (wS p m (ZMod p) a (tEl p m)) * MvPolynomial.C (α a) := by
 classical
 have _ : CharP (LS (ZMod p)) p := lCP p; have _ : CharP (MvP (Fin m) E₁) p := charP_of_injective_ringHom (C_injective (Fin m) E₁) p; dsimp only; let F₀ := LS (ZMod p); let ℛ := MvP (Fin m) E₁; let ιFE : MvP (Fin m) F₀ →+* ℛ := MvPolynomial.map (algebraMap F₀ E₁); have hιFE_inj : fInj ιFE := map_injective _ (algebraMap F₀ E₁).injective; let B₀ : Subring ℛ := (wSub p m F₀).toSubring.map ιFE; let xv : TWV p m ℛ := vVec p m E₁ + wittMap p m MvPolynomial.C uE; let L_S : Subring ℛ := Subring.closure ((B₀ : Set ℛ) ∪ Set.range fun i : Fin m => xv.coeff i); let σe : TWV p m (ZMod p) → ℛ := fun a => MvPolynomial.map (zc p E₁) (wS p m (ZMod p) a (tEl p m)); let θ : ℛ := ∑ a, σe a * MvPolynomial.C (τ a π)
 have hθ_exp : θ = MvPolynomial.C π + MvPolynomial.C (π ^ 2) * ∑ a, σe a * MvPolynomial.C (α a) := (by dsimp only [θ]; simp_rw [show ∀ a, σe a * MvPolynomial.C (τ a π) = σe a * MvPolynomial.C π + MvPolynomial.C (π ^ 2) * (σe a * MvPolynomial.C (α a)) from fun a => by rw [hπ_act a, map_add, map_mul]; ring]; rw [sum_add_distrib, ← sum_mul, ← mul_sum, show (∑ a, σe a) = 1 from by dsimp only [σe]; rw [← map_sum, sum_wS p m, map_one], one_mul]); let eE := Module.finBasisOfFinrankEq F₀ E₁ hrank; let bW := wB p m F₀; have hιW : ∀ d, ιFE (wMn p m F₀ d) = wMn p m E₁ d := fun d => by dsimp only [wMn, ιFE]; rw [map_prod]; exact prod_congr rfl fun i _ => by rw [map_pow, MvPolynomial.map_X]
 let bF : (Fin m → Fin p) × Fin (p ^ m) → ℛ := fun idx => wMn p m E₁ idx.1 * MvPolynomial.C (eE idx.2)
 have q0 : LinearIndependent B₀ bF := Fintype.linearIndependent_iff.mpr fun c hsum => by
  choose c' hc' using fun idx => show ∃ q : wSub p m F₀, ιFE q.1 = (c idx : ℛ) from by obtain ⟨q, hq, he⟩ := (c idx).2; exact ⟨⟨q, hq⟩, he⟩
  let Pj : Fin (p ^ m) → MvP (Fin m) F₀ := fun j => ∑ d, (c' (d, j) : MvP (Fin m) F₀) * wMn p m F₀ d
  have hs0 : (∑ j, ιFE (Pj j) * MvPolynomial.C (eE j)) = 0 := by
   rw [← hsum, Fintype.sum_prod_type_right]; refine sum_congr rfl fun j _ => ?_
   dsimp only [Pj]; rw [map_sum, sum_mul]; exact sum_congr rfl fun d _ => by rw [map_mul, hc' (d, j), hιW]; change (c (d, j) : ℛ) * _ * _ = (c (d, j) : ℛ) * (_ * _); ring
  have hPj0 : ∀ j, Pj j = 0 := fun j => by
   apply MvPolynomial.ext; intro s; rw [MvPolynomial.coeff_zero]; have h0 : MvPolynomial.coeff s (∑ k, ιFE (Pj k) * MvPolynomial.C (eE k)) = 0 := by rw [hs0, MvPolynomial.coeff_zero]
   rw [MvPolynomial.coeff_sum] at h0; simp_rw [show ∀ k, MvPolynomial.coeff s (ιFE (Pj k) * MvPolynomial.C (eE k)) = ((Pj k).coeff s) • eE k from fun k => by dsimp only [ιFE]; rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Algebra.smul_def, mul_comm]] at h0; exact Fintype.linearIndependent_iff.mp eE.linearIndependent _ h0 j
  intro ⟨d, j⟩; have hc0 := Fintype.linearIndependent_iff.mp bW.linearIndependent (fun d' => c' (d', j)) (by rw [← hPj0 j]; exact sum_congr rfl fun d' _ => by rw [wB_a]; rfl) d; exact Subtype.ext (by rw [← hc' (d, j), hc0, ZeroMemClass.coe_zero, map_zero, ZeroMemClass.coe_zero])
 have hιg_eq : ∀ g : MvP (Fin m) F₀, ιFE g = ∑ d, (⟨ιFE (bW.repr g d).1, ⟨_, (bW.repr g d).2, rfl⟩⟩ : B₀).1 * wMn p m E₁ d := fun g => by
  conv_lhs => rw [← bW.sum_repr g]
  rw [map_sum]; exact sum_congr rfl fun d _ => by rw [show bW d = wMn p m F₀ d from by dsimp only [bW, wB]; rw [Module.Basis.coe_mk]]; change ιFE ((bW.repr g d).1 * _) = _; rw [map_mul, hιW]
 have q1 : ⊤ ≤ Submodule.span B₀ (Set.range bF) := fun f _ => by
  have hf : f = ∑ j, ιFE (∑ s ∈ f.support, MvPolynomial.monomial s (eE.repr (f.coeff s) j)) * MvPolynomial.C (eE j) := by
   conv_lhs => rw [f.as_sum]
   trans (∑ s ∈ f.support, ∑ j, ιFE (MvPolynomial.monomial s (eE.repr (f.coeff s) j)) * MvPolynomial.C (eE j))
   · refine sum_congr rfl fun s _ => ?_; conv_lhs => rw [← eE.sum_repr (f.coeff s)]
     rw [map_sum]; exact sum_congr rfl fun j _ => by dsimp only [ιFE]; rw [MvPolynomial.map_monomial, ← monomial_zero', monomial_mul, add_zero, Algebra.smul_def]
   · rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [map_sum, sum_mul]
  rw [hf]; exact Submodule.sum_mem _ fun j _ => by rw [hιg_eq, sum_mul]; exact Submodule.sum_mem _ fun d _ => by rw [mul_assoc]; exact Submodule.smul_mem _ (⟨ιFE (bW.repr _ d).1, ⟨_, (bW.repr _ d).2, rfl⟩⟩ : B₀) (subset_span ⟨(d, j), rfl⟩)
 have q2 : Module.finrank B₀ ℛ = p ^ m * p ^ m := (by rw [Module.finrank_eq_card_basis (Module.Basis.mk q0 q1)]; simp [Fintype.card_prod]); let xM : (Fin m → Fin p) → ℛ := fun b => ∏ i, (xv.coeff i) ^ (b i : ℕ)
 have q3 : wittFrob p m ℛ xv - xv = wittMap p m ιFE (wVec p m F₀ + wittTeich p m (MvP (Fin m) F₀) (MvPolynomial.C (HahnSeries.single (-1 : ℤ) (1 : ZMod p)))) := by
  rw [show wittFrob p m ℛ xv - xv = (wittFrob p m ℛ (vVec p m E₁) - vVec p m E₁) + (wittFrob p m ℛ (wittMap p m MvPolynomial.C uE) - wittMap p m MvPolynomial.C uE) from by dsimp only [xv]; rw [map_add]; ring, ← wittMap_wittFrob p m MvPolynomial.C uE, ← map_sub, huE, wM_ca, map_add]; congr 1
  · dsimp only [wVec]; rw [map_sub, wittMap_wittFrob p m ιFE, show wittMap p m ιFE (vVec p m F₀) = vVec p m E₁ from twE fun i => by simp only [vVec, wittMap_coeff, coeff_mk]; exact MvPolynomial.map_X _ i]
  · exact twE fun i => by
     rw [wittMap_coeff, wittMap_coeff]
     by_cases hi : i.1 = 0
     · rw [show i = ⟨0, hi ▸ i.2⟩ from Fin.ext hi, wittTeich_coeff_zero, wittTeich_coeff_zero]; simp only [ιFE, MvPolynomial.map_C]; rfl
     · rw [wittTeich_coeff_pos p m F₀ _ i (Nat.pos_of_ne_zero hi), wittTeich_coeff_pos p m (MvP (Fin m) F₀) _ i (Nat.pos_of_ne_zero hi), map_zero, map_zero]
 have q4 : ∀ i : Fin m, (wittFrob p m ℛ xv - xv).coeff i ∈ B₀ := fun i => by
  rw [q3, wittMap_coeff]; let wL : TWV p m (wSub p m F₀) := wMk p fun j => ⟨(wVec p m F₀).coeff j, Algebra.subset_adjoin ⟨j, rfl⟩⟩; let tL : TWV p m (wSub p m F₀) := wMk p fun j => ⟨(wittTeich p m (MvP (Fin m) F₀) (MvPolynomial.C (HahnSeries.single (-1 : ℤ) (1 : ZMod p)))).coeff j, if hj : j.1 = 0 then by rw [show j = ⟨0, hj ▸ j.2⟩ from Fin.ext hj, wittTeich_coeff_zero]; exact Subalgebra.algebraMap_mem _ _ else by rw [wittTeich_coeff_pos p m (MvP (Fin m) F₀) _ j (Nat.pos_of_ne_zero hj)]; exact Subalgebra.zero_mem _⟩; have hms : wittMap p m (wSub p m F₀).val.toRingHom (wL + tL) = wVec p m F₀ + wittTeich p m (MvP (Fin m) F₀) (MvPolynomial.C (HahnSeries.single (-1 : ℤ) (1 : ZMod p))) := (by rw [map_add]; congr 1 <;> (apply twE; intro j; simp [wL, tL, wittMap_coeff])); refine ⟨((wL + tL).coeff i).1, ((wL + tL).coeff i).2, ?_⟩
  have hi := congr_arg (fun z : TWV p m (MvP (Fin m) F₀) => z.coeff i) hms; simp only [wittMap_coeff] at hi; congr 1
 let Rk : ℕ → Subring ℛ := fun k => Subring.closure ((B₀ : Set ℛ) ∪ { r | ∃ j : Fin m, j.1 < k ∧ r = xv.coeff j }); let xSp : ℕ → Submodule B₀ ℛ := fun k => Submodule.span B₀ { r | ∃ b : Fin m → Fin p, (∀ i : Fin m, k ≤ i.1 → b i = 0) ∧ r = xM b }; have q5 : ∀ k, (1 : ℛ) ∈ xSp k := fun k => subset_span ⟨0, fun _ _ => rfl, by simp [xM]⟩
 have q6 : ∀ {A : Subring ℛ} (S : Submodule A ℛ) (c : A) (a b : ℛ), b * a ∈ S → b * (c • a) ∈ S := fun S c a b h => by
  have h' := S.smul_mem c h; change (c : ℛ) * _ ∈ S at h'; rwa [show b * (c • a) = (c : ℛ) * (b * a) from by change _ * ((c : ℛ) * a) = _; ring]
 have q7 : ∀ {A : Subring ℛ} (S : Submodule A ℛ) (c : A) (a b : ℛ), a * b ∈ S → (c • a) * b ∈ S := fun S c a b h => by
  have h' := S.smul_mem c h; change (c : ℛ) * _ ∈ S at h'; rwa [show (c • a) * b = (c : ℛ) * (a * b) from by change ((c : ℛ) * a) * _ = _; ring]
 have q8 : ∀ k, k ≤ m → ∀ r ∈ Rk k, r ∈ xSp k := fun k => by
  induction k with
  | zero =>
   intro _ r hr; have h := (xSp 0).smul_mem ⟨r, Subring.closure_le.mpr (by rintro z (hz | ⟨j, hj, _⟩); exact hz; exact (Nat.not_lt_zero _ hj).elim) hr⟩ (q5 0); change r * 1 ∈ xSp 0 at h; rwa [mul_one] at h
  | succ k ih =>
   intro hk_le; have hk : k < m := Nat.lt_of_succ_le hk_le; let j₀ : Fin m := ⟨k, hk⟩; have q9 : B₀ ≤ Rk k := fun _ hz => Subring.subset_closure (Or.inl hz); have qa : ∀ j : Fin m, j.1 < k → xv.coeff j ∈ Rk k := fun j hj => Subring.subset_closure (Or.inr ⟨j, hj, rfl⟩)
   have qb : ∃ s_k ∈ Rk k, (xv.coeff j₀) ^ p = xv.coeff j₀ + s_k := by
    have hsub := wSub_c p m (wittFrob p m ℛ xv) xv j₀; rw [wittFrob_coeff] at hsub; let fv : Fin 2 × ℕ → Rk k := fun v => if hv : v.2 < k then if v.1 = 0 then ⟨(xv.coeff ⟨v.2, lt_trans hv hk⟩) ^ p, (Rk k).pow_mem (qa _ hv) p⟩ else ⟨xv.coeff ⟨v.2, lt_trans hv hk⟩, qa _ hv⟩ else 0; let vS : Rk k := MvPolynomial.eval₂ (Int.castRingHom (Rk k)) fv (wSP p k)
    have heq : peval (wSP p k) ![(wittFrob p m ℛ xv).out.coeff, xv.out.coeff] = vS.1 := by
     change MvPolynomial.eval₂Hom (Int.castRingHom ℛ) _ _ = (Rk k).subtype (MvPolynomial.eval₂ _ fv _); rw [MvPolynomial.hom_eval₂]; change MvPolynomial.eval₂Hom _ _ _ = MvPolynomial.eval₂Hom ((Rk k).subtype.comp (Int.castRingHom (Rk k))) ((Rk k).subtype ∘ fv) _; refine eval₂Hom_congr' (RingHom.ext_int _ _) (fun v hv _ => ?_) rfl; rcases v with ⟨vi, vj⟩; have hlt : vj < k := mem_range.mp (mem_product.mp (wSP_v p k hv)).2
     by_cases hvi : vi = 0
     · subst hvi; simp only [Function.uncurry, Function.comp_apply, fv, dif_pos hlt, ↓reduceIte, Matrix.cons_val_zero, Subring.coe_subtype]; rw [coeff_out (wittFrob p m ℛ xv) ⟨vj, lt_trans hlt hk⟩, wittFrob_coeff]
     · have h1 : vi = 1 := (by omega); subst h1; simp only [Function.uncurry, Function.comp_apply, fv, dif_pos hlt, hvi, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Subring.coe_subtype]; exact coeff_out xv ⟨vj, lt_trans hlt hk⟩
    exact ⟨(wittFrob p m ℛ xv - xv).coeff j₀ - vS.1, (Rk k).sub_mem (q9 (q4 j₀)) vS.2, by rw [← heq, hsub]; ring⟩
   obtain ⟨s_k, hs_k, hxj0_eq⟩ := qb; let T : Submodule (Rk k) ℛ := Submodule.span (Rk k) (Set.range fun t : Fin p => (xv.coeff j₀) ^ (t : ℕ)); have hT1 : (1 : ℛ) ∈ T := (by rw [show (1 : ℛ) = (xv.coeff j₀) ^ ((⟨0, hp.out.pos⟩ : Fin p) : ℕ) from by simp]; exact subset_span ⟨⟨0, hp.out.pos⟩, rfl⟩)
   have hTx : ∀ r ∈ T, xv.coeff j₀ * r ∈ T := fun r hr => span_induction (by
    rintro _ ⟨t, rfl⟩; rw [show xv.coeff j₀ * (xv.coeff j₀) ^ (t : ℕ) = (xv.coeff j₀) ^ (t.1 + 1) from by rw [pow_succ']]
    by_cases ht : t.1 + 1 < p
    · exact subset_span ⟨⟨t.1 + 1, ht⟩, rfl⟩
    · rw [show t.1 + 1 = p from by omega, hxj0_eq]; exact Submodule.add_mem _ (by rw [show xv.coeff j₀ = (xv.coeff j₀) ^ ((⟨1, hp.out.one_lt⟩ : Fin p) : ℕ) from by simp]; exact subset_span ⟨⟨1, hp.out.one_lt⟩, rfl⟩) (by have h := T.smul_mem ⟨s_k, hs_k⟩ hT1; change s_k * 1 ∈ T at h; rwa [mul_one] at h)) (by simp) (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb) (fun c a _ ha => q6 T c a _ ha) hr
   have hTm : ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ * r₂ ∈ T := fun r₁ hr₁ r₂ hr₂ => span_induction (by
    rintro _ ⟨t, rfl⟩; dsimp only; induction (t : ℕ) with | zero => simpa using hr₂ | succ n ihn => rw [pow_succ', mul_assoc]; exact hTx _ ihn) (by simp) (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb) (fun c a _ ha => q7 T c a _ ha) hr₁
   let Tring : Subring ℛ := { carrier := T, mul_mem' := fun ha hb => hTm _ ha _ hb, one_mem' := hT1, add_mem' := fun ha hb => Submodule.add_mem _ ha hb, zero_mem' := Submodule.zero_mem _, neg_mem' := fun ha => Submodule.neg_mem _ ha }
   have qc : Rk (k + 1) ≤ Tring := Subring.closure_le.mpr (by
    rintro z (hz | ⟨j, hj, rfl⟩)
    · have h := T.smul_mem ⟨z, q9 hz⟩ hT1; change z * 1 ∈ T at h; rwa [mul_one] at h
    · by_cases hjk : j.1 < k
      · have h := T.smul_mem ⟨xv.coeff j, qa j hjk⟩ hT1; change xv.coeff j * 1 ∈ T at h; rwa [mul_one] at h
      · rw [show j = j₀ from Fin.ext (by dsimp [j₀]; omega)]; have h := hTx 1 hT1; rwa [mul_one] at h)
   have qd : ∀ g ∈ xSp k, ∀ t : Fin p, g * (xv.coeff j₀) ^ (t : ℕ) ∈ xSp (k + 1) := fun g hg t => span_induction (by
    rintro _ ⟨b, hb, rfl⟩; let b' := Function.update b j₀ t; have hpr : xM b * (xv.coeff j₀) ^ (t : ℕ) = xM b' := (by dsimp only [xM]; rw [← mul_prod_erase univ _ (mem_univ j₀), ← mul_prod_erase univ _ (mem_univ j₀), hb j₀ (le_refl k), Fin.val_zero, pow_zero, one_mul, show b' j₀ = t from by simp [b'], mul_comm]; congr 1; exact prod_congr rfl fun i hi => by simp [b', (mem_erase.mp hi).1]); rw [hpr]; exact subset_span ⟨b', fun i hi => by have hij : i ≠ j₀ := fun h => (by subst h; dsimp [j₀] at hi; omega); simp [b', hij, hb i (by omega)], rfl⟩) (by simp) (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb) (fun c a _ ha => q7 (xSp (k + 1)) c a _ ha) hg
   intro r hr; have hT_r : r ∈ T := qc hr; rw [Submodule.mem_span_range_iff_exists_fun] at hT_r; obtain ⟨f, rfl⟩ := hT_r; exact Submodule.sum_mem _ fun t _ => qd (f t).1 (ih (Nat.le_of_lt hk) (f t).1 (f t).2) t
 have qe : ∀ r ∈ L_S, r ∈ xSp m := fun r hr => q8 m (le_refl m) r ((Subring.closure_mono (by rintro z (hz | ⟨i, rfl⟩); exact Or.inl hz; exact Or.inr ⟨i, i.2, rfl⟩)) hr); let φ : (Fin m → Fin p) × (Fin m → Fin p) → ℛ := fun ab => wMn p m E₁ ab.1 * xM ab.2
 have hφ_top : ⊤ ≤ Submodule.span B₀ (Set.range φ) := by
  let Sφ : Submodule B₀ ℛ := Submodule.span B₀ (Set.range φ); have h1φ : (1 : ℛ) ∈ Sφ := (by rw [show (1 : ℛ) = φ (0, 0) from by simp [φ, wMn, xM]]; exact subset_span ⟨(0, 0), rfl⟩)
  have hw_x : ∀ g : MvP (Fin m) F₀, ∀ r ∈ xSp m, ιFE g * r ∈ Sφ := fun g r hr => by
   rw [hιg_eq g, sum_mul]; refine Submodule.sum_mem _ fun a _ => ?_; rw [mul_assoc]; exact Sφ.smul_mem ⟨ιFE (bW.repr g a).1, ⟨_, (bW.repr g a).2, rfl⟩⟩ (span_induction (by rintro _ ⟨b, _, rfl⟩; exact subset_span ⟨(a, b), rfl⟩) (by simp) (fun _ _ _ _ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂) (fun c r₁ _ h₁ => q6 Sφ c r₁ _ h₁) hr)
  have hSφ_m : ∀ r₁ ∈ Sφ, ∀ r₂ ∈ Sφ, r₁ * r₂ ∈ Sφ := fun r₁ hr₁ r₂ hr₂ => span_induction (by
   rintro _ ⟨⟨a₁, b₁⟩, rfl⟩; refine span_induction (by
    rintro _ ⟨⟨a₂, b₂⟩, rfl⟩; rw [show φ (a₁, b₁) * φ (a₂, b₂) = ιFE (wMn p m F₀ a₁ * wMn p m F₀ a₂) * (xM b₁ * xM b₂) from by dsimp only [φ]; rw [map_mul, hιW, hιW]; ring]; have qf : ∀ b, xM b ∈ L_S := fun b => L_S.prod_mem fun i _ => L_S.pow_mem (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) _; exact hw_x _ _ (qe _ (L_S.mul_mem (qf b₁) (qf b₂)))) (by simp) (fun _ _ _ _ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂) (fun c y _ hy => q6 Sφ c y _ hy) hr₂) (by simp) (fun _ _ _ _ h₁ h₂ => by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂) (fun c y _ hy => q7 Sφ c y _ hy) hr₁
  let Sφr : Subring ℛ := { carrier := Sφ, mul_mem' := fun ha hb => hSφ_m _ ha _ hb, one_mem' := h1φ, add_mem' := fun ha hb => Submodule.add_mem _ ha hb, zero_mem' := Submodule.zero_mem _, neg_mem' := fun ha => Submodule.neg_mem _ ha }; have qg : ∀ i : Fin m, MvPolynomial.X i ∈ Sφr := fun i => by change MvPolynomial.X i ∈ Sφ; rw [show (MvPolynomial.X i : ℛ) = ιFE (MvPolynomial.X i) * 1 from by rw [mul_one]; exact (MvPolynomial.map_X _ i).symm]; exact hw_x _ _ (q5 m)
  have qh : ∀ i : Fin m, xv.coeff i ∈ Sφr := fun i => by change xv.coeff i ∈ Sφ; rw [show xv.coeff i = ιFE 1 * xv.coeff i from by rw [map_one, one_mul]]; exact hw_x 1 _ (qe _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩)))
  have qi : ∀ i : Fin m, MvPolynomial.C (uE.coeff i) ∈ Sφr := fun i => by
   let xL : TWV p m Sφr := wMk p fun j => ⟨xv.coeff j, qh j⟩; let vL : TWV p m Sφr := wMk p fun j => ⟨(vVec p m E₁).coeff j, by simp [vVec, qg]⟩; have hd : wittMap p m Sφr.subtype (xL - vL) = wittMap p m MvPolynomial.C uE := (by rw [map_sub, show wittMap p m Sφr.subtype xL = xv from twE fun j => by simp [xL, wittMap_coeff], show wittMap p m Sφr.subtype vL = vVec p m E₁ from twE fun j => by simp [vL, wittMap_coeff]]; dsimp only [xv]; ring); have hi := congr_arg (fun z : TWV p m ℛ => z.coeff i) hd; simp only [wittMap_coeff, Subring.coe_subtype] at hi; rw [← hi]; exact ((xL - vL).coeff i).2
  have qj : ∀ z : E₁, MvPolynomial.C z ∈ Sφr := fun z => by
   have hz : z ∈ Algebra.adjoin F₀ (Set.range fun i : Fin m => uE.coeff i) := huE_gen ▸ trivial; exact Algebra.adjoin_induction (by rintro _ ⟨i, rfl⟩; exact qi i) (fun c => by have h := Sφ.smul_mem ⟨MvPolynomial.C (algebraMap F₀ E₁ c), ⟨MvPolynomial.C c, Subalgebra.algebraMap_mem _ c, MvPolynomial.map_C _ c⟩⟩ h1φ; change MvPolynomial.C _ * 1 ∈ Sφ at h; rwa [mul_one] at h) (fun _ _ _ _ ha hb => by rw [map_add]; exact Sφr.add_mem ha hb) (fun _ _ _ _ ha hb => by rw [map_mul]; exact Sφr.mul_mem ha hb) hz
  exact fun f _ => induction_on f qj (fun _ _ h₁ h₂ => Sφr.add_mem h₁ h₂) (fun _ i h₁ => Sφr.mul_mem h₁ (qg i))
 let φB := basisOfTopLeSpanOfCardEqFinrank φ hφ_top (by rw [q2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]); let γ : TWV p m (ZMod p) → (ℛ →+* ℛ) := fun g => MvPolynomial.eval₂Hom (MvPolynomial.C.comp (τ g).toRingHom) fun i => (vVec p m E₁ + wittMap p m (zc p ℛ) g).coeff i
 have hγ_ι : ∀ g P, γ g (ιFE P) = ιFE (wS p m F₀ g P) := fun g P => congrFun (congrArg DFunLike.coe (ringHom_ext (fun c => by
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; have hc : wS p m F₀ g (MvPolynomial.C c) = MvPolynomial.C c := AlgHom.commutes (wS p m F₀ g) c; rw [hc]; dsimp only [ιFE, γ]
  rw [MvPolynomial.map_C, eval₂Hom_C, RingHom.comp_apply]; change MvPolynomial.C (τ g (algebraMap F₀ E₁ c)) = _; rw [AlgEquiv.commutes]) (fun i => by
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; dsimp only [ιFE, γ]; rw [MvPolynomial.map_X, eval₂Hom_X', wS_X]; have h1 : wittMap p m ιFE (vVec p m F₀ + wittMap p m (MvPolynomial.C.comp (zc p F₀)) g) = vVec p m E₁ + wittMap p m (zc p ℛ) g := (by rw [map_add, wM_ca, show wittMap p m ιFE (vVec p m F₀) = vVec p m E₁ from twE fun j => by simp only [vVec, wittMap_coeff, coeff_mk]; exact MvPolynomial.map_X _ j, eZ (ιFE.comp (MvPolynomial.C.comp (zc p F₀))) (zc p ℛ)]); have hi := congr_arg (fun z : TWV p m ℛ => z.coeff i) h1; rw [wittMap_coeff] at hi; exact hi.symm) : (γ g).comp ιFE = ιFE.comp (wS p m F₀ g).toRingHom)) P
 have hγ_xV : ∀ g, wittMap p m (γ g) xv = xv := fun g => by
  dsimp only [xv]; rw [map_add, wM_ca]; have hv : wittMap p m (γ g) (vVec p m E₁) = vVec p m E₁ + wittMap p m (zc p ℛ) g := twE fun i => by simp only [vVec, wittMap_coeff, coeff_mk]; exact eval₂Hom_X' _ _ i
  have hu : wittMap p m ((γ g).comp MvPolynomial.C) uE = wittMap p m MvPolynomial.C uE - wittMap p m (zc p ℛ) g := (by rw [(RingHom.ext fun z => eval₂Hom_C _ _ z : (γ g).comp MvPolynomial.C = MvPolynomial.C.comp (τ g).toRingHom), ← wM_ca, hτ_u g, map_sub, wM_ca, eZ (MvPolynomial.C.comp (zc p E₁)) (zc p ℛ)]); rw [hv, hu]; ring
 have hγ_xM : ∀ g b, γ g (xM b) = xM b := fun g b => by dsimp only [xM]; rw [map_prod]; exact prod_congr rfl fun i _ => by rw [map_pow]; have hi := congr_arg (fun z : TWV p m ℛ => z.coeff i) (hγ_xV g); rw [wittMap_coeff] at hi; rw [hi]
 have hγ_θ : ∀ g, γ g θ = θ := fun g => by
  dsimp only [θ]; rw [map_sum]
  have ht : ∀ a, γ g (σe a * MvPolynomial.C (τ a π)) = σe (g + a) * MvPolynomial.C (τ (g + a) π) := fun a => by
   rw [map_mul]; congr 1
   · rw [show σe a = ιFE (MvPolynomial.map (zc p F₀) (wS p m (ZMod p) a (tEl p m))) from by dsimp only [σe, ιFE]; rw [MvPolynomial.map_map]; congr 2; exact eZ _ _, hγ_ι]
     have hcm : ∀ q, wS p m F₀ g (MvPolynomial.map (zc p F₀) q) = MvPolynomial.map (zc p F₀) (wS p m (ZMod p) g q) := fun q => congrFun (congrArg DFunLike.coe (ringHom_ext (fun z => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_C]; have h1 : wS p m F₀ g (MvPolynomial.C (zc p F₀ z)) = MvPolynomial.C (zc p F₀ z) := AlgHom.commutes (wS p m F₀ g) _; have h2 : wS p m (ZMod p) g (MvPolynomial.C z) = MvPolynomial.C z := AlgHom.commutes (wS p m (ZMod p) g) z
      rw [h1, h2, MvPolynomial.map_C]) (fun i => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]; rw [MvPolynomial.map_X, wS_X, wS_X]; have h1 : wittMap p m (MvPolynomial.map (zc p F₀)) (vVec p m (ZMod p) + wittMap p m (MvPolynomial.C.comp (zc p (ZMod p))) g) = vVec p m F₀ + wittMap p m (MvPolynomial.C.comp (zc p F₀)) g := (by rw [map_add, wM_ca, show wittMap p m (MvPolynomial.map (zc p F₀)) (vVec p m (ZMod p)) = vVec p m F₀ from twE fun j => by simp only [vVec, wittMap_coeff, coeff_mk]; exact MvPolynomial.map_X _ j, eZ ((MvPolynomial.map (σ := Fin m) (zc p F₀)).comp ((MvPolynomial.C (σ := Fin m)).comp (zc p (ZMod p)))) ((MvPolynomial.C (σ := Fin m)).comp (zc p F₀))]); have hi := congr_arg (fun z : TWV p m (MvP (Fin m) F₀) => z.coeff i) h1; rw [wittMap_coeff] at hi; exact hi.symm) : (wS p m F₀ g).toRingHom.comp (MvPolynomial.map (zc p F₀)) = (MvPolynomial.map (zc p F₀)).comp (wS p m (ZMod p) g).toRingHom)) q
     rw [hcm, ← AlgHom.comp_apply, wS_c]; dsimp only [σe, ιFE]; rw [MvPolynomial.map_map, eZ ((algebraMap F₀ E₁).comp (zc p F₀)) (zc p E₁)]
   · dsimp only [γ]; rw [eval₂Hom_C, RingHom.comp_apply, hτ_add]; rfl
  simp_rw [ht]; exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun _ => rfl
 choose cθ hcθ using fun ab => show ∃ q : wSub p m F₀, ιFE q.1 = (φB.repr θ ab : ℛ) from by obtain ⟨q, hq, he⟩ := (φB.repr θ ab).2; exact ⟨⟨q, hq⟩, he⟩
 let Pb : (Fin m → Fin p) → MvP (Fin m) F₀ := fun b => ∑ a, (cθ (a, b) : MvP (Fin m) F₀) * wMn p m F₀ a
 have hθ_Pb : θ = ∑ b, ιFE (Pb b) * xM b := by
  conv_lhs => rw [← φB.sum_repr θ]
  rw [Fintype.sum_prod_type_right]; refine sum_congr rfl fun b _ => ?_; dsimp only [Pb]; conv_rhs => rw [map_sum, sum_mul]
  exact sum_congr rfl fun a _ => by rw [map_mul, hcθ (a, b), hιW, coe_basisOfTopLeSpanOfCardEqFinrank]; change (φB.repr θ (a, b) : ℛ) * (_ * _) = ((φB.repr θ (a, b) : ℛ) * _) * _; ring
 have qk : ∀ b g, wS p m F₀ g (Pb b) = Pb b := fun b g => by
  have h1 : θ = ∑ b', ιFE (wS p m F₀ g (Pb b')) * xM b' := (by rw [← hγ_θ g, hθ_Pb, map_sum]; exact sum_congr rfl fun b' _ => by rw [map_mul, hγ_ι, hγ_xM]); let d := fun a b' => bW.repr (wS p m F₀ g (Pb b')) a; have hθ_alt : θ = ∑ ab : (Fin m → Fin p) × (Fin m → Fin p), (⟨ιFE (d ab.1 ab.2).1, ⟨_, (d ab.1 ab.2).2, rfl⟩⟩ : B₀) • φB ab := (by rw [h1, Fintype.sum_prod_type_right]; refine sum_congr rfl fun b' _ => ?_; rw [hιg_eq, sum_mul]; exact sum_congr rfl fun a _ => by rw [coe_basisOfTopLeSpanOfCardEqFinrank, Subring.smul_def]; dsimp only [φ]; ring)
  have hdc : ∀ a, d a b = cθ (a, b) := fun a => by
   have hr : φB.repr θ (a, b) = ⟨ιFE (d a b).1, ⟨_, (d a b).2, rfl⟩⟩ := by
    conv_lhs => rw [hθ_alt]
    rw [map_sum, Finsupp.finsetSum_apply, sum_eq_single (a, b) (fun ab' _ hab' => by rw [map_smul, φB.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, if_neg hab', mul_zero]) (fun h => (h (mem_univ _)).elim), map_smul, φB.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
   have hv := congr_arg Subtype.val hr; rw [← hcθ (a, b)] at hv; exact Subtype.ext (hιFE_inj hv.symm)
  rw [← bW.sum_repr (wS p m F₀ g (Pb b))]; dsimp only [Pb]; exact sum_congr rfl fun a _ => by rw [wB_a]; change (d a b : MvP (Fin m) F₀) * _ = _; rw [hdc a]; rfl
 exact ⟨by show θ ∈ L_S; rw [hθ_Pb]; exact L_S.sum_mem fun b _ => L_S.mul_mem (Subring.subset_closure (Or.inl ⟨Pb b, wS_fx p m F₀ (Pb b) (qk b), rfl⟩)) (L_S.prod_mem fun i _ => L_S.pow_mem (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) _), hθ_exp⟩
private theorem lem (p : ℕ) [hp : Fact p.Prime]
    (K : Type*) [NNF K] [CompleteSpace K] [CharP K p] [IUD K]
    (b : K) (N : ℕ) (hN : 0 < N) (hb0 : b ≠ 0) (hb_norm : ‖b‖ = (2 : ℝ) ^ (N : ℤ)) :
    let _ := lNN p
    ∃ ι₁ : LS (ZMod p) →+* K, (∀ f : LS (ZMod p), ‖ι₁ f‖ = ‖f‖ ^ N) ∧ ι₁ (HahnSeries.single (-1 : ℤ) (1 : ZMod p)) = b := by
 classical
 let _ : NNF (LS (ZMod p)) := lNN p; have _ : IUD (LS (ZMod p)) := lUD p; have _ : CharP (LS (ZMod p)) p := lCP p; let F₀ := LS (ZMod p); let t : K := b⁻¹; have ht0 : t ≠ 0 := inv_ne_zero hb0; have q0 : ‖t‖ = (2 : ℝ) ^ (-(N : ℤ)) := (by dsimp only [t]; rw [norm_inv, hb_norm, zpow_neg]); have q1 : ‖t‖ < 1 := (by rw [q0, zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hN.ne')); let term : PS (ZMod p) → ℕ → K := fun g n => zc p K (PowerSeries.coeff n g) * t ^ n
 have htn : ∀ g n, ‖term g n‖ ≤ ‖t‖ ^ n := fun g n => by
  dsimp only [term]; rw [norm_mul, norm_pow]; have hl : ‖zc p K (PowerSeries.coeff n g)‖ ≤ 1 := if hc : PowerSeries.coeff n g = 0 then by simp [hc] else le_of_eq (zm_n1 p _ hc)
  exact (mul_le_mul_of_nonneg_right hl (pow_nonneg (norm_nonneg t) n)).trans_eq (one_mul _)
 have hsn : ∀ g, Summable fun n => ‖term g n‖ := fun g => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (htn g) (summable_geometric_of_lt_one (norm_nonneg t) q1)
 let q2 : PS (ZMod p) →+* K :=
  { toFun := fun g => ∑' n, term g n
    map_one' := by rw [tsum_eq_single 0 (fun n hn => by simp [term, PowerSeries.coeff_one, hn])]; simp [term]
    map_mul' := fun g₁ g₂ => by
     rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsn g₁) (hsn g₂)]
     congr 1; funext n; dsimp only [term]; rw [PowerSeries.coeff_mul, map_sum, sum_mul]
     exact sum_congr rfl fun kl hkl => by rw [map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]; ring
    map_zero' := by simp [term]
    map_add' := fun g₁ g₂ => by rw [← (hsn g₁).of_norm.tsum_add (hsn g₂).of_norm]; congr 1; funext n; dsimp only [term]; rw [map_add, map_add, add_mul] }
 have q3 : ∀ g : PS (ZMod p), ‖q2 g‖ = ‖(HahnSeries.ofPowerSeries ℤ (ZMod p) g : F₀)‖ ^ N := fun g => by
  by_cases hg : g = 0; · rw [hg, map_zero, map_zero, norm_zero, norm_zero, zero_pow hN.ne']
  · have hex : ∃ n, PowerSeries.coeff n g ≠ 0 := by by_contra h0; push Not at h0; exact hg (PowerSeries.ext fun n => by simp [h0 n])
    let k := Nat.find hex; have q4 := Nat.find_spec hex; have q5 : ∀ j < k, PowerSeries.coeff j g = 0 := fun j hj => by_contra fun h => Nat.find_min hex hj h; have q6 : (HahnSeries.ofPowerSeries ℤ (ZMod p) g : F₀) ≠ 0 := fun h0 => q4 (by simpa [LaurentSeries.coeff_coe_powerSeries] using congr_arg (fun z : F₀ => z.coeff (k : ℤ)) h0)
    have q7 : ‖(HahnSeries.ofPowerSeries ℤ (ZMod p) g : F₀)‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
     obtain ⟨r, hr⟩ := lNz p _ q6
     have hle : ‖(HahnSeries.ofPowerSeries ℤ (ZMod p) g : F₀)‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := (lNl p k _).mpr fun d hd => by
      by_cases hd0 : 0 ≤ d
      · obtain ⟨dn, rfl⟩ := Int.eq_ofNat_of_zero_le hd0; rw [LaurentSeries.coeff_coe_powerSeries]; exact q5 dn (by omega)
      · exact LaurentSeries.coeff_zero_of_lt_valuation (ZMod p) (D := 0) (by simpa [WithZero.exp_zero, LaurentSeries.valuation_def, ← LaurentSeries.coe_algebraMap] using (PowerSeries.idealX (ZMod p)).valuation_le_one g) (by omega)
     have hnl : ¬ ‖(HahnSeries.ofPowerSeries ℤ (ZMod p) g : F₀)‖ ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) := fun h => q4 (by
      have hk0 := (lNl p (k + 1) _).mp h (k : ℤ) (by omega); rwa [LaurentSeries.coeff_coe_powerSeries] at hk0)
     rw [hr] at hle hnl; have h1 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hle; have h2 : ¬ r ≤ -((k : ℤ) + 1) := fun h => hnl ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr h); rw [hr, show r = -(k : ℤ) from by omega]
    have q8 : q2 g = term g k + ∑' j, term g (j + (k + 1)) := (by change ∑' n, term g n = _; rw [← (hsn g).of_norm.sum_add_tsum_nat_add (k + 1)]; congr 1; exact sum_eq_single k (fun j hj hjk => by simp [term, q5 j (by have := mem_range.mp hj; omega)]) (fun h => (h (mem_range.mpr (Nat.lt_succ_self k))).elim)); have hhn : ‖term g k‖ = ‖t‖ ^ k := (by dsimp only [term]; rw [norm_mul, zm_n1 p _ q4, one_mul, norm_pow]); have htl : ‖∑' j, term g (j + (k + 1))‖ < ‖term g k‖ := (IsUltrametricDist.norm_tsum_le_of_forall_le fun j => (htn g _).trans (pow_le_pow_of_le_one (norm_nonneg t) q1.le (Nat.le_add_left _ _))).trans_lt (by rw [pow_succ, hhn]; exact (mul_lt_mul_of_pos_left q1 (pow_pos (norm_pos_iff.mpr ht0) k)).trans_eq (mul_one _)); rw [q8, add_comm, uNr htl, hhn, q7, q0, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]; congr 1; ring
 have q9 : fInj q2 := fun g₁ g₂ h => sub_eq_zero.mp (HahnSeries.ofPowerSeries_injective ((norm_eq_zero.mp (eq_zero_of_pow_eq_zero (by rw [← q3, map_sub, h, sub_self, norm_zero]))).trans (map_zero _).symm)); let ι₁ : F₀ →+* K := IsFractionRing.lift q9; have hι₁_alg : ∀ g : PS (ZMod p), ι₁ (HahnSeries.ofPowerSeries ℤ (ZMod p) g) = q2 g := fun g => IsFractionRing.lift_algebraMap q9 g
 refine ⟨ι₁, fun f => by
  obtain ⟨⟨g, s⟩, hfs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (PS (ZMod p))) f; dsimp only at hfs; rw [← hfs, IsFractionRing.mk'_eq_div, map_div₀, norm_div, norm_div, div_pow]; change ‖ι₁ (HahnSeries.ofPowerSeries ℤ (ZMod p) g)‖ / ‖ι₁ (HahnSeries.ofPowerSeries ℤ (ZMod p) s.1)‖ = _; rw [hι₁_alg, hι₁_alg, q3, q3]; rfl, ?_⟩
 have qa : ι₁ (HahnSeries.single (-1 : ℤ) (1 : ZMod p)) * t = 1 := (by rw [← show q2 PowerSeries.X = t from by change ∑' n, term PowerSeries.X n = _; rw [tsum_eq_single 1 (fun n hn => by simp [term, PowerSeries.coeff_X, hn])]; simp [term, PowerSeries.coeff_one_X], ← hι₁_alg, ← map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]; simp); exact mul_right_cancel₀ ht0 (qa.trans (mul_inv_cancel₀ hb0).symm)
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem llf (p : ℕ) [hp : Fact p.Prime]
    (K : Type) [NNF K] [CompleteSpace K] [CharP K p] [IUD K]
    (N : ℕ) (hN : 0 < N) (E₁ : Type) [Field E₁] [Algebra (LS (ZMod p)) E₁] [FD (LS (ZMod p)) E₁]
    (ι₁ : LS (ZMod p) →+* K) (hι₁_norm : let _ := lNN p; ∀ f : LS (ZMod p), ‖ι₁ f‖ = ‖f‖ ^ N) :
    let _ := lNN p
    ∃ ι₁_E : E₁ →+* AC K,
      (∀ c : LS (ZMod p), ι₁_E (algebraMap (LS (ZMod p)) E₁ c) = algebraMap K (AC K) (ι₁ c)) ∧
      (∀ z : E₁, spectralNorm K (AC K) (ι₁_E z) = spectralNorm (LS (ZMod p)) E₁ z ^ N) := by
 classical
 let _ : NNF (LS (ZMod p)) := lNN p; have _ : IUD (LS (ZMod p)) := lUD p; have _ : CompleteSpace (LS (ZMod p)) := LaurentSeries.instLaurentSeriesComplete; let F₀ := LS (ZMod p); let _ : Algebra F₀ (AC K) := ((algebraMap K (AC K)).comp ι₁).toAlgebra; have _ : Module.IsTorsionFree F₀ (AC K) := .of_smul_eq_zero (fun {c x} h => by rw [Algebra.smul_def, mul_eq_zero] at h; exact h.imp (fun hc => RingHom.injective (algebraMap F₀ (AC K)) (hc.trans (map_zero _).symm)) id); let q0 : E₁ →ₐ[F₀] AC K := IsAlgClosed.lift; refine ⟨q0.toRingHom, fun c => q0.commutes c, fun z => ?_⟩; have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN; have hNip : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNp
 let q1 : AbsoluteValue E₁ ℝ :=
  { toFun := fun y => spectralNorm K (AC K) (q0 y) ^ ((1 : ℝ) / (N : ℝ))
    map_mul' := fun y₁ y₂ => by rw [map_mul, sNm, Real.mul_rpow (sNN _) (sNN _)]
    nonneg' := fun y => Real.rpow_nonneg (sNN _) _
    eq_zero' := fun y => ⟨fun hy => q0.injective ((eq_zero_of_map_spectralNorm_eq_zero ((Real.rpow_eq_zero (sNN _) hNip.ne').mp hy) (aIA _)).trans (map_zero q0).symm), fun hy => by rw [hy, map_zero, sN0, Real.zero_rpow hNip.ne']⟩
    add_le' := fun y₁ y₂ => by
     have hna : spectralNorm K (AC K) (q0 (y₁ + y₂)) ≤ max (spectralNorm K (AC K) (q0 y₁)) (spectralNorm K (AC K) (q0 y₂)) := by rw [map_add]; exact nSN _ _
     have hpow : spectralNorm K (AC K) (q0 (y₁ + y₂)) ^ ((1 : ℝ) / (N : ℝ)) ≤ max (spectralNorm K (AC K) (q0 y₁) ^ ((1 : ℝ) / (N : ℝ))) (spectralNorm K (AC K) (q0 y₂) ^ ((1 : ℝ) / (N : ℝ))) := by
      rcases le_total (spectralNorm K (AC K) (q0 y₁)) (spectralNorm K (AC K) (q0 y₂)) with h | h
      · rw [max_eq_right h] at hna; exact (Real.rpow_le_rpow (sNN _) hna hNip.le).trans (le_max_right _ _)
      · rw [max_eq_left h] at hna; exact (Real.rpow_le_rpow (sNN _) hna hNip.le).trans (le_max_left _ _)
     exact hpow.trans (max_le (le_add_of_nonneg_right (Real.rpow_nonneg (sNN _) _)) (le_add_of_nonneg_left (Real.rpow_nonneg (sNN _) _))) }
 have q2 : ∀ c : F₀, q1 (algebraMap F₀ E₁ c) = ‖c‖ := fun c => by
  change spectralNorm K (AC K) (q0 (algebraMap F₀ E₁ c)) ^ ((1 : ℝ) / (N : ℝ)) = ‖c‖; rw [q0.commutes c]; change spectralNorm K (AC K) (algebraMap K (AC K) (ι₁ c)) ^ ((1 : ℝ) / (N : ℝ)) = ‖c‖; rw [sNe, hι₁_norm c, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hNp.ne', Real.rpow_one]
 have q3 := spectralNorm_unique_field_norm_ext q2 z; change spectralNorm K (AC K) (q0 z) ^ ((1 : ℝ) / (N : ℝ)) = spectralNorm F₀ E₁ z at q3; rw [← q3, ← Real.rpow_natCast, ← Real.rpow_mul (sNN _), one_div_mul_cancel hNp.ne', Real.rpow_one]; rfl
theorem wild_domination_lemma
    (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : 0 < m)
    (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [CharP K p]
    (hna : IsNonarchimedean (norm : K → ℝ))
    (hdisc : ∀ x : K, x ≠ 0 → ∃ k : ℤ, ‖x‖ = (2 : ℝ) ^ k)
    (ω : TruncatedWittVector p m K) :
    ∃ C : ℕ, ∀ (b : K) (N : ℕ), b ≠ 0 → ‖b‖ = (2 : ℝ) ^ (N : ℤ) → ¬ p ∣ N → p ^ m * C < N →
      ∃ (x : TruncatedWittVector p m (AlgebraicClosure K)),
        wittFrob p m (AlgebraicClosure K) x - x =
          wittMap p m (algebraMap K (AlgebraicClosure K)) (ω + wittTeich p m K b) ∧
        let E := IntermediateField.adjoin K (Set.range (fun i : Fin m => x.coeff i))
        FiniteDimensional K E ∧ Module.finrank K E = p ^ m ∧
        IsGalois K E ∧ IsCyclic (E ≃ₐ[K] E) ∧
        ∃ θ : E, θ ≠ 0 ∧ spectralNorm K E θ ^ (p ^ m) = (2 : ℝ) ^ (-(N : ℤ)) := by
 classical
 have _ : IUD K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hna; let _ : NNF (LS (ZMod p)) := lNN p; have _ : IUD (LS (ZMod p)) := lUD p; have _ : CompleteSpace (LS (ZMod p)) := LaurentSeries.instLaurentSeriesComplete; have _ : CharP (LS (ZMod p)) p := lCP p; let F₀ := LS (ZMod p); obtain ⟨u, hu, hfin1, hrank1, hgal1, τ, hτ_zero, hτ_add, hτ_u, π, α, hπ_norm, hα⟩ := urm p m hm; let E₁ : Type := IntermediateField.adjoin F₀ (Set.range fun i : Fin m => u.coeff i); have _ : FD F₀ E₁ := hfin1; have _ : CharP E₁ p := charP_of_injective_algebraMap (algebraMap F₀ E₁).injective p; let uE : TWV p m E₁ := wMk p fun i => ⟨u.coeff i, iSub F₀ _ ⟨i, rfl⟩⟩; have q0 : wittMap p m (IntermediateField.adjoin F₀ (Set.range fun i : Fin m => u.coeff i)).val.toRingHom uE = u := twE fun i => by simp [uE, wittMap_coeff]
 have q1 : wittFrob p m E₁ uE - uE = wittMap p m (algebraMap F₀ E₁) (wittTeich p m F₀ (HahnSeries.single (-1 : ℤ) (1 : ZMod p))) := wM_ij p m (IntermediateField.adjoin F₀ (Set.range fun i : Fin m => u.coeff i)).val.injective (by rw [map_sub, wittMap_wittFrob, wM_ca, q0]; exact hu)
 have q2 : Algebra.adjoin F₀ (Set.range fun i : Fin m => uE.coeff i) = ⊤ := eq_top_iff.mpr fun z _ => by
  have h1 := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (F := F₀) (S := Set.range fun i : Fin m => u.coeff i) fun x _ => aIA x; have hz : (z : AC F₀) ∈ Algebra.adjoin F₀ (Set.range fun i : Fin m => u.coeff i) := (by rw [← h1]; exact z.2); have hmap : (Algebra.adjoin F₀ (Set.range fun i : Fin m => uE.coeff i)).map (IntermediateField.adjoin F₀ (Set.range fun i : Fin m => u.coeff i)).val = Algebra.adjoin F₀ (Set.range fun i : Fin m => u.coeff i) := (by rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl); rw [← hmap] at hz; obtain ⟨y, hy, hyz⟩ := hz; rwa [← Subtype.ext hyz]
 have hτ_uE : ∀ a, wittMap p m (τ a).toRingHom uE = uE - wittMap p m (zc p E₁) a := fun a => twE fun i => Subtype.ext (by
  rw [wittMap_coeff]; have hmap : wittMap p m (IntermediateField.adjoin F₀ (Set.range fun i : Fin m => u.coeff i)).val.toRingHom (uE - wittMap p m (zc p E₁) a) = u - wittMap p m (zc p (AC F₀)) a := (by rw [map_sub, wM_ca, q0]; congr 3; exact eZ _ _); have hi := congr_arg (fun z : TWV p m (AC F₀) => z.coeff i) hmap; rw [wittMap_coeff] at hi; have q3 : (((uE - wittMap p m (zc p E₁) a).coeff i : E₁) : AC F₀) = (u - wittMap p m (zc p (AC F₀)) a).coeff i := hi; rw [q3]; exact hτ_u a i)
 obtain ⟨hθ_mem_LS, hθ_expand⟩ := thL p m E₁ hrank1 uE q1 q2 τ hτ_add hτ_uE π α fun a => (hα a).2; obtain ⟨vs, hvs⟩ := ex_asw p m ω; let ev : TWV p m (ZMod p) → AC K := fun a => MvPolynomial.eval₂ (zc p (AC K)) vs.coeff (wS p m (ZMod p) a (tEl p m)); obtain ⟨C, hC⟩ := exists_nat_gt (univ.sup' ⟨0, mem_univ 0⟩ fun a => spectralNorm K (AC K) (ev a)); have q4 : ∀ a, spectralNorm K (AC K) (ev a) ≤ (2 : ℝ) ^ C := fun a => (le_sup' (fun a => spectralNorm K (AC K) (ev a)) (mem_univ a)).trans (hC.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := C)).le)); refine ⟨C, fun b N hb0 hb_norm hNdvd hNC => ?_⟩; have q5 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hNC; obtain ⟨ι₁, hι₁_norm, hι₁_Tinv⟩ := lem p K b N q5 hb0 hb_norm; obtain ⟨ιE, hιE_comm, hιE_norm⟩ := llf p K N q5 E₁ ι₁ hι₁_norm; let x : TWV p m (AC K) := vs + wittMap p m ιE uE
 have q6 : wittFrob p m (AC K) x - x = wittMap p m (algebraMap K (AC K)) (ω + wittTeich p m K b) := (by dsimp only [x]; rw [map_add, map_add, show (wittFrob p m (AC K) vs + wittFrob p m (AC K) (wittMap p m ιE uE)) - (vs + wittMap p m ιE uE) = (wittFrob p m (AC K) vs - vs) + (wittFrob p m (AC K) (wittMap p m ιE uE) - wittMap p m ιE uE) from by ring, hvs, ← wittMap_wittFrob p m ιE uE, ← map_sub, q1, wM_ca, (RingHom.ext hιE_comm : ιE.comp (algebraMap F₀ E₁) = (algebraMap K (AC K)).comp ι₁), ← wM_ca, wittMap_wittTeich, hι₁_Tinv]); let E := IntermediateField.adjoin K (Set.range fun i : Fin m => x.coeff i); obtain ⟨hE_fin, hE_rank_le, -⟩ := asw_p p m (ω + wittTeich p m K b) x q6; obtain ⟨hE_gal, hE_cyc, -⟩ := asw_g p m (ω + wittTeich p m K b) x q6; let ℛ := MvP (Fin m) E₁; let ιFE : MvP (Fin m) F₀ →+* ℛ := MvPolynomial.map (algebraMap F₀ E₁); let B₀ : Subring ℛ := (wSub p m F₀).toSubring.map ιFE
 let xv : TWV p m ℛ := vVec p m E₁ + wittMap p m MvPolynomial.C uE; let L_S : Subring ℛ := Subring.closure ((B₀ : Set ℛ) ∪ Set.range fun i : Fin m => xv.coeff i); let θp : ℛ := ∑ a, MvPolynomial.map (zc p E₁) (wS p m (ZMod p) a (tEl p m)) * MvPolynomial.C (τ a π); let Φ : ℛ →+* AC K := MvPolynomial.eval₂Hom ιE vs.coeff
 have hΦ_le : L_S ≤ E.toSubring.comap Φ := Subring.closure_le.mpr (by
  rintro r (⟨P, hP, rfl⟩ | ⟨i, rfl⟩)
  · refine Algebra.adjoin_induction ?_ (fun c => by change Φ (ιFE (MvPolynomial.C c)) ∈ E; dsimp only [ιFE, Φ]; rw [MvPolynomial.map_C, eval₂Hom_C, hιE_comm]; exact E.algebraMap_mem (ι₁ c)) (fun a b _ _ ha hb => by change Φ (ιFE (a + b)) ∈ E; rw [map_add, map_add]; exact E.add_mem ha hb) (fun a b _ _ ha hb => by change Φ (ιFE (a * b)) ∈ E; rw [map_mul, map_mul]; exact E.mul_mem ha hb) hP
    rintro _ ⟨i, rfl⟩; change Φ (ιFE ((wVec p m F₀).coeff i)) ∈ E; have h1 : wittMap p m (Φ.comp ιFE) (wVec p m F₀) = wittMap p m (algebraMap K (AC K)) ω := (by dsimp only [wVec]; rw [map_sub, wittMap_wittFrob, show wittMap p m (Φ.comp ιFE) (vVec p m F₀) = vs from twE fun j => by simp only [vVec, wittMap_coeff, RingHom.comp_apply, coeff_mk]; dsimp only [ιFE, Φ]; rw [MvPolynomial.map_X, eval₂Hom_X'], hvs]); have hi := congr_arg (fun z : TWV p m (AC K) => z.coeff i) h1; simp only [wittMap_coeff, RingHom.comp_apply] at hi; rw [hi]; exact E.algebraMap_mem (ω.coeff i)
  · change Φ (xv.coeff i) ∈ E; have hm : wittMap p m Φ xv = x := (by dsimp only [xv, x]; rw [map_add, wM_ca, show wittMap p m Φ (vVec p m E₁) = vs from twE fun j => by simp only [vVec, wittMap_coeff, coeff_mk]; exact eval₂Hom_X' _ _ j, (RingHom.ext fun z => eval₂Hom_C _ _ z : Φ.comp MvPolynomial.C = ιE)]); have hi := congr_arg (fun z : TWV p m (AC K) => z.coeff i) hm; rw [wittMap_coeff] at hi; rw [hi]; exact iSub K _ ⟨i, rfl⟩)
 have hΦθ_mem : Φ θp ∈ E := hΦ_le hθ_mem_LS; let θ_E : E := ⟨Φ θp, hΦθ_mem⟩; have hΦθ_eq : Φ θp = ιE π + (ιE π) ^ 2 * ∑ a, ev a * ιE (α a) := (by dsimp only [θp]; rw [hθ_expand, map_add, map_mul, map_sum]; dsimp only [Φ]; rw [eval₂Hom_C, eval₂Hom_C, map_pow]; congr 2; exact sum_congr rfl fun a _ => by rw [map_mul, eval₂Hom_C]; congr 1; dsimp only [ev]; rw [eval₂Hom_map_hom]; change MvPolynomial.eval₂ (ιE.comp _) _ _ = _; rw [eZ (ιE.comp (zc p E₁)) (zc p (AC K))]); have q7 : (0 : ℝ) < (p ^ m : ℝ) := pow_pos (Nat.cast_pos.mpr hp.out.pos) m; have hπ_img_norm : spectralNorm K (AC K) (ιE π) = (2 : ℝ) ^ (-(N : ℝ) / (p ^ m : ℝ)) := (by rw [hιE_norm π, hπ_norm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring)
 have q8 : spectralNorm K (AC K) ((ιE π) ^ 2 * ∑ a, ev a * ιE (α a)) < spectralNorm K (AC K) (ιE π) := by
  rw [sNm, sNp, hπ_img_norm]; have hsl : spectralNorm K (AC K) (∑ a, ev a * ιE (α a)) ≤ (2 : ℝ) ^ C := sNs univ _ (by positivity) fun a _ => by rw [sNm, hιE_norm]; exact (mul_le_mul (q4 a) (pow_le_one₀ (sNN _) (hα a).1) (pow_nonneg (sNN _) N) (by positivity)).trans_eq (mul_one _)
  have hpl : ((2 : ℝ) ^ (-(N : ℝ) / (p ^ m : ℝ))) ^ 2 * spectralNorm K (AC K) (∑ a, ev a * ιE (α a)) ≤ (2 : ℝ) ^ ((C : ℝ) - 2 * (N : ℝ) / (p ^ m : ℝ)) := (mul_le_mul_of_nonneg_left hsl (sq_nonneg _)).trans_eq (by rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) C, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring); refine hpl.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ?_); have hdiv : (C : ℝ) < (N : ℝ) / (p ^ m : ℝ) := (lt_div_iff₀ q7).mpr (by have : ((p ^ m * C : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hNC; simpa [mul_comm] using this); linarith [show 2 * (N : ℝ) / (p ^ m : ℝ) = 2 * ((N : ℝ) / (p ^ m : ℝ)) from by ring, show -(N : ℝ) / (p ^ m : ℝ) = -((N : ℝ) / (p ^ m : ℝ)) from by ring]
 have hθ_norm : spectralNorm K E θ_E = (2 : ℝ) ^ (-(N : ℝ) / (p ^ m : ℝ)) := (by rw [spectralNorm.eq_of_tower (L := AC K) θ_E]; change spectralNorm K (AC K) (Φ θp) = _; rw [hΦθ_eq, sNl q8, hπ_img_norm]); have hθ_ne : θ_E ≠ 0 := fun h0 => (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' (by rw [h0, sN0] at hθ_norm; exact hθ_norm.symm); have hθ_pow : spectralNorm K E θ_E ^ (p ^ m) = (2 : ℝ) ^ (-(N : ℤ)) := (by rw [hθ_norm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rw [show -(N : ℝ) / (p ^ m : ℝ) * (p ^ m : ℝ) = -(N : ℝ) from by field_simp [q7.ne'], ← Real.rpow_intCast]; congr 1; push_cast; rfl)
 have q9 : Module.finrank K E = p ^ m := by
  have _ : FD K E := hE_fin; let d := (minpoly K θ_E).natDegree; have qa := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) θ_E); have hsp := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := K) (L := E) θ_E; let c0 := (minpoly K θ_E).coeff 0
  have qb : c0 ≠ 0 := fun h0 => by
   have h1 : spectralNorm K E θ_E = 0 := (by rw [hsp]; change ‖c0‖ ^ (1 / (d : ℝ)) = 0; rw [h0, norm_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr qa.ne'))]); rw [hθ_norm] at h1; exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne' h1
  obtain ⟨k, hk⟩ := hdisc c0 qb; have qc : (2 : ℝ) ^ (-(N : ℤ) * (d : ℤ)) = (2 : ℝ) ^ (k * (p ^ m : ℤ)) := (by have h1 : (spectralNorm K E θ_E ^ (p ^ m)) ^ d = (spectralNorm K E θ_E ^ d) ^ (p ^ m) := (by rw [← pow_mul, ← pow_mul, mul_comm]); have h2 : spectralNorm K E θ_E ^ d = ‖c0‖ := (by rw [hsp]; change (‖c0‖ ^ (1 / (d : ℝ))) ^ d = _; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c0), one_div_mul_cancel (Nat.cast_ne_zero.mpr qa.ne'), Real.rpow_one]); rw [hθ_pow, h2, hk, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul] at h1; simpa using h1)
  have hexp := StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)) qc; have qd : p ^ m ≤ d := Nat.le_of_dvd qa (((hp.out.coprime_iff_not_dvd.mpr hNdvd).pow_left m).dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp ⟨-k, by push_cast; linarith⟩)); have qe : d ≤ Module.finrank K E := (by dsimp only [d]; rw [← iAF (Algebra.IsIntegral.isIntegral (R := K) θ_E)]; exact Submodule.finrank_le (IntermediateField.adjoin K ({θ_E} : Set E)).toSubmodule); change Module.finrank K E ≤ p ^ m at hE_rank_le; omega
 exact ⟨x, q6, hE_fin, q9, hE_gal, hE_cyc, θ_E, hθ_ne, hθ_pow⟩
end WildDomination
end Palgebra.Mod2

namespace Palgebra.Mod3
open scoped TensorProduct
noncomputable section
open Algebra.TensorProduct renaming tmul_mul_tmul → TMT,includeRight → TPR,includeLeft → TPL,lift → TPF,algebraMap_apply → TPA
open TensorProduct renaming induction_on → TPI,smul_tmul → TPS,smul_tmul' → TPS',tmul_smul → TPTS,tmul_add → TPTA,add_tmul → TPAT,tmul_zero → TPTZ,zero_tmul → TPZT
open TruncatedWittVector renaming truncate → TWT,coeff_truncate → TWCT,coeff_mk → TWCM,mk → TWM
open WittVector renaming coeff_truncate → WVCT,truncate → WVT,verschiebung → WVV,truncate_surjective → WVTS,add_coeff_zero → WVA0,one_coeff_zero → WVO0,zero_coeff → WVZ0
open LinearMap renaming injective_iff_surjective_of_finrank_eq_finrank → BIJF,ker → LKR,mem_ker → LMK,range → LRG,finrank_range_add_finrank_ker → LRNK,finrank_le_finrank_of_injective → LFLI
open Module renaming finrank → MFR,finrank_self → MFS,finrank_mul_finrank → MFM,finBasis → MFB
open Module.Finite renaming of_basis → MFOB,of_restrictScalars_finite → MFOR
open Module.End renaming mul_apply → MEM,one_apply → MEO
open Finset renaming sum_eq_single → FSS,sum_congr → FSC,mem_univ → FMU,sum_mul → FSM,mul_sum → FMS,sum_add_distrib → FSA,sum_comm → FSX,sum_ite_eq → FSI,sum_ite_eq' → FSI',sum_insert → FSIn,prod_insert → FPIn,prod_eq_zero → FPZ,sum_eq_zero → FSZ,sum_empty → FSEm,prod_empty → FPEm
open Matrix renaming algebraMap_eq_diagonal → MAD,diagonal_apply → MDA,mul_apply → MMA,single_apply → MSA
open Algebra renaming algebraMap_eq_smul_one → ASM,ofId → AID,commutes → ACM,smul_def → ASD,IsCentral → AIC,adjoin → AAD,adjoin_induction → AAI,subset_adjoin → AAS,norm → ANM,norm_eq_of_algEquiv → ANAE,norm_norm → ANMN
open IntermediateField renaming adjoin → IAD
open Subalgebra renaming center → SCN,mem_center_iff → SMC
open Submodule renaming finrank_le → SFL
open Polynomial renaming X → PX,C → PC,eval → PEV,aeval → PAE,eval₂RingHom → PE2H,evalRingHom → PEH,coe_evalRingHom → PCEH,coe_eval₂RingHom → PCE2,eval₂_X → PE2X,natDegree → PND,Monic → PMN,eval_pow → PEPw,eval_X → PEX,eval_C → PEC,eval_sub → PESb,eval_prod → PEPr,coeff_zero_eq_eval_zero → PC0E,mem_support_iff → PMSI
open AdjoinRoot renaming root → ARR,powerBasis' → ARPB,lift → ARL,lift_root → ARLR,lift_of → ARLO
open AlgEquiv renaming ofBijective → AEB,ofAlgHom → AEH,symm_apply_apply → AESA,apply_symm_apply → AEAS,mul_apply → AEM
open AlgHom renaming ext → AHE,id → AHI
open RingHom renaming id_apply → RHI,comp_apply → RHC
open Function renaming Injective → FINJ,Surjective → FSUR,Bijective → FBIJ
open Fintype renaming card → FCD,prod_equiv → FPE,sum_equiv → FSE
open ZMod renaming natCast_zmod_val → ZMV,val_lt → ZML,val_zero → ZM0,val_one → ZM1,pow_card → ZMP,val_natCast_of_lt → ZMNL,unitOfCoprime → ZMUC,coe_unitOfCoprime → ZMCU,natCast_eq_zero_iff → ZMN0,nontrivial_iff → ZMNT
open Subtype renaming ext → SEX
open Fact renaming out → FOT
open Nat renaming le_succ → NLS,cast_mul → NCM,cast_add → NCA,cast_one → NC1,cast_zero → NC0,mod_eq_of_lt → NML,sub_add_cancel → NSA,div_add_mod → NDM,mod_lt → NMLt,succ_ne_zero → NS0,eq_of_mul_eq_mul_left → NMLq
open IsScalarTower renaming algebraMap_apply → ISTA,algebraMap_eq → ISTE,of_algebraMap_eq → ISTO
open Units renaming mk0 → UM0,val_mul → UVM,val_one → UV1,val_pow_eq_pow_val → UVP,ext → UEX
open Set renaming range → SRG,mem_singleton → SMS
open Commute renaming zero_right → CZR,zero_left → CZL
open PowerBasis renaming basis_eq_pow → PBEP
open LinearEquiv renaming ofBijective → LEB
private abbrev TW:=TruncatedWittVector
private abbrev FDi:=FiniteDimensional
private abbrev CR:=CommRing
private abbrev ISR:=IsSimpleRing
private abbrev IST:=IsScalarTower
private abbrev AM (R A:Type*)[CommSemiring R][Semiring A][Algebra R A]:=algebraMap R A
private abbrev Fld:=Field
private abbrev Alg:=Algebra
private abbrev ChP:=CharP
private abbrev Mat:=Matrix
private abbrev ZM:=ZMod
private abbrev FP (p:ℕ):=Fact p.Prime
variable {p:ℕ} [FP p]
def wittMap (p m:ℕ)[FP p]{R S:Type*}[CR R][CR S](f:R→+*S):TW p m R→+*TW p m S where
 toFun x:=TWM p (fun i=>f (x.coeff i))
 map_one':=by ext i;have h1:(1:TW p m R)=WVT m (1:WittVector p R):=rfl;have h2:(1:TW p m S)=WVT m (1:WittVector p S):=rfl;rw[TWCM,h1,h2,WVCT,WVCT];have hm:=congr_arg (fun z:WittVector p S=>z.coeff i.val) (map_one (WittVector.map f));rw[WittVector.map_coeff] at hm;exact hm
 map_mul' x y:=by
  obtain ⟨X,rfl⟩:=WVTS (p:=p) m R x;obtain ⟨Y,rfl⟩:=WVTS (p:=p) m R y
  have hX:TWM p (fun j:Fin m=>f ((WVT m X).coeff j))=WVT m (WittVector.map f X):=by ext j;simp
  have hY:TWM p (fun j:Fin m=>f ((WVT m Y).coeff j))=WVT m (WittVector.map f Y):=by ext j;simp
  have h0:TWM p (fun j:Fin m=>f ((WVT m X*WVT m Y).coeff j))=WVT m (WittVector.map f (X*Y)):=by ext j;rw[<-map_mul,WVCT,TWCM,WVCT,WittVector.map_coeff]
  rw[hX,hY,h0,map_mul,map_mul]
 map_zero':=by ext i;simp
 map_add' x y:=by
  obtain ⟨X,rfl⟩:=WVTS (p:=p) m R x;obtain ⟨Y,rfl⟩:=WVTS (p:=p) m R y
  have hX:TWM p (fun j:Fin m=>f ((WVT m X).coeff j))=WVT m (WittVector.map f X):=by ext j;simp
  have hY:TWM p (fun j:Fin m=>f ((WVT m Y).coeff j))=WVT m (WittVector.map f Y):=by ext j;simp
  have h0:TWM p (fun j:Fin m=>f ((WVT m X+WVT m Y).coeff j))=WVT m (WittVector.map f (X+Y)):=by ext j;rw[<-map_add,WVCT,TWCM,WVCT,WittVector.map_coeff]
  rw[hX,hY,h0,map_add,map_add]
open Palgebra.Mod3 renaming wittMap → WM
@[simp]
lemma q0 (p m:ℕ)[FP p]{R S:Type*}[CR R][CR S](f:R→+*S) (x:TW p m R) (i:Fin m):(WM p m f x).coeff i=f (x.coeff i) :=
 rfl
@[simp]
lemma q1 (p m:ℕ)[FP p](R:Type*)[CR R](x:TW p m R):WM p m (RingHom.id R) x=x:=by ext i;simp
lemma q2 (p m:ℕ)[FP p]{R S T:Type*}[CR R][CR S][CR T](g:S→+*T) (f:R→+*S) (x:TW p m R):WM p m (g.comp f) x=WM p m g (WM p m f x):=by ext i;simp
lemma q3 (p:ℕ)[FP p]{m n:ℕ}(h:m ≤ n){R S:Type*}[CR R][CR S](f:R→+*S) (x:TW p n R):TWT h (WM p n f x)=WM p m f (TWT h x):=by ext i;simp
lemma q4 (p m:ℕ)[FP p]{R S:Type*}[CR R][CR S]{f:R→+*S}(hf:FINJ f):FINJ (WM p m f):=by intro x y h;ext i;apply hf;have:=congr_arg (fun z=>z.coeff i) h;simpa using this
def wittFrob (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p]:TW p m R→+*TW p m R :=
 WM p m (frobenius R p)
open Palgebra.Mod3 renaming wittFrob → WF
@[simp]
lemma q5 (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p](x:TW p m R) (i:Fin m):(WF p m R x).coeff i=x.coeff i^p:=by simp[WF,frobenius_def]
lemma q6 (p m:ℕ)[FP p]{R S:Type*}[CR R][CR S][ChP R p][ChP S p](f:R→+*S) (x:TW p m R):WM p m f (WF p m R x)=WF p m S (WM p m f x):=by ext i;simp[map_pow]
lemma q7 (p:ℕ)[FP p]{m n:ℕ}(h:m ≤ n) (R:Type*)[CR R][ChP R p](x:TW p n R):TWT h (WF p n R x)=WF p m R (TWT h x):=by ext i;simp
def wittV (p m:ℕ)[FP p](R:Type*)[CR R]:TW p m R→+TW p (m+1) R where
 toFun x:=WVT (m+1) (WVV x.out)
 map_zero':=by
  ext i
  cases i using Fin.cases with
  | zero=>simp[WittVector.verschiebung_coeff_zero]
  | succ j=>simp[WittVector.verschiebung_coeff_succ]
 map_add' x y:=by
  have h1:WVT (m+1) (WVV (x+y).out)=WVT (m+1) (WVV (x.out+y.out)):=by
   ext i;rw[WVCT,WVCT]
   cases i using Fin.cases with
   | zero=>rw[Fin.val_zero,WittVector.verschiebung_coeff_zero,WittVector.verschiebung_coeff_zero]
   | succ j=>rw[Fin.val_succ,WittVector.verschiebung_coeff_succ,WittVector.verschiebung_coeff_succ,TruncatedWittVector.coeff_out];change (WittVector.truncateFun m (x.out+y.out)).coeff j=_;exact WittVector.coeff_truncateFun (x.out+y.out) j
  rw[h1,map_add,map_add]
open Palgebra.Mod3 renaming wittV → WV
@[simp]
lemma q8 (p m:ℕ)[FP p](R:Type*)[CR R](x:TW p m R):(WV p m R x).coeff 0=0:=by simp[WV,WittVector.verschiebung_coeff_zero]
@[simp]
lemma q9 (p m:ℕ)[FP p](R:Type*)[CR R](x:TW p m R) (i:Fin m):(WV p m R x).coeff i.succ=x.coeff i:=by change (WVV x.out).coeff (i.val+1)=x.coeff i;rw[WittVector.verschiebung_coeff_add_one,TruncatedWittVector.coeff_out]
lemma qa (p m:ℕ)[FP p](R:Type*)[CR R]:FINJ (WV p m R):=by intro x y h;ext i;have:=congr_arg (fun z=>z.coeff i.succ) h;simpa using this
lemma qb (p m:ℕ)[FP p](R:Type*)[CR R](y:TW p (m+1) R) (hy:y.coeff 0=0) : ∃ x:TW p m R,WV p m R x=y:=by
 refine ⟨TWM p (fun i=>y.coeff i.succ),?_⟩
 ext i
 cases i using Fin.cases with
 | zero=>simp[hy]
 | succ j=>simp
lemma qc (p m:ℕ)[FP p]{R S:Type*}[CR R][CR S](f:R→+*S) (x:TW p m R):WM p (m+1) f (WV p m R x)=WV p m S (WM p m f x):=by
 ext i
 cases i using Fin.cases with
 | zero=>simp
 | succ j=>simp
lemma qd (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p](x:TW p m R):WF p (m+1) R (WV p m R x)=WV p m R (WF p m R x) :=
 qc p m (frobenius R p) x
def wittTeich (p m:ℕ)[FP p](R:Type*)[CR R]:R →* TW p m R :=
 (WVT m).toMonoidHom.comp (WittVector.teichmuller p)
open Palgebra.Mod3 renaming wittTeich → WT
@[simp]
lemma qe (p m:ℕ)[FP p](R:Type*)[CR R]:WT p m R 0=0:=by simp[WT]
@[simp]
lemma qf (p m:ℕ)[FP p](R:Type*)[CR R](r:R):(WT p (m+1) R r).coeff 0=r:=by simp[WT]
@[simp]
lemma qg (p m:ℕ)[FP p](R:Type*)[CR R](r:R) (i:Fin m):(WT p (m+1) R r).coeff i.succ=0:=by change (WittVector.teichmuller p r).coeff (i.val+1)=0;exact WittVector.teichmuller_coeff_pos p r (i.val+1) (Nat.succ_pos _)
lemma qh (p m:ℕ)[FP p]{R S:Type*}[CR R][CR S](f:R→+*S) (r:R):WM p m f (WT p m R r)=WT p m S (f r):=by
 ext i
 cases m with
 | zero=>exact Fin.elim0 i
 | succ m =>
  cases i using Fin.cases with
  | zero=>simp
  | succ j=>simp
lemma qi (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p](r:R):WF p m R (WT p m R r)=WT p m R (r^p) :=
 qh p m (frobenius R p) r
lemma qj (p:ℕ)[FP p]{m n:ℕ}(h:m ≤ n) (R:Type*)[CR R](r:R):TWT h (WT p n R r)=WT p m R r:=by simp[WT]
def qk (p m:ℕ)[FP p]{R:Type*}[CR R](x:TW p m R):TW p (m+1) R :=
 WVT (m+1) x.out
@[simp]
lemma ql (p m:ℕ)[FP p]{R:Type*}[CR R](x:TW p m R) (i:Fin m):(qk p m x).coeff i.castSucc=x.coeff i:=by change x.out.coeff i.val=x.coeff i;exact TruncatedWittVector.coeff_out x i
@[simp]
lemma qm (p m:ℕ)[FP p]{R:Type*}[CR R](x:TW p m R):(qk p m x).coeff (Fin.last m)=0:=by change x.out.coeff m=0;simp[TruncatedWittVector.out]
@[simp]
lemma qn (p m:ℕ)[FP p]{R:Type*}[CR R](x:TW p m R):TWT (NLS m) (qk p m x)=x:=by ext i;rw[TWCT];exact ql p m x i
lemma qo (p m:ℕ)[FP p]{R S:Type*}[CR R][CR S](f:R→+*S) (x:TW p m R):WM p (m+1) f (qk p m x)=qk p m (WM p m f x):=by
 ext i
 cases i using Fin.lastCases with
 | last=>simp
 | cast j=>simp
def qp (p m:ℕ)[FP p](R:Type*)[CR R](a:R):TW p (m+1) R :=
 WVT (m+1) (WVV^[m] (WittVector.teichmuller p a))
@[simp]
lemma qq (p m:ℕ)[FP p](R:Type*)[CR R](a:R) (i:Fin m):(qp p m R a).coeff i.castSucc=0:=by change (WVV^[m] (WittVector.teichmuller p a)).coeff i.val=0;exact WittVector.iterate_verschiebung_coeff_eq_zero _ i.isLt
@[simp]
lemma qr (p m:ℕ)[FP p](R:Type*)[CR R](a:R):(qp p m R a).coeff (Fin.last m)=a:=by change (WVV^[m] (WittVector.teichmuller p a)).coeff m=a;have h:=WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p a) m 0;simpa using h
lemma qs (p m:ℕ)[FP p]{R S:Type*}[CR R][CR S](f:R→+*S) (a:R):WM p (m+1) f (qp p m R a)=qp p m S (f a):=by
 ext i
 cases i using Fin.lastCases with
 | last=>simp
 | cast j=>simp
private lemma qt (p m:ℕ)[FP p](u v:WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)):(∀ k< m,(u+WVV^[m] v).coeff k=u.coeff k)∧(u+WVV^[m] v).coeff m=u.coeff m+v.coeff 0:=by
 have h0 : ∀ (n k:ℕ) (w:WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)),k ≤ n->WittVector.ghostComponent k (WVV^[n] w)=if k=n then (p:MvPolynomial (Fin 2 × ℕ) ℤ)^n*w.coeff 0 else 0:=by
  intro n
  induction n with
  | zero=>intro k w hk;have h1:k=0:=Nat.eq_zero_of_le_zero hk;subst h1;simp[WittVector.ghostComponent_apply,wittPolynomial_zero]
  | succ n ih =>
   intro k w hk;rw[Function.iterate_succ_apply']
   cases k with
   | zero=>simp[WittVector.ghostComponent_zero_verschiebung]
   | succ k =>
    rw[WittVector.ghostComponent_verschiebung];have h2:k ≤ n:=Nat.le_of_succ_le_succ hk;rw[ih k w h2]
    by_cases hkn:k=n
    .
     subst hkn
     simp[pow_succ',mul_assoc]
    .
     have h3:k+1≠n+1:=by omega
     rw[if_neg hkn,if_neg h3,mul_zero]
 have h4 : ∀ k ≤ m,WittVector.ghostComponent k (u+WVV^[m] v)=WittVector.ghostComponent k u+if k=m then (p:MvPolynomial (Fin 2 × ℕ) ℤ)^m*v.coeff 0 else 0:=by intro k hk;rw[map_add,h0 m k v hk]
 have h5 : ∀ k< m,(u+WVV^[m] v).coeff k=u.coeff k:=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
   intro hk;have hg:=h4 k (le_of_lt hk);rw[if_neg (ne_of_lt hk),add_zero] at hg;simp only[WittVector.ghostComponent_apply,aeval_wittPolynomial] at hg;rw[Finset.sum_range_succ,Finset.sum_range_succ] at hg
   have h6 : ∑ i∈Finset.range k,(p:MvPolynomial (Fin 2 × ℕ) ℤ)^i*((u+WVV^[m] v).coeff i)^p^(k-i) = ∑ i∈Finset.range k,(p:MvPolynomial (Fin 2 × ℕ) ℤ)^i*(u.coeff i)^p^(k-i):=by
    refine FSC rfl fun i hi => ?_
    rw[Finset.mem_range] at hi;rw[ih i hi (lt_trans hi hk)]
   rw[h6,Nat.sub_self,pow_zero,pow_one,pow_one] at hg;have h7:=add_left_cancel hg;have h8:((p:MvPolynomial (Fin 2 × ℕ) ℤ)^k)≠0:=pow_ne_zero k (Nat.cast_ne_zero.mpr (FOT:p.Prime).ne_zero);exact mul_left_cancel₀ h8 h7
 refine ⟨h5,?_⟩
 have hg:=h4 m (le_refl m);rw[if_pos rfl] at hg;simp only[WittVector.ghostComponent_apply,aeval_wittPolynomial] at hg;rw[Finset.sum_range_succ,Finset.sum_range_succ] at hg
 have h6 : ∑ i∈Finset.range m,(p:MvPolynomial (Fin 2 × ℕ) ℤ)^i*((u+WVV^[m] v).coeff i)^p^(m-i) = ∑ i∈Finset.range m,(p:MvPolynomial (Fin 2 × ℕ) ℤ)^i*(u.coeff i)^p^(m-i):=by
  refine FSC rfl fun i hi => ?_
  rw[Finset.mem_range] at hi;rw[h5 i hi]
 rw[h6,Nat.sub_self,pow_zero,pow_one,pow_one,add_assoc,<-mul_add] at hg;have h7:=add_left_cancel hg;have h8:((p:MvPolynomial (Fin 2 × ℕ) ℤ)^m)≠0:=pow_ne_zero m (Nat.cast_ne_zero.mpr (FOT:p.Prime).ne_zero);exact mul_left_cancel₀ h8 h7
lemma qu (p m:ℕ)[FP p]{R:Type*}[CR R](u v:WittVector p R){k:ℕ}(hk:k< m):(u+WVV^[m] v).coeff k=u.coeff k:=by
 let f:MvPolynomial (Fin 2 × ℕ) ℤ→+*R:=(MvPolynomial.aeval (R := ℤ) (Function.uncurry ![u.coeff,v.coeff])).toRingHom;let h0:WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ):=WittVector.mk p (fun n=>MvPolynomial.X (0,n));let h1:WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ):=WittVector.mk p (fun n=>MvPolynomial.X (1,n))
 have hu:WittVector.map f h0=u:=by ext n;simp[f,h0]
 have hv:WittVector.map f h1=v:=by ext n;simp[f,h1]
 have h2:WittVector.map f (WVV^[m] h1)=WVV^[m] (WittVector.map f h1):=by
  clear hk
  induction m with
  | zero=>rfl
  | succ m ih=>rw[Function.iterate_succ_apply',Function.iterate_succ_apply',WittVector.map_verschiebung,ih]
 rw[<-hu,<-hv,<-h2,<-map_add,WittVector.map_coeff,WittVector.map_coeff];exact congr_arg f ((qt p m h0 h1).1 k hk)
lemma qv (p m:ℕ)[FP p]{R:Type*}[CR R](u v:WittVector p R):(u+WVV^[m] v).coeff m=u.coeff m+v.coeff 0:=by
 let f:MvPolynomial (Fin 2 × ℕ) ℤ→+*R:=(MvPolynomial.aeval (R := ℤ) (Function.uncurry ![u.coeff,v.coeff])).toRingHom;let h0:WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ):=WittVector.mk p (fun n=>MvPolynomial.X (0,n));let h1:WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ):=WittVector.mk p (fun n=>MvPolynomial.X (1,n))
 have hu:WittVector.map f h0=u:=by ext n;simp[f,h0]
 have hv:WittVector.map f h1=v:=by ext n;simp[f,h1]
 have h2:WittVector.map f (WVV^[m] h1)=WVV^[m] (WittVector.map f h1):=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw[Function.iterate_succ_apply',Function.iterate_succ_apply',WittVector.map_verschiebung,ih]
 rw[<-hu,<-hv,<-h2,<-map_add,WittVector.map_coeff,WittVector.map_coeff,WittVector.map_coeff,<-map_add];exact congr_arg f ((qt p m h0 h1).2)
@[simp]
lemma qw (p m:ℕ)[FP p]{R:Type*}[CR R](u:TW p (m+1) R) (a:R) (i:Fin m):(u+qp p m R a).coeff i.castSucc=u.coeff i.castSucc:=by obtain ⟨U,rfl⟩:=WVTS (p:=p) (m+1) R u;rw[qp,<-map_add,WVCT,WVCT];exact qu p m U (WittVector.teichmuller p a) i.isLt
@[simp]
lemma qx (p m:ℕ)[FP p]{R:Type*}[CR R](u:TW p (m+1) R) (a:R):(u+qp p m R a).coeff (Fin.last m)=u.coeff (Fin.last m)+a:=by obtain ⟨U,rfl⟩:=WVTS (p:=p) (m+1) R u;rw[qp,<-map_add,WVCT,WVCT];simpa using qv p m U (WittVector.teichmuller p a)
lemma qy (p m:ℕ)[FP p]{R:Type*}[CR R](x:TW p (m+1) R):x=qk p m (TWT (NLS m) x)+qp p m R (x.coeff (Fin.last m)):=by
 ext i
 cases i using Fin.lastCases with
 | last=>simp
 | cast j=>rw[qw,ql,TWCT];rfl
lemma qz (p m:ℕ)[FP p]{R:Type*}[CR R][ChP R p](x w:TW p (m+1) R):WF p (m+1) R x=x+w↔WF p m R (TWT (NLS m) x)=TWT (NLS m) x+TWT (NLS m) w∧x.coeff (Fin.last m)^p-x.coeff (Fin.last m)=(qk p m (TWT (NLS m) x)+w).coeff (Fin.last m):=by
 set x':=TWT (NLS m) x
 set a:=x.coeff (Fin.last m)
 have hx:x=qk p m x'+qp p m R a:=qy p m x;constructor
 .
  intro h
  refine ⟨?_,?_⟩
  .
   have ht:=congr_arg (TWT (NLS m)) h
   simpa[q7,map_add] using ht
  .
   have hl:=congr_arg (fun z=>z.coeff (Fin.last m)) h
   rw[q5] at hl
   conv_rhs at hl=>rw[hx,add_right_comm]
   rw[qx] at hl;exact sub_eq_of_eq_add hl
 .
  rintro ⟨hprev,hlast⟩
  ext i
  cases i using Fin.lastCases with
  | cast j=>have hj:=congr_arg (fun z=>z.coeff j) hprev;rw[q5,TWCT] at hj;rw[<-map_add,TWCT] at hj;have h0:Fin.castLE (NLS m) j=j.castSucc:=Fin.ext rfl;rw[h0] at hj;simpa[q5] using hj
  | last =>
   rw[q5]
   conv_rhs=>rw[hx,add_right_comm]
   rw[qx];exact eq_add_of_sub_eq hlast
lemma Q0 (p:ℕ)[FP p](R:Type*)[CR R][ChP R p]:(p:WittVector p R)=WVV 1:=by rw[<-one_mul (p:WittVector p R),<-WittVector.verschiebung_frobenius,map_one]
lemma Q1 (p:ℕ)[FP p](R:Type*)[CR R][ChP R p](k:ℕ):((p^k:ℕ):WittVector p R)=WVV^[k] 1:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  rw[pow_succ',NCM,ih,Function.iterate_succ_apply'];rw[mul_comm,<-WittVector.verschiebung_frobenius];congr 1;clear ih
  induction k with
  | zero=>simp
  | succ k ihk=>rw[Function.iterate_succ_apply',WittVector.frobenius_eq_map_frobenius,WittVector.map_verschiebung,<-WittVector.frobenius_eq_map_frobenius,ihk]
lemma Q2 (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p]:((p:ℕ):TW p (m+1) R)=WV p m R 1:=by
 have h1:((p:ℕ):TW p (m+1) R)=WVT (m+1) (p:WittVector p R):=by rw[map_natCast]
 rw[h1,Q0];ext i
 cases i using Fin.cases with
 | zero=>simp[WittVector.verschiebung_coeff_zero]
 | succ j=>rw[q9,WVCT,Fin.val_succ,WittVector.verschiebung_coeff_succ];change (1:WittVector p R).coeff j.val=(WVT m (1:WittVector p R)).coeff j;rw[WVCT]
lemma Q3 (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p]:((p^m:ℕ):TW p m R)=0:=by
 have h1:((p^m:ℕ):TW p m R)=WVT m ((p^m:ℕ):WittVector p R):=by rw[map_natCast]
 rw[h1,Q1];ext i;rw[WVCT,TruncatedWittVector.coeff_zero];exact WittVector.iterate_verschiebung_coeff_eq_zero _ i.isLt
lemma Q4 (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p][Nontrivial R]{n:ℕ}(hn0:0<n) (hnm:n<p^m):(n:TW p m R)≠0:=by
 have hp:p.Prime:=FOT;let k:=padicValNat p n;have h1:p^k∣n:=pow_padicValNat_dvd;obtain ⟨u,hu⟩:=h1
 have h2:u≠0:=by intro h0;rw[h0,mul_zero] at hu;omega
 have h3 : ¬ p∣u:=by
  intro hdvd;obtain ⟨v,rfl⟩:=hdvd
  have h4:p^(k+1)∣n:=by
   refine ⟨v,?_⟩
   rw[hu,pow_succ];ring
  have h5:=(padicValNat_dvd_iff_le (Nat.ne_of_gt hn0)).mp h4;omega
 have h6:k< m:=by
  by_contra hge
  have h5:m ≤ k:=Nat.le_of_not_lt hge;have h7:p^m ≤ p^k:=Nat.pow_le_pow_right hp.pos h5;have h8:p^k ≤ n:=Nat.le_of_dvd hn0 ⟨u,hu⟩;omega
 intro hzero;have h9:=congr_arg (fun z=>z.coeff ⟨k,h6⟩) hzero;rw[TruncatedWittVector.coeff_zero] at h9
 have ha:(n:TW p m R)=WVT m ((n:ℕ):WittVector p R):=by rw[map_natCast]
 rw[ha,WVCT] at h9
 have hb:((n:ℕ):WittVector p R).coeff k=(u:R):=by
  rw[hu,NCM,Q1];have hc:=WittVector.iterate_verschiebung_mul_left (1:WittVector p R) ((u:ℕ):WittVector p R) k
  have hd:(WVV^[k] (1:WittVector p R))*((u:ℕ):WittVector p R)=WVV^[k] ((WittVector.frobenius^[k]) ((u:ℕ):WittVector p R)):=by simpa using hc
  rw[hd]
  have he:(WittVector.frobenius^[k]) ((u:ℕ):WittVector p R)=((u:ℕ):WittVector p R):=by
   induction k with
   | zero=>rfl
   | succ k ihk=>rw[Function.iterate_succ_apply',ihk,map_natCast]
  rw[he];have hf:=WittVector.iterate_verschiebung_coeff ((u:ℕ):WittVector p R) k 0;rw[zero_add] at hf;rw[hf];change (WittVector.constantCoeff ((u:ℕ):WittVector p R))=(u:R);rw[map_natCast]
 rw[hb] at h9;exact h3 ((CharP.cast_eq_zero_iff R p u).mp h9)
lemma Q5 (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p](i j:ZM (p^m)):(((i+j).val:ℕ):TW p m R)=((i.val:ℕ):TW p m R)+((j.val:ℕ):TW p m R):=by have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;have h0:(i+j).val=(i.val+j.val) % (p^m):=ZMod.val_add i j;rw[h0];have h1:i.val+j.val=(p^m)*((i.val+j.val) / (p^m))+(i.val+j.val) % (p^m):=(NDM (i.val+j.val) (p^m)).symm;have h2:=congr_arg (fun t:ℕ=>(t:TW p m R)) h1;simp only[NCA,NCM,Q3,zero_mul,zero_add] at h2;exact h2.symm
lemma Q6 (p m:ℕ)[FP p](R:Type*)[CR R][ChP R p][Nontrivial R]:FINJ (fun i:ZM (p^m)=>((i.val:ℕ):TW p m R)):=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;intro i j hij;dsimp only at hij
 by_contra hne
 have h1:(((i-j).val:ℕ):TW p m R)=0:=by have h2:=Q5 p m R (i-j) j;rw[sub_add_cancel] at h2;rw[hij] at h2;exact add_right_cancel (h2.symm.trans (zero_add _).symm)
 have h3:0<(i-j).val:=by
  apply Nat.pos_of_ne_zero;intro h0
  have : i-j=0:=by rw[<-ZMV (i-j),h0,NC0]
  exact hne (sub_eq_zero.mp this)
 exact Q4 p m R h3 (ZML (i-j)) h1
def Q7 (p:ℕ){R:Type*}[CR R](c:R):Polynomial R :=
 PX^p-PX-PC c
lemma Q8 (p:ℕ)[FP p]{R:Type*}[CR R](c:R):(Q7 p c).Monic:=by
 rcases subsingleton_or_nontrivial R with hsub | hnt
 . exact Polynomial.monic_of_subsingleton _
 .
  have hp:1<p:=(FOT:p.Prime).one_lt
  unfold Q7;rw[sub_sub];apply PMN.sub_of_left (Polynomial.monic_X_pow p);rw[Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  .
   rw[Polynomial.degree_X]
   exact_mod_cast hp
  . exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (FOT:p.Prime).pos)
lemma Q9 (p:ℕ)[FP p]{R:Type*}[CR R][Nontrivial R](c:R):(Q7 p c).natDegree=p:=by
 have hp:1<p:=(FOT:p.Prime).one_lt;unfold Q7;rw[sub_sub,sub_eq_add_neg]
 have h0:(-(PX+PC c)).degree<(PX^p:Polynomial R).degree:=by
  rw[Polynomial.degree_neg,Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  .
   rw[Polynomial.degree_X]
   exact_mod_cast hp
  . exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (FOT:p.Prime).pos)
 rw[Polynomial.natDegree_add_eq_left_of_degree_lt h0,Polynomial.natDegree_X_pow]
structure Qa (p:ℕ)[FP p](m:ℕ) (K:Type)[Fld K][ChP K p]
  (w:TW p m K) where
 carrier:Type
 instCommRing:CR carrier
 instAlgebra:Alg K carrier
 gen:TW p m carrier
def Qb (p:ℕ)[FP p](K:Type)[Fld K][ChP K p] : ∀ (m:ℕ) (w:TW p m K),Qa p m K w
 | 0,_ =>
  {
   carrier:=K
   instCommRing:=inferInstance
   instAlgebra:=Algebra.id K
   gen:=0 }
 | m+1,w =>
  let h0:=Qb p K m (TWT (NLS m) w)
  letI:CR h0.carrier:=h0.instCommRing
  letI:Alg K h0.carrier:=h0.instAlgebra
  let c:h0.carrier:=(qk p m h0.gen+WM p (m+1) (AM K h0.carrier) w).coeff (Fin.last m);let f:Polynomial h0.carrier:=Q7 p c
  {
   carrier:=AdjoinRoot f
   instCommRing:=inferInstance
   instAlgebra:=AdjoinRoot.instAlgebra f
   gen:=qk p m (WM p m (AdjoinRoot.of f) h0.gen) +
    qp p m (AdjoinRoot f) (ARR f) }
def ASWAlg (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):Type :=
 (Qb p K m w).carrier
open Palgebra.Mod3 renaming ASWAlg → AW
instance Qc (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):CR (AW p m K w) :=
 (Qb p K m w).instCommRing
instance Qd (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):Alg K (AW p m K w) :=
 (Qb p K m w).instAlgebra
def Qe (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):TW p m (AW p m K w) :=
 (Qb p K m w).gen
def Qf (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p (m+1) K):AW p m K (TWT (NLS m) w) :=
 (qk p m (Qe p m K (TWT (NLS m) w)) +
  WM p (m+1) (AM K _) w).coeff (Fin.last m)
def Qg (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p (m+1) K):Polynomial (AW p m K (TWT (NLS m) w)) :=
 Q7 p (Qf p m K w)
def Qh (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p (m+1) K):AW p m K (TWT (NLS m) w)→ₐ[K]AW p (m+1) K w where
 toRingHom:=AdjoinRoot.of (Qg p m K w)
 commutes' _:=rfl
def Qi (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p (m+1) K):AW p (m+1) K w :=
 ARR (Qg p m K w)
lemma Qj (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p (m+1) K):Qe p (m+1) K w=qk p m (WM p m (Qh p m K w).toRingHom (Qe p m K (TWT (NLS m) w)))+qp p m (AW p (m+1) K w) (Qi p m K w) :=
 rfl
lemma Qk (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p (m+1) K):Qi p m K w^p-Qi p m K w=Qh p m K w (Qf p m K w):=by have h0:(Qg p m K w).eval₂ (AdjoinRoot.of (Qg p m K w)) (ARR (Qg p m K w))=0:=AdjoinRoot.eval₂_root (Qg p m K w);change (Q7 p (Qf p m K w)).eval₂ (Qh p m K w).toRingHom (Qi p m K w)=0 at h0;rw[Q7,Polynomial.eval₂_sub,Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,PE2X,Polynomial.eval₂_C] at h0;exact sub_eq_zero.mp h0
def Ql (p:ℕ)[FP p](K:Type)[Fld K][ChP K p] : ∀ (m:ℕ) (w:TW p m K),Module.Basis (Fin (p^m)) K (AW p m K w)
 | 0,_=>(Module.Basis.singleton (Fin 1) K).reindex (Equiv.refl (Fin 1))
 | m+1,w=>by
  let prevB:=Ql p K m (TWT (NLS m) w)
  haveI:Nontrivial (AW p m K (TWT (NLS m) w)):=by refine ⟨⟨prevB ⟨0,pow_pos (FOT:p.Prime).pos m⟩,0,prevB.ne_zero _⟩⟩
  let f:=Qg p m K w;have h0:f.Monic:=Q8 p _;have h1:f.natDegree=p:=Q9 p _;let pb:=(ARPB h0).basis
  letI:Alg (AW p m K (TWT (NLS m) w))
    (AW p (m+1) K w):=AdjoinRoot.instAlgebra f
  haveI:IST K (AW p m K (TWT (NLS m) w))
    (AW p (m+1) K w):=ISTO (fun _=>rfl)
  let h2:=prevB.smulTower pb
  have h3:p^m*(ARPB h0).dim=p^(m+1):=by change p^m*f.natDegree=p^(m+1);rw[h1,pow_succ]
  exact h2.reindex (finProdFinEquiv.trans (finCongr h3))
instance Qm (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):FDi K (AW p m K w) :=
 MFOB (Ql p K m w)
lemma Qn (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):MFR K (AW p m K w)=p^m:=by rw[Module.finrank_eq_card_basis (Ql p K m w),Fintype.card_fin]
instance Qo (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):Nontrivial (AW p m K w):=by
 have h0:0<MFR K (AW p m K w):=by rw[Qn];exact pow_pos (FOT:p.Prime).pos m
 exact Module.nontrivial_of_finrank_pos h0
instance Qp (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):ChP (AW p m K w) p :=
 charP_of_injective_algebraMap (AM K (AW p m K w)).injective p
lemma Qq (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):WF p m (AW p m K w) (Qe p m K w)-Qe p m K w=WM p m (AM K (AW p m K w)) w:=by
 induction m with
 | zero=>ext i;exact Fin.elim0 i
 | succ m ih =>
  rw[sub_eq_iff_eq_add',qz]
  set w':=TWT (NLS m) w
  set g:=Qh p m K w
  have h0:TWT (NLS m) (Qe p (m+1) K w)=WM p m g.toRingHom (Qe p m K w'):=by ext i;rw[TWCT,Qj];have h2:Fin.castLE (NLS m) i=i.castSucc:=Fin.ext rfl;rw[h2,qw,ql]
  have h3:(Qe p (m+1) K w).coeff (Fin.last m)=Qi p m K w:=by rw[Qj,qx,qm,zero_add]
  refine ⟨?_,?_⟩
  .
   rw[h0,<-q6,q3 p (NLS m)]
   have h1:=congr_arg (WM p m g.toRingHom) (ih w');rw[map_sub,<-q2] at h1;have h4:g.toRingHom.comp (AM K (AW p m K w'))=AM K (AW p (m+1) K w):=rfl;rw[h4] at h1;rw[sub_eq_iff_eq_add'] at h1;exact h1
  .
   rw[h3,h0,Qk,Qf]
   have h4:g.toRingHom.comp (AM K (AW p m K w'))=AM K (AW p (m+1) K w):=rfl;rw[<-h4,q2,<-qo,<-map_add];exact (q0 p (m+1) g.toRingHom _ (Fin.last m)).symm
def Qr (p:ℕ)[FP p]{K:Type}[Fld K][ChP K p] : ∀ {m:ℕ} {w:TW p m K} {S:Type*}[CR S][Alg K S][ChP S p](v:TW p m S),WF p m S v-v=WM p m (AM K S) w->{ f:AW p m K w→ₐ[K]S // WM p m f.toRingHom (Qe p m K w)=v }
 | 0,_,S,_,_,_,v,_=>⟨AID K S,by ext i;exact Fin.elim0 i⟩
 | m+1,w,S,_,_,_,v,hv=>by
  have hv':WF p (m+1) S v=v+WM p (m+1) (AM K S) w:=sub_eq_iff_eq_add'.mp hv;rw[qz] at hv';obtain ⟨hprev,hlast⟩:=hv'
  have h0:WF p m S (TWT (NLS m) v)-TWT (NLS m) v=WM p m (AM K S) (TWT (NLS m) w):=by rw[sub_eq_iff_eq_add',<-q3];exact hprev
  let h1:=Qr p (TWT (NLS m) v) h0
  have h2:(Qg p m K w).eval₂ h1.1.toRingHom (v.coeff (Fin.last m))=0:=by rw[Qg,Q7,Polynomial.eval₂_sub,Polynomial.eval₂_sub,Polynomial.eval₂_X_pow,PE2X,Polynomial.eval₂_C];rw[sub_eq_zero,hlast,Qf];rw[<-q0 p (m+1) h1.1.toRingHom];rw[map_add,qo,h1.2,<-q2];have h3:h1.1.toRingHom.comp (AM K _)=AM K S:=h1.1.comp_algebraMap;rw[h3]
  let f:AW p (m+1) K w→ₐ[K]S:=AdjoinRoot.liftAlgHom (Qg p m K w) h1.1 (v.coeff (Fin.last m)) h2
  refine ⟨f,?_⟩
  have h4:f.toRingHom.comp (Qh p m K w).toRingHom=h1.1.toRingHom:=by ext x;exact AdjoinRoot.liftAlgHom_of (Qg p m K w) h1.1 (v.coeff (Fin.last m)) h2 x
  have h5:f (Qi p m K w)=v.coeff (Fin.last m):=AdjoinRoot.liftAlgHom_root (Qg p m K w) h1.1 (v.coeff (Fin.last m)) h2;rw[Qj,map_add,qo,<-q2,h4,h1.2,qs];change qk p m (TWT (NLS m) v)+qp p m S (f (Qi p m K w))=v;rw[h5];exact (qy p m v).symm
def Qs (p:ℕ)[FP p]{K:Type}[Fld K][ChP K p]{m:ℕ} {w:TW p m K} {S:Type*}[CR S][Alg K S][ChP S p](v:TW p m S) (hv:WF p m S v-v=WM p m (AM K S) w):AW p m K w→ₐ[K]S :=
 (Qr p v hv).1
@[simp]
lemma Qt (p:ℕ)[FP p]{K:Type}[Fld K][ChP K p]{m:ℕ} {w:TW p m K} {S:Type*}[CR S][Alg K S][ChP S p](v:TW p m S) (hv:WF p m S v-v=WM p m (AM K S) w):WM p m (Qs p v hv).toRingHom (Qe p m K w)=v :=
 (Qr p v hv).2
lemma Qu (p:ℕ)[FP p]{K:Type}[Fld K][ChP K p] : ∀ {m:ℕ} {w:TW p m K} {S:Type*}[CR S][Alg K S]{fx y:AW p m K w→ₐ[K]S},WM p m fx.toRingHom (Qe p m K w)=WM p m y.toRingHom (Qe p m K w)->fx=y
 | 0,_,_,_,_,fx,y,_=>by
  apply AHE;intro k;let k':K:=k;have hk:k=AM K (AW p 0 K _) k':=rfl;rw[hk,fx.commutes,y.commutes]
 | m+1,w,S,_,_,fx,y,h=>by
  have h0:fx.comp (Qh p m K w)=y.comp (Qh p m K w):=by apply Qu p;ext i;have hi:=congr_arg (fun z=>z.coeff i.castSucc) h;simp only[q0,Qj,qw,ql] at hi ⊢;exact hi
  have h1:fx (Qi p m K w)=y (Qi p m K w):=by have hl:=congr_arg (fun z=>z.coeff (Fin.last m)) h;simp only[q0,Qj,qx,qm,zero_add] at hl;exact hl
  apply AHE;intro x;let R:=AW p m K (TWT (NLS m) w);let f:Polynomial R:=Qg p m K w
  have h2 : @Eq (AdjoinRoot f→+*S) fx.toRingHom y.toRingHom:=by
   apply @AdjoinRoot.ringHom_ext R S _ _ f fx.toRingHom y.toRingHom
   .
    ext a
    exact congr_arg (fun g=>g a) h0
   . exact h1
  exact congr_arg (fun g=>g x) h2
def Qv (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):AW p m K w≃ₐ[K]AW p m K w:=by
 have h1:WF p m (AW p m K w) (Qe p m K w+1)-(Qe p m K w+1)=WM p m (AM K (AW p m K w)) w:=by rw[map_add,map_one,add_sub_add_right_eq_sub,Qq]
 have h2:WF p m (AW p m K w) (Qe p m K w-1)-(Qe p m K w-1)=WM p m (AM K (AW p m K w)) w:=by rw[map_sub,map_one,sub_sub_sub_cancel_right,Qq]
 let f:=Qs p (Qe p m K w+1) h1;let g:=Qs p (Qe p m K w-1) h2
 have h0:g.comp f=AHI K _:=by apply Qu p;have h3:(g.comp f).toRingHom=g.toRingHom.comp f.toRingHom:=rfl;rw[h3,q2,Qt,map_add,map_one,Qt,sub_add_cancel];exact (q1 p m _ _).symm
 have h4:f.comp g=AHI K _:=by apply Qu p;have h3:(f.comp g).toRingHom=f.toRingHom.comp g.toRingHom:=rfl;rw[h3,q2,Qt,map_sub,map_one,Qt,add_sub_cancel_right];exact (q1 p m _ _).symm
 exact AEH f g h4 h0
lemma Qw (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):WM p m (Qv p m K w).toRingHom (Qe p m K w)=Qe p m K w+1 :=
 Qt p _ _
lemma Qx (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (k:ℕ):WM p m ((Qv p m K w)^k).toRingHom (Qe p m K w)=Qe p m K w+(k:TW p m (AW p m K w)):=by
 induction k with
 | zero=>rw[pow_zero,NC0,add_zero];exact q1 p m _ _
 | succ k ih=>rw[pow_succ,Nat.cast_succ,<-add_assoc];have h0:(((Qv p m K w)^k*Qv p m K w).toRingHom)=((Qv p m K w)^k).toRingHom.comp (Qv p m K w).toRingHom:=rfl;rw[h0,q2,Qw,map_add,map_one,ih]
lemma Qy (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):(Qv p m K w)^(p^m)=1:=by apply AlgEquiv.coe_toAlgHom_injective;apply Qu p;change WM p m ((Qv p m K w)^(p^m)).toRingHom (Qe p m K w)=WM p m (RingHom.id _) (Qe p m K w);rw[Qx,Q3,add_zero,q1]
def Qz (p m:ℕ)[FP p](K F:Type)[Fld K][ChP K p][Fld F][Alg K F][ChP F p](w:TW p m K):(F⊗[K]AW p m K w)≃ₐ[F]AW p m F (WM p m (AM K F) w):=by
 letI:Alg K (AW p m F (WM p m (AM K F) w)) :=
  RingHom.toAlgebra ((AM F (AW p m F (WM p m (AM K F) w))).comp (AM K F))
 haveI:IST K F (AW p m F (WM p m (AM K F) w)) :=
  ISTO (fun _=>rfl)
 have h1:WF p m (AW p m F (WM p m (AM K F) w)) (Qe p m F (WM p m (AM K F) w))-Qe p m F (WM p m (AM K F) w)=WM p m (AM K (AW p m F (WM p m (AM K F) w))) w:=by rw[Qq,<-q2];rfl
 let h0:AW p m K w→ₐ[K]AW p m F (WM p m (AM K F) w):=Qs p (Qe p m F (WM p m (AM K F) w)) h1;let h3:(F⊗[K]AW p m K w)→ₐ[F]AW p m F (WM p m (AM K F) w):=TPF (AID F _) h0 (fun _ _=>Commute.all _ _)
 haveI:Nontrivial (F⊗[K]AW p m K w):=by let b:=(Ql p K m w).baseChange F;exact ⟨⟨b ⟨0,pow_pos (FOT:p.Prime).pos m⟩,0,b.ne_zero _⟩⟩
 haveI:ChP (F⊗[K]AW p m K w) p :=
  charP_of_injective_algebraMap (AM F (F⊗[K]AW p m K w)).injective p
 let h4:AW p m K w→ₐ[K](F⊗[K]AW p m K w):=TPR
 have h2:WF p m (F⊗[K]AW p m K w) (WM p m h4.toRingHom (Qe p m K w))-WM p m h4.toRingHom (Qe p m K w)=WM p m (AM F (F⊗[K]AW p m K w)) (WM p m (AM K F) w):=by rw[<-q6,<-map_sub,Qq,<-q2,<-q2];congr 1;ext k;simp[h4,TPA]
 let h5:AW p m F (WM p m (AM K F) w)→ₐ[F](F⊗[K]AW p m K w):=Qs p (WM p m h4.toRingHom (Qe p m K w)) h2
 have h6:h5.comp h3=AHI F _:=by
  apply Algebra.TensorProduct.ext';intro f a
  have h7:(h5.restrictScalars K).comp h0=h4:=by apply Qu p;have hc:((h5.restrictScalars K).comp h0).toRingHom=h5.toRingHom.comp h0.toRingHom:=rfl;rw[hc,q2,Qt,Qt]
  have h8:f⊗ₜ[K]a=f•(1⊗ₜ[K]a):=by rw[TPS',smul_eq_mul,mul_one]
  rw[h8,map_smul,map_smul];congr 1;change h5 (h3 (1⊗ₜ[K]a))=1⊗ₜ[K]a
  have h9:h3 (1⊗ₜ[K]a)=h0 a:=by simp[h3]
  rw[h9];exact congr_arg (fun g=>g a) h7
 have ha:h3.comp h5=AHI F _:=by
  apply Qu p;have hc:(h3.comp h5).toRingHom=h3.toRingHom.comp h5.toRingHom:=rfl;rw[hc,q2,Qt,<-q2]
  have hb:h3.toRingHom.comp h4.toRingHom=h0.toRingHom:=by ext a;simp[h3,h4]
  rw[hb,Qt];exact (q1 p m _ _).symm
 exact AEH h3 h5 ha h6
lemma j0 (p m:ℕ)[FP p](K F:Type)[Fld K][ChP K p][Fld F][Alg K F][ChP F p](w:TW p m K):WM p m (((Qz p m K F w).toRingHom).comp (TPR:AW p m K w→ₐ[K](F⊗[K]AW p m K w)).toRingHom) (Qe p m K w)=Qe p m F (WM p m (AM K F) w):=by
 let : Alg K (AW p m F (WM p m (AM K F) w)):=RingHom.toAlgebra ((AM F (AW p m F (WM p m (AM K F) w))).comp (AM K F));have : IST K F (AW p m F (WM p m (AM K F) w)):=ISTO (fun _=>rfl)
 have h1:WF p m (AW p m F (WM p m (AM K F) w)) (Qe p m F (WM p m (AM K F) w))-Qe p m F (WM p m (AM K F) w)=WM p m (AM K (AW p m F (WM p m (AM K F) w))) w:=by rw[Qq,<-q2];rfl
 have h0:((Qz p m K F w).toRingHom).comp (TPR:AW p m K w→ₐ[K](F⊗[K]AW p m K w)).toRingHom=(Qs p (Qe p m F (WM p m (AM K F) w)) h1).toRingHom:=by ext x;change Qz p m K F w (1⊗ₜ[K]x)=_;simp[Qz]
 rw[h0,Qt]
lemma j1 (p m:ℕ)[FP p](K F:Type)[Fld K][ChP K p][Fld F][Alg K F][ChP F p](w:TW p m K) (a:AW p m K w):Qz p m K F w (1⊗ₜ[K]Qv p m K w a)=Qv p m F (WM p m (AM K F) w) (Qz p m K F w (1⊗ₜ[K]a)):=by
 let : Alg K (AW p m F (WM p m (AM K F) w)):=RingHom.toAlgebra ((AM F (AW p m F (WM p m (AM K F) w))).comp (AM K F));have : IST K F (AW p m F (WM p m (AM K F) w)):=ISTO (fun _=>rfl);let j:AW p m K w→ₐ[K]AW p m F (WM p m (AM K F) w):=((Qz p m K F w).toAlgHom.restrictScalars K).comp TPR;have h0:WM p m j.toRingHom (Qe p m K w)=Qe p m F (WM p m (AM K F) w):=j0 p m K F w
 have h1:j.comp (Qv p m K w).toAlgHom=((Qv p m F (WM p m (AM K F) w)).toAlgHom.restrictScalars K).comp j:=by apply Qu p;have h2:(j.comp (Qv p m K w).toAlgHom).toRingHom=j.toRingHom.comp (Qv p m K w).toRingHom:=rfl;have h3:(((Qv p m F (WM p m (AM K F) w)).toAlgHom.restrictScalars K).comp j).toRingHom=(Qv p m F (WM p m (AM K F) w)).toRingHom.comp j.toRingHom:=rfl;rw[h2,h3,q2,q2,Qw,map_add,map_one,h0,Qw]
 exact congr_arg (fun f=>f a) h1
def j2 (p m:ℕ)[FP p](F:Type)[Fld F][ChP F p](w v:TW p m F) (hv:WF p m F v-v=w) (i:ZM (p^m)):AW p m F w→ₐ[F]F :=
 Qs p (v+((i.val:ℕ):TW p m F)) (by
  rw[map_add,map_natCast,add_sub_add_right_eq_sub,hv]
  exact (q1 p m F w).symm)
def j3 (p m:ℕ)[FP p](F:Type)[Fld F][ChP F p](w v:TW p m F) (hv:WF p m F v-v=w):AW p m F w≃ₐ[F](ZM (p^m)->F):=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;let ev:=j2 p m F w v hv;let h1:AW p m F w→ₐ[F](ZM (p^m)->F):=AlgHom.pi ev
 have h2:LinearIndependent F (fun i:ZM (p^m)=>(ev i).toLinearMap):=by
  have h3:FINJ ev:=by
   intro i j hij
   have h4:WM p m (ev i).toRingHom (Qe p m F w)=WM p m (ev j).toRingHom (Qe p m F w):=by rw[hij]
   simp only[ev,j2,Qt] at h4;exact Q6 p m F (add_left_cancel h4)
  exact (linearIndependent_algHom_toLinearMap F (AW p m F w) F).comp ev h3
 have h5:FSUR h1:=by
  have h6:LRG h1.toLinearMap = ⊤ := by
   by_contra hne
   obtain ⟨fx,hφ0,hφ_ker⟩:=(LRG h1.toLinearMap).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
   let c:ZM (p^m)->F:=fun i=>fx (Pi.single i 1)
   have h7 : ∑ i:ZM (p^m),c i•(ev i).toLinearMap=0:=by
    ext a;simp only[LinearMap.coe_sum,Finset.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,smul_eq_mul,LinearMap.zero_apply]
    have h8:h1 a = ∑ i:ZM (p^m),(ev i a)•(Pi.single i (1:F)):=by ext j;simp[h1,Pi.single_apply]
    have h0:fx (h1 a)=0:=hφ_ker ⟨a,rfl⟩;rw[h8,map_sum] at h0;simpa[c,mul_comm] using h0
   have h9 : ∀ i,c i=0:=by intro i;exact (Fintype.linearIndependent_iff.mp h2 c h7) i
   apply hφ0;apply LinearMap.ext;intro g
   have hg:g = ∑ i:ZM (p^m),g i•Pi.single i (1:F):=by ext j;simp[Pi.single_apply]
   rw[hg,map_sum];simp[c,h9]
  intro g
  have : g∈LRG h1.toLinearMap:=by rw[h6];trivial
  exact this
 have ha:MFR F (AW p m F w)=MFR F (ZM (p^m)->F):=by rw[Qn,Module.finrank_pi_fintype];simp[ZMod.card]
 have h3:FINJ h1:=(BIJF (f:=h1.toLinearMap) ha).mpr h5;exact AEB h1 ⟨h3,h5⟩
lemma j4 (p m:ℕ)[FP p](F:Type)[Fld F][ChP F p](w v:TW p m F) (hv:WF p m F v-v=w) (a:AW p m F w) (i:ZM (p^m)):j3 p m F w v hv a i=j2 p m F w v hv i a :=
 rfl
lemma j5 (p m:ℕ)[FP p](F:Type)[Fld F][ChP F p](w v:TW p m F) (hv:WF p m F v-v=w) (i:ZM (p^m)):WM p m (j2 p m F w v hv i).toRingHom (Qe p m F w)=v+((i.val:ℕ):TW p m F) :=
 Qt p _ _
lemma j6 (p m:ℕ)[FP p](F:Type)[Fld F][ChP F p](w v:TW p m F) (hv:WF p m F v-v=w) (a:AW p m F w) (i:ZM (p^m)):j3 p m F w v hv (Qv p m F w a) i=j3 p m F w v hv a (i+1):=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;rw[j4,j4];let L:AW p m F w→ₐ[F]F:=(j2 p m F w v hv i).comp (Qv p m F w).toAlgHom;let R:AW p m F w→ₐ[F]F:=j2 p m F w v hv (i+1)
 have h0:L=R:=by
  apply Qu p;have h2:L.toRingHom=(j2 p m F w v hv i).toRingHom.comp (Qv p m F w).toRingHom:=rfl;rw[h2,q2,Qw,map_add,map_one,j5];have hR:WM p m R.toRingHom (Qe p m F w)=v+(((i+1).val:ℕ):TW p m F):=j5 p m F w v hv (i+1)
  have h1:(((1:ZM (p^m)).val:ℕ):TW p m F)=1:=by
   by_cases hm:m=0
   .
    subst hm
    ext j;exact Fin.elim0 j
   .
    have h3:1<p^m:=one_lt_pow₀ (FOT:p.Prime).one_lt hm
    have h4:(1:ZM (p^m)).val=1:=by rw[ZMod.val_one_eq_one_mod,NML h3]
    rw[h4,NC1]
  rw[hR,Q5 p m F i 1,h1,add_assoc]
 exact congr_arg (fun f=>f a) h0
lemma j7 (p m:ℕ)[FP p](F:Type)[Fld F][ChP F p][IsAlgClosed F](w:TW p m F) : ∃ v:TW p m F,WF p m F v-v=w:=by
 induction m with
 | zero =>
  refine ⟨0,?_⟩
  ext i;exact Fin.elim0 i
 | succ m ih =>
  obtain ⟨v',hv'⟩:=ih (TWT (NLS m) w)
  set c:F:=(qk p m v'+w).coeff (Fin.last m)
  have h0:(Q7 p c).degree≠0:=by
   have h1:=Q9 p c;rw[Polynomial.degree_eq_natDegree (Q8 p c).ne_zero,h1]
   exact_mod_cast (FOT:p.Prime).ne_zero
  obtain ⟨a,ha⟩:=IsAlgClosed.exists_root (Q7 p c) h0
  have h2:a^p-a=c:=by simp only[Q7,Polynomial.IsRoot.def,PESb,PEPw,PEX,PEC] at ha;exact sub_eq_zero.mp ha
  refine ⟨qk p m v'+qp p m F a,?_⟩
  rw[sub_eq_iff_eq_add',qz]
  have h3:TWT (NLS m) (qk p m v'+qp p m F a)=v':=by ext i;rw[TWCT];have h4:Fin.castLE (NLS m) i=i.castSucc:=Fin.ext rfl;rw[h4,qw,ql]
  have h5:(qk p m v'+qp p m F a).coeff (Fin.last m)=a:=by rw[qx,qm,zero_add]
  refine ⟨?_,?_⟩
  .
   rw[h3]
   exact sub_eq_iff_eq_add'.mp hv'
  .
   rw[h5,h3]
   exact h2
def j8 (p:ℕ)[FP p](R:Type*)[Ring R][ChP R p]:ZM p→+*R :=
 ZMod.castHom (dvd_refl p) R
lemma j9 (p:ℕ)[FP p](R:Type*)[CR R][ChP R p]:(PX^p-PX:Polynomial R) = ∏ j:ZM p,(PX-PC (j8 p R j)):=by
 have hz:(PX^p-PX:Polynomial (ZM p)) = ∏ j:ZM p,(PX-PC j):=by
  have h1:(PX^p-PX:Polynomial (ZM p)).Monic:=by simpa[Q7] using Q8 p (0:ZM p)
  have h2:(PX^p-PX:Polynomial (ZM p)).roots=(Finset.univ:Finset (ZM p)).val:=by have h0:=FiniteField.roots_X_pow_card_sub_X (ZM p);simpa only [ZMod.card p] using h0
  have h3:(PX^p-PX:Polynomial (ZM p)).roots.card=(PX^p-PX:Polynomial (ZM p)).natDegree:=by rw[h2];change (Finset.univ:Finset (ZM p)).card=_;rw[Finset.card_univ,ZMod.card p];simpa[Q7] using (Q9 p (0:ZM p)).symm
  have h4:=Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq h1 h3;rw[h2] at h4;exact h4.symm
 have hm:=congr_arg (Polynomial.map (j8 p R)) hz;simpa[Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C] using hm
lemma ja (p:ℕ)[FP p]{R:Type*}[CR R][ChP R p](x:R) : ∏ j:ZM p,(x+j8 p R j)=x^p-x:=by
 have h1:=congr_arg (PEV x) (j9 p R);simp only[PESb,PEPw,PEX,PEPr,PEC] at h1;rw[h1]
 refine FPE (Equiv.neg (ZM p)) _ _ (fun j => ?_)
 simp[sub_eq_add_neg,map_neg]
lemma jb (p:ℕ)[FP p]{K:Type}[Fld K][ChP K p](c:K) (hc : ∀ a:K,a^p-a≠c):Irreducible (Q7 p c):=by
 have hp:p.Prime:=FOT;have h2:(Q7 p c).Monic:=Q8 p c;have h3:(Q7 p c).natDegree=p:=Q9 p c
 have h4 : ¬ IsUnit (Q7 p c):=by intro hu;have h0:=Polynomial.natDegree_eq_zero_of_isUnit hu;have h5:p≠0:=hp.ne_zero;omega
 refine ⟨h4,fun g h hgh => ?_⟩
 have h6:g≠0:=by rintro rfl;rw[zero_mul] at hgh;exact h2.ne_zero hgh
 have h7:h≠0:=by rintro rfl;rw[mul_zero] at hgh;exact h2.ne_zero hgh
 have h8:g.natDegree+h.natDegree=p:=by rw[<-Polynomial.natDegree_mul h6 h7,<-hgh,h3]
 by_cases hg_deg:g.natDegree=0
 .
  left
  rw[Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree h6,hg_deg];rfl
 .
  by_cases hh_deg:h.natDegree=0
  .
   right
   rw[Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree h7,hh_deg];rfl
  .
   exfalso
   classical
   set d:=g.natDegree
   have h9:0<d:=Nat.pos_of_ne_zero hg_deg
   have ha:d<p:=by omega
   let hb:=AlgebraicClosure K;have : ChP hb p:=charP_of_injective_algebraMap (AM K hb).injective p
   have hd:(Q7 p (AM K hb c)).degree≠0:=by
    rw[Polynomial.degree_eq_natDegree (Q8 p _).ne_zero,Q9 p _]
    exact_mod_cast hp.ne_zero
   obtain ⟨ax,hα⟩:=IsAlgClosed.exists_root (Q7 p (AM K hb c)) hd
   have he:ax^p-ax=AM K hb c:=by simp only[Q7,Polynomial.IsRoot.def,PESb,PEPw,PEX,PEC] at hα;exact sub_eq_zero.mp hα
   have hf:(Q7 p c).map (AM K hb) = ∏ j:ZM p,(PX-PC (ax+j8 p hb j)):=by
    have hg:=congr_arg (Polynomial.comp · (PX-PC ax)) (j9 p hb);simp only[Polynomial.sub_comp,Polynomial.pow_comp,Polynomial.X_comp,Polynomial.prod_comp,Polynomial.C_comp] at hg
    have hh:(PX-PC ax)^p-(PX-PC ax)=(Q7 p c).map (AM K hb):=by rw[sub_pow_char,Q7,Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,<-he,map_sub,map_pow];ring
    rw[hh] at hg;rw[hg]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw[map_add,sub_sub]
   let g':Polynomial K:=PC g.leadingCoeff⁻¹ * g
   have hi:g'.Monic:=by have h':=Polynomial.monic_mul_leadingCoeff_inv h6;rwa[mul_comm] at h'
   have hk:g'.natDegree=d:=by rw[Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h6))]
   have hl:g'.map (AM K hb)∣∏ j:ZM p,(PX-PC (ax+j8 p hb j)):=by
    rw[<-hf]
    refine ⟨(PC g.leadingCoeff*h).map (AM K hb),?_⟩
    rw[<-Polynomial.map_mul];congr 1;rw[hgh]
    have hu:PC g.leadingCoeff⁻¹ * PC g.leadingCoeff=1:=by rw[<-map_mul,inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr h6),map_one]
    calc
     g*h=1*(g*h):=(one_mul _).symm
     _=(PC g.leadingCoeff⁻¹ * PC g.leadingCoeff)*(g*h):=by rw[hu]
     _=g'*(PC g.leadingCoeff*h):=by simp only[g'];ring
   have hm:(g'.map (AM K hb)).Monic:=hi.map _
   have hn:(g'.map (AM K hb)).natDegree=d:=by rw[Polynomial.natDegree_map_eq_of_injective (AM K hb).injective,hk]
   have ho:(g'.map (AM K hb)).roots.card=d:=by rw[<-hn];exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
   have hq:(g'.map (AM K hb)).roots ≤ (∏ j:ZM p,(PX-PC (ax+j8 p hb j))).roots:=Polynomial.roots.le_of_dvd (by
     rw[<-hf];exact (h2.map (AM K hb)).ne_zero) hl
   have hs:(∏ j:ZM p,(PX-PC (ax+j8 p hb j))).roots=(Finset.univ.val:Multiset (ZM p)).map (fun j:ZM p=>ax+j8 p hb j):=by
    have ht:(∏ j:ZM p,(PX-PC (ax+j8 p hb j)))=(((Finset.univ.val:Multiset (ZM p)).map (fun j:ZM p=>ax+j8 p hb j)).map (fun r=>PX-PC r)).prod:=by rw[Multiset.map_map];rfl
    rw[ht,Polynomial.roots_multiset_prod_X_sub_C]
   rw[hs] at hq
   have hv:((Finset.univ.val:Multiset (ZM p)).map (fun j:ZM p=>ax+j8 p hb j)).Nodup:=by
    refine Multiset.Nodup.map ?_ Finset.univ.nodup
    intro j1 j2 hj;exact (j8 p hb).injective (add_left_cancel hj)
   have hw : ∀ r∈(g'.map (AM K hb)).roots,∃ j:ZM p,ax+j8 p hb j=r:=by intro r hr;have:=Multiset.mem_of_le hq hr;simpa using this
   let S:Multiset (ZM p):=(Finset.univ.filter (fun j:ZM p=>ax+j8 p hb j∈(g'.map (AM K hb)).roots)).val
   have hx:S.map (fun j:ZM p=>ax+j8 p hb j)=(g'.map (AM K hb)).roots:=by
    have hy:(g'.map (AM K hb)).roots.Nodup:=Multiset.nodup_of_le hq hv;rw[Multiset.Nodup.ext (Multiset.Nodup.map (fun j1 j2 hj=>(j8 p hb).injective (add_left_cancel hj)) (Finset.nodup _)) hy];intro r;simp only[Multiset.mem_map,Finset.mem_val,Finset.mem_filter,FMU,true_and];constructor
    . rintro ⟨j,hj,rfl⟩;exact hj
    .
     intro hr
     obtain ⟨j,rfl⟩:=hw r hr;exact ⟨j,hr,rfl⟩
   have hz:S.card=d:=by rw[<-Multiset.card_map (fun j:ZM p=>ax+j8 p hb j),hx,ho]
   have u0:(g'.map (AM K hb)).roots.sum = -(g'.map (AM K hb)).coeff (d-1):=by
    have u1:=Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw[ho,hn]);have u2:=Polynomial.multiset_prod_X_sub_C_coeff_card_pred (g'.map (AM K hb)).roots (by rw[ho];exact h9);rw[u1,ho] at u2
    linear_combination u2
   rw[<-hx,Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,hz,nsmul_eq_mul] at u0;rw[Polynomial.coeff_map] at u0
   have u3:(d:K)≠0:=by intro hd0;have u4:=(CharP.cast_eq_zero_iff K p d).mp hd0;exact absurd (Nat.le_of_dvd h9 u4) (not_le_of_gt ha)
   let sK:K:=(S.map (fun j:ZM p=>j8 p K j)).sum
   have u5:AM K hb sK=(S.map (fun j:ZM p=>j8 p hb j)).sum:=by
    simp only[sK,map_multiset_sum,Multiset.map_map,Function.comp_def];congr 1
    refine Multiset.map_congr rfl fun j _ => ?_
    have u6:(AM K hb).comp (j8 p K)=j8 p hb:=Subsingleton.elim _ _;exact congr_arg (fun f=>f j) u6
   let a:K := -(d:K)⁻¹ * (g'.coeff (d-1)+sK)
   have u7:AM K hb a=ax:=by
    have h1:(d:hb)*ax = -(AM K hb (g'.coeff (d-1))+AM K hb sK):=by
     rw[u5]
     linear_combination u0
    have u8:(d:hb)≠0:=by simpa using (AM K hb).injective.ne u3
    apply mul_left_cancel₀ u8;rw[h1];simp only[a,map_mul,map_neg,map_inv₀,map_natCast,map_add];rw[<-mul_assoc,mul_neg,mul_inv_cancel₀ u8,neg_one_mul]
   apply hc a;apply (AM K hb).injective;rw[map_sub,map_pow,u7,he]
lemma jc (p:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p 1 K) (hω : ∀ a:K,a^p-a≠w.coeff 0):IsField (AW p 1 K w):=by
 let : Fld (AW p 0 K (TWT (NLS 0) w)):=inferInstanceAs (Fld K)
 have h1:Qf p 0 K w=AM K (AW p 0 K (TWT (NLS 0) w)) (w.coeff 0):=by
  have h0:qk p 0 (Qe p 0 K (TWT (NLS 0) w))=0:=by ext i;have hi:i=Fin.last 0:=Fin.ext (by omega);rw[hi,qm,TruncatedWittVector.coeff_zero]
  unfold Qf;rw[h0,zero_add (WM p (0+1) _ w),q0];rfl
 have h2:Irreducible (Qg p 0 K w):=by change Irreducible (Q7 p (Qf p 0 K w));rw[h1];exact jb p (w.coeff 0) hω
 have : Fact (Irreducible (Qg p 0 K w)):=⟨h2⟩;let h3:Fld (AdjoinRoot (Qg p 0 K w)):=AdjoinRoot.instField (f:=Qg p 0 K w);exact h3.toIsField
lemma jd (K E:Type*)[Fld K][CR E][Alg K E][FDi K E][Nontrivial E](hred : ∀ x:E,∀ n:ℕ,x^n=0->x=0) (hidem : ∀ e:E,e*e=e->e=0∨e=1):IsField E:=by
 refine ⟨exists_pair_ne E,mul_comm,fun {x} hx => ?_⟩
 let R:ℕ->Submodule K E:=fun n=>LRG (LinearMap.mulLeft K (x^n))
 have h0 : ∀ n,R (n+1) ≤ R n:=by
  intro n y hy
  rcases hy with ⟨z,rfl⟩
  refine ⟨x*z,?_⟩
  simp[pow_succ]
 have h1 : ∃ n:ℕ,1 ≤ n∧R (n+1)=R n:=by
  by_contra hno
  push Not at hno
  have h2 : ∀ n ≥ 1,MFR K (R (n+1))<MFR K (R n):=by intro n hn;exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (h0 n) (hno n hn))
  have h3 : ∀ k:ℕ,MFR K (R (k+1))+k ≤ MFR K (R 1):=by
   intro k
   induction k with
   | zero=>simp
   | succ k ih=>have hk:=h2 (k+1) (Nat.succ_pos k);omega
  have:=h3 (MFR K (R 1)+1);omega
 obtain ⟨n,hn1,hstab⟩:=h1
 have h4 : ∀ k:ℕ,R (n+k)=R n:=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih =>
   apply le_antisymm
   .
    clear ih
    induction k with
    | zero=>exact h0 n
    | succ k ihk=>exact (h0 _).trans ihk
   .
    intro y hy
    rw[<-ih] at hy
    rcases hy with ⟨z,rfl⟩
    have hz:x^n*z∈R n:=⟨z,rfl⟩;rw[<-hstab] at hz
    rcases hz with ⟨w,hw⟩
    change x^(n+1)*w=x^n*z at hw
    refine ⟨w,?_⟩
    change x^(n+(k+1))*w=x^(n+k)*z
    calc
     x^(n+(k+1))*w=x^k*(x^(n+1)*w):=by ring
     _=x^k*(x^n*z):=by rw[hw]
     _=x^(n+k)*z:=by ring
 have h5:x^n∈R (n+n):=by rw[h4 n];exact ⟨1,mul_one _⟩
 rcases h5 with ⟨y,hy⟩
 change x^(n+n)*y=x^n at hy;let e:E:=x^n*y
 have h6:e*e=e:=by
  calc
   e*e=(x^(n+n)*y)*y:=by simp only[e,pow_add];ring
   _=x^n*y:=by rw[hy]
   _=e:=rfl
 have h7:e≠0:=by
  intro he0
  have h8:x^n=0:=by
   calc
    x^n=x^(n+n)*y:=hy.symm
    _=x^n*e:=by simp only[e,pow_add];ring
    _=0:=by rw[he0,mul_zero]
  exact hx (hred x n h8)
 have h9:e=1:=(hidem e h6).resolve_left h7
 refine ⟨x^(n-1)*y,?_⟩
 calc
  x*(x^(n-1)*y)=x^(n-1+1)*y:=by rw[pow_succ'];ring
  _=x^n*y:=by rw[NSA hn1]
  _=1:=h9
lemma je (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p (m+1) K) (hω : ∀ a:K,a^p-a≠w.coeff 0):IsField (AW p (m+1) K w):=by
 classical
 have hp:p.Prime:=FOT;have : NeZero (p^(m+1)):=⟨pow_ne_zero (m+1) hp.ne_zero⟩
 set E:=AW p (m+1) K w
 set s:=Qv p (m+1) K w
 let h3:=AlgebraicClosure K;have : ChP h3 p:=charP_of_injective_algebraMap (AM K h3).injective p;obtain ⟨v,hv⟩:=j7 p (m+1) h3 (WM p (m+1) (AM K h3) w);let h4:(h3⊗[K]E)≃ₐ[h3](ZM (p^(m+1))->h3):=(Qz p (m+1) K h3 w).trans (j3 p (m+1) h3 _ v hv);let h5:E→ₐ[K](ZM (p^(m+1))->h3):=(h4.toAlgHom.restrictScalars K).comp TPR;have h6:FINJ h5:=h4.injective.comp (Algebra.TensorProduct.includeRight_injective (R:=K) (A:=h3) (AM K h3).injective)
 have h7 : ∀ (e:E) (i:ZM (p^(m+1))),h5 (s e) i=h5 e (i+1):=by intro e i;change j3 p (m+1) h3 _ v hv (Qz p (m+1) K h3 w (1⊗ₜ[K]s e)) i=_;rw[j1,j6];rfl
 have h8 : ∀ (k:ℕ) (e:E) (i:ZM (p^(m+1))),h5 ((s^k) e) i=h5 e (i+(k:ZM (p^(m+1)))):=by
  intro k
  induction k with
  | zero=>intro e i;simp
  | succ k ih=>intro e i;rw[pow_succ' s k,AEM,h7,ih,NCA,NC1,add_assoc,add_comm (1:ZM (p^(m+1))) (k:ZM (p^(m+1)))]
 have h9 : ∀ (x:E) (n:ℕ),x^n=0->x=0:=by intro x n hxn;apply h6;ext i;have hi:=congr_arg (fun g:ZM (p^(m+1))->h3=>g i) (congr_arg h5 hxn);simp only[map_pow,Pi.pow_apply,map_zero,Pi.zero_apply] at hi;rw[map_zero,Pi.zero_apply];exact eq_zero_of_pow_eq_zero hi
 have hd : ∀ e:E,s e=e->∃ c:K,AM K E c=e:=by
  intro e he
  have hf : ∀ i:ZM (p^(m+1)),h5 e i=h5 e 0:=by
   intro i
   have hg : ∀ k:ℕ,h5 e (k:ZM (p^(m+1)))=h5 e 0:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>rw[Nat.cast_succ,<-h7,he,ih]
   have hi:=hg i.val;rwa[ZMV] at hi
  have hh:h4 (1⊗ₜ[K]e)=h4 ((h5 e 0)⊗ₜ[K]1):=by
   ext i
   have h1:h4 ((h5 e 0)⊗ₜ[K]1) i=h5 e 0:=by
    have : (h5 e 0)⊗ₜ[K](1:E)=(h5 e 0)•(1⊗ₜ[K](1:E)):=by rw[TPS',smul_eq_mul,mul_one]
    rw[this,map_smul];have hl:h4 (1⊗ₜ[K](1:E))=1:=map_one h4;rw[hl];simp
   rw[h1];exact hf i
  have ht:(1:h3)⊗ₜ[K]e=(h5 e 0)⊗ₜ[K](1:E):=h4.injective hh;have hm:(1:h3)≠0:=one_ne_zero;obtain ⟨fx,hφ⟩:=Module.Projective.exists_dual_eq_one K hm;let ho:(h3⊗[K]E)→ₗ[K]E:=(TensorProduct.lid K E).toLinearMap.comp (TensorProduct.map fx LinearMap.id);have hq:=congr_arg ho ht;simp only[ho,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,hφ,LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,one_smul] at hq
  refine ⟨fx (h5 e 0),?_⟩
  rw[ASM,<-hq]
 let hw:TW p 1 K:=TWT (Nat.succ_le_succ (Nat.zero_le m)) w
 have hz : ∀ a:K,a^p-a≠hw.coeff 0:=by intro a;simpa[hw] using hω a
 let : Fld (AW p 1 K hw):=(jc p K hw hz).toField
 let j:AW p 1 K hw→ₐ[K]E:=Qs p (TWT (Nat.succ_le_succ (Nat.zero_le m)) (Qe p (m+1) K w)) (by
   rw[<-q7,<-map_sub,Qq,q3])
 have u0:FINJ j:=j.toRingHom.injective
 have u1 : ∀ x:AW p 1 K hw,s (j x)=j (Qv p 1 K hw x):=by
  have u2:s.toAlgHom.comp j=j.comp (Qv p 1 K hw).toAlgHom:=by apply Qu p;have u3:(s.toAlgHom.comp j).toRingHom=s.toRingHom.comp j.toRingHom:=rfl;have u4:(j.comp (Qv p 1 K hw).toAlgHom).toRingHom=j.toRingHom.comp (Qv p 1 K hw).toRingHom:=rfl;rw[u3,u4,q2,q2,Qt,Qw,map_add,map_one,Qt,<-q3,Qw,map_add,map_one]
  exact fun x=>congr_arg (fun f=>f x) u2
 have u5 : ∀ x:AW p 1 K hw,(s^p) (j x)=j x:=by
  intro x
  have u6 : ∀ k:ℕ,(s^k) (j x)=j (((Qv p 1 K hw)^k) x):=by
   intro k
   induction k with
   | zero=>simp
   | succ k ih=>rw[pow_succ',pow_succ',AEM,AEM,ih,u1]
  rw[u6 p];have u7:=Qy p 1 K hw;rw[pow_one] at u7;rw[u7];rfl
 let V:Submodule K E :=
  {
   carrier:={e:E | (s^p) e=e}
   add_mem':=fun ha hb=>by simp only[Set.mem_ofPred_eq,map_add] at ha hb ⊢;rw[ha,hb]
   zero_mem':=by simp
   smul_mem':=fun c _ hx=>by simp only[Set.mem_ofPred_eq,map_smul] at hx ⊢;rw[hx] }
 have u8 : ∀ e:E,(s^p) e=e->∃ x:AW p 1 K hw,j x=e:=by
  let u9:Submodule K E:=LRG j.toLinearMap
  have ua:u9 ≤ V:=by
   rintro _ ⟨x,rfl⟩
   exact u5 x
  have ub:MFR K u9=p:=by rw[LinearMap.finrank_range_of_inj u0,Qn,pow_one]
  have uc:MFR K V ≤ p:=by
   let bV:=MFB K V;let ud:V→ₗ[K](Fin p->h3) :=
    {
     toFun:=fun x r=>h5 x.1 (r.val:ZM (p^(m+1)))
     map_add':=fun x y=>by ext r;simp
     map_smul':=fun c x=>by ext r;simp[ASD] }
   let ue:h3→ₗ[K]V→ₗ[K](Fin p->h3) :=
    {
     toFun:=fun c =>
      {
       toFun:=fun x=>c•ud x
       map_add':=fun x y=>by simp[smul_add]
       map_smul':=fun k x=>by
        rw[map_smul,smul_comm];rfl }
     map_add':=fun c1 c2=>by
      apply LinearMap.ext;intro x;ext r;simp[add_mul]
     map_smul':=fun k c=>by
      apply LinearMap.ext;intro x;ext r;simp[ASD,mul_assoc] }
   let uf:(h3⊗[K]V)→ₗ[K](Fin p->h3):=TensorProduct.lift ue;let ug:(h3⊗[K]V)→ₗ[h3](Fin p->h3) :=
    {
     toFun:=uf
     map_add':=uf.map_add
     map_smul':=fun c t=>by
      induction t using TPI with
      | zero=>simp
      | tmul a x=>change uf ((c*a)⊗ₜ[K]x)=c•uf (a⊗ₜ[K]x);ext r;simp[uf,ue,mul_assoc]
      | add t1 t2 ih₁ ih₂ =>
       simp only[smul_add,map_add] at ih₁ ih₂ ⊢
       rw[ih₁,ih₂] }
   have uh:FINJ ug:=by
    rw[injective_iff_map_eq_zero];intro t ht;let ui:V→ₗ[K]E:=V.subtype
    have uj : ∀ (u:h3⊗[K]V) (i:ZM (p^(m+1))),h4 (TensorProduct.map LinearMap.id ui u) (i+(p:ZM (p^(m+1))))=h4 (TensorProduct.map LinearMap.id ui u) i:=by
     intro u i
     induction u using TPI with
     | zero=>simp
     | tmul c x =>
      change h4 (c⊗ₜ[K]x.1) (i+(p:ZM (p^(m+1))))=h4 (c⊗ₜ[K]x.1) i
      have uk:c⊗ₜ[K]x.1=c•(1⊗ₜ[K]x.1):=by rw[TPS',smul_eq_mul,mul_one]
      rw[uk,map_smul,Pi.smul_apply,Pi.smul_apply];congr 1;have:=h8 p x.1 i;rw[x.2] at this;exact this.symm
     | add u1x u2x ih₁ ih₂ => simp only[map_add,Pi.add_apply] at ih₁ ih₂ ⊢;rw[ih₁,ih₂]
    have ul : ∀ (u:h3⊗[K]V) (r:Fin p),h4 (TensorProduct.map LinearMap.id ui u) (r.val:ZM (p^(m+1)))=ug u r:=by
     intro u r
     induction u using TPI with
     | zero=>simp
     | tmul c x =>
      change h4 (c⊗ₜ[K]x.1) (r.val:ZM (p^(m+1)))=c*h5 x.1 (r.val:ZM (p^(m+1)))
      have uk:c⊗ₜ[K]x.1=c•(1⊗ₜ[K]x.1):=by rw[TPS',smul_eq_mul,mul_one]
      rw[uk,map_smul,Pi.smul_apply,smul_eq_mul];rfl
     | add u1x u2x ih₁ ih₂ => simp only[map_add,Pi.add_apply] at ih₁ ih₂ ⊢;rw[ih₁,ih₂]
    let tE:h3⊗[K]E:=TensorProduct.map LinearMap.id ui t
    have um:h4 tE=0:=by
     ext i;have un:i.val=p*(i.val / p)+i.val % p:=(NDM i.val p).symm;have uo:i.val % p<p:=NMLt i.val hp.pos
     have hg : ∀ q:ℕ,h4 tE ((p*q+i.val % p:ℕ):ZM (p^(m+1)))=h4 tE ((i.val % p:ℕ):ZM (p^(m+1))):=by
      intro q
      induction q with
      | zero=>simp
      | succ q ihq =>
       have up:((p*(q+1)+i.val % p:ℕ):ZM (p^(m+1)))=((p*q+i.val % p:ℕ):ZM (p^(m+1)))+(p:ZM (p^(m+1))):=by push_cast;ring
       rw[up,uj t,ihq]
     have uq:i=((p*(i.val / p)+i.val % p:ℕ):ZM (p^(m+1))):=by rw[<-un,ZMV]
     rw[uq,hg (i.val / p)];have hr:=ul t ⟨i.val % p,uo⟩;rw[hr,ht];rfl
    have ur:tE=0:=h4.injective (by simpa using um);have us:FINJ (TensorProduct.map (LinearMap.id:h3→ₗ[K]h3) ui):=Module.Flat.lTensor_preserves_injective_linearMap ui Subtype.val_injective;exact us (by simpa[tE] using ur)
   have ut:=LFLI uh
   have uu:MFR h3 (h3⊗[K]V)=MFR K V:=by rw[Module.finrank_eq_card_basis (bV.baseChange h3),Fintype.card_fin]
   rw[uu,Module.finrank_pi_fintype] at ut;simpa using ut
  have uv:u9=V:=Submodule.eq_of_le_of_finrank_le ua (by omega);intro e he
  have : e∈u9:=by rw[uv];exact he
  exact this
 refine jd K E h9 ?_
 intro e he_idem
 by_contra hnot
 push Not at hnot;obtain ⟨he0,he1⟩:=hnot
 let uw:E->Finset (ZM (p^(m+1))):=fun x=>Finset.univ.filter (fun i=>h5 x i≠0)
 have ux : ∀ (x:E),x*x=x->∀ i,h5 x i=0∨h5 x i=1:=by
  intro x hx i
  have uy:h5 x i*h5 x i=h5 x i:=by have:=congr_arg (fun g:ZM (p^(m+1))->h3=>g i) (congr_arg h5 hx);simpa[map_mul] using this
  have uz:h5 x i*(h5 x i-1)=0:=by linear_combination uy
  rcases mul_eq_zero.mp uz with h0 | h1
  . left;exact h0
  . right;exact sub_eq_zero.mp h1
 have w0 : ∀ {x y:E},x*x=x->y*y=y->(uw x=uw y↔x=y):=by
  intro x y hx hy;constructor
  .
   intro hs
   apply h6;ext i
   rcases ux x hx i with hx0 | hx1 <;> rcases ux y hy i with hy0 | hy1
   . rw[hx0,hy0]
   .
    exfalso
    have : i∈uw y:=by simp[uw,hy1]
    rw[<-hs] at this;simp[uw,hx0] at this
   .
    exfalso
    have : i∈uw x:=by simp[uw,hx1]
    rw[hs] at this;simp[uw,hy0] at this
   . rw[hx1,hy1]
  . rintro rfl;rfl
 have w1:(uw e).card<p^(m+1):=by
  have w2:uw e≠Finset.univ:=by intro huniv;apply he1;apply (w0 he_idem (mul_one 1)).mp;rw[huniv];ext i;simp[uw]
  have w3:=Finset.card_lt_card (Finset.ssubset_univ_iff.mpr w2);simpa[ZMod.card] using w3
 have w4 : ∃ n:ℕ,∃ x:E,x*x=x∧x≠0∧(uw x).card=n:=⟨(uw e).card,e,he_idem,he0,rfl⟩;let w5:=Nat.find w4;obtain ⟨e0,he₀_idem,he₀_ne,he₀_card⟩:=Nat.find_spec w4
 have w6 : ∀ x:E,x*x=x->x≠0->w5 ≤ (uw x).card:=fun x hx hx0=>Nat.find_min' w4 ⟨x,hx,hx0,rfl⟩
 have w7:w5<p^(m+1):=lt_of_le_of_lt (w6 e he_idem he0) w1
 have w8 : ∀ k:ℕ,(uw ((s^k) e0)).card=w5:=by
  intro k;change (uw ((s^k) e0)).card=Nat.find w4;rw[<-he₀_card]
  refine Finset.card_bij (fun i _=>i+(k:ZM (p^(m+1)))) ?_ ?_ ?_
  .
   intro i hi
   simp only[uw,Finset.mem_filter,FMU,true_and] at hi ⊢;rwa[<-h8 k e0 i]
  .
   intro i1 _ i2 _ h
   exact add_right_cancel h
  .
   intro j hj
   refine ⟨j-(k:ZM (p^(m+1))),?_,sub_add_cancel j _⟩
   simp only[uw,Finset.mem_filter,FMU,true_and] at hj ⊢;rw[h8,sub_add_cancel];exact hj
 have w9 : ∀ k1 k2:ℕ,(s^k1) e0=(s^k2) e0∨(s^k1) e0*(s^k2) e0=0:=by
  intro k1 k2
  by_cases uy:(s^k1) e0*(s^k2) e0=0
  . right;exact uy
  .
   left
   have wa:(s^k1) e0*(s^k1) e0=(s^k1) e0:=by rw[<-map_mul,he₀_idem]
   have wb:(s^k2) e0*(s^k2) e0=(s^k2) e0:=by rw[<-map_mul,he₀_idem]
   have wc:((s^k1) e0*(s^k2) e0)*((s^k1) e0*(s^k2) e0)=(s^k1) e0*(s^k2) e0:=by
    calc
     ((s^k1) e0*(s^k2) e0)*((s^k1) e0*(s^k2) e0)=((s^k1) e0*(s^k1) e0)*((s^k2) e0*(s^k2) e0):=by ring
     _=(s^k1) e0*(s^k2) e0:=by rw[wa,wb]
   have wd:uw ((s^k1) e0*(s^k2) e0) ⊆ uw ((s^k1) e0):=by intro i hi;simp only[uw,Finset.mem_filter,FMU,true_and,map_mul,Pi.mul_apply] at hi ⊢;exact left_ne_zero_of_mul hi
   have we:uw ((s^k1) e0*(s^k2) e0) ⊆ uw ((s^k2) e0):=by intro i hi;simp only[uw,Finset.mem_filter,FMU,true_and,map_mul,Pi.mul_apply] at hi ⊢;exact right_ne_zero_of_mul hi
   have wf:=w6 _ wc uy;have wg:uw ((s^k1) e0*(s^k2) e0)=uw ((s^k1) e0):=Finset.eq_of_subset_of_card_le wd (by rw[w8];exact wf);have wh:uw ((s^k1) e0*(s^k2) e0)=uw ((s^k2) e0):=Finset.eq_of_subset_of_card_le we (by rw[w8];exact wf);exact (w0 wa wb).mp (wg.symm.trans wh)
 have wi : ∀ k:ℕ,(s^k) e0=e0->p∣k:=by
  intro k hk
  by_contra hndvd
  have wj:Nat.Coprime k (p^(m+1)):=(hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (m+1);have wk:IsUnit (k:ZM (p^(m+1))):=(ZMod.isUnit_iff_coprime k _).mpr wj;obtain ⟨u,hu⟩:=wk
  have wl:(k*u.inv.val) % (p^(m+1))=1:=by
   have h1:((k*u.inv.val:ℕ):ZM (p^(m+1)))=1:=by rw[NCM,ZMV,<-hu];exact u.val_inv
   have h2:=congr_arg ZMod.val h1;rw[ZMod.val_natCast,ZMod.val_one_eq_one_mod,NML (one_lt_pow₀ hp.one_lt (NS0 m))] at h2;exact h2
  have u6 : ∀ t:ℕ,(s^(k*t)) e0=e0:=by
   intro t
   induction t with
   | zero=>simp
   | succ t iht=>rw[Nat.mul_succ,pow_add,AEM,hk,iht]
  have wm : ∀ a:ℕ,(s^a) e0=(s^(a % (p^(m+1)))) e0:=by
   intro a;have un:a=(p^(m+1))*(a / (p^(m+1)))+a % (p^(m+1)):=(NDM a (p^(m+1))).symm
   conv_lhs=>rw[un,pow_add,pow_mul,Qy,one_pow,one_mul]
  have wn:s e0=e0:=by have h1:=u6 u.inv.val;rw[wm,wl,pow_one] at h1;exact h1
  obtain ⟨c,hc⟩:=hd e0 wn;have wo:c*c=c:=(AM K E).injective (by rw[map_mul,hc,he₀_idem])
  have wp:c=0∨c=1:=by
   have h0:c*(c-1)=0:=by linear_combination wo
   rcases mul_eq_zero.mp h0 with h | h
   . left;exact h
   . right;exact sub_eq_zero.mp h
  rcases wp with rfl | rfl
  . rw[map_zero] at hc;exact he₀_ne hc.symm
  .
   rw[map_one] at hc
   have wq:(uw e0).card=p^(m+1):=by
    rw[<-hc]
    have : uw (1:E)=Finset.univ:=by ext i;simp[uw]
    rw[this];simp[ZMod.card]
   omega
 let wr:Finset E:=Finset.univ.image (fun j:Fin (p^m)=>(s^(p*j.val)) e0);let ws:E := ∑ x∈wr,x
 have wt : ∀ x∈wr,x*x=x:=by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨j,_,rfl⟩
  rw[<-map_mul,he₀_idem]
 have wu : ∀ x∈wr,∀ y∈wr,x≠y->x*y=0:=by
  intro x hx y hy hxy
  rcases Finset.mem_image.mp hx with ⟨j1x,_,rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j2,_,rfl⟩
  exact (w9 _ _).resolve_left hxy
 have wv:ws*ws=ws:=by
  change (∑ x∈wr,x)*(∑ y∈wr,y) = ∑ x∈wr,x;rw[FSM]
  refine FSC rfl fun x hx => ?_
  rw[FMS,FSS x]
  . exact wt x hx
  . intro y hy hyx;exact wu x hx y hy hyx.symm
  . intro hnx;exact absurd hx hnx
 have ww:e0∈wr:=by
  refine Finset.mem_image.mpr ⟨⟨0,pow_pos hp.pos m⟩,FMU _,?_⟩
  simp
 have wx:ws≠0:=by
  intro h0
  have uy:ws*e0=0:=by rw[h0,zero_mul]
  have wy:ws*e0=e0:=by
   change (∑ y∈wr,y)*e0=e0;rw[FSM,FSS e0]
   . exact he₀_idem
   . intro y hy hye;exact wu y hy e0 ww hye
   . intro hn;exact absurd ww hn
  exact he₀_ne (wy.symm.trans uy)
 have wz:(s^p) ws=ws:=by
  simp only[ws,map_sum]
  have g0:wr.image (s^p)=wr:=by
   ext y;simp only[wr,Finset.mem_image,FMU,true_and];constructor
   .
    rintro ⟨_,⟨j,rfl⟩,rfl⟩
    by_cases hj:j.val+1<p^m
    .
     refine ⟨⟨j.val+1,hj⟩,?_⟩
     rw[<-AEM,<-pow_add];congr 2;ring
    .
     have g1:j.val+1=p^m:=by omega
     refine ⟨⟨0,pow_pos hp.pos m⟩,?_⟩
     rw[<-AEM,<-pow_add]
     have g2:p+p*j.val=p^(m+1):=by
      calc
       p+p*j.val=p*(j.val+1):=by ring
       _=p*p^m:=by rw[g1]
       _=p^(m+1):=(pow_succ' p m).symm
     rw[g2,Qy,mul_zero,pow_zero]
   .
    rintro ⟨j,rfl⟩
    by_cases hj0:j.val=0
    .
     refine ⟨(s^(p*(p^m-1))) e0,
      ⟨⟨p^m-1,Nat.sub_lt (pow_pos hp.pos m) Nat.one_pos⟩,rfl⟩,?_⟩
     rw[<-AEM,<-pow_add]
     have g2:p+p*(p^m-1)=p^(m+1):=by
      have h1:1 ≤ p^m:=Nat.one_le_pow m p hp.pos
      calc
       p+p*(p^m-1)=p*(1+(p^m-1)):=by ring
       _=p*p^m:=by rw[add_comm,NSA h1]
       _=p^(m+1):=by rw[pow_succ']
     rw[g2,Qy,hj0,mul_zero,pow_zero]
    .
     refine ⟨(s^(p*(j.val-1))) e0,
      ⟨⟨j.val-1,lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩,rfl⟩,?_⟩
     rw[<-AEM,<-pow_add]
     have g2:p+p*(j.val-1)=p*j.val:=by
      have h1:1 ≤ j.val:=Nat.pos_of_ne_zero hj0
      calc
       p+p*(j.val-1)=p*(1+(j.val-1)):=by ring
       _=p*j.val:=by rw[add_comm,NSA h1]
     rw[g2]
  rw[<-Finset.sum_image (f:=fun x=>x) (g:=s^p) (fun a _ b _ h=>(s^p).injective h),g0]
 have g3:ws≠1:=by
  intro h1
  have g4:ws*s ws=0:=by
   change (∑ x∈wr,x)*s (∑ y∈wr,y)=0;rw[map_sum,FSM]
   refine FSZ fun x hx => ?_
   rw[FMS]
   refine FSZ fun y hy => ?_
   rcases Finset.mem_image.mp hx with ⟨j1x,_,rfl⟩
   rcases Finset.mem_image.mp hy with ⟨j2,_,rfl⟩
   have g5:s ((s^(p*j2.val)) e0)=(s^(p*j2.val+1)) e0:=by rw[pow_succ',AEM]
   rw[g5]
   refine (w9 (p*j1x.val) (p*j2.val+1)).resolve_left ?_
   intro u2
   have g6:(s^(p*j2.val+1+(p^(m+1)-p*j1x.val))) e0=e0:=by
    have ua:p*j1x.val ≤ p^(m+1):=by
     have : j1x.val ≤ p^m:=le_of_lt j1x.isLt
     calc
      p*j1x.val ≤ p*p^m:=Nat.mul_le_mul_left p this
      _=p^(m+1):=(pow_succ' p m).symm
    calc
     (s^(p*j2.val+1+(p^(m+1)-p*j1x.val))) e0=(s^(p^(m+1)-p*j1x.val)) ((s^(p*j2.val+1)) e0):=by
       rw[add_comm (p*j2.val+1) (p^(m+1)-p*j1x.val),pow_add s,AEM]
     _=(s^(p^(m+1)-p*j1x.val)) ((s^(p*j1x.val)) e0):=by rw[<-u2]
     _=(s^(p^(m+1)-p*j1x.val+p*j1x.val)) e0:=by rw[pow_add s,AEM]
     _=(s^(p^(m+1))) e0:=by rw[NSA ua]
     _=e0:=by rw[Qy];rfl
   have g7:=wi _ g6
   have ua:p*j1x.val ≤ p^(m+1):=by
    have : j1x.val ≤ p^m:=le_of_lt j1x.isLt
    calc
     p*j1x.val ≤ p*p^m:=Nat.mul_le_mul_left p this
     _=p^(m+1):=(pow_succ' p m).symm
   have g8:p∣(p^(m+1)-p*j1x.val):=by
    refine ⟨p^m-j1x.val,?_⟩
    rw[Nat.mul_sub_left_distrib,<-pow_succ']
   have g9:p∣p*j2.val:=dvd_mul_right p _;have ga:p∣(p*j2.val+(p^(m+1)-p*j1x.val)):=dvd_add g9 g8
   have up:p*j2.val+1+(p^(m+1)-p*j1x.val)=(p*j2.val+(p^(m+1)-p*j1x.val))+1:=by omega
   rw[up] at g7;have gb:p∣1:=(Nat.dvd_add_right ga).mp g7;exact hp.not_dvd_one gb
  rw[h1,map_one,mul_one] at g4;exact one_ne_zero g4
 obtain ⟨x1,hx₁⟩:=u8 ws wz;have gc:x1*x1=x1:=u0 (by rw[map_mul,hx₁,wv])
 have gd:x1=0∨x1=1:=by
  have h0:x1*(x1-1)=0:=by linear_combination gc
  rcases mul_eq_zero.mp h0 with h | h
  . left;exact h
  . right;exact sub_eq_zero.mp h
 rcases gd with rfl | rfl
 . rw[map_zero] at hx₁;exact wx hx₁.symm
 . rw[map_one] at hx₁;exact g3 hx₁.symm
def jf (p m:ℕ)[FP p](K:Type)[Fld K](b:Kˣ) (i j:ZM (p^m)):K :=
 if i.val+j.val<p^m then 1 else (b:K)
lemma jg (p m:ℕ)[FP p](K:Type)[Fld K](b:Kˣ) (j:ZM (p^m)):jf p m K b 0 j=1:=by have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;unfold jf;rw[ZM0,zero_add,if_pos (ZML j)]
lemma jh (p m:ℕ)[FP p](K:Type)[Fld K](b:Kˣ) (i:ZM (p^m)):jf p m K b i 0=1:=by have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;unfold jf;rw[ZM0,add_zero,if_pos (ZML i)]
lemma ji (p m:ℕ)[FP p](K:Type)[Fld K](b:Kˣ) (i j k:ZM (p^m)):jf p m K b i j*jf p m K b (i+j) k=jf p m K b j k*jf p m K b i (j+k):=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;have hi:i.val<p^m:=ZML i;have hj:j.val<p^m:=ZML j;have hk:k.val<p^m:=ZML k
 have h0:(i+j).val=if i.val+j.val<p^m then i.val+j.val else i.val+j.val-p^m:=by
  rw[ZMod.val_add]
  split_ifs with h
  . exact NML h
  .
   rw[Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)]
   exact NML (by omega)
 have h1:(j+k).val=if j.val+k.val<p^m then j.val+k.val else j.val+k.val-p^m:=by
  rw[ZMod.val_add]
  split_ifs with h
  . exact NML h
  .
   rw[Nat.mod_eq_sub_mod (Nat.le_of_not_lt h)]
   exact NML (by omega)
 unfold jf;rw[h0,h1]
 split_ifs <;> first | (exfalso;omega) | ring
lemma jj (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (i j:ZM (p^m)) (x:AW p m K w):((Qv p m K w)^i.val) (((Qv p m K w)^j.val) x)=((Qv p m K w)^(i+j).val) x:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;rw[<-AEM,<-pow_add,ZMod.val_add];have h0:i.val+j.val=(p^m)*((i.val+j.val) / (p^m))+(i.val+j.val) % (p^m):=(NDM (i.val+j.val) (p^m)).symm
 conv_lhs=>rw[h0,pow_add,pow_mul,Qy,one_pow,one_mul]
structure CyclicPAlg (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p]
  (w:TW p m K) (_b:Kˣ) where
 coeff:ZM (p^m)->AW p m K w
open Palgebra.Mod3 renaming CyclicPAlg → CP
lemma jk {p m:ℕ}[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ} {f g:CP p m K w b}(h : ∀ k,f.coeff k=g.coeff k):f=g:=by cases f;cases g;congr 1;exact funext h
instance jl (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):Ring (CP p m K w b) where
 add f g:=⟨fun k=>f.coeff k+g.coeff k⟩
 add_assoc f g h:=jk fun k=>add_assoc (f.coeff k) (g.coeff k) (h.coeff k)
 zero:=⟨fun _=>0⟩
 zero_add f:=jk fun k=>zero_add (f.coeff k)
 add_zero f:=jk fun k=>add_zero (f.coeff k)
 nsmul n f:=⟨fun k=>n•f.coeff k⟩
 nsmul_zero f:=jk fun k=>zero_nsmul (f.coeff k)
 nsmul_succ n f:=jk fun k=>succ_nsmul (f.coeff k) n
 neg f:=⟨fun k => -f.coeff k⟩
 sub f g:=⟨fun k=>f.coeff k-g.coeff k⟩
 sub_eq_add_neg f g:=jk fun k=>sub_eq_add_neg (f.coeff k) (g.coeff k)
 zsmul z f:=⟨fun k=>z•f.coeff k⟩
 zsmul_zero' f:=jk fun k=>zero_zsmul (f.coeff k)
 zsmul_succ' n f:=jk fun k=>by
  change ((n.succ:ℕ) : ℤ)•f.coeff k=((n:ℕ) : ℤ)•f.coeff k+f.coeff k;rw[Nat.cast_succ,add_zsmul,one_zsmul]
 zsmul_neg' n f:=jk fun k=>by
  change Int.negSucc n•f.coeff k = -(((n.succ:ℕ) : ℤ)•f.coeff k);rw[Int.negSucc_eq,neg_zsmul,Nat.cast_succ]
 neg_add_cancel f:=jk fun k=>neg_add_cancel (f.coeff k)
 add_comm f g:=jk fun k=>add_comm (f.coeff k) (g.coeff k)
 one:=⟨fun k=>if k=0 then 1 else 0⟩
 mul f g:=⟨fun k =>
  ∑ i:ZM (p^m),
   f.coeff i*((Qv p m K w)^i.val) (g.coeff (k-i)) *
    AM K (AW p m K w) (jf p m K b i (k-i))⟩
 left_distrib f g h:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;change ∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (g.coeff (k-i)+h.coeff (k-i))*AM K (AW p m K w) (jf p m K b i (k-i))=(∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (g.coeff (k-i))*AM K (AW p m K w) (jf p m K b i (k-i)))+(∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (h.coeff (k-i))*AM K (AW p m K w) (jf p m K b i (k-i)));rw[<-FSA]
  refine FSC rfl fun i _ => ?_
  rw[map_add];ring
 right_distrib f g h:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;change ∑ i:ZM (p^m),(f.coeff i+g.coeff i)*((Qv p m K w)^i.val) (h.coeff (k-i))*AM K (AW p m K w) (jf p m K b i (k-i))=(∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (h.coeff (k-i))*AM K (AW p m K w) (jf p m K b i (k-i)))+(∑ i:ZM (p^m),g.coeff i*((Qv p m K w)^i.val) (h.coeff (k-i))*AM K (AW p m K w) (jf p m K b i (k-i)));rw[<-FSA]
  refine FSC rfl fun i _=>by ring
 zero_mul g:=by have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;change ∑ i:ZM (p^m),(0:AW p m K w)*_*_=0;simp
 mul_zero f:=by have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;change ∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) 0*_=0;simp
 one_mul g:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;change ∑ i:ZM (p^m),(if i=0 then 1 else 0)*((Qv p m K w)^i.val) (g.coeff (k-i))*AM K (AW p m K w) (jf p m K b i (k-i))=g.coeff k;rw[FSS (0:ZM (p^m))]
  .
   rw[if_pos rfl,one_mul,ZM0,pow_zero,AlgEquiv.one_apply,sub_zero,
    jg,map_one,mul_one]
  . intro i _ hi;rw[if_neg hi,zero_mul,zero_mul]
  . intro h0;exact absurd (FMU _) h0
 mul_one f:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;change ∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (if k-i=0 then 1 else 0)*AM K (AW p m K w) (jf p m K b i (k-i))=f.coeff k;rw[FSS k]
  . rw[sub_self,if_pos rfl,map_one,mul_one,jh,map_one,mul_one]
  . intro i _ hi;rw[if_neg (sub_ne_zero.mpr hi.symm),map_zero,mul_zero,zero_mul]
  . intro hk;exact absurd (FMU _) hk
 mul_assoc f g h:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;change ∑ r:ZM (p^m),(∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (g.coeff (r-i))*AM K (AW p m K w) (jf p m K b i (r-i)))*((Qv p m K w)^r.val) (h.coeff (k-r))*AM K (AW p m K w) (jf p m K b r (k-r)) = ∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (∑ j:ZM (p^m),g.coeff j*((Qv p m K w)^j.val) (h.coeff (k-i-j))*AM K (AW p m K w) (jf p m K b j (k-i-j)))*AM K (AW p m K w) (jf p m K b i (k-i))
  have hL:(∑ r:ZM (p^m),(∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (g.coeff (r-i))*AM K (AW p m K w) (jf p m K b i (r-i)))*((Qv p m K w)^r.val) (h.coeff (k-r))*AM K (AW p m K w) (jf p m K b r (k-r))) = ∑ i:ZM (p^m),∑ r:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (g.coeff (r-i))*((Qv p m K w)^r.val) (h.coeff (k-r))*AM K (AW p m K w) (jf p m K b i (r-i)*jf p m K b r (k-r)):=by
   calc
    _ = ∑ r:ZM (p^m),∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (g.coeff (r-i))*((Qv p m K w)^r.val) (h.coeff (k-r))*AM K (AW p m K w) (jf p m K b i (r-i)*jf p m K b r (k-r)):=by
      refine FSC rfl fun r _ => ?_
      rw[FSM,FSM]
      refine FSC rfl fun i _ => ?_
      rw[map_mul];ring
    _=_:=FSX
  rw[hL]
  refine FSC rfl fun i _ => ?_
  rw[map_sum,FMS,FSM]
  refine FSE (Equiv.subRight i) _ _ (fun r => ?_)
  simp only[Equiv.subRight_apply,map_mul,AlgEquiv.commutes];rw[jj p m K w i (r-i),add_sub_cancel]
  have h3:k-i-(r-i)=k-r:=by abel
  rw[h3]
  have h4:jf p m K b i (r-i)*jf p m K b r (k-r)=jf p m K b (r-i) (k-r)*jf p m K b i (k-i):=by
   have hc:=ji p m K b i (r-i) (k-r)
   have h1:i+(r-i)=r:=by abel
   have h2:(r-i)+(k-r)=k-i:=by abel
   rw[h1,h2] at hc;exact hc
  have h5:=congr_arg (AM K (AW p m K w)) h4;rw[map_mul,map_mul] at h5;rw[h5];ring
@[simp]
lemma jm (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ) (k:ZM (p^m)):(0:CP p m K w b).coeff k=0:=rfl
@[simp]
lemma jn (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ) (k:ZM (p^m)):(1:CP p m K w b).coeff k=if k=0 then 1 else 0:=rfl
@[simp]
lemma jo {p m:ℕ}[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ}(f g:CP p m K w b) (k:ZM (p^m)):(f+g).coeff k=f.coeff k+g.coeff k:=rfl
lemma jp {p m:ℕ}[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ} {ix:Type*}(s:Finset ix) (f:ix->CP p m K w b) (k:ZM (p^m)):(∑ i∈s,f i).coeff k = ∑ i∈s,(f i).coeff k:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>simp[FSIn ha,ih]
lemma jq {p m:ℕ}[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ}(f g:CP p m K w b) (k:ZM (p^m)):(f*g).coeff k = ∑ i:ZM (p^m),f.coeff i*((Qv p m K w)^i.val) (g.coeff (k-i))*AM K (AW p m K w) (jf p m K b i (k-i)):=rfl
instance jr (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):Alg K (CP p m K w b) where
 smul c f:=⟨fun k=>c•f.coeff k⟩
 algebraMap :=
  {
   toFun:=fun c=>⟨fun k=>if k=0 then AM K (AW p m K w) c else 0⟩
   map_one':=jk fun k=>by simp
   map_mul':=fun c1 c2=>by
    have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;rw[jq];rw[FSS (0:ZM (p^m))]
    .
     dsimp only
     rw[if_pos rfl,ZM0,pow_zero,AlgEquiv.one_apply,sub_zero,jg,map_one,mul_one]
     split_ifs <;> simp[map_mul]
    . intro i _ hi;dsimp only;rw[if_neg hi,zero_mul,zero_mul]
    . intro h0;exact absurd (FMU _) h0
   map_zero':=jk fun k=>by simp
   map_add':=fun c1 c2=>jk fun k=>by
    change (if k=0 then AM K (AW p m K w) (c1+c2) else 0)=(if k=0 then AM K (AW p m K w) c1 else 0)+(if k=0 then AM K (AW p m K w) c2 else 0)
    split_ifs <;> simp[map_add] }
 commutes' c f:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;rw[jq,jq];rw[FSS (0:ZM (p^m))]
  .
   rw[FSS k]
   .
    change (if (0:ZM (p^m))=0 then AM K (AW p m K w) c else 0) *
      ((Qv p m K w)^(0:ZM (p^m)).val) (f.coeff (k-0)) *
      AM K (AW p m K w) (jf p m K b 0 (k-0)) =
     f.coeff k*((Qv p m K w)^k.val)
       (if k-k=0 then AM K (AW p m K w) c else 0) *
      AM K (AW p m K w) (jf p m K b k (k-k))
    rw[if_pos rfl,ZM0,pow_zero,AlgEquiv.one_apply,sub_zero,jg,map_one,mul_one,sub_self,if_pos rfl,AlgEquiv.commutes,jh,map_one,mul_one,mul_comm]
   .
    intro i _ hi
    change f.coeff i*((Qv p m K w)^i.val) (if k-i=0 then AM K (AW p m K w) c else 0)*AM K (AW p m K w) (jf p m K b i (k-i))=0;rw[if_neg (sub_ne_zero.mpr hi.symm),map_zero,mul_zero,zero_mul]
   . intro hk;exact absurd (FMU _) hk
  .
   intro i _ hi
   change (if i=0 then AM K (AW p m K w) c else 0)*_*_=0;rw[if_neg hi,zero_mul,zero_mul]
  . intro h0;exact absurd (FMU _) h0
 smul_def' c f:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;rw[jq];rw[FSS (0:ZM (p^m))]
  .
   change c•f.coeff k =
    (if (0:ZM (p^m))=0 then AM K (AW p m K w) c else 0) *
     ((Qv p m K w)^(0:ZM (p^m)).val) (f.coeff (k-0)) *
     AM K (AW p m K w) (jf p m K b 0 (k-0))
   rw[if_pos rfl,ZM0,pow_zero,AlgEquiv.one_apply,sub_zero,jg,map_one,mul_one,ASD]
  .
   intro i _ hi
   change (if i=0 then AM K (AW p m K w) c else 0)*_*_=0;rw[if_neg hi,zero_mul,zero_mul]
  . intro h0;exact absurd (FMU _) h0
@[simp]
lemma js (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ) (c:K) (k:ZM (p^m)):(AM K (CP p m K w b) c).coeff k=if k=0 then AM K (AW p m K w) c else 0:=rfl
def jt (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):CP p m K w b≃ₗ[K](ZM (p^m)->AW p m K w) where
 toFun f:=f.coeff
 invFun f:=⟨f⟩
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
instance ju (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):FDi K (CP p m K w b):=by have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;exact (jt p m K w b).symm.finiteDimensional
lemma finrank_cyclicPAlg (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):MFR K (CP p m K w b)=(p^m)^2:=by have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;rw[(jt p m K w b).finrank_eq,Module.finrank_pi_fintype];simp[Qn,ZMod.card,sq]
instance jv (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):Nontrivial (CP p m K w b):=by
 have h0:0<MFR K (CP p m K w b):=by rw[finrank_cyclicPAlg];exact pow_pos (pow_pos (FOT:p.Prime).pos m) 2
 exact Module.nontrivial_of_finrank_pos h0
def jw (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):AW p m K w→ₐ[K]CP p m K w b where
 toFun a:=⟨fun k=>if k=0 then a else 0⟩
 map_one':=rfl
 map_mul' a1 a2:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;rw[jq];rw[FSS (0:ZM (p^m))]
  .
   dsimp only
   rw[if_pos rfl,ZM0,pow_zero,AlgEquiv.one_apply,sub_zero,jg,map_one,mul_one]
   split_ifs <;> simp
  . intro i _ hi;dsimp only;rw[if_neg hi,zero_mul,zero_mul]
  . intro h0;exact absurd (FMU _) h0
 map_zero':=jk fun k=>by simp
 map_add' a1 a2:=jk fun k=>by
  change (if k=0 then a1+a2 else 0)=(if k=0 then a1 else 0)+(if k=0 then a2 else 0)
  split_ifs <;> simp
 commutes' _:=rfl
@[simp]
lemma jx (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ) (a:AW p m K w) (k:ZM (p^m)):(jw p m K w b a).coeff k=if k=0 then a else 0:=rfl
def jy (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):CP p m K w b :=
 if m=0 then AM K (CP p m K w b) (b:K)
 else ⟨fun k=>if k=1 then 1 else 0⟩
lemma jz (p:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p 0 K) (b:Kˣ):jy p 0 K w b=AM K (CP p 0 K w b) (b:K) :=
 if_pos rfl
lemma J0 {p m:ℕ}[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ}(hm:m≠0) (k:ZM (p^m)):(jy p m K w b).coeff k=if k=1 then 1 else 0:=by unfold jy;rw[if_neg hm]
lemma J1 (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ) (a:AW p m K w):jy p m K w b*jw p m K w b a=jw p m K w b (Qv p m K w a)*jy p m K w b:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩
 by_cases hm:m=0
 .
  subst hm
  have h2:Qv p 0 K w a=a:=by have h1:=Qy p 0 K w;rw[pow_zero,pow_one] at h1;rw[h1];rfl
  rw[h2,jz,ACM]
 .
  have h3:1<p^m:=one_lt_pow₀ (FOT:p.Prime).one_lt hm
  have h4:(1:ZM (p^m)).val=1:=by rw[ZMod.val_one_eq_one_mod,NML h3]
  apply jk;intro k;rw[jq,jq];rw[FSS (1:ZM (p^m))]
  .
   rw[FSS (0:ZM (p^m))]
   .
    rw[J0 hm,if_pos rfl,one_mul,h4,pow_one,
     jx,jx,if_pos rfl,ZM0,pow_zero,
     AlgEquiv.one_apply,sub_zero,jg,map_one,mul_one,
     J0 hm]
    by_cases hk:k=1
    .
     subst hk
     rw[sub_self,if_pos rfl,if_pos rfl,jh,map_one,mul_one]
    .
     have h5:k-1≠0:=sub_ne_zero.mpr hk
     rw[if_neg h5,if_neg hk,map_zero,zero_mul,mul_zero]
   .
    intro i _ hi
    rw[jx,if_neg hi,zero_mul,zero_mul]
   . intro h0;exact absurd (FMU _) h0
  .
   intro i _ hi
   rw[J0 hm,if_neg hi,zero_mul,zero_mul]
  . intro h1;exact absurd (FMU _) h1
lemma J2 (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ){n:ℕ}(hn:n<p^m) (k:ZM (p^m)):(jy p m K w b^n).coeff k=if k=(n:ZM (p^m)) then 1 else 0:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩
 induction n generalizing k with
 | zero=>rw[pow_zero,NC0,jn]
 | succ n ih =>
  have hm:m≠0:=by intro hm0;subst hm0;simp at hn
  have h0:1<p^m:=one_lt_pow₀ (FOT:p.Prime).one_lt hm
  have h2:(1:ZM (p^m)).val=1:=by rw[ZMod.val_one_eq_one_mod,NML h0]
  have h3:n<p^m:=lt_trans (Nat.lt_succ_self n) hn
  have h4:((n:ZM (p^m)).val)=n:=by rw[ZMod.val_natCast,NML h3]
  rw[pow_succ',jq];rw[FSS (1:ZM (p^m))]
  .
   rw[J0 hm,if_pos rfl,one_mul,ih h3]
   by_cases hk:k=((n+1:ℕ):ZM (p^m))
   .
    subst hk
    have h5:((n+1:ℕ):ZM (p^m))-1=(n:ZM (p^m)):=by push_cast;ring
    rw[h5,if_pos rfl,if_pos rfl,map_one,one_mul];unfold jf;rw[h2,h4,if_pos (by omega),map_one]
   .
    have h5:k-1≠(n:ZM (p^m)):=by
     intro heq;apply hk;rw[Nat.cast_succ,<-heq];ring
    rw[if_neg h5,if_neg hk,map_zero,zero_mul]
  .
   intro i _ hi
   rw[J0 hm,if_neg hi,zero_mul,zero_mul]
  . intro h1;exact absurd (FMU _) h1
lemma J3 (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):jy p m K w b^(p^m)=AM K (CP p m K w b) (b:K):=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩
 by_cases hm:m=0
 .
  subst hm
  rw[pow_zero,pow_one,jz]
 .
  have h0:0<p^m:=pow_pos (FOT:p.Prime).pos m
  have h2:1<p^m:=one_lt_pow₀ (FOT:p.Prime).one_lt hm
  have h3:(1:ZM (p^m)).val=1:=by rw[ZMod.val_one_eq_one_mod,NML h2]
  have h4:p^m-1<p^m:=Nat.sub_lt h0 Nat.one_pos;have h5:p^m=(p^m-1)+1:=(NSA h0).symm
  conv_lhs=>rw[h5,pow_succ']
  apply jk;intro k;rw[jq,js];rw[FSS (1:ZM (p^m))]
  .
   rw[J0 hm,if_pos rfl,one_mul,J2 p m K w b h4]
   have h6:((p^m-1:ℕ):ZM (p^m)) = -1:=by
    have h7:((p^m-1:ℕ):ZM (p^m))+((1:ℕ):ZM (p^m))=0:=by rw[<-NCA,NSA h0,ZMod.natCast_self]
    rw[NC1] at h7;exact eq_neg_of_add_eq_zero_left h7
   by_cases hk:k=0
   .
    subst hk
    rw[zero_sub,<-h6,if_pos rfl,if_pos rfl,map_one,one_mul];unfold jf;rw[h3,ZMod.val_natCast,NML h4,if_neg (by omega)]
   .
    have h8:k-1≠((p^m-1:ℕ):ZM (p^m)):=by
     rw[h6];intro heq;apply hk;have:=sub_eq_iff_eq_add.mp heq;simpa using this
    rw[if_neg h8,if_neg hk,map_zero,zero_mul]
  .
   intro i _ hi
   rw[J0 hm,if_neg hi,zero_mul,zero_mul]
  . intro h1;exact absurd (FMU _) h1
lemma J4 (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ) (a:AW p m K w) (i:ZM (p^m)) (k:ZM (p^m)):(jw p m K w b a*jy p m K w b^i.val).coeff k=if k=i then a else 0:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;rw[jq];rw[FSS (0:ZM (p^m))]
 .
  rw[jx,if_pos rfl,ZM0,pow_zero,AlgEquiv.one_apply,sub_zero,
   jg,map_one,mul_one,
   J2 p m K w b (ZML i),ZMV]
  split_ifs <;> simp
 . intro j _ hj;rw[jx,if_neg hj,zero_mul,zero_mul]
 . intro h0;exact absurd (FMU _) h0
lemma J5 (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ) (f:CP p m K w b):f = ∑ i:ZM (p^m),jw p m K w b (f.coeff i)*jy p m K w b^i.val:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply jk;intro k;rw[jp];simp_rw[J4];rw[FSS k]
 . rw[if_pos rfl]
 . intro i _ hi;rw[if_neg (Ne.symm hi)]
 . intro hk;exact absurd (FMU _) hk
def J6 (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):(CP p m K w b)ˣ where
 val:=jy p m K w b
 inv:=AM K (CP p m K w b) (b⁻¹ : Kˣ)*jy p m K w b^(p^m-1)
 val_inv:=by have h0:0<p^m:=pow_pos (FOT:p.Prime).pos m;rw[<-mul_assoc,<-ACM,mul_assoc,<-pow_succ',NSA h0,J3,<-map_mul,Units.inv_mul,map_one]
 inv_val:=by have h0:0<p^m:=pow_pos (FOT:p.Prime).pos m;rw[mul_assoc,<-pow_succ,NSA h0,J3,<-map_mul,Units.inv_mul,map_one]
def J7 (p m:ℕ)[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ} {S:Type*}[Ring S][Alg K S](fx:AW p m K w→ₐ[K]S) (z:S) (hcomm : ∀ e:AW p m K w,z*fx e=fx (Qv p m K w e)*z) (hpow:z^(p^m)=AM K S (b:K)):CP p m K w b→ₐ[K]S:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩
 have h1 : ∀ (n:ℕ) (e:AW p m K w),z^n*fx e=fx (((Qv p m K w)^n) e)*z^n:=by
  intro n
  induction n with
  | zero=>intro e;simp
  | succ n ih=>intro e;rw[pow_succ',mul_assoc,ih,<-mul_assoc,hcomm,mul_assoc,<-pow_succ',pow_succ' (Qv p m K w) n];rfl
 have h2 : ∀ i j:ZM (p^m),z^i.val*z^j.val=AM K S (jf p m K b i j)*z^(i+j).val:=by
  intro i j;rw[<-pow_add];have hi:i.val<p^m:=ZML i;have hj:j.val<p^m:=ZML j;unfold jf
  by_cases hlt:i.val+j.val<p^m
  . rw[if_pos hlt,map_one,one_mul,ZMod.val_add,NML hlt]
  .
   rw[if_neg hlt,<-hpow,ZMod.val_add,Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt),
    NML (by omega),<-pow_add,Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
 refine
  {
   toFun:=fun f => ∑ i:ZM (p^m),fx (f.coeff i)*z^i.val
   map_one':=by
    rw[FSS (0:ZM (p^m))]
    . rw[jn,if_pos rfl,map_one,ZM0,pow_zero,mul_one]
    .
     intro i _ hi
     rw[jn,if_neg hi,map_zero,zero_mul]
    . intro h0;exact absurd (FMU _) h0
   map_zero':=by simp
   map_add':=fun f g=>by
    rw[<-FSA]
    refine FSC rfl fun i _ => ?_
    rw[jo,map_add,add_mul]
   commutes':=fun c=>by
    rw[FSS (0:ZM (p^m))]
    . rw[js,if_pos rfl,fx.commutes,ZM0,pow_zero,mul_one]
    .
     intro i _ hi
     rw[js,if_neg hi,map_zero,zero_mul]
    . intro h0;exact absurd (FMU _) h0
   map_mul':=fun f g=>by
    calc
     ∑ k:ZM (p^m),fx ((f*g).coeff k)*z^k.val = ∑ k:ZM (p^m),∑ i:ZM (p^m),fx (f.coeff i)*fx (((Qv p m K w)^i.val) (g.coeff (k-i)))*AM K S (jf p m K b i (k-i))*z^k.val:=by
       refine FSC rfl fun k _ => ?_
       rw[jq,map_sum,FSM]
       refine FSC rfl fun i _ => ?_
       rw[map_mul,map_mul,fx.commutes]
     _ = ∑ i:ZM (p^m),∑ k:ZM (p^m),fx (f.coeff i)*fx (((Qv p m K w)^i.val) (g.coeff (k-i)))*AM K S (jf p m K b i (k-i))*z^k.val:=FSX
     _ = ∑ i:ZM (p^m),∑ j:ZM (p^m),fx (f.coeff i)*z^i.val*(fx (g.coeff j)*z^j.val):=by
       refine FSC rfl fun i _ => ?_
       refine FSE (Equiv.subRight i) _ _ (fun k => ?_)
       simp only[Equiv.subRight_apply]
       have hk:i+(k-i)=k:=by abel
       have h3:z^i.val*z^(k-i).val=AM K S (jf p m K b i (k-i))*z^k.val:=by rw[h2,hk]
       calc
        fx (f.coeff i)*fx (((Qv p m K w)^i.val) (g.coeff (k-i)))*AM K S (jf p m K b i (k-i))*z^k.val=fx (f.coeff i)*fx (((Qv p m K w)^i.val) (g.coeff (k-i)))*(AM K S (jf p m K b i (k-i))*z^k.val):=by
           rw[mul_assoc]
        _=fx (f.coeff i)*fx (((Qv p m K w)^i.val) (g.coeff (k-i)))*(z^i.val*z^(k-i).val):=by rw[<-h3]
        _=fx (f.coeff i)*(fx (((Qv p m K w)^i.val) (g.coeff (k-i)))*z^i.val)*z^(k-i).val:=by simp only[mul_assoc]
        _=fx (f.coeff i)*(z^i.val*fx (g.coeff (k-i)))*z^(k-i).val:=by rw[<-h1]
        _=fx (f.coeff i)*z^i.val*(fx (g.coeff (k-i))*z^(k-i).val):=by simp only[mul_assoc]
     _=(∑ i:ZM (p^m),fx (f.coeff i)*z^i.val)*(∑ j:ZM (p^m),fx (g.coeff j)*z^j.val):=by
       rw[FSM]
       refine FSC rfl fun i _ => ?_
       rw[FMS] }
@[simp]
lemma J8 (p m:ℕ)[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ} {S:Type*}[Ring S][Alg K S](f:AW p m K w→ₐ[K]S) (z:S) (hcomm : ∀ e,z*f e=f (Qv p m K w e)*z) (hpow:z^(p^m)=AM K S (b:K)) (e:AW p m K w):J7 p m f z hcomm hpow (jw p m K w b e)=f e:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;change ∑ i:ZM (p^m),f ((jw p m K w b e).coeff i)*z^i.val=f e;rw[FSS (0:ZM (p^m))]
 . rw[jx,if_pos rfl,ZM0,pow_zero,mul_one]
 . intro i _ hi;rw[jx,if_neg hi,map_zero,zero_mul]
 . intro h0;exact absurd (FMU _) h0
@[simp]
lemma J9 (p m:ℕ)[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ} {S:Type*}[Ring S][Alg K S](f:AW p m K w→ₐ[K]S) (z:S) (hcomm : ∀ e,z*f e=f (Qv p m K w e)*z) (hpow:z^(p^m)=AM K S (b:K)):J7 p m f z hcomm hpow (jy p m K w b)=z:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩
 by_cases hm:m=0
 .
  subst hm
  rw[jz,AlgHom.commutes];rw[pow_zero,pow_one] at hpow;exact hpow.symm
 .
  have h0:1<p^m:=one_lt_pow₀ (FOT:p.Prime).one_lt hm
  have h2:(1:ZM (p^m)).val=1:=by rw[ZMod.val_one_eq_one_mod,NML h0]
  change ∑ i:ZM (p^m),f ((jy p m K w b).coeff i)*z^i.val=z;rw[FSS (1:ZM (p^m))]
  . rw[J0 hm,if_pos rfl,map_one,one_mul,h2,pow_one]
  . intro i _ hi;rw[J0 hm,if_neg hi,map_zero,zero_mul]
  . intro h1;exact absurd (FMU _) h1
lemma Ja (p m:ℕ)[FP p]{K:Type}[Fld K][ChP K p]{w:TW p m K} {b:Kˣ} {S:Type*}[Ring S][Alg K S]{F G:CP p m K w b→ₐ[K]S}(hE:F.comp (jw p m K w b)=G.comp (jw p m K w b)) (hZ:F (jy p m K w b)=G (jy p m K w b)):F=G:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;apply AHE;intro f;rw[J5 p m K w b f,map_sum,map_sum]
 refine FSC rfl fun i _ => ?_
 rw[map_mul,map_mul,map_pow,map_pow,hZ];congr 1;exact congr_arg (fun h=>h (f.coeff i)) hE
def cyclicPAlgBaseChange (p m:ℕ)[FP p](K F:Type)[Fld K][ChP K p][Fld F][Alg K F][ChP F p](w:TW p m K) (b:Kˣ):(F⊗[K]CP p m K w b)≃ₐ[F]CP p m F (WM p m (AM K F) w) (Units.map (AM K F).toMonoidHom b):=by
 set ωF:=WM p m (AM K F) w
 set bF:=Units.map (AM K F).toMonoidHom b
 letI:Alg K (AW p m F ωF) :=
  Algebra.compHom (AW p m F ωF) (AM K F)
 haveI:IST K F (AW p m F ωF):=ISTO (fun _=>rfl)
 letI:Alg K (CP p m F ωF bF) :=
  Algebra.compHom (CP p m F ωF bF) (AM K F)
 haveI:IST K F (CP p m F ωF bF):=ISTO (fun _=>rfl)
 let jE:AW p m K w→ₐ[K]AW p m F ωF:=((Qz p m K F w).toAlgHom.restrictScalars K).comp TPR;let h0:AW p m K w→ₐ[K]CP p m F ωF bF:=((jw p m F ωF bF).restrictScalars K).comp jE
 have h1 : ∀ e:AW p m K w,jy p m F ωF bF*h0 e=h0 (Qv p m K w e)*jy p m F ωF bF:=by intro e;change jy p m F ωF bF*jw p m F ωF bF (Qz p m K F w (1⊗ₜ[K]e))=jw p m F ωF bF (Qz p m K F w (1⊗ₜ[K]Qv p m K w e))*jy p m F ωF bF;rw[j1,J1]
 have h2:jy p m F ωF bF^(p^m)=AM K (CP p m F ωF bF) (b:K):=by rw[J3];rfl
 let h3:CP p m K w b→ₐ[K]CP p m F ωF bF:=J7 p m h0 (jy p m F ωF bF) h1 h2
 let h4:(F⊗[K]CP p m K w b)→ₐ[F]CP p m F ωF bF:=TPF (AID F _) h3 (fun f c=>by
    change AM F _ f*h3 c=h3 c*AM F _ f
    exact ACM f (h3 c))
 let h5:(F⊗[K]AW p m K w)→ₐ[F](F⊗[K]CP p m K w b):=Algebra.TensorProduct.map (AHI F F) (jw p m K w b);let h6:AW p m F ωF→ₐ[F](F⊗[K]CP p m K w b):=h5.comp (Qz p m K F w).symm.toAlgHom;let zF:F⊗[K]CP p m K w b:=1⊗ₜ[K]jy p m K w b
 have h7 : ∀ e:AW p m F ωF,zF*h6 e=h6 (Qv p m F ωF e)*zF:=by
  intro e;obtain ⟨t,rfl⟩:=(Qz p m K F w).surjective e
  induction t using TPI with
  | zero=>simp
  | tmul f a =>
   have h8:f⊗ₜ[K]a=f•(1⊗ₜ[K]a):=by rw[TPS',smul_eq_mul,mul_one]
   rw[h8,map_smul,map_smul,map_smul,map_smul,mul_smul_comm,smul_mul_assoc];congr 1;rw[<-j1];simp only[h6,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AESA,h5,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,zF,TMT,mul_one,J1]
  | add t1 t2 ih₁ ih₂ => simp only[map_add,mul_add,add_mul] at ih₁ ih₂ ⊢;rw[ih₁,ih₂]
 have h9:zF^(p^m)=AM F (F⊗[K]CP p m K w b) (bF:F):=by
  have ha : ∀ n:ℕ,zF^n=1⊗ₜ[K](jy p m K w b^n):=by
   intro n
   induction n with
   | zero=>rfl
   | succ n ih=>rw[pow_succ,pow_succ,ih];simp[zF,TMT]
  rw[ha,J3,<-Algebra.TensorProduct.includeRight_apply,AlgHom.commutes];simp[bF,TPA]
 let hb:CP p m F ωF bF→ₐ[F](F⊗[K]CP p m K w b):=J7 p m h6 zF h7 h9
 have hc:hb.comp h4=AHI F _:=by
  apply Algebra.TensorProduct.ext';intro f c
  have hd:f⊗ₜ[K]c=f•(1⊗ₜ[K]c):=by rw[TPS',smul_eq_mul,mul_one]
  rw[hd,map_smul,map_smul];congr 1
  have he:(hb.restrictScalars K).comp h3=TPR:=by
   apply Ja p m
   .
    apply AHE
    intro e;simp only[AlgHom.comp_apply,AlgHom.restrictScalars_apply,h3,J8,h0,jE,hb,Algebra.TensorProduct.includeRight_apply,h6,AlgEquiv.coe_toAlgHom,AESA,h5,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
   .
    simp only[AlgHom.comp_apply,AlgHom.restrictScalars_apply,h3,J9,
     hb,zF,Algebra.TensorProduct.includeRight_apply]
  change hb (h4 (1⊗ₜ[K]c))=1⊗ₜ[K]c
  have hf:h4 (1⊗ₜ[K]c)=h3 c:=by simp[h4]
  rw[hf];exact congr_arg (fun g=>g c) he
 have hg:h4.comp hb=AHI F _:=by
  apply Ja p m
  .
   apply AHE
   intro e;obtain ⟨t,rfl⟩:=(Qz p m K F w).surjective e;change h4 (hb (jw p m F ωF bF (Qz p m K F w t)))=jw p m F ωF bF (Qz p m K F w t);rw[J8];simp only[h6,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AESA]
   induction t using TPI with
   | zero=>simp
   | tmul f a =>
    simp only[h5,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,h4,Algebra.TensorProduct.lift_tmul,Algebra.ofId_apply,h3,J8,h0,jE,AlgHom.comp_apply,AlgHom.restrictScalars_apply,AlgEquiv.coe_toAlgHom,Algebra.TensorProduct.includeRight_apply]
    have h8:f⊗ₜ[K]a=f•(1⊗ₜ[K]a):=by rw[TPS',smul_eq_mul,mul_one]
    rw[h8,map_smul,map_smul,ASD]
   | add t1 t2 ih₁ ih₂ => simp only[map_add] at ih₁ ih₂ ⊢;rw[ih₁,ih₂]
  .
   change h4 (hb (jy p m F ωF bF))=jy p m F ωF bF
   rw[J9];simp[zF,h4,h3]
 exact AEH h4 hb hg hc
def cyclicPAlgSplit (p m:ℕ)[FP p](F:Type)[Fld F][ChP F p](w v:TW p m F) (b:Fˣ) (hv:WF p m F v-v=w):CP p m F w b≃ₐ[F]Mat (Fin (p^m)) (Fin (p^m)) F:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;let eA:=j3 p m F w v hv;let V:=ZM (p^m)->F;let h0:AW p m F w→ₐ[F]Module.End F V :=
  {
   toFun:=fun a =>
    {
     toFun:=fun g i=>eA a i*g i
     map_add':=fun g1 g2=>by funext i;exact mul_add (eA a i) (g1 i) (g2 i)
     map_smul':=fun c g=>by
      funext i
      change eA a i*(c*g i)=c*(eA a i*g i)
      ring }
   map_one':=by apply LinearMap.ext;intro g;funext i;simp
   map_mul':=fun a1 a2=>by
    apply LinearMap.ext;intro g;funext i;change eA (a1*a2) i*g i=eA a1 i*(eA a2 i*g i);rw[map_mul];simp[mul_assoc]
   map_zero':=by apply LinearMap.ext;intro g;funext i;simp;rfl
   map_add':=fun a1 a2=>by
    apply LinearMap.ext;intro g;funext i;change eA (a1+a2) i*g i=eA a1 i*g i+eA a2 i*g i;rw[map_add];simp[add_mul]
   commutes':=fun c=>by
    apply LinearMap.ext;intro g;funext i;change eA (AM F (AW p m F w) c) i*g i=c*g i
    rw[eA.commutes];rfl }
 let h2:ZM (p^m)->F:=fun i=>if i.val+1<p^m then 1 else (b:F)
 let Z:Module.End F V :=
  {
   toFun:=fun g i=>h2 i*g (i+1)
   map_add':=fun g1 g2=>by funext i;exact mul_add (h2 i) (g1 (i+1)) (g2 (i+1))
   map_smul':=fun c g=>by
    funext i
    change h2 i*(c*g (i+1))=c*(h2 i*g (i+1))
    ring }
 have h3 : ∀ a:AW p m F w,Z*h0 a=h0 (Qv p m F w a)*Z:=by intro a;apply LinearMap.ext;intro g;funext i;change h2 i*(eA a (i+1)*g (i+1))=eA (Qv p m F w a) i*(h2 i*g (i+1));rw[j6];ring
 have h4 : ∀ (n:ℕ) (g:V) (i:ZM (p^m)),(Z^n) g i=(∏ j∈Finset.range n,h2 (i+(j:ZM (p^m))))*g (i+(n:ZM (p^m))):=by
  intro n
  induction n with
  | zero=>intro g i;simp
  | succ n ih =>
   intro g i;rw[pow_succ',MEM];change h2 i*(Z^n) g (i+1)=_;rw[ih g (i+1),Finset.prod_range_succ',NC0,add_zero,<-mul_assoc];congr 1
   .
    rw[mul_comm (h2 i)]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    push_cast;ring
   .
    congr 1
    push_cast;ring
 have h5:Z^(p^m)=AM F (Module.End F V) (b:F):=by
  apply LinearMap.ext;intro g;funext i;rw[h4]
  have h6 : ∏ j∈Finset.range (p^m),h2 (i+(j:ZM (p^m)))=(b:F):=by
   have h7 : ∏ j∈Finset.range (p^m),h2 (i+(j:ZM (p^m))) = ∏ r:ZM (p^m),h2 r:=by
    refine Finset.prod_bij (fun j _=>i+(j:ZM (p^m))) ?_ ?_ ?_ ?_
    . intro _ _;exact FMU _
    .
     intro j1 hj₁ j2 hj₂ h
     rw[Finset.mem_range] at hj₁ hj₂;have h1:(j1:ZM (p^m))=(j2:ZM (p^m)):=add_left_cancel h;have hv:=congr_arg ZMod.val h1;rwa[ZMod.val_natCast,ZMod.val_natCast,NML hj₁,NML hj₂] at hv
    .
     intro r _
     refine ⟨(r-i).val,Finset.mem_range.mpr (ZML _),?_⟩
     rw[ZMV];abel
    . intro _ _;rfl
   rw[h7];let h8:ZM (p^m):=((p^m-1:ℕ):ZM (p^m))
   have h9:h8.val=p^m-1:=by rw[ZMod.val_natCast,NML (Nat.sub_lt (pow_pos (FOT:p.Prime).pos m) Nat.one_pos)]
   rw[Finset.prod_eq_single h8]
   .
    simp only[h2,h9]
    rw[if_neg (by have:=pow_pos (FOT:p.Prime).pos m;omega)]
   .
    intro r _ hr
    simp only[h2]
    have ha:r.val+1<p^m:=by
     have hb:r.val<p^m:=ZML r
     by_contra hge
     apply hr
     have hc:r.val=p^m-1:=by omega
     rw[<-ZMV r,hc]
    rw[if_pos ha]
   . intro ht;exact absurd (FMU _) ht
  rw[h6,ZMod.natCast_self,add_zero];rfl
 let hd:CP p m F w b→ₐ[F]Module.End F V:=J7 p m h0 Z h3 h5
 have he:FSUR hd:=by
  let hf:ZM (p^m)->ZM (p^m)->Module.End F V:=fun i j =>
   {
    toFun:=fun g r=>if r=i then g j else 0
    map_add':=fun g1 g2=>by
     funext r
     change (if r=i then g1 j+g2 j else 0)=(if r=i then g1 j else 0)+(if r=i then g2 j else 0)
     split_ifs <;> simp
    map_smul':=fun c g=>by
     funext r
     change (if r=i then c*g j else 0)=c*(if r=i then g j else 0)
     split_ifs <;> simp }
  have hh : ∀ i j:ZM (p^m),hf i j∈LRG hd.toLinearMap:=by
   intro i j;let k:ZM (p^m):=j-i;let coeff:F := ∏ r∈Finset.range k.val,h2 (i+(r:ZM (p^m)))
   have hi:coeff≠0:=by
    apply Finset.prod_ne_zero_iff.mpr;intro r _;simp only[h2]
    split_ifs
    . exact one_ne_zero
    . exact b.ne_zero
   let a:AW p m F w:=eA.symm (Pi.single i coeff⁻¹)
   refine ⟨jw p m F w b a*jy p m F w b^k.val,?_⟩
   change hd (jw p m F w b a*jy p m F w b^k.val)=hf i j;rw[map_mul,map_pow,J8,J9];apply LinearMap.ext;intro g;funext r;change eA a r*(Z^k.val) g r=if r=i then g j else 0;rw[AEAS,h4]
   by_cases hri:r=i
   .
    subst hri
    rw[Pi.single_eq_same,if_pos rfl,ZMV,<-mul_assoc,inv_mul_cancel₀ hi,one_mul];congr 1;simp only[k];abel
   . rw[Pi.single_eq_of_ne hri,if_neg hri,zero_mul]
  intro T
  have hT:T = ∑ i:ZM (p^m),∑ j:ZM (p^m),T (Pi.single j 1) i•hf i j:=by
   apply LinearMap.ext;intro g;funext r;simp only[LinearMap.coe_sum,Finset.sum_apply,LinearMap.smul_apply];rw[Finset.sum_apply,FSS r]
   .
    have hg:g = ∑ j:ZM (p^m),g j•Pi.single j (1:F):=by
     ext s;simp[Pi.single_apply]
    conv_lhs=>rw[hg,map_sum]
    rw[Finset.sum_apply,Finset.sum_apply]
    refine FSC rfl fun j _ => ?_
    rw[map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul];change g j*T (Pi.single j 1) r=T (Pi.single j 1) r*(if r=r then g j else 0);rw[if_pos rfl,mul_comm]
   .
    intro i _ hir
    rw[Finset.sum_apply]
    refine FSZ fun j _ => ?_
    change T (Pi.single j 1) i*(if r=i then g j else 0)=0;rw[if_neg (Ne.symm hir),mul_zero]
   . intro hr;exact absurd (FMU _) hr
  have hj:T∈LRG hd.toLinearMap:=by
   rw[hT]
   refine Submodule.sum_mem _ fun i _=>Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (hh i j)
  exact hj
 let bV:Module.Basis (Fin (p^m)) F V:=(Pi.basisFun F (ZM (p^m))).reindex (ZMod.finEquiv (p^m)).symm
 have hk:MFR F (CP p m F w b)=MFR F (Module.End F V):=by rw[finrank_cyclicPAlg,(LinearMap.toMatrixAlgEquiv bV).toLinearEquiv.finrank_eq,Module.finrank_matrix,Fintype.card_fin,MFS,mul_one,sq]
 have hl:FINJ hd:=(BIJF (f:=hd.toLinearMap) hk).mpr he;let hm:CP p m F w b≃ₐ[F]Module.End F V:=AEB hd ⟨hl,he⟩;exact hm.trans (LinearMap.toMatrixAlgEquiv bV)
lemma Jb {K F A:Type*}[Fld K][Fld F][Alg K F][Ring A][Alg K A][Nontrivial A][hS:ISR (F⊗[K]A)]:ISR A:=by
 refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
 by_cases hbot:I = ⊥
 . left;exact hbot
 .
  right
  by_contra htop
  let Q:=I.ringCon.Quotient;let h1:A→+*Q:=I.ringCon.mk';have h2:FSUR h1:=Quotient.mk''_surjective;let : Alg K Q :=
   {
    smul:=fun k q=>h1 (AM K A k)*q
    algebraMap:=h1.comp (AM K A)
    commutes':=fun k q=>by
     obtain ⟨a,rfl⟩:=h2 q;change h1 (AM K A k)*h1 a=h1 a*h1 (AM K A k);rw[<-map_mul,<-map_mul,ACM]
    smul_def':=fun _ _=>rfl }
  let h3:A→ₐ[K]Q :=
   {
    toRingHom:=h1
    commutes':=fun _=>rfl }
  have h4:Nontrivial Q:=by
   refine ⟨⟨1,0,fun h10=>htop ?_⟩⟩
   have h5:(1:A)∈I:=by rw[<-I.ker_ringCon_mk',TwoSidedIdeal.mem_ker];simpa[h1] using h10
   exact le_antisymm le_top (fun a _=>by simpa using I.mul_mem_left a _ h5)
  have h6:Nontrivial (F⊗[K]Q):=by
   have h7:(1:F)≠0:=one_ne_zero;have h8:(1:Q)≠0:=one_ne_zero;obtain ⟨φF,hφF⟩:=Module.Projective.exists_dual_eq_one K h7;obtain ⟨φQ,hφQ⟩:=Module.Projective.exists_dual_eq_one K h8;let ev:(F⊗[K]Q)→ₗ[K]K:=(TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map φF φQ)
   refine ⟨⟨1⊗ₜ[K]1,0,fun h0 => ?_⟩⟩
   have:=congr_arg ev h0;simp[ev,hφF,hφQ] at this
  let h9:(F⊗[K]A)→ₐ[F](F⊗[K]Q):=Algebra.TensorProduct.map (AHI F F) h3;have ha:FINJ h9:=h9.toRingHom.injective;obtain ⟨x,hxI,hx0⟩:=SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hbot : ⊥ < I)
  have hb:h3 x=0:=by change I.ringCon.mk' x=0;rw[<-TwoSidedIdeal.mem_ker,I.ker_ringCon_mk'];exact hxI
  have hc:h9 (1⊗ₜ[K]x)=0:=by simp[h9,hb]
  have hd:(1:F)⊗ₜ[K]x=0:=ha (by rw[hc,map_zero]);have he:FINJ (TPR (R:=K) (A:=F) (B:=A)):=Algebra.TensorProduct.includeRight_injective (AM K F).injective;exact hx0 (he (by simpa using hd))
lemma Jc {K F A:Type*}[Fld K][Fld F][Alg K F][Ring A][Alg K A][hC:AIC F (F⊗[K]A)]:AIC K A:=by
 refine ⟨fun x hx => ?_⟩
 have h0:(1:F)⊗ₜ[K]x∈SCN F (F⊗[K]A):=by
  rw[SMC];intro t
  induction t using TPI with
  | zero=>simp
  | tmul f a=>simp only[TMT,one_mul,mul_one];congr 1;exact SMC.mp hx a
  | add t1 t2 ih₁ ih₂ => simp only[mul_add,add_mul];rw[ih₁,ih₂]
 obtain ⟨f,hf⟩:=(AIC.mem_center_iff F).mp h0
 have h1:(1:F)⊗ₜ[K]x=f⊗ₜ[K](1:A):=by simpa[TPA] using hf
 have h2:(1:F)≠0:=one_ne_zero;obtain ⟨fx,hφ⟩:=Module.Projective.exists_dual_eq_one K h2;let h3:(F⊗[K]A)→ₗ[K]A:=(TensorProduct.lid K A).toLinearMap.comp (TensorProduct.map fx LinearMap.id);have h4:=congr_arg h3 h1;simp only[h3,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,hφ,LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,one_smul] at h4;rw[Algebra.mem_bot]
 exact ⟨fx f,by rw[ASM,<-h4]⟩
instance instIsSimpleRingCyclicPAlg (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):ISR (CP p m K w b):=by let h0:=AlgebraicClosure K;have : ChP h0 p:=charP_of_injective_algebraMap (AM K h0).injective p;obtain ⟨v,hv⟩:=j7 p m h0 (WM p m (AM K h0) w);let e:(h0⊗[K]CP p m K w b)≃ₐ[h0]Mat (Fin (p^m)) (Fin (p^m)) h0:=(cyclicPAlgBaseChange p m K h0 w b).trans (cyclicPAlgSplit p m h0 _ v _ hv);have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;have : Nonempty (Fin (p^m)):=⟨⟨0,pow_pos (FOT:p.Prime).pos m⟩⟩;have : ISR (h0⊗[K]CP p m K w b):=IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance;exact Jb (K:=K) (F:=h0) (A:=CP p m K w b)
instance instIsCentralCyclicPAlg (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):AIC K (CP p m K w b):=by let h0:=AlgebraicClosure K;have : ChP h0 p:=charP_of_injective_algebraMap (AM K h0).injective p;obtain ⟨v,hv⟩:=j7 p m h0 (WM p m (AM K h0) w);let e:(h0⊗[K]CP p m K w b)≃ₐ[h0]Mat (Fin (p^m)) (Fin (p^m)) h0:=(cyclicPAlgBaseChange p m K h0 w b).trans (cyclicPAlgSplit p m h0 _ v _ hv);have : Nonempty (Fin (p^m)):=⟨⟨0,pow_pos (FOT:p.Prime).pos m⟩⟩;have : AIC h0 (h0⊗[K]CP p m K w b):=AIC.of_algEquiv h0 _ _ e.symm;exact Jc (F:=h0)
lemma Jd (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K):Nonempty (CP p m K w 1≃ₐ[K]Mat (Fin (p^m)) (Fin (p^m)) K):=by
 let E:=AW p m K w;let h0:E→ₐ[K]Module.End K E :=
  {
   toFun:=fun a=>LinearMap.mulLeft K a
   map_one':=by ext x;simp
   map_mul':=fun a1 a2=>by ext x;simp
   map_zero':=by ext x;simp
   map_add':=fun a1 a2=>by ext x;simp[add_mul]
   commutes':=fun c=>by ext x;simp[ASD] }
 let z:Module.End K E:=(Qv p m K w).toLinearMap
 have h1 : ∀ e:E,z*h0 e=h0 (Qv p m K w e)*z:=by intro e;ext x;change Qv p m K w (e*x)=Qv p m K w e*Qv p m K w x;exact map_mul _ _ _
 have h2:z^(p^m)=AM K (Module.End K E) ((1:Kˣ):K):=by
  have h3 : ∀ n:ℕ,z^n=((Qv p m K w)^n).toLinearMap:=by
   intro n
   induction n with
   | zero=>ext x;rfl
   | succ n ih=>rw[pow_succ',pow_succ',ih];ext x;rfl
  rw[h3,Qy];ext x;simp
 let h4:CP p m K w 1→ₐ[K]Module.End K E:=J7 p m h0 z h1 h2
 have : Nontrivial (Module.End K E):=by
  refine ⟨⟨1,0,fun h10 => ?_⟩⟩
  have:=LinearMap.congr_fun h10 (1:E);simp at this
 have h5:FINJ h4:=h4.toRingHom.injective
 have h6:MFR K (CP p m K w 1)=MFR K (Module.End K E):=by rw[finrank_cyclicPAlg,(LinearMap.toMatrixAlgEquiv (Ql p K m w)).toLinearEquiv.finrank_eq,Module.finrank_matrix,Fintype.card_fin,MFS,mul_one,sq]
 have h7:FSUR h4:=(BIJF (f:=h4.toLinearMap) h6).mp h5;exact ⟨(AEB h4 ⟨h5,h7⟩).trans (LinearMap.toMatrixAlgEquiv (Ql p K m w))⟩
lemma cyclicPAlg_mul_pow_equiv (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b c:Kˣ):Nonempty (CP p m K w (c^(p^m)*b)≃ₐ[K]CP p m K w b):=by
 let z1:CP p m K w b:=(c:K)•jy p m K w b
 have h0 : ∀ e:AW p m K w,z1*jw p m K w b e=jw p m K w b (Qv p m K w e)*z1:=by intro e;simp only[z1,smul_mul_assoc,mul_smul_comm,J1]
 have h1:z1^(p^m)=AM K (CP p m K w b) ((c^(p^m)*b:Kˣ):K):=by change ((c:K)•jy p m K w b)^(p^m)=_;rw[smul_pow,J3,ASD,<-map_mul];rfl
 let h2:=J7 p m (jw p m K w b) z1 h0 h1;let z2:CP p m K w (c^(p^m)*b):=((c⁻¹ : Kˣ):K)•jy p m K w (c^(p^m)*b)
 have h3 : ∀ e:AW p m K w,z2*jw p m K w (c^(p^m)*b) e=jw p m K w (c^(p^m)*b) (Qv p m K w e)*z2:=by intro e;simp only[z2,smul_mul_assoc,mul_smul_comm,J1]
 have h4:z2^(p^m)=AM K (CP p m K w (c^(p^m)*b)) (b:K):=by change (((c⁻¹ : Kˣ):K)•jy p m K w (c^(p^m)*b))^(p^m)=_;rw[smul_pow,J3,ASD,<-map_mul];congr 1;rw[UVM,UVP,<-mul_assoc,<-mul_pow,Units.inv_mul,one_pow,one_mul]
 let h5:=J7 p m (jw p m K w (c^(p^m)*b)) z2 h3 h4
 have h6:h5.comp h2=AHI K _:=by
  apply Ja p m
  .
   apply AHE;intro e
   simp[h2,h5]
  .
   simp only[AlgHom.comp_apply,AlgHom.id_apply,h2,J9,z1,map_smul,
    h5,z2]
   rw[smul_smul,Units.mul_inv,one_smul]
 have h7:h2.comp h5=AHI K _:=by
  apply Ja p m
  .
   apply AHE;intro e
   simp[h2,h5]
  .
   simp only[AlgHom.comp_apply,AlgHom.id_apply,h5,J9,z2,map_smul,
    h2,z1]
   rw[smul_smul,Units.inv_mul,one_smul]
 exact ⟨AEH h2 h5 h7 h6⟩
lemma isSimpleRing_tensorProduct (K A B:Type*)[Fld K][Ring A][Alg K A][ISR A][AIC K A][Ring B][Alg K B][ISR B]:ISR (A⊗[K]B):=by
 classical
 let eB:=Module.Basis.ofVectorSpace K B;let h3:=Module.Basis.ofVectorSpaceIndex K B
 let coord:h3->(A⊗[K]B)→ₗ[K]A:=fun j=>(TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map LinearMap.id (eB.coord j))
 have h4 : ∀ (j:h3) (a:A) (b:B),coord j (a⊗ₜ[K]b)=eB.repr b j•a:=by intro j a b;simp[coord,Module.Basis.coord_apply]
 have h5 : ∀ (j:h3) (r:A) (x:A⊗[K]B),coord j ((r⊗ₜ[K](1:B))*x)=r*coord j x:=by
  intro j r x
  induction x using TPI with
  | zero=>simp
  | tmul a b=>rw[TMT,one_mul,h4,h4,mul_smul_comm]
  | add x1 x2 ih₁ ih₂ => simp only[mul_add,map_add,ih₁,ih₂]
 have h6 : ∀ (j:h3) (x:A⊗[K]B) (s:A),coord j (x*(s⊗ₜ[K](1:B)))=coord j x*s:=by
  intro j x s
  induction x using TPI with
  | zero=>simp
  | tmul a b=>rw[TMT,mul_one,h4,h4,smul_mul_assoc]
  | add x1 x2 ih₁ ih₂ => simp only[add_mul,map_add,ih₁,ih₂]
 have h7 : ∀ x:A⊗[K]B,∃ s:Finset h3,(∀ j,j ∉ s->coord j x=0)∧x = ∑ j∈s,coord j x⊗ₜ[K]eB j:=by
  intro x
  induction x using TPI with
  | zero=>exact ⟨∅,fun _ _=>by simp,by simp⟩
  | tmul a b =>
   refine ⟨(eB.repr b).support,fun j hj => ?_,?_⟩
   . rw[h4,Finsupp.notMem_support_iff.mp hj,zero_smul]
   .
    have hb:b = ∑ j∈(eB.repr b).support,eB.repr b j•eB j:=by
     simpa[Finsupp.linearCombination_apply,Finsupp.sum] using (eB.linearCombination_repr b).symm
    conv_lhs=>rw[hb]
    rw[TensorProduct.tmul_sum]
    refine FSC rfl fun j _ => ?_
    rw[h4,TPS]
  | add x1 x2 ih₁ ih₂ =>
   obtain ⟨s1,h1,hx₁⟩:=ih₁;obtain ⟨s2,h2,hx₂⟩:=ih₂
   refine ⟨s1 ∪ s2,fun j hj => ?_,?_⟩
   .
    rw[Finset.mem_union,not_or] at hj
    rw[map_add,h1 j hj.1,h2 j hj.2,add_zero]
   .
    have h8 : ∑ j∈s1 ∪ s2,coord j x1⊗ₜ[K]eB j = ∑ j∈s1,coord j x1⊗ₜ[K]eB j:=by
     symm
     refine Finset.sum_subset Finset.subset_union_left fun j _ hj => ?_
     rw[h1 j hj,TPZT]
    have h9 : ∑ j∈s1 ∪ s2,coord j x2⊗ₜ[K]eB j = ∑ j∈s2,coord j x2⊗ₜ[K]eB j:=by
     symm
     refine Finset.sum_subset Finset.subset_union_right fun j _ hj => ?_
     rw[h2 j hj,TPZT]
    simp_rw[map_add,TPAT,FSA,h8,h9,<-hx₁,<-hx₂]
 have ha:Nontrivial (A⊗[K]B):=by
  obtain ⟨φA,hφA⟩:=Module.Projective.exists_dual_eq_one K (one_ne_zero:(1:A)≠0);obtain ⟨φB,hφB⟩:=Module.Projective.exists_dual_eq_one K (one_ne_zero:(1:B)≠0);let ev:(A⊗[K]B)→ₗ[K]K:=(TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map φA φB)
  refine ⟨⟨1⊗ₜ[K]1,0,fun h0 => ?_⟩⟩
  have:=congr_arg ev h0;simp[ev,hφA,hφB] at this
 refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
 by_cases hbot:I = ⊥
 . left;exact hbot
 .
  right
  obtain ⟨x0,hx₀I,hx₀_ne⟩:=SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hbot : ⊥ < I);obtain ⟨s0,hs₀,_⟩:=h7 x0;have hd : ∃ n:ℕ,∃ x∈I,x≠0∧∃ s:Finset h3,s.card=n∧∀ j,j ∉ s->coord j x=0:=⟨s0.card,x0,hx₀I,hx₀_ne,s0,rfl,hs₀⟩;let he:=Nat.find hd;obtain ⟨x,hxI,hx_ne,s,hs_card,hs_zero⟩:=Nat.find_spec hd
  have hf : ∀ y∈I,∀ t:Finset h3,t.card<he->(∀ j,j ∉ t->coord j y=0)->y=0:=by
   intro y hm t ht htz
   by_contra hy_ne
   have hg:he ≤ t.card:=Nat.find_min' hd ⟨y,hm,hy_ne,t,rfl,htz⟩;omega
  have hh : ∃ j0∈s,coord j0 x≠0:=by
   by_contra hall
   push Not at hall;obtain ⟨s',_,hx_eq⟩:=h7 x;apply hx_ne;rw[hx_eq]
   refine FSZ fun j _ => ?_
   by_cases hjs:j∈s
   . rw[hall j hjs,TPZT]
   . rw[hs_zero j hjs,TPZT]
  obtain ⟨j0,hj₀s,hj₀_ne⟩:=hh
  let JA:TwoSidedIdeal A:=TwoSidedIdeal.mk' {a:A | ∃ x'∈I,coord j0 x'=a∧∀ j,j ∉ s->coord j x'=0} ⟨0,I.zero_mem,map_zero _,fun _ _=>map_zero _⟩ (by
     rintro _ _ ⟨x1,hx₁,rfl,hs₁⟩ ⟨x2,hx₂,rfl,hs₂⟩
     exact ⟨x1+x2,I.add_mem hx₁ hx₂,map_add _ _ _,fun j hj=>by
      rw[map_add,hs₁ j hj,hs₂ j hj,add_zero]⟩)
    (by
     rintro _ ⟨x1,hx₁,rfl,hs₁⟩
     exact ⟨-x1,I.neg_mem hx₁,map_neg _ _,fun j hj=>by rw[map_neg,hs₁ j hj,neg_zero]⟩)
    (by
     rintro r _ ⟨x1,hx₁,rfl,hs₁⟩
     refine ⟨(r⊗ₜ[K](1:B))*x1,I.mul_mem_left _ _ hx₁,h5 j0 r x1,fun j hj => ?_⟩
     rw[h5,hs₁ j hj,mul_zero])
    (by
     rintro _ r ⟨x1,hx₁,rfl,hs₁⟩
     refine ⟨x1*(r⊗ₜ[K](1:B)),I.mul_mem_right _ _ hx₁,h6 j0 x1 r,fun j hj => ?_⟩
     rw[h6,hs₁ j hj,zero_mul])
  have hi:(1:A)∈JA:=IsSimpleRing.one_mem_of_ne_zero_mem JA hj₀_ne ⟨x,hxI,(sub_zero _).symm,hs_zero⟩;obtain ⟨x',hx'I,hx'_j₀,hx'_supp⟩:=hi;rw[sub_zero] at hx'_j₀
  have hl : ∀ j:h3,coord j x'∈SCN K A:=by
   intro j;rw[SMC];intro a;let y:A⊗[K]B:=(a⊗ₜ[K](1:B))*x'-x'*(a⊗ₜ[K](1:B));have hm:y∈I:=I.sub_mem (I.mul_mem_left _ _ hx'I) (I.mul_mem_right _ _ hx'I)
   have hn : ∀ k,k ∉ s.erase j0->coord k y=0:=by
    intro k hk;simp only[y,map_sub,h5,h6]
    by_cases hkj:k=j0
    . subst hkj;rw[hx'_j₀,mul_one,one_mul,sub_self]
    .
     have ho:k ∉ s:=fun h=>hk (Finset.mem_erase.mpr ⟨hkj,h⟩)
     rw[hx'_supp k ho,mul_zero,zero_mul,sub_self]
   have hp:(s.erase j0).card<he:=by rw[Finset.card_erase_of_mem hj₀s,hs_card];have hq:0<s.card:=Finset.card_pos.mpr ⟨j0,hj₀s⟩;omega
   have hr:y=0:=hf y hm (s.erase j0) hp hn
   have hs:coord j y=0:=by rw[hr,map_zero]
   simp only[y,map_sub,h5,h6,sub_eq_zero] at hs;exact hs
  choose c hc using fun j=>(AIC.mem_center_iff K).mp (hl j)
  let b':B := ∑ j∈s,c j•eB j
  have hu:x'=(1:A)⊗ₜ[K]b':=by
   obtain ⟨s',hs',hx'sum⟩:=h7 x'
   have hv : ∑ j∈s',coord j x'⊗ₜ[K]eB j = ∑ j∈s,coord j x'⊗ₜ[K]eB j:=by
    have h1 : ∑ j∈s' ∪ s,coord j x'⊗ₜ[K]eB j = ∑ j∈s',coord j x'⊗ₜ[K]eB j:=by
     symm
     refine Finset.sum_subset Finset.subset_union_left fun j _ hj => ?_
     rw[hs' j hj,TPZT]
    have h2 : ∑ j∈s' ∪ s,coord j x'⊗ₜ[K]eB j = ∑ j∈s,coord j x'⊗ₜ[K]eB j:=by
     symm
     refine Finset.sum_subset Finset.subset_union_right fun j _ hj => ?_
     rw[hx'_supp j hj,TPZT]
    rw[<-h1,h2]
   rw[hx'sum,hv];simp only[b',TensorProduct.tmul_sum]
   refine FSC rfl fun j _ => ?_
   rw[hc j,ASM,TPS]
  have hw:b'≠0:=by
   intro hb0
   have hx:x'=0:=by rw[hu,hb0,TPTZ]
   have hy:(1:A)=0:=by rw[<-hx'_j₀,hx,map_zero]
   exact one_ne_zero hy
  let JB:TwoSidedIdeal B:=TwoSidedIdeal.mk' {b:B | (1:A)⊗ₜ[K]b∈I} (by simp[I.zero_mem]) (by intro b1 b2 h1x h2x;simpa[TPTA] using I.add_mem h1x h2x) (by intro b1 h1x;simpa[TensorProduct.tmul_neg] using I.neg_mem h1x) (by
     intro r b1 h1x;have:=I.mul_mem_left ((1:A)⊗ₜ[K]r) _ h1x
     simpa[TMT] using this)
    (by
     intro b1 r h1x;have:=I.mul_mem_right _ ((1:A)⊗ₜ[K]r) h1x
     simpa[TMT] using this)
  have hz:(1:B)∈JB:=IsSimpleRing.one_mem_of_ne_zero_mem JB hw (show (1:A)⊗ₜ[K](b'-0)∈I by simpa[<-hu] using hx'I)
  have u0:(1:A⊗[K]B)∈I:=by have hy:(1:A)⊗ₜ[K]((1:B)-0)∈I:=hz;rw[sub_zero] at hy;exact hy
  exact le_antisymm le_top fun z _=>by simpa using I.mul_mem_left z _ u0
lemma isCentral_tensorProduct (K A B:Type*)[Fld K][Ring A][Alg K A][AIC K A][Ring B][Alg K B][AIC K B]:AIC K (A⊗[K]B):=by
 classical
 let eB:=Module.Basis.ofVectorSpace K B;let h0:=Module.Basis.ofVectorSpaceIndex K B
 let coord:h0->(A⊗[K]B)→ₗ[K]A:=fun j=>(TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map LinearMap.id (eB.coord j))
 have h3 : ∀ (j:h0) (a:A) (b:B),coord j (a⊗ₜ[K]b)=eB.repr b j•a:=by intro j a b;simp[coord,Module.Basis.coord_apply]
 have h4 : ∀ (j:h0) (r:A) (x:A⊗[K]B),coord j ((r⊗ₜ[K](1:B))*x)=r*coord j x:=by
  intro j r x
  induction x using TPI with
  | zero=>simp
  | tmul a b=>rw[TMT,one_mul,h3,h3,mul_smul_comm]
  | add x1 x2 ih₁ ih₂ => simp only[mul_add,map_add,ih₁,ih₂]
 have h5 : ∀ (j:h0) (x:A⊗[K]B) (s:A),coord j (x*(s⊗ₜ[K](1:B)))=coord j x*s:=by
  intro j x s
  induction x using TPI with
  | zero=>simp
  | tmul a b=>rw[TMT,mul_one,h3,h3,smul_mul_assoc]
  | add x1 x2 ih₁ ih₂ => simp only[add_mul,map_add,ih₁,ih₂]
 have h6 : ∀ x:A⊗[K]B,∃ s:Finset h0,x = ∑ j∈s,coord j x⊗ₜ[K]eB j:=by
  intro x
  induction x using TPI with
  | zero=>exact ⟨∅,by simp⟩
  | tmul a b =>
   refine ⟨(eB.repr b).support,?_⟩
   have hb:b = ∑ j∈(eB.repr b).support,eB.repr b j•eB j:=by simpa[Finsupp.linearCombination_apply,Finsupp.sum] using (eB.linearCombination_repr b).symm
   conv_lhs=>rw[hb]
   rw[TensorProduct.tmul_sum]
   refine FSC rfl fun j _ => ?_
   rw[h3,TPS]
  | add x1 x2 ih₁ ih₂ =>
   obtain ⟨s1,hx₁⟩:=ih₁;obtain ⟨s2,hx₂⟩:=ih₂
   have h1 : ∀ j ∉ s1,coord j x1=0:=by
    intro j hj;rw[hx₁,map_sum]
    refine FSZ fun k hk => ?_
    rw[h3,eB.repr_self,Finsupp.single_apply,if_neg (by rintro rfl;exact hj hk),zero_smul]
   have h2 : ∀ j ∉ s2,coord j x2=0:=by
    intro j hj;rw[hx₂,map_sum]
    refine FSZ fun k hk => ?_
    rw[h3,eB.repr_self,Finsupp.single_apply,if_neg (by rintro rfl;exact hj hk),zero_smul]
   refine ⟨s1 ∪ s2,?_⟩
   have h7 : ∑ j∈s1 ∪ s2,coord j x1⊗ₜ[K]eB j = ∑ j∈s1,coord j x1⊗ₜ[K]eB j:=by
    symm
    exact Finset.sum_subset Finset.subset_union_left fun j _ hj=>by
     rw[h1 j hj,TPZT]
   have h8 : ∑ j∈s1 ∪ s2,coord j x2⊗ₜ[K]eB j = ∑ j∈s2,coord j x2⊗ₜ[K]eB j:=by
    symm
    exact Finset.sum_subset Finset.subset_union_right fun j _ hj=>by
     rw[h2 j hj,TPZT]
   simp_rw[map_add,TPAT,FSA,h7,h8,<-hx₁,<-hx₂]
 refine ⟨fun x hx => ?_⟩
 rcases subsingleton_or_nontrivial A with hsub | hntA
 .
  have h9:x=0:=by
   clear hx
   induction x using TPI with
   | zero=>rfl
   | tmul a _=>rw[Subsingleton.elim a 0,TPZT]
   | add _ _ ih₁ ih₂ => rw[ih₁,ih₂,add_zero]
  rw[h9,Algebra.mem_bot];exact ⟨0,map_zero _⟩
 .
  have ha : ∀ j:h0,coord j x∈SCN K A:=by
   intro j;rw[SMC];intro a;have hd:=SMC.mp hx (a⊗ₜ[K]1);have he:=congr_arg (coord j) hd;rw[h4,h5] at he;exact he
  choose c hc using fun j=>(AIC.mem_center_iff K).mp (ha j)
  obtain ⟨s,hx_eq⟩:=h6 x;let b:B := ∑ j∈s,c j•eB j
  have hf:x=(1:A)⊗ₜ[K]b:=by
   rw[hx_eq];simp only[b,TensorProduct.tmul_sum]
   refine FSC rfl fun j _ => ?_
   rw[hc j,ASM,TPS]
  have hg:b∈SCN K B:=by rw[SMC];intro b';have hd:=SMC.mp hx ((1:A)⊗ₜ[K]b');rw[hf,TMT,TMT,mul_one] at hd;have hh:FINJ (TPR (R:=K) (A:=A) (B:=B)):=Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective K A);exact hh hd
  obtain ⟨k,hk⟩:=(AIC.mem_center_iff K).mp hg;rw[Algebra.mem_bot]
  refine ⟨k,?_⟩
  rw[hf,hk,ASM,ASM,TPTS];rfl
lemma isCentral_baseChange (K F A:Type*)[Fld K][Fld F][Alg K F][Ring A][Alg K A][AIC K A]:AIC F (F⊗[K]A):=by
 classical
 let eF:=Module.Basis.ofVectorSpace K F;let h0:=Module.Basis.ofVectorSpaceIndex K F
 let coord:h0->(F⊗[K]A)→ₗ[K]A:=fun j=>(TensorProduct.lid K A).toLinearMap.comp (TensorProduct.map (eF.coord j) LinearMap.id)
 have h3 : ∀ (j:h0) (f:F) (a:A),coord j (f⊗ₜ[K]a)=eF.repr f j•a:=by intro j f a;simp[coord,Module.Basis.coord_apply]
 have h4 : ∀ (j:h0) (r:A) (x:F⊗[K]A),coord j (((1:F)⊗ₜ[K]r)*x)=r*coord j x:=by
  intro j r x
  induction x using TPI with
  | zero=>simp
  | tmul f a=>rw[TMT,one_mul,h3,h3,mul_smul_comm]
  | add x1 x2 ih₁ ih₂ => simp only[mul_add,map_add,ih₁,ih₂]
 have h5 : ∀ (j:h0) (x:F⊗[K]A) (s:A),coord j (x*((1:F)⊗ₜ[K]s))=coord j x*s:=by
  intro j x s
  induction x using TPI with
  | zero=>simp
  | tmul f a=>rw[TMT,mul_one,h3,h3,smul_mul_assoc]
  | add x1 x2 ih₁ ih₂ => simp only[add_mul,map_add,ih₁,ih₂]
 have h6 : ∀ x:F⊗[K]A,∃ s:Finset h0,x = ∑ j∈s,eF j⊗ₜ[K]coord j x:=by
  intro x
  induction x using TPI with
  | zero=>exact ⟨∅,by simp⟩
  | tmul f a =>
   refine ⟨(eF.repr f).support,?_⟩
   have hf:f = ∑ j∈(eF.repr f).support,eF.repr f j•eF j:=by simpa[Finsupp.linearCombination_apply,Finsupp.sum] using (eF.linearCombination_repr f).symm
   conv_lhs=>rw[hf]
   rw[TensorProduct.sum_tmul]
   refine FSC rfl fun j _ => ?_
   rw[h3,TPS]
  | add x1 x2 ih₁ ih₂ =>
   obtain ⟨s1,hx₁⟩:=ih₁;obtain ⟨s2,hx₂⟩:=ih₂
   have h1 : ∀ j ∉ s1,coord j x1=0:=by
    intro j hj;rw[hx₁,map_sum]
    refine FSZ fun k hk => ?_
    rw[h3,eF.repr_self,Finsupp.single_apply,if_neg (by rintro rfl;exact hj hk),zero_smul]
   have h2 : ∀ j ∉ s2,coord j x2=0:=by
    intro j hj;rw[hx₂,map_sum]
    refine FSZ fun k hk => ?_
    rw[h3,eF.repr_self,Finsupp.single_apply,if_neg (by rintro rfl;exact hj hk),zero_smul]
   refine ⟨s1 ∪ s2,?_⟩
   have h7 : ∑ j∈s1 ∪ s2,eF j⊗ₜ[K]coord j x1 = ∑ j∈s1,eF j⊗ₜ[K]coord j x1:=by
    symm
    exact Finset.sum_subset Finset.subset_union_left fun j _ hj=>by
     rw[h1 j hj,TPTZ]
   have h8 : ∑ j∈s1 ∪ s2,eF j⊗ₜ[K]coord j x2 = ∑ j∈s2,eF j⊗ₜ[K]coord j x2:=by
    symm
    exact Finset.sum_subset Finset.subset_union_right fun j _ hj=>by
     rw[h2 j hj,TPTZ]
   simp_rw[map_add,TPTA,FSA,h7,h8,<-hx₁,<-hx₂]
 refine ⟨fun x hx => ?_⟩
 have h9 : ∀ j:h0,coord j x∈SCN K A:=by intro j;rw[SMC];intro a;have ha:=SMC.mp hx ((1:F)⊗ₜ[K]a);have hb:=congr_arg (coord j) ha;rw[h4,h5] at hb;exact hb
 choose c hc using fun j=>(AIC.mem_center_iff K).mp (h9 j)
 obtain ⟨s,hx_eq⟩:=h6 x;rw[Algebra.mem_bot]
 refine ⟨∑ j∈s,c j•eF j,?_⟩
 rw[TPA,Algebra.algebraMap_self,RHI,TensorProduct.sum_tmul,hx_eq]
 refine FSC rfl fun j _ => ?_
 rw[hc j,ASM,TPS]
lemma isSimpleRing_baseChange (K F A:Type*)[Fld K][Fld F][Alg K F][Ring A][Alg K A][ISR A][AIC K A]:ISR (F⊗[K]A):=by have : ISR (A⊗[K]F):=isSimpleRing_tensorProduct K A F;exact IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm K A F).toRingEquiv inferInstance
def Je (m n:Type*)[Fintype m][Fintype n][DecidableEq m][DecidableEq n](K A:Type*)[CommSemiring K][Semiring A][Alg K A]:Mat m m (Mat n n A)≃ₐ[K]Mat (m × n) (m × n) A where
 toFun M:=Matrix.of fun p q=>M p.1 q.1 p.2 q.2
 invFun M:=Matrix.of fun i j=>Matrix.of fun a b=>M (i,a) (j,b)
 left_inv _:=by ext i j a b;rfl
 right_inv _:=by ext p q;rfl
 map_mul' M1 M2:=by ext ⟨i,a⟩ ⟨j,b⟩;simp only[Matrix.of_apply,MMA,Fintype.sum_prod_type,Matrix.sum_apply]
 map_add' _ _:=by ext ⟨i,a⟩ ⟨j,b⟩;rfl
 commutes' c:=by
  ext ⟨i,a⟩ ⟨j,b⟩;simp only[Matrix.of_apply,MAD,MDA]
  by_cases h1:i=j
  .
   subst h1
   rw[if_pos rfl,Pi.algebraMap_apply,MAD,MDA]
   by_cases h2:a=b <;> simp[h2]
  . simp[h1]
def Jf (K A B C D:Type*)[CommSemiring K][Semiring A][Semiring B][Semiring C][Semiring D][Alg K A][Alg K B][Alg K C][Alg K D]:((A⊗[K]B)⊗[K](C⊗[K]D))≃ₐ[K]((A⊗[K]C)⊗[K](B⊗[K]D)) :=
 (Algebra.TensorProduct.assoc K K K A B (C⊗[K]D)).trans <|
  (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.assoc K K K B C D).symm).trans <|
  (Algebra.TensorProduct.congr AlgEquiv.refl
   (Algebra.TensorProduct.congr (Algebra.TensorProduct.comm K B C) AlgEquiv.refl)).trans <|
  (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.assoc K K K C B D)).trans
   (Algebra.TensorProduct.assoc K K K A C (B⊗[K]D)).symm
def Jg (K A:Type*)[Fld K][Ring A][Alg K A](n:ℕ):(A⊗[K]Mat (Fin n) (Fin n) K)≃ₐ[K]Mat (Fin n) (Fin n) A:=by
 let h0:A→ₐ[K]Mat (Fin n) (Fin n) A :=
  {
   toFun:=fun a=>Matrix.diagonal (fun _=>a)
   map_one':=by ext i j;simp[MDA,Matrix.one_apply]
   map_mul':=fun a1 a2=>by ext i j;simp[MDA]
   map_zero':=by ext i j;simp[MDA]
   map_add':=fun a1 a2=>by
    ext i j;simp only[MDA,Matrix.add_apply];split_ifs <;> simp
   commutes':=fun c=>by ext i j;simp[MAD,MDA] }
 let h1:Mat (Fin n) (Fin n) K→ₐ[K]Mat (Fin n) (Fin n) A :=
  {
   toFun:=fun M=>M.map (AM K A)
   map_one':=by ext i j;simp[Matrix.one_apply]
   map_mul':=fun M1 M2=>by
    ext i j;simp[MMA,map_sum,map_mul]
   map_zero':=by ext i j;simp
   map_add':=fun M1 M2=>by ext i j;simp
   commutes':=fun c=>by
    ext i j;simp[MAD,MDA]
    split_ifs <;> simp }
 let h2:(A⊗[K]Mat (Fin n) (Fin n) K)→ₐ[K]Mat (Fin n) (Fin n) A:=TPF h0 h1 (fun a M=>by
   ext i j
   simp[h0,h1,Matrix.diagonal_mul,Matrix.mul_diagonal,ACM])
 have h3 : ∀ (a:A) (M:Mat (Fin n) (Fin n) K),h2 (a⊗ₜ[K]M)=h0 a*h1 M:=fun _ _=>rfl
 let h4:Mat (Fin n) (Fin n) A->(A⊗[K]Mat (Fin n) (Fin n) K):=fun M => ∑ i:Fin n,∑ j:Fin n,M i j⊗ₜ[K]Matrix.single i j (1:K)
 have h5 : ∀ M:Mat (Fin n) (Fin n) A,h2 (h4 M)=M:=by
  intro M;ext r c;simp only[h4,map_sum,Matrix.sum_apply,h3];rw[FSS r]
  .
   rw[FSS c]
   . simp[h0,h1,Matrix.diagonal_mul,Matrix.single]
   . intro j _ hj;simp[h0,h1,Matrix.diagonal_mul,Matrix.single,hj]
   . intro hc;exact absurd (FMU _) hc
  .
   intro i _ hi
   refine FSZ fun j _ => ?_
   simp[h0,h1,Matrix.diagonal_mul,Matrix.single,hi]
  . intro hr;exact absurd (FMU _) hr
 have h6 : ∀ t:A⊗[K]Mat (Fin n) (Fin n) K,h4 (h2 t)=t:=by
  intro t
  induction t using TPI with
  | zero=>simp[h4]
  | tmul a M =>
   have hM:M = ∑ i:Fin n,∑ j:Fin n,M i j•Matrix.single i j (1:K):=by
    ext r c;simp only[Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul];rw[FSS r]
    .
     rw[FSS c]
     . simp[Matrix.single]
     . intro j _ hj;simp[Matrix.single,hj]
     . intro hc;exact absurd (FMU _) hc
    .
     intro i _ hi
     refine FSZ fun j _ => ?_
     simp[Matrix.single,hi]
    . intro hr;exact absurd (FMU _) hr
   conv_rhs=>rw[hM,TensorProduct.tmul_sum]
   simp only[h4,h3]
   refine FSC rfl fun i _ => ?_
   rw[TensorProduct.tmul_sum]
   refine FSC rfl fun j _ => ?_
   simp only[h0,h1,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.diagonal_mul,Matrix.map_apply];rw[<-ACM,<-ASD,TPS]
  | add t1 t2 ih₁ ih₂ =>
   have h7 : ∀ M1 M2:Mat (Fin n) (Fin n) A,h4 (M1+M2)=h4 M1+h4 M2:=by intro M1 M2;simp only[h4,Matrix.add_apply,TPAT,FSA]
   rw[map_add,h7,ih₁,ih₂]
 exact AEB h2 ⟨Function.LeftInverse.injective h6,Function.RightInverse.surjective h5⟩
lemma Jh (K A B C:Type*)[Fld K][Ring A][Alg K A][ISR A][AIC K A][FDi K A][Ring B][Alg K B][ISR B][AIC K B][FDi K B][Ring C][Alg K C][Nontrivial C][FDi K C](f:A→ₐ[K]C) (g:B→ₐ[K]C) (hcomm : ∀ a b,f a*g b=g b*f a) (hdim:MFR K C=MFR K A*MFR K B):Nonempty ((A⊗[K]B)≃ₐ[K]C):=by
 let h0:(A⊗[K]B)→ₐ[K]C:=TPF f g (fun a b=>hcomm a b);have : ISR (A⊗[K]B):=isSimpleRing_tensorProduct K A B;have h1:FINJ h0:=h0.toRingHom.injective
 have h2:MFR K (A⊗[K]B)=MFR K C:=by rw[Module.finrank_tensorProduct,hdim]
 have h3:FSUR h0:=(BIJF (f:=h0.toLinearMap) h2).mp h1;exact ⟨AEB h0 ⟨h1,h3⟩⟩
lemma Ji (K A:Type*)[Fld K][Ring A][Alg K A][ISR A][AIC K A][FDi K A]:Nonempty ((A⊗[K]Aᵐᵒᵖ)≃ₐ[K]Mat (Fin (MFR K A)) (Fin (MFR K A)) K):=by
 let f:A→ₐ[K]Module.End K A :=
  {
   toFun:=fun a=>LinearMap.mulLeft K a
   map_one':=by ext x;simp
   map_mul':=fun a1 a2=>by ext x;simp
   map_zero':=by ext x;simp
   map_add':=fun a1 a2=>by ext x;simp[add_mul]
   commutes':=fun c=>by ext x;simp[ASD] }
 let g:Aᵐᵒᵖ→ₐ[K]Module.End K A :=
  {
   toFun:=fun b=>LinearMap.mulRight K b.unop
   map_one':=by ext x;simp
   map_mul':=fun b1 b2=>by ext x;simp[mul_assoc]
   map_zero':=by ext x;simp
   map_add':=fun b1 b2=>by ext x;simp[mul_add]
   commutes':=fun c=>by ext x;simp[ASD,ACM] }
 have h0 : ∀ (a:A) (b:Aᵐᵒᵖ),f a*g b=g b*f a:=by intro a b;ext x;exact (mul_assoc a x b.unop).symm
 have : Nontrivial (Module.End K A):=by
  refine ⟨⟨1,0,fun h10 => ?_⟩⟩
  have:=LinearMap.congr_fun h10 (1:A);simp at this
 let bA:=MFB K A
 have h1:MFR K (Module.End K A)=MFR K A*MFR K Aᵐᵒᵖ := by rw[(LinearMap.toMatrixAlgEquiv bA).toLinearEquiv.finrank_eq,Module.finrank_matrix,Fintype.card_fin,MFS,mul_one,(MulOpposite.opLinearEquiv K (M:=A)).finrank_eq]
 obtain ⟨e⟩:=Jh K A Aᵐᵒᵖ (Module.End K A) f g h0 h1;exact ⟨e.trans (LinearMap.toMatrixAlgEquiv bA)⟩
def BrauerEquiv (K:Type)[Fld K](A B:Type)[Ring A][Ring B][Alg K A][Alg K B]:Prop :=
 ∃ r s:ℕ,0<r∧0<s∧Nonempty (Mat (Fin r) (Fin r) A≃ₐ[K]Mat (Fin s) (Fin s) B)
open Palgebra.Mod3 renaming BrauerEquiv → BE
lemma BrauerEquiv.refl (K A:Type)[Fld K][Ring A][Alg K A]:BE K A A :=
 ⟨1,1,Nat.one_pos,Nat.one_pos,⟨AlgEquiv.refl⟩⟩
lemma BrauerEquiv.symm {K A B:Type}[Fld K][Ring A][Ring B][Alg K A][Alg K B](h:BE K A B):BE K B A:=by obtain ⟨r,s,hr,hs,⟨e⟩⟩:=h;exact ⟨s,r,hs,hr,⟨e.symm⟩⟩
lemma BrauerEquiv.trans {K A B C:Type}[Fld K][Ring A][Ring B][Ring C][Alg K A][Alg K B][Alg K C](hAB:BE K A B) (hBC:BE K B C):BE K A C:=by
 obtain ⟨r,s,hr,hs,⟨e1⟩⟩:=hAB;obtain ⟨u,v,hu,hv,⟨e2⟩⟩:=hBC
 refine ⟨u*r,s*v,Nat.mul_pos hu hr,Nat.mul_pos hs hv,⟨?_⟩⟩
 exact (Matrix.reindexAlgEquiv K A finProdFinEquiv).symm.trans <| (Je (Fin u) (Fin r) K A).symm.trans <| (e1.mapMatrix (m:=Fin u)).trans <| (Je (Fin u) (Fin s) K B).trans <| (Matrix.reindexAlgEquiv K B (Equiv.prodComm (Fin u) (Fin s))).trans <| (Je (Fin s) (Fin u) K B).symm.trans <| (e2.mapMatrix (m:=Fin s)).trans <| (Je (Fin s) (Fin v) K C).trans <| Matrix.reindexAlgEquiv K C finProdFinEquiv
lemma BrauerEquiv.of_algEquiv {K A B:Type}[Fld K][Ring A][Ring B][Alg K A][Alg K B](h:Nonempty (A≃ₐ[K]B)):BE K A B:=by obtain ⟨e⟩:=h;exact ⟨1,1,Nat.one_pos,Nat.one_pos,⟨e.mapMatrix⟩⟩
open BrauerEquiv renaming of_algEquiv → BEO
lemma BrauerEquiv.matrix_left (K A:Type)[Fld K][Ring A][Alg K A](n:ℕ) (hn:0<n):BE K (Mat (Fin n) (Fin n) A) A:=by
 refine ⟨1,n,Nat.one_pos,hn,⟨?_⟩⟩
 let e1:Fin 1 × Fin n ≃ Fin n :=
  {
   toFun:=fun p=>p.2
   invFun:=fun i=>(0,i)
   left_inv:=fun ⟨i,j⟩=>Prod.ext (Subsingleton.elim _ _) rfl
   right_inv:=fun _=>rfl }
 exact (Je (Fin 1) (Fin n) K A).trans (Matrix.reindexAlgEquiv K A e1)
open BrauerEquiv renaming matrix_left → BEM
lemma BrauerEquiv.tensor_matrix_right (K A:Type)[Fld K][Ring A][Alg K A](n:ℕ) (hn:0<n):BE K (A⊗[K]Mat (Fin n) (Fin n) K) A :=
 (BEO ⟨Jg K A n⟩).trans (BEM K A n hn)
lemma BrauerEquiv.tensor_congr {K A1 B1 A2 B2:Type}[Fld K][Ring A1][Ring B1][Ring A2][Ring B2][Alg K A1][Alg K B1][Alg K A2][Alg K B2](h1:BE K A1 B1) (h2:BE K A2 B2):BE K (A1⊗[K]A2) (B1⊗[K]B2):=by
 obtain ⟨r1,s1,hr₁,hs₁,⟨e1⟩⟩:=h1;obtain ⟨r2,s2,hr₂,hs₂,⟨e2⟩⟩:=h2
 have hL:Nonempty (Mat (Fin (r1*r2)) (Fin (r1*r2)) (A1⊗[K]A2)≃ₐ[K]Mat (Fin r1) (Fin r1) A1⊗[K]Mat (Fin r2) (Fin r2) A2):=by
  let h0:=Jg K A1 r1;let h3:=Jg K A2 r2;let h4:Mat (Fin r1) (Fin r1) K⊗[K]Mat (Fin r2) (Fin r2) K≃ₐ[K]Mat (Fin (r1*r2)) (Fin (r1*r2)) K:=(Jg K (Mat (Fin r1) (Fin r1) K) r2).trans <| (Je (Fin r2) (Fin r1) K K).trans <| (Matrix.reindexAlgEquiv K K (Equiv.prodComm (Fin r2) (Fin r1))).trans <| Matrix.reindexAlgEquiv K K finProdFinEquiv;let h5:(A1⊗[K]A2)⊗[K]Mat (Fin (r1*r2)) (Fin (r1*r2)) K≃ₐ[K](A1⊗[K]Mat (Fin r1) (Fin r1) K)⊗[K](A2⊗[K]Mat (Fin r2) (Fin r2) K):=(Algebra.TensorProduct.congr AlgEquiv.refl h4.symm).trans (Jf K A1 A2 (Mat (Fin r1) (Fin r1) K) (Mat (Fin r2) (Fin r2) K))
  exact ⟨(Jg K (A1⊗[K]A2) (r1*r2)).symm.trans <| h5.trans (Algebra.TensorProduct.congr h0 h3)⟩
 have hR:Nonempty (Mat (Fin s1) (Fin s1) B1⊗[K]Mat (Fin s2) (Fin s2) B2≃ₐ[K]Mat (Fin (s1*s2)) (Fin (s1*s2)) (B1⊗[K]B2)):=by
  let h0:=Jg K B1 s1;let h3:=Jg K B2 s2;let h4:Mat (Fin s1) (Fin s1) K⊗[K]Mat (Fin s2) (Fin s2) K≃ₐ[K]Mat (Fin (s1*s2)) (Fin (s1*s2)) K:=(Jg K (Mat (Fin s1) (Fin s1) K) s2).trans <| (Je (Fin s2) (Fin s1) K K).trans <| (Matrix.reindexAlgEquiv K K (Equiv.prodComm (Fin s2) (Fin s1))).trans <| Matrix.reindexAlgEquiv K K finProdFinEquiv;let h5:(B1⊗[K]Mat (Fin s1) (Fin s1) K)⊗[K](B2⊗[K]Mat (Fin s2) (Fin s2) K)≃ₐ[K](B1⊗[K]B2)⊗[K]Mat (Fin (s1*s2)) (Fin (s1*s2)) K:=(Jf K B1 (Mat (Fin s1) (Fin s1) K) B2 (Mat (Fin s2) (Fin s2) K)).trans (Algebra.TensorProduct.congr AlgEquiv.refl h4)
  exact ⟨(Algebra.TensorProduct.congr h0.symm h3.symm).trans <| h5.trans (Jg K (B1⊗[K]B2) (s1*s2))⟩
 obtain ⟨eL⟩:=hL;obtain ⟨eR⟩:=hR;exact ⟨r1*r2,s1*s2,Nat.mul_pos hr₁ hr₂,Nat.mul_pos hs₁ hs₂,⟨eL.trans ((Algebra.TensorProduct.congr e1 e2).trans eR)⟩⟩
open BrauerEquiv renaming tensor_congr → BET
def Jj (K F A:Type*)[Fld K][Fld F][Alg K F][Ring A][Alg K A](r:ℕ):(F⊗[K]Mat (Fin r) (Fin r) A)≃ₐ[F]Mat (Fin r) (Fin r) (F⊗[K]A):=by
 let h0:Mat (Fin r) (Fin r) A→ₐ[K]Mat (Fin r) (Fin r) (F⊗[K]A) :=
  {
   toFun:=fun M=>M.map (fun a=>(1:F)⊗ₜ[K]a)
   map_one':=by
    ext i j;simp only[Matrix.map_apply,Matrix.one_apply]
    split_ifs
    . rfl
    . exact TPTZ _ _
   map_mul':=fun M1 M2=>by
    ext i j;simp only[Matrix.map_apply,MMA];rw[TensorProduct.tmul_sum]
    refine FSC rfl fun k _ => ?_
    rw[TMT,one_mul]
   map_zero':=by ext i j;simp
   map_add':=fun M1 M2=>by ext i j;simp[TPTA]
   commutes':=fun c=>by
    ext i j;simp only[Matrix.map_apply,MAD,MDA]
    split_ifs
    .
     change (1:F)⊗ₜ[K]AM K A c=AM F (F⊗[K]A) (AM K F c)
     rw[TPA,Algebra.algebraMap_self,RHI,ASM,ASM,TPTS,TPS']
    . simp }
 let h3:(F⊗[K]Mat (Fin r) (Fin r) A)→ₐ[F]Mat (Fin r) (Fin r) (F⊗[K]A):=TPF (AID F _) h0 (fun f M=>by
   ext i j
   simp[h0,MAD,Matrix.diagonal_mul,Matrix.mul_diagonal,TPA,TMT])
 have h4 : ∀ (f:F) (M:Mat (Fin r) (Fin r) A),h3 (f⊗ₜ[K]M)=AM F _ f*h0 M:=fun _ _=>rfl
 let singleLM (i j:Fin r):A→ₗ[K]Mat (Fin r) (Fin r) A :=
  {
   toFun:=Matrix.single i j
   map_add':=fun a1 a2=>by
    ext a b;simp only[Matrix.single,Matrix.of_apply,Matrix.add_apply];split_ifs <;> simp
   map_smul':=fun c a=>by ext a' b';simp[Matrix.single] }
 let h5:Mat (Fin r) (Fin r) (F⊗[K]A)->(F⊗[K]Mat (Fin r) (Fin r) A):=fun M => ∑ i:Fin r,∑ j:Fin r,TensorProduct.map LinearMap.id (singleLM i j) (M i j)
 have h6 : ∀ M:Mat (Fin r) (Fin r) (F⊗[K]A),h3 (h5 M)=M:=by
  intro M;ext a b;simp only[h5,map_sum,Matrix.sum_apply]
  have h7 : ∀ (i j:Fin r) (t:F⊗[K]A),h3 (TensorProduct.map LinearMap.id (singleLM i j) t) a b=if a=i∧b=j then t else 0:=by
   intro i j t
   induction t using TPI with
   | zero=>simp
   | tmul f x =>
    rw[TensorProduct.map_tmul,LinearMap.id_apply];change (h3 (f⊗ₜ[K]Matrix.single i j x)) a b=_;rw[h4,MAD,Matrix.diagonal_mul];simp only[h0,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.map_apply,Matrix.single,Matrix.of_apply]
    by_cases h:i=a∧j=b
    .
     rw[if_pos h,if_pos ⟨h.1.symm,h.2.symm⟩,Pi.algebraMap_apply,
      TPA,Algebra.algebraMap_self,RHI,
      TMT,mul_one,one_mul]
    .
     have h' : ¬ (a=i∧b=j):=fun ⟨h1,h2⟩=>h ⟨h1.symm,h2.symm⟩
     rw[if_neg h,if_neg h',TPTZ,mul_zero]
   | add t1 t2 ih₁ ih₂ =>
    rw[map_add,map_add,Matrix.add_apply,ih₁,ih₂]
    split_ifs <;> simp
  simp_rw[h7];rw[FSS a]
  .
   rw[FSS b]
   . simp
   . intro j _ hj;rw[if_neg (fun h=>hj h.2.symm)]
   . intro hb;exact absurd (FMU _) hb
  .
   intro i _ hi
   refine FSZ fun j _ => ?_
   rw[if_neg (fun h=>hi h.1.symm)]
  . intro ha;exact absurd (FMU _) ha
 have h8 : ∀ t:F⊗[K]Mat (Fin r) (Fin r) A,h5 (h3 t)=t:=by
  intro t
  induction t using TPI with
  | zero=>simp[h5]
  | tmul f M =>
   have hM:M = ∑ i:Fin r,∑ j:Fin r,Matrix.single i j (M i j):=by
    ext a b;simp only[Matrix.sum_apply,Matrix.single,Matrix.of_apply];rw[FSS a]
    .
     rw[FSS b]
     . simp
     . intro j _ hj;rw[if_neg (fun h=>hj h.2)]
     . intro hb;exact absurd (FMU _) hb
    .
     intro i _ hi
     refine FSZ fun j _ => ?_
     rw[if_neg (fun h=>hi h.1)]
    . intro ha;exact absurd (FMU _) ha
   conv_rhs=>rw[hM,TensorProduct.tmul_sum]
   simp only[h5]
   refine FSC rfl fun i _ => ?_
   rw[TensorProduct.tmul_sum]
   refine FSC rfl fun j _ => ?_
   have h9:h3 (f⊗ₜ[K]M) i j=f⊗ₜ[K]M i j:=by rw[h4,MAD,Matrix.diagonal_mul];simp only[h0,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.map_apply,Pi.algebraMap_apply,TPA,Algebra.algebraMap_self,RHI,TMT,mul_one,one_mul]
   rw[h9,TensorProduct.map_tmul];rfl
  | add t1 t2 ih₁ ih₂ =>
   have hc : ∀ M1 M2:Mat (Fin r) (Fin r) (F⊗[K]A),h5 (M1+M2)=h5 M1+h5 M2:=by intro M1 M2;simp only[h5,Matrix.add_apply,map_add,FSA]
   rw[map_add,hc,ih₁,ih₂]
 exact AEB h3 ⟨Function.LeftInverse.injective h8,Function.RightInverse.surjective h6⟩
lemma BrauerEquiv.baseChange {K A B:Type}(F:Type)[Fld K][Fld F][Alg K F][Ring A][Ring B][Alg K A][Alg K B](h:BE K A B):BE F (F⊗[K]A) (F⊗[K]B):=by
 obtain ⟨r,s,hr,hs,⟨e⟩⟩:=h
 refine ⟨r,s,hr,hs,⟨?_⟩⟩
 exact (Jj K F A r).symm.trans <| (Algebra.TensorProduct.congr (AlgEquiv.refl:F≃ₐ[F]F) e).trans (Jj K F B s)
open BrauerEquiv renaming baseChange → BEB
lemma BrauerEquiv.tensor_one_right (K A:Type)[Fld K][Ring A][Alg K A]:BE K (A⊗[K]K) A :=
 BEO ⟨Algebra.TensorProduct.rid K K A⟩
open BrauerEquiv renaming tensor_one_right → BE1
lemma BrauerEquiv.tensor_assoc (K A B C:Type)[Fld K][Ring A][Ring B][Ring C][Alg K A][Alg K B][Alg K C]:BE K ((A⊗[K]B)⊗[K]C) (A⊗[K](B⊗[K]C)) :=
 BEO ⟨Algebra.TensorProduct.assoc K K K A B C⟩
lemma BrauerEquiv.cancel_right {K A B C:Type}[Fld K][Ring A][Ring B][Ring C][Alg K A][Alg K B][Alg K C][ISR C][AIC K C][FDi K C](h:BE K (A⊗[K]C) (B⊗[K]C)):BE K A B:=by obtain ⟨eC⟩:=Ji K C;have h0:0<MFR K C:=Module.finrank_pos;have h1:BE K ((A⊗[K]C)⊗[K]Cᵐᵒᵖ) A:=(BrauerEquiv.tensor_assoc K A C Cᵐᵒᵖ).trans <| (BET (BrauerEquiv.refl K A) (BEO ⟨eC⟩)).trans (BrauerEquiv.tensor_matrix_right K A (MFR K C) h0);have h2:BE K ((B⊗[K]C)⊗[K]Cᵐᵒᵖ) B:=(BrauerEquiv.tensor_assoc K B C Cᵐᵒᵖ).trans <| (BET (BrauerEquiv.refl K B) (BEO ⟨eC⟩)).trans (BrauerEquiv.tensor_matrix_right K B (MFR K C) h0);exact h1.symm.trans ((BET h (BrauerEquiv.refl K Cᵐᵒᵖ)).trans h2)
lemma BrauerEquiv.split_algEquiv_matrix {K A:Type}[Fld K][Ring A][Alg K A][ISR A][AIC K A][FDi K A](h:BE K A K) : ∃ d:ℕ,0<d∧Nonempty (A≃ₐ[K]Mat (Fin d) (Fin d) K):=by
 obtain ⟨r,s,hr,hs,⟨eM⟩⟩:=h;have : IsArtinianRing A:=IsArtinianRing.of_finite K A;obtain ⟨n,hn,D,hD_div,hD_alg,hD_fin,⟨eWA⟩⟩:=IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A;let : DivisionRing D:=hD_div;let : Alg K D:=hD_alg;let : FDi K D:=hD_fin;have h0:0<n:=Nat.pos_of_ne_zero hn.out;let h3:Mat (Fin (r*n)) (Fin (r*n)) D≃ₐ[K]Mat (Fin s) (Fin s) K:=(Matrix.reindexAlgEquiv K D finProdFinEquiv).symm.trans <| (Je (Fin r) (Fin n) K D).symm.trans <| (eWA.symm.mapMatrix (m:=Fin r)).trans eM
 have h4:(r*n)^2*MFR K D=s^2:=by have h1:=h3.toLinearEquiv.finrank_eq;rw[Module.finrank_matrix,Module.finrank_matrix,Fintype.card_fin,Fintype.card_fin,MFS,mul_one] at h1;simpa[sq,mul_assoc] using h1
 let M1:=Fin (r*n)->D;let M2:=Fin s->K
 have h5 : ∀ N:Submodule (Mat (Fin (r*n)) (Fin (r*n)) D) M1,N = ⊥∨N = ⊤ := by
  intro N
  by_cases hN:N = ⊥
  . left;exact hN
  .
   right
   obtain ⟨v,hvN,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN
   have h6 : ∃ j:Fin (r*n),v j≠0:=by by_contra hall;push Not at hall;exact hv0 (funext hall)
   obtain ⟨j,hj⟩:=h6;rw[eq_top_iff];intro w _
   let M:Mat (Fin (r*n)) (Fin (r*n)) D:=fun i k=>if k=j then w i*(v j)⁻¹ else 0
   have h7:Matrix.mulVec M v=w:=by
    ext i;simp only[Matrix.mulVec,dotProduct,M];rw[FSS j]
    . rw[if_pos rfl,mul_assoc,inv_mul_cancel₀ hj,mul_one]
    . intro k _ hk;rw[if_neg hk,zero_mul]
    . intro hj';exact absurd (FMU _) hj'
   have h8:M•v∈N:=N.smul_mem M hvN;rwa[show M•v=Matrix.mulVec M v from rfl,h7] at h8
 have h9 : ∀ N:Submodule (Mat (Fin s) (Fin s) K) M2,N = ⊥∨N = ⊤ := by
  intro N
  by_cases hN:N = ⊥
  . left;exact hN
  .
   right
   obtain ⟨v,hvN,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN
   have h6 : ∃ j:Fin s,v j≠0:=by by_contra hall;push Not at hall;exact hv0 (funext hall)
   obtain ⟨j,hj⟩:=h6;rw[eq_top_iff];intro w _
   let M:Mat (Fin s) (Fin s) K:=fun i k=>if k=j then w i*(v j)⁻¹ else 0
   have h7:Matrix.mulVec M v=w:=by
    ext i;simp only[Matrix.mulVec,dotProduct,M];rw[FSS j]
    . rw[if_pos rfl,mul_assoc,inv_mul_cancel₀ hj,mul_one]
    . intro k _ hk;rw[if_neg hk,zero_mul]
    . intro hj';exact absurd (FMU _) hj'
   have h8:M•v∈N:=N.smul_mem M hvN;rwa[show M•v=Matrix.mulVec M v from rfl,h7] at h8
 let : Module (Mat (Fin (r*n)) (Fin (r*n)) D) M2:=Module.compHom M2 h3.toRingHom
 have ha : ∀ N:Submodule (Mat (Fin (r*n)) (Fin (r*n)) D) M2,N = ⊥∨N = ⊤ := by
  intro N;let N':Submodule (Mat (Fin s) (Fin s) K) M2 :=
   {
    carrier:=N.carrier
    add_mem':=N.add_mem'
    zero_mem':=N.zero_mem'
    smul_mem':=fun M x hx=>by
     have:=N.smul_mem (h3.symm M) hx;change h3 (h3.symm M)•x∈N at this
     rwa[AEAS] at this }
  rcases h9 N' with hbot | htop
  . left;ext x;exact SetLike.ext_iff.mp hbot x
  . right;ext x;exact SetLike.ext_iff.mp htop x
 obtain ⟨iso⟩ : Nonempty (M1≃ₗ[Mat (Fin (r*n)) (Fin (r*n)) D]M2):=by
  have hb : ∃ f:M1→ₗ[Mat (Fin (r*n)) (Fin (r*n)) D]M2,f≠0:=by
   let g:Mat (Fin (r*n)) (Fin (r*n)) D→ₗ[Mat (Fin (r*n)) (Fin (r*n)) D]M2:=LinearMap.toSpanSingleton _ M2 (fun _=>(1:K))
   have hc:g≠0:=by intro h;have h1:g 1 ⟨0,hs⟩=(0:Fin s->K) ⟨0,hs⟩:=congr_fun (LinearMap.congr_fun h 1) ⟨0,hs⟩;simp only[g,LinearMap.toSpanSingleton_apply,one_smul,Pi.zero_apply] at h1;exact one_ne_zero h1
   let hd:Fin (r*n)->(M1→ₗ[Mat (Fin (r*n)) (Fin (r*n)) D]Mat (Fin (r*n)) (Fin (r*n)) D):=fun j =>
     {
      toFun:=fun v=>Matrix.of fun i k=>if k=j then v i else 0
      map_add':=fun v1 v2=>by
       ext i k;change (if k=j then v1 i+v2 i else 0)=(if k=j then v1 i else 0)+(if k=j then v2 i else 0)
       split_ifs <;> simp
      map_smul':=fun M v=>by
       ext i k;change (if k=j then (Matrix.mulVec M v) i else 0) = ∑ l,M i l*(if k=j then v l else 0)
       split_ifs with h
       . rfl
       . simp }
   by_contra hnone
   push Not at hnone;apply hc;apply LinearMap.ext;intro M
   have he:M = ∑ j:Fin (r*n),hd j (fun i=>M i j):=by
    ext i k;rw[Matrix.sum_apply];rw[FSS k]
    .
     change M i k=if k=k then M i k else 0
     rw[if_pos rfl]
    .
     intro j _ hj
     change (if k=j then M i j else 0)=0;rw[if_neg (Ne.symm hj)]
    . intro hk;exact absurd (FMU _) hk
   rw[he,map_sum]
   refine FSZ fun j _ => ?_
   have hf:g.comp (hd j)=0:=hnone (g.comp (hd j));exact LinearMap.congr_fun hf _
  obtain ⟨f,hf0⟩:=hb
  have hg:FINJ f:=by
   rw[<-LinearMap.ker_eq_bot]
   exact (h5 (LKR f)).resolve_right fun htop=>hf0 (LinearMap.ext fun x=>LMK.mp (htop.symm ▸ Submodule.mem_top))
  have hh:FSUR f:=by
   rw[<-LinearMap.range_eq_top]
   exact (ha (LRG f)).resolve_left fun hbot=>hf0 (LinearMap.ext fun x=>(Submodule.mem_bot _).mp (hbot ▸ LinearMap.mem_range_self f x))
  exact ⟨LEB f ⟨hg,hh⟩⟩
 let hi:M1≃ₗ[K]M2 :=
  {
   toFun:=iso
   invFun:=iso.symm
   left_inv:=iso.left_inv
   right_inv:=iso.right_inv
   map_add':=iso.map_add
   map_smul':=fun c v=>by
    have h1:c•v=AM K (Mat (Fin (r*n)) (Fin (r*n)) D) c•v:=by ext i;change c•v i=(Matrix.mulVec (Matrix.diagonal (fun _=>AM K D c)) v) i;simp[Matrix.mulVec_diagonal,ASD]
    have h2:c•iso v=AM K (Mat (Fin (r*n)) (Fin (r*n)) D) c•iso v:=by ext i;change c*iso v i=(Matrix.mulVec (h3 (AM K _ c)) (iso v)) i;rw[h3.commutes,MAD,Matrix.mulVec_diagonal];rfl
    change iso (c•v)=c•iso v
    rw[h1,h2,iso.map_smul] }
 have hl:r*n*MFR K D=s:=by have h1:=hi.finrank_eq;rw[Module.finrank_pi_fintype,Module.finrank_pi_fintype] at h1;simpa[Fintype.card_fin,MFS] using h1
 have hm:MFR K D=1:=by
  have ho:(r*n)^2*(MFR K D)^2=(r*n)^2*MFR K D:=by
   calc
    (r*n)^2*(MFR K D)^2=(r*n*MFR K D)^2:=by ring
    _=s^2:=by rw[hl]
    _=(r*n)^2*MFR K D:=h4.symm
  have hp:0<(r*n)^2*MFR K D:=Nat.mul_pos (pow_pos (Nat.mul_pos hr h0) 2) Module.finrank_pos
  have h2:(r*n)^2*MFR K D*MFR K D=(r*n)^2*MFR K D*1:=by linarith [ho]
  exact NMLq hp h2
 have hq:FBIJ (AID K D):=by
  have hg:FINJ (AID K D):=(AM K D).injective
  have ht:MFR K K=MFR K D:=by rw[MFS,hm]
  have hh:FSUR (AID K D):=(BIJF (f:=(AID K D).toLinearMap) ht).mp hg;exact ⟨hg,hh⟩
 let hu:D≃ₐ[K]K:=(AEB (AID K D) hq).symm;exact ⟨n,h0,⟨eWA.trans hu.mapMatrix⟩⟩
lemma cyclicPAlg_add_left (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w1 w2:TW p m K) (b:Kˣ):BE K (CP p m K w1 b⊗[K]CP p m K w2 b) (CP p m K (w1+w2) b):=by
 have : Nontrivial (AW p m K w1⊗[K]AW p m K w2):=by
  have h0:0<MFR K (AW p m K w1⊗[K]AW p m K w2):=by rw[Module.finrank_tensorProduct,Qn,Qn];exact Nat.mul_pos (pow_pos (FOT:p.Prime).pos m) (pow_pos (FOT:p.Prime).pos m)
  exact Module.nontrivial_of_finrank_pos h0
 have : ChP (AW p m K w1⊗[K]AW p m K w2) p:=charP_of_injective_algebraMap (AM K (AW p m K w1⊗[K]AW p m K w2)).injective p;let h3:(AW p m K w1⊗[K]AW p m K w2)→ₐ[K](CP p m K w1 b⊗[K]CP p m K w2 b):=Algebra.TensorProduct.map (jw p m K w1 b) (jw p m K w2 b);let h4:TW p m (AW p m K w1⊗[K]AW p m K w2):=WM p m (TPL:AW p m K w1→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom (Qe p m K w1);let h5:TW p m (AW p m K w1⊗[K]AW p m K w2):=WM p m (TPR:AW p m K w2→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom (Qe p m K w2)
 have h6:WF p m (AW p m K w1⊗[K]AW p m K w2) (h4+h5)-(h4+h5)=WM p m (AM K (AW p m K w1⊗[K]AW p m K w2)) (w1+w2):=by
  rw[map_add,add_sub_add_comm,map_add];congr 1
  .
   rw[<-q6,<-map_sub,Qq,<-q2]
   rfl
  .
   rw[<-q6,<-map_sub,Qq,<-q2]
   congr 1;ext c;simp
 let h7:AW p m K (w1+w2)→ₐ[K](AW p m K w1⊗[K]AW p m K w2):=Qs p (h4+h5) h6;let h8:AW p m K (w1+w2)→ₐ[K](CP p m K w1 b⊗[K]CP p m K w2 b):=h3.comp h7;let h9:CP p m K w1 b⊗[K]CP p m K w2 b:=jy p m K w1 b⊗ₜ[K]1;let ha:(AW p m K w1⊗[K]AW p m K w2)→ₐ[K](AW p m K w1⊗[K]AW p m K w2):=Algebra.TensorProduct.map (Qv p m K w1).toAlgHom (AHI K (AW p m K w2))
 have hb : ∀ t:AW p m K w1⊗[K]AW p m K w2,h9*h3 t=h3 (ha t)*h9:=by
  intro t
  induction t using TPI with
  | zero=>simp
  | tmul a1 a2=>change (jy p m K w1 b⊗ₜ[K](1:CP p m K w2 b))*(jw p m K w1 b a1⊗ₜ[K]jw p m K w2 b a2)=(jw p m K w1 b (Qv p m K w1 a1)⊗ₜ[K]jw p m K w2 b a2)*(jy p m K w1 b⊗ₜ[K]1);rw[TMT,TMT,one_mul,mul_one,J1]
  | add t1 t2 ih₁ ih₂ => simp only[map_add,mul_add,add_mul,ih₁,ih₂]
 have hd:ha.comp h7=h7.comp (Qv p m K (w1+w2)).toAlgHom:=by
  apply Qu p;have he:(ha.comp h7).toRingHom=ha.toRingHom.comp h7.toRingHom:=rfl;have hf:(h7.comp (Qv p m K (w1+w2)).toAlgHom).toRingHom=h7.toRingHom.comp (Qv p m K (w1+w2)).toRingHom:=rfl;rw[he,hf,q2,q2,Qt,Qw,map_add,map_add,map_one,Qt]
  have h1:WM p m ha.toRingHom h4=h4+1:=by
   simp only[h4,<-q2]
   have hg:ha.toRingHom.comp (TPL:AW p m K w1→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom=(TPL:AW p m K w1→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom.comp (Qv p m K w1).toRingHom:=by ext e;rfl
   rw[hg,q2,Qw,map_add,map_one]
  have h2:WM p m ha.toRingHom h5=h5:=by
   simp only[h5,<-q2]
   have hg:ha.toRingHom.comp (TPR:AW p m K w2→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom=(TPR:AW p m K w2→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom:=by ext e;change (Qv p m K w1 1)⊗ₜ[K]e=(1:AW p m K w1)⊗ₜ[K]e;rw[map_one]
   rw[hg]
  rw[h1,h2];abel
 have hh : ∀ e,h9*h8 e=h8 (Qv p m K (w1+w2) e)*h9:=by intro e;change h9*h3 (h7 e)=h3 (h7 (Qv p m K (w1+w2) e))*h9;rw[hb];have:=congr_arg (fun f=>f e) hd;exact congr_arg (fun t=>h3 t*h9) this
 have hi:h9^(p^m)=AM K (CP p m K w1 b⊗[K]CP p m K w2 b) (b:K):=by
  have hz : ∀ n:ℕ,h9^n=(jy p m K w1 b^n)⊗ₜ[K](1:CP p m K w2 b):=by
   intro n
   induction n with
   | zero=>rfl
   | succ n ih=>rw[pow_succ,pow_succ,ih];change ((jy p m K w1 b^n)⊗ₜ[K](1:CP p m K w2 b))*(jy p m K w1 b⊗ₜ[K]1)=_;rw[TMT,mul_one]
  rw[hz,J3];rfl
 let f:CP p m K (w1+w2) b→ₐ[K](CP p m K w1 b⊗[K]CP p m K w2 b):=J7 p m h8 h9 hh hi;let hj:AW p m K w2→ₐ[K](CP p m K w1 b⊗[K]CP p m K w2 b):=TPR.comp (jw p m K w2 b);let hk:CP p m K w1 b:=((J6 p m K w1 b)⁻¹ : (CP p m K w1 b)ˣ);let hl:CP p m K w1 b⊗[K]CP p m K w2 b:=hk⊗ₜ[K]jy p m K w2 b;have hm:hk*jy p m K w1 b=1:=(J6 p m K w1 b).inv_mul;have hn:jy p m K w1 b*hk=1:=(J6 p m K w1 b).mul_inv
 have ho : ∀ a1:AW p m K w1,hk*jw p m K w1 b a1=jw p m K w1 b ((Qv p m K w1).symm a1)*hk:=by
  intro a1;have hp:=J1 p m K w1 b ((Qv p m K w1).symm a1);rw[AEAS] at hp
  calc
   hk*jw p m K w1 b a1=hk*(jw p m K w1 b a1*(jy p m K w1 b*hk)):=by rw[hn,mul_one]
   _=hk*((jw p m K w1 b a1*jy p m K w1 b)*hk):=by rw[mul_assoc]
   _=hk*((jy p m K w1 b*jw p m K w1 b ((Qv p m K w1).symm a1))*hk):=by rw[<-hp]
   _=(hk*jy p m K w1 b)*jw p m K w1 b ((Qv p m K w1).symm a1)*hk:=by simp only[mul_assoc]
   _=jw p m K w1 b ((Qv p m K w1).symm a1)*hk:=by rw[hm,one_mul]
 have hq : ∀ e:AW p m K w2,hl*hj e=hj (Qv p m K w2 e)*hl:=by intro e;change (hk⊗ₜ[K]jy p m K w2 b)*((1:CP p m K w1 b)⊗ₜ[K]jw p m K w2 b e)=((1:CP p m K w1 b)⊗ₜ[K]jw p m K w2 b (Qv p m K w2 e))*(hk⊗ₜ[K]jy p m K w2 b);rw[TMT,TMT,mul_one,one_mul,J1]
 have hr:hl^(p^m)=AM K (CP p m K w1 b⊗[K]CP p m K w2 b) ((1:Kˣ):K):=by
  have hz : ∀ n:ℕ,hl^n=(hk^n)⊗ₜ[K](jy p m K w2 b^n):=by
   intro n
   induction n with
   | zero=>rfl
   | succ n ih=>rw[pow_succ,pow_succ,pow_succ,ih];change ((hk^n)⊗ₜ[K](jy p m K w2 b^n))*(hk⊗ₜ[K]jy p m K w2 b)=_;rw[TMT]
  have hs:hk^(p^m)=AM K (CP p m K w1 b) ((b⁻¹ : Kˣ):K):=by
   have ht:Commute hk (jy p m K w1 b):=by
    show hk*jy p m K w1 b=jy p m K w1 b*hk
    rw[hm,hn]
   have hp:(hk^(p^m))*(jy p m K w1 b^(p^m))=1:=by rw[<-ht.mul_pow,hm,one_pow]
   rw[J3] at hp
   calc
    hk^(p^m)=hk^(p^m)*(AM K (CP p m K w1 b) (b:K)*AM K (CP p m K w1 b) ((b⁻¹ : Kˣ):K)):=by
      rw[<-map_mul,Units.mul_inv,map_one,mul_one]
    _=(hk^(p^m)*AM K (CP p m K w1 b) (b:K))*AM K (CP p m K w1 b) ((b⁻¹ : Kˣ):K):=by rw[mul_assoc]
    _=AM K (CP p m K w1 b) ((b⁻¹ : Kˣ):K):=by rw[hp,one_mul]
  rw[hz,hs,J3,ASM,ASM,<-TPS',TPTS,smul_smul,Units.inv_mul,one_smul];exact (map_one _).symm
 let g:CP p m K w2 1→ₐ[K](CP p m K w1 b⊗[K]CP p m K w2 b):=J7 p m hj hl hq hr;let hu:(AW p m K w1⊗[K]AW p m K w2)→ₐ[K](AW p m K w1⊗[K]AW p m K w2):=Algebra.TensorProduct.map (Qv p m K w1).symm.toAlgHom (Qv p m K w2).toAlgHom
 have hv : ∀ t:AW p m K w1⊗[K]AW p m K w2,hl*h3 t=h3 (hu t)*hl:=by
  intro t
  induction t using TPI with
  | zero=>simp
  | tmul a1 a2=>change (hk⊗ₜ[K]jy p m K w2 b)*(jw p m K w1 b a1⊗ₜ[K]jw p m K w2 b a2)=(jw p m K w1 b ((Qv p m K w1).symm a1)⊗ₜ[K]jw p m K w2 b (Qv p m K w2 a2))*(hk⊗ₜ[K]jy p m K w2 b);rw[TMT,TMT,ho,J1]
  | add t1 t2 ih₁ ih₂ => simp only[map_add,mul_add,add_mul,ih₁,ih₂]
 have hw:hu.comp h7=h7:=by
  apply Qu p;have hc:(hu.comp h7).toRingHom=hu.toRingHom.comp h7.toRingHom:=rfl;rw[hc,q2,Qt,map_add]
  have h1:WM p m hu.toRingHom h4=h4-1:=by
   simp only[h4,<-q2]
   have hg:hu.toRingHom.comp (TPL:AW p m K w1→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom=(TPL:AW p m K w1→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom.comp (Qv p m K w1).symm.toRingHom:=by ext e;change (Qv p m K w1).symm e⊗ₜ[K]Qv p m K w2 1=(Qv p m K w1).symm e⊗ₜ[K]1;rw[map_one]
   have hx:WM p m (Qv p m K w1).symm.toRingHom (Qe p m K w1)=Qe p m K w1-1:=by
    have h:=congr_arg (WM p m (Qv p m K w1).symm.toRingHom) (Qw p m K w1);rw[<-q2,map_add,map_one] at h
    have hy:(Qv p m K w1).symm.toRingHom.comp (Qv p m K w1).toRingHom=RingHom.id _:=by ext e;simp
    rw[hy,q1] at h;exact eq_sub_of_add_eq h.symm
   rw[hg,q2,hx,map_sub,map_one]
  have h2:WM p m hu.toRingHom h5=h5+1:=by
   simp only[h5,<-q2]
   have hg:hu.toRingHom.comp (TPR:AW p m K w2→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom=(TPR:AW p m K w2→ₐ[K]AW p m K w1⊗[K]AW p m K w2).toRingHom.comp (Qv p m K w2).toRingHom:=by ext e;change (Qv p m K w1).symm 1⊗ₜ[K]Qv p m K w2 e=(1:AW p m K w1)⊗ₜ[K]Qv p m K w2 e;rw[map_one]
   rw[hg,q2,Qw,map_add,map_one]
  rw[h1,h2];abel
 have u0 : ∀ e,hl*h8 e=h8 e*hl:=by intro e;change hl*h3 (h7 e)=h3 (h7 e)*hl;rw[hv];exact congr_arg (fun t=>h3 t*hl) (congr_arg (fun h=>h e) hw)
 have u1 : ∀ a b',f a*g b'=g b'*f a:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩
  have u2 : ∀ y:CP p m K w1 b⊗[K]CP p m K w2 b,∀ a:CP p m K (w1+w2) b,(∀ e,f (jw p m K (w1+w2) b e)*y=y*f (jw p m K (w1+w2) b e))->f (jy p m K (w1+w2) b)*y=y*f (jy p m K (w1+w2) b)->f a*y=y*f a:=by
   intro y a hEy hZy;rw[J5 p m K (w1+w2) b a,map_sum,FSM,FMS]
   refine FSC rfl fun i _ => ?_
   rw[map_mul,map_pow]
   have u3:(f (jy p m K (w1+w2) b))^i.val*y=y*(f (jy p m K (w1+w2) b))^i.val:=by
    induction i.val with
    | zero=>simp
    | succ k ih=>rw[pow_succ,mul_assoc,hZy,<-mul_assoc,ih,mul_assoc]
   rw[mul_assoc,u3,<-mul_assoc,hEy,mul_assoc]
  have u4:h9*hl=hl*h9:=by change (jy p m K w1 b⊗ₜ[K](1:CP p m K w2 b))*(hk⊗ₜ[K]jy p m K w2 b)=(hk⊗ₜ[K]jy p m K w2 b)*(jy p m K w1 b⊗ₜ[K]1);rw[TMT,TMT,one_mul,mul_one,hn,hm]
  have u5 : ∀ e2,h9*hj e2=hj e2*h9:=by intro e2;change (jy p m K w1 b⊗ₜ[K](1:CP p m K w2 b))*((1:CP p m K w1 b)⊗ₜ[K]jw p m K w2 b e2)=((1:CP p m K w1 b)⊗ₜ[K]jw p m K w2 b e2)*(jy p m K w1 b⊗ₜ[K]1);simp only[TMT,mul_one,one_mul]
  have u6 : ∀ e1 e2,h8 e1*hj e2=hj e2*h8 e1:=by
   intro e1 e2
   have u7:hj e2=h3 ((1:AW p m K w1)⊗ₜ[K]e2):=by change (1:CP p m K w1 b)⊗ₜ[K]jw p m K w2 b e2=jw p m K w1 b 1⊗ₜ[K]jw p m K w2 b e2;rw[map_one]
   change h3 (h7 e1)*hj e2=hj e2*h3 (h7 e1);rw[u7,<-map_mul,<-map_mul,mul_comm]
  intro a b';rw[J5 p m K w2 1 b',map_sum,FMS,FSM]
  refine FSC rfl fun j _ => ?_
  rw[map_mul,map_pow]
  have h1:f a*g (jw p m K w2 1 (b'.coeff j))=g (jw p m K w2 1 (b'.coeff j))*f a:=by
   refine u2 _ a (fun e => ?_) ?_
   . simp only[f,g,J8];exact u6 e _
   . simp only[f,g,J9,J8];exact u5 _
  have h2:f a*g (jy p m K w2 1)=g (jy p m K w2 1)*f a:=by
   refine u2 _ a (fun e => ?_) ?_
   . simp only[f,g,J8,J9];exact (u0 e).symm
   . simp only[f,g,J9];exact u4
  have u8:f a*(g (jy p m K w2 1))^j.val=(g (jy p m K w2 1))^j.val*f a:=by
   induction j.val with
   | zero=>simp
   | succ k ih=>rw[pow_succ,<-mul_assoc,ih,mul_assoc,h2,<-mul_assoc]
  rw[<-mul_assoc,h1,mul_assoc,u8,<-mul_assoc]
 have u9:MFR K (CP p m K w1 b⊗[K]CP p m K w2 b)=MFR K (CP p m K (w1+w2) b)*MFR K (CP p m K w2 1):=by simp[Module.finrank_tensorProduct,finrank_cyclicPAlg]
 have : Nontrivial (CP p m K w1 b⊗[K]CP p m K w2 b):=by
  have h0:0<MFR K (CP p m K w1 b⊗[K]CP p m K w2 b):=by rw[u9,finrank_cyclicPAlg,finrank_cyclicPAlg];exact Nat.mul_pos (pow_pos (pow_pos (FOT:p.Prime).pos m) 2) (pow_pos (pow_pos (FOT:p.Prime).pos m) 2)
  exact Module.nontrivial_of_finrank_pos h0
 obtain ⟨eTen⟩:=Jh K (CP p m K (w1+w2) b) (CP p m K w2 1) (CP p m K w1 b⊗[K]CP p m K w2 b) f g u1 u9;obtain ⟨eSplit⟩:=Jd p m K w2;have h0:0<p^m:=pow_pos (FOT:p.Prime).pos m;exact (BEO ⟨eTen.symm⟩).trans <| (BET (BrauerEquiv.refl K _) (BEO ⟨eSplit⟩)).trans (BrauerEquiv.tensor_matrix_right K _ (p^m) h0)
lemma Jk (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b1 b2:Kˣ):BE K (CP p m K w b1⊗[K]CP p m K w b2) (CP p m K w (b1*b2)):=by
 have : Nontrivial (AW p m K w⊗[K]AW p m K w):=by
  have h0:0<MFR K (AW p m K w⊗[K]AW p m K w):=by rw[Module.finrank_tensorProduct,Qn];exact Nat.mul_pos (pow_pos (FOT:p.Prime).pos m) (pow_pos (FOT:p.Prime).pos m)
  exact Module.nontrivial_of_finrank_pos h0
 have : ChP (AW p m K w⊗[K]AW p m K w) p:=charP_of_injective_algebraMap (AM K (AW p m K w⊗[K]AW p m K w)).injective p;let h3:(AW p m K w⊗[K]AW p m K w)→ₐ[K](CP p m K w b1⊗[K]CP p m K w b2):=Algebra.TensorProduct.map (jw p m K w b1) (jw p m K w b2);let h4:AW p m K w→ₐ[K](CP p m K w b1⊗[K]CP p m K w b2):=TPL.comp (jw p m K w b1);let h5:CP p m K w b1⊗[K]CP p m K w b2:=jy p m K w b1⊗ₜ[K]jy p m K w b2
 have h6 : ∀ e:AW p m K w,h5*h4 e=h4 (Qv p m K w e)*h5:=by intro e;change (jy p m K w b1⊗ₜ[K]jy p m K w b2)*(jw p m K w b1 e⊗ₜ[K](1:CP p m K w b2))=(jw p m K w b1 (Qv p m K w e)⊗ₜ[K](1:CP p m K w b2))*(jy p m K w b1⊗ₜ[K]jy p m K w b2);rw[TMT,TMT,mul_one,one_mul,J1]
 have h7:h5^(p^m)=AM K (CP p m K w b1⊗[K]CP p m K w b2) ((b1*b2:Kˣ):K):=by
  have hz : ∀ n:ℕ,h5^n=(jy p m K w b1^n)⊗ₜ[K](jy p m K w b2^n):=by
   intro n
   induction n with
   | zero=>rfl
   | succ n ih=>rw[pow_succ,pow_succ,pow_succ,ih];change ((jy p m K w b1^n)⊗ₜ[K](jy p m K w b2^n))*(jy p m K w b1⊗ₜ[K]jy p m K w b2)=_;rw[TMT]
  rw[hz,J3,J3,ASM,ASM,<-TPS',TPTS,smul_smul,<-UVM];exact (ASM ((b1*b2:Kˣ):K)).symm
 let f:CP p m K w (b1*b2)→ₐ[K](CP p m K w b1⊗[K]CP p m K w b2):=J7 p m h4 h5 h6 h7;let h8:TW p m (AW p m K w⊗[K]AW p m K w):=WM p m (TPL:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom (Qe p m K w);let h9:TW p m (AW p m K w⊗[K]AW p m K w):=WM p m (TPR:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom (Qe p m K w)
 have ha:WF p m (AW p m K w⊗[K]AW p m K w) (h8-h9)-(h8-h9)=WM p m (AM K (AW p m K w⊗[K]AW p m K w)) 0:=by
  rw[map_sub,sub_sub_sub_comm,map_zero]
  have h1:WF p m (AW p m K w⊗[K]AW p m K w) h8-h8=WM p m (AM K (AW p m K w⊗[K]AW p m K w)) w:=by rw[<-q6,<-map_sub,Qq,<-q2];rfl
  have h2:WF p m (AW p m K w⊗[K]AW p m K w) h9-h9=WM p m (AM K (AW p m K w⊗[K]AW p m K w)) w:=by rw[<-q6,<-map_sub,Qq,<-q2];congr 1;ext c;simp
  rw[h1,h2,sub_self]
 let hb:AW p m K 0→ₐ[K](AW p m K w⊗[K]AW p m K w):=Qs p (h8-h9) ha;let hd:AW p m K 0→ₐ[K](CP p m K w b1⊗[K]CP p m K w b2):=h3.comp hb;let he:CP p m K w b2:=((J6 p m K w b2)⁻¹ : (CP p m K w b2)ˣ);let hf:CP p m K w b1⊗[K]CP p m K w b2:=1⊗ₜ[K]he;have hg:he*jy p m K w b2=1:=(J6 p m K w b2).inv_mul;have hh:jy p m K w b2*he=1:=(J6 p m K w b2).mul_inv
 have hi : ∀ a2:AW p m K w,he*jw p m K w b2 a2=jw p m K w b2 ((Qv p m K w).symm a2)*he:=by
  intro a2;have hj:=J1 p m K w b2 ((Qv p m K w).symm a2);rw[AEAS] at hj
  calc
   he*jw p m K w b2 a2=he*(jw p m K w b2 a2*(jy p m K w b2*he)):=by rw[hh,mul_one]
   _=he*((jw p m K w b2 a2*jy p m K w b2)*he):=by rw[mul_assoc]
   _=he*((jy p m K w b2*jw p m K w b2 ((Qv p m K w).symm a2))*he):=by rw[<-hj]
   _=(he*jy p m K w b2)*jw p m K w b2 ((Qv p m K w).symm a2)*he:=by simp only[mul_assoc]
   _=jw p m K w b2 ((Qv p m K w).symm a2)*he:=by rw[hg,one_mul]
 let hk:(AW p m K w⊗[K]AW p m K w)→ₐ[K](AW p m K w⊗[K]AW p m K w):=Algebra.TensorProduct.map (AHI K (AW p m K w)) (Qv p m K w).symm.toAlgHom
 have hl : ∀ t:AW p m K w⊗[K]AW p m K w,hf*h3 t=h3 (hk t)*hf:=by
  intro t
  induction t using TPI with
  | zero=>simp
  | tmul a1 a2=>change ((1:CP p m K w b1)⊗ₜ[K]he)*(jw p m K w b1 a1⊗ₜ[K]jw p m K w b2 a2)=(jw p m K w b1 a1⊗ₜ[K]jw p m K w b2 ((Qv p m K w).symm a2))*((1:CP p m K w b1)⊗ₜ[K]he);rw[TMT,TMT,one_mul,mul_one,hi]
  | add t1 t2 ih₁ ih₂ => simp only[map_add,mul_add,add_mul,ih₁,ih₂]
 have hm:hk.comp hb=hb.comp (Qv p m K 0).toAlgHom:=by
  apply Qu p;have hn:(hk.comp hb).toRingHom=hk.toRingHom.comp hb.toRingHom:=rfl;have ho:(hb.comp (Qv p m K 0).toAlgHom).toRingHom=hb.toRingHom.comp (Qv p m K 0).toRingHom:=rfl;rw[hn,ho,q2,q2,Qt,Qw,map_sub,map_add,map_one,Qt]
  have h1:WM p m hk.toRingHom h8=h8:=by
   simp only[h8,<-q2]
   have hp:hk.toRingHom.comp (TPL:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom=(TPL:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom:=by ext e;change e⊗ₜ[K](Qv p m K w).symm 1=e⊗ₜ[K](1:AW p m K w);rw[map_one]
   rw[hp]
  have h2:WM p m hk.toRingHom h9=h9-1:=by
   simp only[h9,<-q2]
   have hp:hk.toRingHom.comp (TPR:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom=(TPR:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom.comp (Qv p m K w).symm.toRingHom:=by ext e;rfl
   have hq:WM p m (Qv p m K w).symm.toRingHom (Qe p m K w)=Qe p m K w-1:=by
    have h:=congr_arg (WM p m (Qv p m K w).symm.toRingHom) (Qw p m K w);rw[<-q2,map_add,map_one] at h
    have hr:(Qv p m K w).symm.toRingHom.comp (Qv p m K w).toRingHom=RingHom.id _:=by ext e;simp
    rw[hr,q1] at h;exact eq_sub_of_add_eq h.symm
   rw[hp,q2,hq,map_sub,map_one]
  rw[h1,h2];abel
 have hs : ∀ e,hf*hd e=hd (Qv p m K 0 e)*hf:=by intro e;change hf*h3 (hb e)=h3 (hb (Qv p m K 0 e))*hf;rw[hl];exact congr_arg (fun t=>h3 t*hf) (congr_arg (fun h=>h e) hm)
 have ht:hf^(p^m)=AM K (CP p m K w b1⊗[K]CP p m K w b2) ((b2⁻¹ : Kˣ):K):=by
  have hz : ∀ n:ℕ,hf^n=(1:CP p m K w b1)⊗ₜ[K](he^n):=by
   intro n
   induction n with
   | zero=>rfl
   | succ n ih=>rw[pow_succ,pow_succ,ih];change ((1:CP p m K w b1)⊗ₜ[K](he^n))*((1:CP p m K w b1)⊗ₜ[K]he)=_;rw[TMT,mul_one]
  have hu:he^(p^m)=AM K (CP p m K w b2) ((b2⁻¹ : Kˣ):K):=by
   have hv:Commute he (jy p m K w b2):=by
    show he*jy p m K w b2=jy p m K w b2*he
    rw[hg,hh]
   have hj:(he^(p^m))*(jy p m K w b2^(p^m))=1:=by rw[<-hv.mul_pow,hg,one_pow]
   rw[J3] at hj
   calc
    he^(p^m)=he^(p^m)*(AM K (CP p m K w b2) (b2:K)*AM K (CP p m K w b2) ((b2⁻¹ : Kˣ):K)):=by
      rw[<-map_mul,Units.mul_inv,map_one,mul_one]
    _=(he^(p^m)*AM K (CP p m K w b2) (b2:K))*AM K (CP p m K w b2) ((b2⁻¹ : Kˣ):K):=by rw[mul_assoc]
    _=AM K (CP p m K w b2) ((b2⁻¹ : Kˣ):K):=by rw[hj,one_mul]
  rw[hz,hu,ASM,TPTS];exact (ASM ((b2⁻¹ : Kˣ):K)).symm
 let g:CP p m K 0 b2⁻¹→ₐ[K](CP p m K w b1⊗[K]CP p m K w b2):=J7 p m hd hf hs ht;let hw:(AW p m K w⊗[K]AW p m K w)→ₐ[K](AW p m K w⊗[K]AW p m K w):=Algebra.TensorProduct.map (Qv p m K w).toAlgHom (Qv p m K w).toAlgHom
 have hx : ∀ t:AW p m K w⊗[K]AW p m K w,h5*h3 t=h3 (hw t)*h5:=by
  intro t
  induction t using TPI with
  | zero=>simp
  | tmul a1 a2=>change (jy p m K w b1⊗ₜ[K]jy p m K w b2)*(jw p m K w b1 a1⊗ₜ[K]jw p m K w b2 a2)=(jw p m K w b1 (Qv p m K w a1)⊗ₜ[K]jw p m K w b2 (Qv p m K w a2))*(jy p m K w b1⊗ₜ[K]jy p m K w b2);rw[TMT,TMT,J1,J1]
  | add t1 t2 ih₁ ih₂ => simp only[map_add,mul_add,add_mul,ih₁,ih₂]
 have hy:hw.comp hb=hb:=by
  apply Qu p;have hc:(hw.comp hb).toRingHom=hw.toRingHom.comp hb.toRingHom:=rfl;rw[hc,q2,Qt,map_sub]
  have h1:WM p m hw.toRingHom h8=h8+1:=by
   simp only[h8,<-q2]
   have hp:hw.toRingHom.comp (TPL:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom=(TPL:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom.comp (Qv p m K w).toRingHom:=by ext e;change Qv p m K w e⊗ₜ[K]Qv p m K w 1=Qv p m K w e⊗ₜ[K]1;rw[map_one]
   rw[hp,q2,Qw,map_add,map_one]
  have h2:WM p m hw.toRingHom h9=h9+1:=by
   simp only[h9,<-q2]
   have hp:hw.toRingHom.comp (TPR:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom=(TPR:AW p m K w→ₐ[K]AW p m K w⊗[K]AW p m K w).toRingHom.comp (Qv p m K w).toRingHom:=by ext e;change Qv p m K w 1⊗ₜ[K]Qv p m K w e=(1:AW p m K w)⊗ₜ[K]Qv p m K w e;rw[map_one]
   rw[hp,q2,Qw,map_add,map_one]
  rw[h1,h2];abel
 have u0 : ∀ e,h5*hd e=hd e*h5:=by intro e;change h5*h3 (hb e)=h3 (hb e)*h5;rw[hx];exact congr_arg (fun t=>h3 t*h5) (congr_arg (fun h=>h e) hy)
 have u1 : ∀ a b',f a*g b'=g b'*f a:=by
  have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩
  have u2 : ∀ y:CP p m K w b1⊗[K]CP p m K w b2,∀ a:CP p m K w (b1*b2),(∀ e,f (jw p m K w (b1*b2) e)*y=y*f (jw p m K w (b1*b2) e))->f (jy p m K w (b1*b2))*y=y*f (jy p m K w (b1*b2))->f a*y=y*f a:=by
   intro y a hEy hZy;rw[J5 p m K w (b1*b2) a,map_sum,FSM,FMS]
   refine FSC rfl fun i _ => ?_
   rw[map_mul,map_pow]
   have u3:(f (jy p m K w (b1*b2)))^i.val*y=y*(f (jy p m K w (b1*b2)))^i.val:=by
    induction i.val with
    | zero=>simp
    | succ k ih=>rw[pow_succ,mul_assoc,hZy,<-mul_assoc,ih,mul_assoc]
   rw[mul_assoc,u3,<-mul_assoc,hEy,mul_assoc]
  have u4:h5*hf=hf*h5:=by change (jy p m K w b1⊗ₜ[K]jy p m K w b2)*((1:CP p m K w b1)⊗ₜ[K]he)=((1:CP p m K w b1)⊗ₜ[K]he)*(jy p m K w b1⊗ₜ[K]jy p m K w b2);rw[TMT,TMT,mul_one,one_mul,hh,hg]
  have u5 : ∀ e1,h4 e1*hf=hf*h4 e1:=by intro e1;change (jw p m K w b1 e1⊗ₜ[K](1:CP p m K w b2))*((1:CP p m K w b1)⊗ₜ[K]he)=((1:CP p m K w b1)⊗ₜ[K]he)*(jw p m K w b1 e1⊗ₜ[K](1:CP p m K w b2));simp only[TMT,mul_one,one_mul]
  have u6 : ∀ e1 e2,h4 e1*hd e2=hd e2*h4 e1:=by
   intro e1 e2
   have u7:h4 e1=h3 (e1⊗ₜ[K](1:AW p m K w)):=by change jw p m K w b1 e1⊗ₜ[K](1:CP p m K w b2)=jw p m K w b1 e1⊗ₜ[K]jw p m K w b2 1;rw[map_one]
   change h4 e1*h3 (hb e2)=h3 (hb e2)*h4 e1;rw[u7,<-map_mul,<-map_mul,mul_comm]
  intro a b';rw[J5 p m K 0 b2⁻¹ b',map_sum,FMS,FSM]
  refine FSC rfl fun j _ => ?_
  rw[map_mul,map_pow]
  have h1:f a*g (jw p m K 0 b2⁻¹ (b'.coeff j))=g (jw p m K 0 b2⁻¹ (b'.coeff j))*f a:=by
   refine u2 _ a (fun e => ?_) ?_
   . simp only[f,g,J8];exact u6 e _
   . simp only[f,g,J9,J8];exact u0 _
  have h2:f a*g (jy p m K 0 b2⁻¹)=g (jy p m K 0 b2⁻¹)*f a:=by
   refine u2 _ a (fun e => ?_) ?_
   . simp only[f,g,J8,J9];exact u5 e
   . simp only[f,g,J9];exact u4
  have u8:f a*(g (jy p m K 0 b2⁻¹))^j.val=(g (jy p m K 0 b2⁻¹))^j.val*f a:=by
   induction j.val with
   | zero=>simp
   | succ k ih=>rw[pow_succ,<-mul_assoc,ih,mul_assoc,h2,<-mul_assoc]
  rw[<-mul_assoc,h1,mul_assoc,u8,<-mul_assoc]
 have u9:MFR K (CP p m K w b1⊗[K]CP p m K w b2)=MFR K (CP p m K w (b1*b2))*MFR K (CP p m K 0 b2⁻¹):=by simp[Module.finrank_tensorProduct,finrank_cyclicPAlg]
 have : Nontrivial (CP p m K w b1⊗[K]CP p m K w b2):=by
  have h0:0<MFR K (CP p m K w b1⊗[K]CP p m K w b2):=by rw[u9,finrank_cyclicPAlg,finrank_cyclicPAlg];exact Nat.mul_pos (pow_pos (pow_pos (FOT:p.Prime).pos m) 2) (pow_pos (pow_pos (FOT:p.Prime).pos m) 2)
  exact Module.nontrivial_of_finrank_pos h0
 obtain ⟨eTen⟩:=Jh K (CP p m K w (b1*b2)) (CP p m K 0 b2⁻¹) (CP p m K w b1⊗[K]CP p m K w b2) f g u1 u9;let ua:=cyclicPAlgSplit p m K 0 0 b2⁻¹ (by simp);have h0:0<p^m:=pow_pos (FOT:p.Prime).pos m;exact (BEO ⟨eTen.symm⟩).trans <| (BET (BrauerEquiv.refl K _) (BEO ⟨ua⟩)).trans (BrauerEquiv.tensor_matrix_right K _ (p^m) h0)
lemma Jl (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):BE K (CP p m K (WF p m K w) b) (CP p m K w b):=by have h0:WF p m K w=w+(WF p m K w-w):=(add_sub_cancel w _).symm;rw[h0];have h1:=cyclicPAlg_add_left p m K w (WF p m K w-w) b;let h2:=cyclicPAlgSplit p m K (WF p m K w-w) w b rfl;have h3:0<p^m:=pow_pos (FOT:p.Prime).pos m;exact h1.symm.trans <| (BET (BrauerEquiv.refl K _) (BEO ⟨h2⟩)).trans (BrauerEquiv.tensor_matrix_right K _ (p^m) h3)
lemma Jm (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ):BE K (CP p (m+1) K (WV p m K w) b) (CP p m K w b):=by
 have hp:0<p:=(FOT:p.Prime).pos;let h0:=AW p m K w;let B:=CP p m K w b
 let u:Fin p->TW p (m+1) h0:=fun i=>WV p m h0 (Qe p m K w)+(i.val:TW p (m+1) h0)
 have h3 : ∀ i:Fin p,WF p (m+1) h0 (u i)-u i=WM p (m+1) (AM K h0) (WV p m K w):=by intro i;dsimp only [u];rw[map_add,qd,map_natCast,add_sub_add_right_eq_sub,<-map_sub,Qq,qc]
 let h4:Fin p->AW p (m+1) K (WV p m K w)→ₐ[K]h0:=fun i=>Qs p (u i) (h3 i)
 have h5 : ∀ (i:Fin p) (hi:i.val+1<p),(h4 i).comp (Qv p (m+1) K (WV p m K w)).toAlgHom=h4 ⟨i.val+1,hi⟩:=by intro i hi;apply Qu p;have hc:((h4 i).comp (Qv p (m+1) K (WV p m K w)).toAlgHom).toRingHom=(h4 i).toRingHom.comp (Qv p (m+1) K (WV p m K w)).toRingHom:=rfl;rw[hc,q2,Qw,map_add,map_one,Qt,Qt];dsimp only [u];rw[add_assoc,NCA,NC1]
 have h6 : ∀ (i:Fin p),¬ (i.val+1<p)->(h4 i).comp (Qv p (m+1) K (WV p m K w)).toAlgHom=(Qv p m K w).toAlgHom.comp (h4 ⟨0,hp⟩):=by
  intro i hi
  have h7:i.val+1=p:=by omega
  apply Qu p;have h8:((h4 i).comp (Qv p (m+1) K (WV p m K w)).toAlgHom).toRingHom=(h4 i).toRingHom.comp (Qv p (m+1) K (WV p m K w)).toRingHom:=rfl;have h9:((Qv p m K w).toAlgHom.comp (h4 ⟨0,hp⟩)).toRingHom=(Qv p m K w).toRingHom.comp (h4 ⟨0,hp⟩).toRingHom:=rfl;rw[h8,h9,q2,q2,Qw,map_add,map_one,Qt,Qt];dsimp only [u]
  have ha:((i.val:TW p (m+1) h0)+1)=((p:ℕ):TW p (m+1) h0):=by
   have h1:((i.val+1:ℕ):TW p (m+1) h0)=(i.val:TW p (m+1) h0)+1:=by rw[NCA,NC1]
   rw[<-h1];exact congr_arg Nat.cast h7
  rw[add_assoc,ha,Q2,<-map_add,NC0,add_zero,qc,Qw]
 let hb:AW p (m+1) K (WV p m K w)→ₐ[K]Mat (Fin p) (Fin p) B :=
  {
   toFun:=fun e=>Matrix.diagonal (fun i:Fin p=>jw p m K w b (h4 i e))
   map_one':=by ext i j;simp[MDA,Matrix.one_apply]
   map_mul':=fun e1 e2=>by
    ext i j;simp only[Matrix.diagonal_mul_diagonal,MDA,map_mul]
   map_zero':=by ext i j;simp[MDA]
   map_add':=fun e1 e2=>by
    ext i j;simp only[MDA,Matrix.add_apply,map_add];split_ifs <;> simp
   commutes':=fun c=>by
    ext i j;simp only[MDA,MAD,Pi.algebraMap_apply]
    by_cases hij:i=j
    . subst hij;rw[if_pos rfl,if_pos rfl,(h4 i).commutes,(jw p m K w b).commutes]
    . rw[if_neg hij,if_neg hij] }
 let Z:Mat (Fin p) (Fin p) B:=Matrix.of fun i j=>if j.val=(i.val+1) % p then (if i.val+1<p then 1 else jy p m K w b) else 0
 have hd : ∀ e:AW p (m+1) K (WV p m K w),Z*hb e=hb (Qv p (m+1) K (WV p m K w) e)*Z:=by
  intro e;ext i j;simp only[hb,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.mul_diagonal,Matrix.diagonal_mul,Z,Matrix.of_apply]
  by_cases hj:j.val=(i.val+1) % p
  .
   rw[if_pos hj]
   by_cases hi:i.val+1<p
   .
    have he:j=⟨i.val+1,hi⟩:=Fin.ext (by rw[hj,NML hi])
    have hf:=congr_arg (fun f=>f e) (h5 i hi);rw[if_pos hi,one_mul,mul_one,he];exact congr_arg (jw p m K w b) hf.symm
   .
    have h7:i.val+1=p:=by omega
    have he:j=⟨0,hp⟩:=Fin.ext (by rw[hj,h7,Nat.mod_self]);have hf:=congr_arg (fun f=>f e) (h6 i hi);rw[if_neg hi,he,J1];exact congr_arg (fun a=>jw p m K w b a*jy p m K w b) hf.symm
  . rw[if_neg hj,zero_mul,mul_zero]
 have hg : ∀ n ≤ p,∀ i j:Fin p,(Z^n) i j=if j.val=(i.val+n) % p then (if i.val+n<p then 1 else jy p m K w b) else 0:=by
  intro n hn
  induction n with
  | zero =>
   intro i j;rw[pow_zero,Matrix.one_apply,add_zero,NML i.isLt,if_pos i.isLt]
   by_cases hij:i=j
   . subst hij;simp
   . rw[if_neg hij,if_neg (fun h=>hij (Fin.ext h.symm))]
  | succ n ih =>
   intro i j;have hh:n<p:=Nat.lt_of_succ_le hn;rw[pow_succ,MMA];let hl:Fin p:=⟨(i.val+n) % p,NMLt _ hp⟩;rw[FSS hl]
   .
    rw[ih (le_of_lt hh) i hl,if_pos rfl]
    simp only[Z,Matrix.of_apply]
    have hm:(hl.val+1) % p=(i.val+(n+1)) % p:=by simp only[hl];rw[Nat.add_mod,Nat.mod_mod,<-Nat.add_mod,add_assoc]
    rw[hm]
    by_cases hj:j.val=(i.val+(n+1)) % p
    .
     rw[if_pos hj,if_pos hj]
     by_cases h1:i.val+(n+1)<p
     .
      have h2:i.val+n<p:=by omega
      have ho:hl.val=i.val+n:=NML h2;rw[if_pos h1,if_pos h2,if_pos (by omega:hl.val+1<p),mul_one]
     .
      rw[if_neg h1]
      by_cases h2:i.val+n<p
      .
       have ho:hl.val=i.val+n:=NML h2
       rw[if_pos h2,if_neg (by omega : ¬ (hl.val+1<p)),one_mul]
      .
       have ho:hl.val=i.val+n-p:=by
        simp only[hl]
        have hq:i.val+n<p+p:=by omega
        rw[Nat.mod_eq_sub_mod (by omega:p ≤ i.val+n),NML (by omega)]
       have hr:hl.val+1<p:=by omega
       rw[if_neg h2,if_pos hr,mul_one]
    . rw[if_neg hj,if_neg hj,mul_zero]
   .
    intro k _ hk
    rw[ih (le_of_lt hh) i k,if_neg (fun h=>hk (Fin.ext h)),zero_mul]
   . intro ho;exact absurd (FMU _) ho
 have hs:Z^p=Matrix.diagonal (fun _:Fin p=>jy p m K w b):=by
  ext i j;rw[hg p (le_refl p) i j,Nat.add_mod_right,NML i.isLt,if_neg (by omega : ¬ (i.val+p<p)),MDA]
  by_cases hij:i=j
  . subst hij;simp
  . rw[if_neg hij,if_neg (fun h=>hij (Fin.ext h.symm))]
 have ht:Z^(p^(m+1))=AM K (Mat (Fin p) (Fin p) B) (b:K):=by
  have hu : ∀ (k:ℕ) (x:B),(Matrix.diagonal (fun _:Fin p=>x))^k=Matrix.diagonal (fun _:Fin p=>x^k):=by
   intro k x
   induction k with
   | zero=>ext i j;simp[MDA,Matrix.one_apply]
   | succ k ih=>rw[pow_succ,pow_succ,ih];ext i j;simp[MDA]
  rw[pow_succ',pow_mul,hs,hu,J3];ext i j;simp only[MAD,MDA,Pi.algebraMap_apply];rfl
 let F:CP p (m+1) K (WV p m K w) b→ₐ[K]Mat (Fin p) (Fin p) B:=J7 p (m+1) hb Z hd ht
 have : Nontrivial (Mat (Fin p) (Fin p) B):=by
  have hv:0<MFR K (Mat (Fin p) (Fin p) B):=by rw[Module.finrank_matrix,Fintype.card_fin,finrank_cyclicPAlg];exact Nat.mul_pos (Nat.mul_pos hp hp) (pow_pos (pow_pos hp m) 2)
  exact Module.nontrivial_of_finrank_pos hv
 have hw:FINJ F:=F.toRingHom.injective
 have hx:MFR K (CP p (m+1) K (WV p m K w) b)=MFR K (Mat (Fin p) (Fin p) B):=by rw[finrank_cyclicPAlg,Module.finrank_matrix,Fintype.card_fin,finrank_cyclicPAlg,pow_succ];ring
 have hy:FSUR F:=(BIJF (f:=F.toLinearMap) hx).mp hw;exact (BEO ⟨AEB F ⟨hw,hy⟩⟩).trans (BEM K B p hp)
set_option maxHeartbeats 800000 in
lemma Jn (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p (m+1) K) (a:Kˣ):BE K (CP p (m+1) K w (a^p)) (CP p m K (TWT (NLS m) w) a):=by
 have hp:0<p:=(FOT:p.Prime).pos;let h3:=TWT (NLS m) w;let h4:=AW p m K h3;let E:=AW p (m+1) K w;let B:=CP p m K h3 a;let : Alg h4 E:=AdjoinRoot.instAlgebra (Qg p m K w);have : IST K h4 E:=ISTO (fun _=>rfl);have h5:(Qg p m K w).Monic:=Q8 p _;have h6:(ARPB h5).dim=p:=Q9 p _;let pb:Module.Basis (Fin p) h4 E:=(ARPB h5).basis.reindex (finCongr h6)
 have h7 : ∀ r:h4,Qv p (m+1) K w (AM h4 E r)=AM h4 E (Qv p m K h3 r):=by
  have h8:(Qv p (m+1) K w).toAlgHom.comp (Qh p m K w)=(Qh p m K w).comp (Qv p m K h3).toAlgHom:=by
   apply Qu p;have h9:((Qv p (m+1) K w).toAlgHom.comp (Qh p m K w)).toRingHom=(Qv p (m+1) K w).toRingHom.comp (Qh p m K w).toRingHom:=rfl;have hb:((Qh p m K w).comp (Qv p m K h3).toAlgHom).toRingHom=(Qh p m K w).toRingHom.comp (Qv p m K h3).toRingHom:=rfl;rw[h9,hb,q2,q2,Qw,map_add,map_one]
   have hd:TWT (NLS m) (Qe p (m+1) K w)=WM p m (Qh p m K w).toRingHom (Qe p m K h3):=by ext i;rw[TWCT,Qj];have he:Fin.castLE (NLS m) i=i.castSucc:=Fin.ext rfl;rw[he,qw,ql]
   rw[<-hd,<-q3 p (NLS m),Qw,map_add,map_one,hd]
  intro r;exact congr_arg (fun f=>f r) h8
 have hf : ∀ (n:ℕ) (r:h4) (x:E),((Qv p (m+1) K w)^n) (r•x)=(((Qv p m K h3)^n) r)•(((Qv p (m+1) K w)^n) x):=by
  intro n
  induction n with
  | zero=>intro r x;simp
  | succ n ih=>intro r x;rw[pow_succ',pow_succ',AEM,AEM,ih,ASD,ASD,map_mul,h7];rfl
 let hg:E→ₐ[K]Mat (Fin p) (Fin p) h4 :=
  {
   toFun:=fun e=>LinearMap.toMatrix pb pb (LinearMap.mulLeft h4 e)
   map_one':=by
    have h1:LinearMap.mulLeft h4 (1:E)=LinearMap.id:=by ext x;simp
    rw[h1,LinearMap.toMatrix_id]
   map_mul':=fun e1 e2=>by
    have hm:LinearMap.mulLeft h4 (e1*e2)=(LinearMap.mulLeft h4 e1).comp (LinearMap.mulLeft h4 e2):=by ext x;simp
    rw[hm,LinearMap.toMatrix_comp pb pb pb]
   map_zero':=by
    have h0:LinearMap.mulLeft h4 (0:E)=0:=by ext x;simp
    rw[h0,map_zero]
   map_add':=fun e1 e2=>by
    have ha:LinearMap.mulLeft h4 (e1+e2)=LinearMap.mulLeft h4 e1+LinearMap.mulLeft h4 e2:=by ext x;simp[add_mul]
    rw[ha,map_add]
   commutes':=fun c=>by
    have hc:LinearMap.mulLeft h4 (AM K E c)=(AM K h4 c)•LinearMap.id:=by ext x;change AM K E c*x=AM K h4 c•x;rw[ASD,<-ISTA K h4 E]
    rw[hc,map_smul,LinearMap.toMatrix_id];ext i j
    simp[MAD,MDA,Matrix.one_apply] }
 have hh : ∀ (e:E) (i j:Fin p),hg e i j=pb.repr (e*pb j) i:=fun e i j=>LinearMap.toMatrix_apply pb pb (LinearMap.mulLeft h4 e) i j
 let hi:Mat (Fin p) (Fin p) h4→ₐ[K]Mat (Fin p) (Fin p) B :=
  {
   toFun:=fun M=>M.map (jw p m K h3 a)
   map_one':=by ext i j;simp[Matrix.one_apply]
   map_mul':=fun M1 M2=>by ext i j;simp[MMA,map_sum,map_mul]
   map_zero':=by ext i j;simp
   map_add':=fun M1 M2=>by ext i j;simp
   commutes':=fun c=>by
    ext i j;simp only[Matrix.map_apply,MAD,MDA]
    split_ifs
    . exact (jw p m K h3 a).commutes c
    . exact map_zero _ }
 let hj:E→ₐ[K]Mat (Fin p) (Fin p) B:=hi.comp hg
 let hk:ℕ->Mat (Fin p) (Fin p) h4:=fun n=>Matrix.of fun i j=>pb.repr (((Qv p (m+1) K w)^n) (pb j)) i
 have hl : ∀ (n:ℕ) (x:E) (i:Fin p),pb.repr (((Qv p (m+1) K w)^n) x) i = ∑ k:Fin p,hk n i k*((Qv p m K h3)^n) (pb.repr x k):=by
  intro n x i
  conv_lhs=>rw[<-pb.sum_repr x]
  rw[map_sum,map_sum,Finsupp.finsetSum_apply]
  refine FSC rfl fun k _ => ?_
  rw[hf,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm];rfl
 have hn : ∀ (n:ℕ) (r:h4),jy p m K h3 a^n*jw p m K h3 a r=jw p m K h3 a (((Qv p m K h3)^n) r)*jy p m K h3 a^n:=by
  intro n
  induction n with
  | zero=>intro r;simp
  | succ n ih=>intro r;rw[pow_succ',mul_assoc,ih,<-mul_assoc,J1,mul_assoc,<-pow_succ',pow_succ' (Qv p m K h3) n];rfl
 have ho : ∀ (n:ℕ) (A:Mat (Fin p) (Fin p) h4),Matrix.diagonal (fun _:Fin p=>jy p m K h3 a^n)*hi A=hi (A.map (fun x=>((Qv p m K h3)^n) x))*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a^n):=by intro n A;ext i j;simp only[hi,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.map_apply,hn]
 let Z:Mat (Fin p) (Fin p) B:=hi (hk 1)*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a)
 have hq : ∀ e:E,Z*hj e=hj (Qv p (m+1) K w e)*Z:=by
  intro e
  have hr:Matrix.diagonal (fun _:Fin p=>jy p m K h3 a)*hi (hg e)=hi ((hg e).map (Qv p m K h3))*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a):=by simpa[pow_one] using ho 1 (hg e)
  have hs:hk 1*(hg e).map (Qv p m K h3)=hg (Qv p (m+1) K w e)*hk 1:=by
   ext i j
   have h1:(hk 1*(hg e).map (Qv p m K h3)) i j=pb.repr (Qv p (m+1) K w (e*pb j)) i:=by simpa[MMA,hh,pow_one] using (hl 1 (e*pb j) i).symm
   have h2:(hg (Qv p (m+1) K w e)*hk 1) i j=pb.repr (Qv p (m+1) K w e*Qv p (m+1) K w (pb j)) i:=by
    have ht:Qv p (m+1) K w (pb j) = ∑ k:Fin p,hk 1 k j•pb k:=by simp[hk,pb.sum_repr]
    conv_rhs=>rw[ht,FMS,map_sum,Finsupp.finsetSum_apply]
    simp only[MMA,hh]
    refine FSC rfl fun k _ => ?_
    rw[mul_smul_comm,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm]
   rw[h1,h2,map_mul]
  calc
   Z*hj e=hi (hk 1)*(Matrix.diagonal (fun _:Fin p=>jy p m K h3 a)*hi (hg e)):=by
      simp only[Z,hj,AlgHom.comp_apply,mul_assoc]
   _=hi (hk 1)*(hi ((hg e).map (Qv p m K h3))*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a)):=by rw[hr]
   _=hi (hk 1*(hg e).map (Qv p m K h3))*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a):=by rw[<-mul_assoc,<-map_mul]
   _=hi (hg (Qv p (m+1) K w e)*hk 1)*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a):=by rw[hs]
   _=hj (Qv p (m+1) K w e)*Z:=by simp only[Z,hj,AlgHom.comp_apply,map_mul,mul_assoc]
 have hu : ∀ n:ℕ,Z^n=hi (hk n)*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a^n):=by
  intro n
  induction n with
  | zero =>
   have hv:hk 0=1:=by
    ext i j;simp only[hk,Matrix.of_apply,pow_zero,AlgEquiv.one_apply,pb.repr_self,Finsupp.single_apply,Matrix.one_apply]
    by_cases h:i=j
    . subst h;simp
    . rw[if_neg (Ne.symm h),if_neg h]
   rw[pow_zero,hv,map_one,one_mul];ext i j;simp[MDA,Matrix.one_apply]
  | succ n ih =>
   have hs:hk n*(hk 1).map (fun x=>((Qv p m K h3)^n) x)=hk (n+1):=by
    ext i j;have h1:=hl n (Qv p (m+1) K w (pb j)) i;simp only[MMA,Matrix.map_apply,hk,Matrix.of_apply,pow_one] at h1 ⊢;rw[<-h1]
    have hw:((Qv p (m+1) K w)^n) (Qv p (m+1) K w (pb j))=((Qv p (m+1) K w)^(n+1)) (pb j):=by rw[pow_succ];rfl
    rw[hw]
   calc
    Z^(n+1)=Z^n*Z:=pow_succ Z n
    _=hi (hk n)*(Matrix.diagonal (fun _:Fin p=>jy p m K h3 a^n)*hi (hk 1))*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a):=by rw[ih];simp only[Z,mul_assoc]
    _=hi (hk n)*(hi ((hk 1).map (fun x=>((Qv p m K h3)^n) x))*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a^n))*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a):=by rw[ho]
    _=hi (hk n*(hk 1).map (fun x=>((Qv p m K h3)^n) x))*(Matrix.diagonal (fun _:Fin p=>jy p m K h3 a^n)*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a)):=by simp only[map_mul,mul_assoc]
    _=hi (hk (n+1))*Matrix.diagonal (fun _:Fin p=>jy p m K h3 a^(n+1)):=by rw[hs];congr 1;ext i j;simp[MDA,pow_succ]
 have hx:Z^(p^(m+1))=AM K (Mat (Fin p) (Fin p) B) ((a^p:Kˣ):K):=by
  rw[hu]
  have hS:hk (p^(m+1))=1:=by
   ext i j;simp only[hk,Matrix.of_apply,Qy,AlgEquiv.one_apply,pb.repr_self,Finsupp.single_apply,Matrix.one_apply]
   by_cases h:i=j
   . subst h;simp
   . rw[if_neg (Ne.symm h),if_neg h]
  have hz:jy p m K h3 a^(p^(m+1))=AM K B ((a^p:Kˣ):K):=by rw[pow_succ,pow_mul,J3,<-map_pow,UVP]
  rw[hS,map_one,one_mul,hz];ext i j;simp[MAD,MDA]
 let F:CP p (m+1) K w (a^p)→ₐ[K]Mat (Fin p) (Fin p) B:=J7 p (m+1) hj Z hq hx
 have : Nontrivial (Mat (Fin p) (Fin p) B):=by
  have hy:0<MFR K (Mat (Fin p) (Fin p) B):=by rw[Module.finrank_matrix,Fintype.card_fin,finrank_cyclicPAlg];exact Nat.mul_pos (Nat.mul_pos hp hp) (pow_pos (pow_pos hp m) 2)
  exact Module.nontrivial_of_finrank_pos hy
 have u0:FINJ F:=F.toRingHom.injective
 have u1:MFR K (CP p (m+1) K w (a^p))=MFR K (Mat (Fin p) (Fin p) B):=by rw[finrank_cyclicPAlg,Module.finrank_matrix,Fintype.card_fin,finrank_cyclicPAlg,pow_succ];ring
 have u2:FSUR F:=(BIJF (f:=F.toLinearMap) u1).mp u0;exact (BEO ⟨AEB F ⟨u0,u2⟩⟩).trans (BEM K B p hp)
lemma Jo (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (a:AW p m K w):AM K (AW p m K w) (ANM K a) = ∏ k:Fin (p^m),((Qv p m K w)^k.val) a:=by
 have : NeZero (p^m):=⟨pow_ne_zero m (FOT:p.Prime).ne_zero⟩;let h0:=AlgebraicClosure K;have : ChP h0 p:=charP_of_injective_algebraMap (AM K h0).injective p;obtain ⟨v,hv⟩:=j7 p m h0 (WM p m (AM K h0) w);let h3:=Qz p m K h0 w;let h4:=j3 p m h0 (WM p m (AM K h0) w) v hv;let h5:(h0⊗[K]AW p m K w)≃ₐ[h0](ZM (p^m)->h0):=h3.trans h4
 have h6:AM K h0 (ANM K a)=ANM h0 ((1:h0)⊗ₜ[K]a):=by
  let b:=Ql p K m w;let b':Module.Basis (Fin (p^m)) h0 (h0⊗[K]AW p m K w):=b.baseChange h0;rw[Algebra.norm_eq_matrix_det b,Algebra.norm_eq_matrix_det b']
  have h7:((Algebra.leftMulMatrix b a).map (AM K h0))=Algebra.leftMulMatrix b' ((1:h0)⊗ₜ[K]a):=by
   ext i j;simp only[Matrix.map_apply,Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply,b'];have h1:(Algebra.lmul K (AW p m K w) a) (b j)=a*b j:=rfl
   have h2:(Algebra.lmul h0 (h0⊗[K]AW p m K w) ((1:h0)⊗ₜ[K]a)) ((b.baseChange h0) j)=(1:h0)⊗ₜ[K](a*b j):=by rw[Module.Basis.baseChange_apply];change ((1:h0)⊗ₜ[K]a)*((1:h0)⊗ₜ[K]b j)=_;rw[TMT,one_mul]
   rw[h1,h2];have h8:a*b j = ∑ k:Fin (p^m),b.repr (a*b j) k•b k:=(b.sum_repr _).symm
   conv_rhs=>rw[h8,TensorProduct.tmul_sum]
   rw[map_sum,Finsupp.finsetSum_apply];rw[FSS i]
   .
    have h9:(1:h0)⊗ₜ[K](b.repr (a*b j) i•b i) =
      (AM K h0 (b.repr (a*b j) i))•(b.baseChange h0 i):=by
     rw[TPTS,algebraMap_smul,Module.Basis.baseChange_apply]
    rw[h9,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one]
   .
    intro k _ hk
    have h9:(1:h0)⊗ₜ[K](b.repr (a*b j) k•b k)=(AM K h0 (b.repr (a*b j) k))•(b.baseChange h0 k):=by rw[TPTS,algebraMap_smul,Module.Basis.baseChange_apply]
    rw[h9,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,Finsupp.single_eq_of_ne (Ne.symm hk),smul_zero]
   . intro hi;exact absurd (FMU _) hi
  rw[<-h7];simpa[RingHom.mapMatrix_apply] using RingHom.map_det (AM K h0) (Algebra.leftMulMatrix b a)
 have ha:ANM h0 ((1:h0)⊗ₜ[K]a) = ∏ j:ZM (p^m),h5 ((1:h0)⊗ₜ[K]a) j:=by
  let f:ZM (p^m)->h0:=h5 ((1:h0)⊗ₜ[K]a);let hb:=Pi.basisFun h0 (ZM (p^m));let b0:=hb.map h5.symm.toLinearEquiv;rw[Algebra.norm_eq_matrix_det b0]
  have hc:Algebra.leftMulMatrix b0 ((1:h0)⊗ₜ[K]a)=Matrix.diagonal f:=by
   ext i j;rw[Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply,MDA]
   have h8:b0.repr (((1:h0)⊗ₜ[K]a)*b0 j) i=(h5 (((1:h0)⊗ₜ[K]a)*h5.symm (Pi.single j 1))) i:=by simp only[b0,hb,Module.Basis.map_repr,Module.Basis.map_apply,LinearEquiv.trans_apply,AlgEquiv.toLinearEquiv_symm,Pi.basisFun_repr,Pi.basisFun_apply];rfl
   change b0.repr (((1:h0)⊗ₜ[K]a)*b0 j) i=_;rw[h8,map_mul,AEAS,Pi.mul_apply,Pi.single_apply]
   by_cases h:i=j
   . subst h;simp[f]
   . simp[h]
  rw[hc,Matrix.det_diagonal]
 have hd : ∀ (k:ℕ) (x:AW p m K w) (j:ZM (p^m)),h5 ((1:h0)⊗ₜ[K]((Qv p m K w)^k) x) j=h5 ((1:h0)⊗ₜ[K]x) (j+(k:ZM (p^m))):=by
  intro k
  induction k with
  | zero=>intro x j;simp
  | succ k ih =>
   intro x j;rw[pow_succ',AEM]
   have h1:h5 ((1:h0)⊗ₜ[K]Qv p m K w (((Qv p m K w)^k) x)) j=h5 ((1:h0)⊗ₜ[K]((Qv p m K w)^k) x) (j+1):=by simp only[h5,AlgEquiv.trans_apply,h3,h4,j1,j6]
   rw[h1,ih,Nat.cast_succ,add_assoc,add_comm (1:ZM (p^m))]
 have he:FINJ (fun x:AW p m K w=>h5 ((1:h0)⊗ₜ[K]x)):=by intro x y hxy;have h1:(1:h0)⊗ₜ[K]x=(1:h0)⊗ₜ[K]y:=h5.injective hxy;exact Algebra.TensorProduct.includeRight_injective (AM K h0).injective h1
 apply he;ext j
 have hf:h5 ((1:h0)⊗ₜ[K]AM K (AW p m K w) (ANM K a)) j=AM K h0 (ANM K a):=by
  have h1:(1:h0)⊗ₜ[K]AM K (AW p m K w) (ANM K a)=AM h0 (h0⊗[K]AW p m K w) (AM K h0 (ANM K a)):=by rw[TPA,Algebra.algebraMap_self,RHI,ASM,ASM,TPTS,TPS']
  rw[h1,h5.commutes];rfl
 dsimp only;rw[hf,h6,ha]
 have hg:h5 ((1:h0)⊗ₜ[K] ∏ k:Fin (p^m),((Qv p m K w)^k.val) a) j = ∏ k:Fin (p^m),h5 ((1:h0)⊗ₜ[K]((Qv p m K w)^k.val) a) j:=by have hm:(1:h0)⊗ₜ[K](∏ k:Fin (p^m),((Qv p m K w)^k.val) a) = ∏ k:Fin (p^m),(1:h0)⊗ₜ[K]((Qv p m K w)^k.val) a:=map_prod (TPR (R:=K) (A:=h0) (B:=AW p m K w)) _ _;rw[hm,map_prod,Finset.prod_apply]
 rw[hg];simp_rw[hd];let hh:Fin (p^m) ≃ ZM (p^m) :=
  {
   toFun:=fun k=>j+(k.val:ZM (p^m))
   invFun:=fun z=>⟨(z-j).val,ZML _⟩
   left_inv:=fun k=>by
    ext;simp only[add_sub_cancel_left,ZMod.val_natCast,NML k.isLt]
   right_inv:=fun z=>by
    simp only[ZMV,add_sub_cancel] }
 exact (FPE hh _ _ (fun _=>rfl)).symm
lemma Jp (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p m K) (b:Kˣ) (hF:IsField (AW p m K w)):BE K (CP p m K w b) K↔∃ ax:AW p m K w,ANM K ax=(b:K):=by
 let E:=AW p m K w;have h0:0<p^m:=pow_pos (FOT:p.Prime).pos m
 have h2 : ∀ (ax:E) (T:Module.End K E),(∀ x:E,T x=ax*Qv p m K w x)->∀ (n:ℕ) (x:E),(T^n) x=(∏ k∈Finset.range n,((Qv p m K w)^k) ax)*((Qv p m K w)^n) x:=by
  intro ax T hT n
  induction n with
  | zero=>intro x;simp
  | succ n ih =>
   intro x
   calc
    (T^(n+1)) x=T ((T^n) x):=by rw[pow_succ',MEM]
    _=ax*Qv p m K w ((∏ k∈Finset.range n,((Qv p m K w)^k) ax)*((Qv p m K w)^n) x):=by rw[hT,ih]
    _=(ax * ∏ k∈Finset.range n,((Qv p m K w)^(k+1)) ax)*((Qv p m K w)^(n+1)) x:=by
      rw[map_mul,map_prod,<-mul_assoc];congr 1
      .
       congr 1
       refine Finset.prod_congr rfl fun k _ => ?_
       rw[pow_succ'];rfl
      . rw[pow_succ'];rfl
    _=(∏ k∈Finset.range (n+1),((Qv p m K w)^k) ax)*((Qv p m K w)^(n+1)) x:=by rw[Finset.prod_range_succ',pow_zero,AlgEquiv.one_apply,mul_comm ax]
 constructor
 .
  intro hsplit
  obtain ⟨d,hd,⟨eM⟩⟩:=BrauerEquiv.split_algEquiv_matrix hsplit
  have h3:d=p^m:=by
   have h4:=eM.toLinearEquiv.finrank_eq;rw[finrank_cyclicPAlg,Module.finrank_matrix,Fintype.card_fin,MFS,mul_one] at h4
   have h5:d^2=(p^m)^2:=by simpa[sq] using h4.symm
   exact Nat.pow_left_injective (by norm_num:2≠0) h5
  subst h3;let bE:=Ql p K m w;let h6:CP p m K w b≃ₐ[K]Module.End K E:=eM.trans (LinearMap.toMatrixAlgEquiv bE).symm;let : Fld E:=hF.toField;let L:E→ₗ[K]E :=
   {
    toFun:=fun e=>h6 (jw p m K w b e) 1
    map_add':=fun e1 e2=>by simp[map_add]
    map_smul':=fun c e=>by simp[map_smul] }
  have h7:FINJ L:=by
   rw[injective_iff_map_eq_zero];intro e he
   by_contra he0
   have h1:h6 (jw p m K w b 1) 1=0:=by
    calc
     h6 (jw p m K w b 1) 1=h6 (jw p m K w b (e⁻¹ * e)) 1:=by rw[inv_mul_cancel₀ he0]
     _=h6 (jw p m K w b e⁻¹ * jw p m K w b e) 1:=by rw[map_mul]
     _=(h6 (jw p m K w b e⁻¹)*h6 (jw p m K w b e)) 1:=by rw[map_mul]
     _=h6 (jw p m K w b e⁻¹) (L e):=rfl
     _=0:=by rw[he,map_zero]
   rw[map_one (jw p m K w b),map_one h6,MEO] at h1;exact one_ne_zero h1
  have h8:FSUR L:=(BIJF (f:=L) rfl).mp h7;let eL:E≃ₗ[K]E:=LEB L ⟨h7,h8⟩;let h9:CP p m K w b→ₐ[K]Module.End K E :=
   {
    toFun:=fun a=>eL.symm.conj (h6 a)
    map_one':=by ext x;simp
    map_mul':=fun a1 a2=>by ext x;simp[map_mul]
    map_zero':=by simp
    map_add':=fun a1 a2=>by simp[map_add]
    commutes':=fun c=>by
     ext x;simp only[LinearEquiv.conj_apply,LinearMap.comp_apply,AlgEquiv.commutes];change eL.symm (c•eL x)=c•x
     rw[map_smul,eL.symm_apply_apply] }
  have ha : ∀ e x:E,h9 (jw p m K w b e) x=e*x:=by intro e x;change eL.symm (h6 (jw p m K w b e) (eL x))=e*x;have hx:eL x=h6 (jw p m K w b x) 1:=rfl;rw[hx,<-MEM,<-map_mul,<-map_mul];exact eL.symm_apply_apply (e*x)
  let T:Module.End K E:=h9 (jy p m K w b);let ax:E:=T 1
  have hT : ∀ x:E,T x=ax*Qv p m K w x:=by
   intro x
   have h1:x=h9 (jw p m K w b x) 1:=by rw[ha,mul_one]
   conv_lhs=>rw[h1]
   change (h9 (jy p m K w b)*h9 (jw p m K w b x)) 1=ax*Qv p m K w x;rw[<-map_mul,J1,map_mul,MEM,ha,mul_comm]
  refine ⟨ax,?_⟩
  have hb:(T^(p^m)) 1=AM K E (ANM K ax):=by rw[h2 ax T hT (p^m) 1,Qy,AlgEquiv.one_apply,mul_one,Jo,Fin.prod_univ_eq_prod_range (fun k=>((Qv p m K w)^k) ax)]
  have hc:(T^(p^m)) 1=AM K E (b:K):=by
   have hf:T^(p^m)=AM K (Module.End K E) (b:K):=by simp only[T,<-map_pow,J3,AlgHom.commutes]
   rw[hf];exact ASM (b:K) |>.symm
  exact (AM K E).injective (hb.symm.trans hc)
 .
  rintro ⟨ax,hα⟩
  let hg:AW p m K w→ₐ[K]Module.End K (AW p m K w) :=
   {
    toFun:=fun e=>LinearMap.mulLeft K e
    map_one':=by ext x;simp
    map_mul':=fun e1 e2=>by ext x;simp
    map_zero':=by ext x;simp
    map_add':=fun e1 e2=>by ext x;simp[add_mul]
    commutes':=fun c=>by ext x;simp[ASD] }
  let T:Module.End K (AW p m K w) :=
   {
    toFun:=fun x=>ax*Qv p m K w x
    map_add':=fun x1 x2=>by rw[map_add,mul_add]
    map_smul':=fun c x=>by
     simp only[RHI,map_smul,mul_smul_comm] }
  have hh : ∀ e:AW p m K w,T*hg e=hg (Qv p m K w e)*T:=by intro e;ext x;simp only[MEM,T,hg,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.mulLeft_apply,map_mul];ring
  have hi:T^(p^m)=AM K (Module.End K (AW p m K w)) (b:K):=by ext x;rw[h2 ax T (fun _=>rfl) (p^m) x,Qy,AlgEquiv.one_apply,<-Fin.prod_univ_eq_prod_range (fun k=>((Qv p m K w)^k) ax),<-Jo,hα];change AM K (AW p m K w) (b:K)*x=(b:K)•x;exact (ASD (b:K) x).symm
  let F:CP p m K w b→ₐ[K]Module.End K (AW p m K w):=J7 p m hg T hh hi
  have : Nontrivial (Module.End K (AW p m K w)):=by
   refine ⟨⟨1,0,fun h10 => ?_⟩⟩
   have:=LinearMap.congr_fun h10 (1:AW p m K w);simp at this
  have hj:FINJ F:=F.toRingHom.injective
  have hk:MFR K (CP p m K w b)=MFR K (Module.End K (AW p m K w)):=by rw[finrank_cyclicPAlg,(LinearMap.toMatrixAlgEquiv (Ql p K m w)).toLinearEquiv.finrank_eq,Module.finrank_matrix,Fintype.card_fin,MFS,mul_one,sq]
  have hl:FSUR F:=(BIJF (f:=F.toLinearMap) hk).mp hj;let hm:CP p m K w b≃ₐ[K]Mat (Fin (p^m)) (Fin (p^m)) K:=(AEB F ⟨hj,hl⟩).trans (LinearMap.toMatrixAlgEquiv (Ql p K m w));exact (BEO ⟨hm⟩).trans (BEM K K (p^m) h0)
lemma Jq (p m:ℕ)[FP p](K:Type)[Fld K][ChP K p](b:Kˣ):BE K (CP p m K 0 b) K:=by have h0:0<p^m:=pow_pos (FOT:p.Prime).pos m;let h1:=cyclicPAlgSplit p m K 0 0 b (by simp);exact (BEO ⟨h1⟩).trans (BEM K K (p^m) h0)
lemma BrauerEquiv.of_split_by_surjective {K L A:Type}[Fld K][Fld L][Alg K L][Ring A][Alg K A](hsurj:FSUR (AM K L)) (hsplit:BE L (L⊗[K]A) L):BE K A K:=by let h0:K≃ₐ[K]L:=AEB (AID K L) ⟨(AM K L).injective,hsurj⟩;obtain ⟨r,s,hr,hs,⟨eM⟩⟩:=hsplit;let h1:A≃ₐ[K](L⊗[K]A):=(Algebra.TensorProduct.lid K A).symm.trans (Algebra.TensorProduct.congr h0 AlgEquiv.refl);exact ⟨r,s,hr,hs,⟨h1.mapMatrix.trans ((eM.restrictScalars K).trans h0.symm.mapMatrix)⟩⟩
lemma Jr (p:ℕ)[FP p](K:Type)[Fld K][ChP K p](b:Kˣ) : ∀ (n:ℕ) (w:TW p 1 K),∃ e:TW p (n+1) K,BE K (CP p (n+1) K e b) (CP p 1 K w b)
 | 0,w=>⟨w,BrauerEquiv.refl K _⟩
 | n+1,w=>by
  obtain ⟨e,hη⟩:=Jr p K b n w;exact ⟨WV p (n+1) K e,(Jm p (n+1) K e b).trans hη⟩
private lemma Js {p:ℕ}[FP p]{R:Type*}[CR R](x y:TW p 1 R):(x+y).coeff 0=x.coeff 0+y.coeff 0:=by obtain ⟨X,rfl⟩:=WVTS (p:=p) 1 R x;obtain ⟨Y,rfl⟩:=WVTS (p:=p) 1 R y;rw[<-map_add,WVCT,WVCT,WVCT];exact WVA0 X Y
private lemma Jt {p:ℕ}[FP p]{R:Type*}[CR R](x y:TW p 1 R):(x-y).coeff 0=x.coeff 0-y.coeff 0 :=
 eq_sub_of_add_eq (by rw[<-Js,sub_add_cancel])
private lemma Ju {p:ℕ}[FP p]{R:Type*}[CR R]:(1:TW p 1 R).coeff 0=1:=by have h1:(1:TW p 1 R)=WVT 1 (1:WittVector p R):=rfl;rw[h1,WVCT];exact WVO0 p R
private def Jv (K F A:Type)[Fld K][Fld F][Alg K F][Ring A][Alg K A]:Type:=F⊗[K]A
private instance Jw (K F A:Type)[Fld K][Fld F][Alg K F][Ring A][Alg K A]:Ring (Jv K F A) :=
 inferInstanceAs (Ring (F⊗[K]A))
private instance Jx (K F A:Type)[Fld K][Fld F][Alg K F][Ring A][Alg K A]:Alg F (Jv K F A) :=
 inferInstanceAs (Alg F (F⊗[K]A))
private instance Jy (K F A:Type)[Fld K][Fld F][Alg K F][Ring A][Alg K A][ISR A][AIC K A]:ISR (Jv K F A) :=
 isSimpleRing_baseChange K F A
private instance Jz (K F A:Type)[Fld K][Fld F][Alg K F][Ring A][Alg K A][AIC K A]:AIC F (Jv K F A) :=
 isCentral_baseChange K F A
private instance k0 (K F A:Type)[Fld K][Fld F][Alg K F][Ring A][Alg K A][FDi K A]:FDi F (Jv K F A):=by let bA:=MFB K A;exact MFOB (bA.baseChange F)
private def k1 (K F A:Type)[Fld K][Fld F][Alg K F][Ring A][Alg K A]:(F⊗[K]A)≃ₐ[F]Jv K F A :=
 AlgEquiv.refl
private def k2 (K F L A:Type)[Fld K][Fld F][Fld L][Alg K F][Alg K L][Alg F L][IST K F L][Ring A][Alg K A]:(L⊗[F]Jv K F A)≃ₐ[L](L⊗[K]A):=by
 let bc:=k1 K F A
 let h0:(F⊗[K]A)→ₐ[F](L⊗[K]A):=TPF (((AID L (L⊗[K]A)).restrictScalars F).comp (AID F L)) (TPR:A→ₐ[K](L⊗[K]A)) (fun f a=>by
    change (AM F L f⊗ₜ[K](1:A))*((1:L)⊗ₜ[K]a)=((1:L)⊗ₜ[K]a)*(AM F L f⊗ₜ[K](1:A))
    simp only[TMT,mul_one,one_mul])
 let h2:Jv K F A→ₐ[F](L⊗[K]A):=h0.comp bc.symm.toAlgHom
 have h3 : ∀ (f:F) (a:A),h2 (bc (f⊗ₜ[K]a))=AM F L f⊗ₜ[K]a:=by intro f a;change h0 (bc.symm (bc (f⊗ₜ[K]a)))=_;rw[AESA];change (AM F L f⊗ₜ[K](1:A))*((1:L)⊗ₜ[K]a)=_;rw[TMT,mul_one,one_mul]
 let h4:(L⊗[F]Jv K F A)→ₐ[L](L⊗[K]A):=TPF (AID L (L⊗[K]A)) h2 (fun l x=>by
   obtain ⟨x',rfl⟩:=bc.surjective x
   induction x' using TPI with
   | zero=>rw[map_zero,map_zero];exact CZR _
   | tmul f a=>rw[h3];change (l⊗ₜ[K](1:A))*(AM F L f⊗ₜ[K]a)=(AM F L f⊗ₜ[K]a)*(l⊗ₜ[K](1:A));rw[TMT,TMT,mul_one,one_mul,mul_comm]
   | add x1 x2 ih₁ ih₂ => rw[map_add,map_add];exact ih₁.add_right ih₂)
 let h5:A→ₐ[K](L⊗[F]Jv K F A) :=
  {
   toFun:=fun a=>(1:L)⊗ₜ[F]bc ((1:F)⊗ₜ[K]a)
   map_one':=rfl
   map_mul':=fun a1 a2=>by
    rw[TMT,one_mul,<-map_mul,TMT,one_mul]
   map_zero':=by rw[TPTZ,map_zero,TPTZ]
   map_add':=fun a1 a2=>by
    rw[TPTA,map_add,TPTA]
   commutes':=fun c=>by
    have h1:((1:F)⊗ₜ[K]AM K A c:F⊗[K]A)=AM K F c•((1:F)⊗ₜ[K](1:A):F⊗[K]A):=by rw[ASM,TPTS,algebraMap_smul]
    rw[h1,map_smul,TPTS,TPA,ISTA K F L,ASM (R:=F) (A:=L),TPS']
    rfl }
 let h6:(L⊗[K]A)→ₐ[L](L⊗[F]Jv K F A):=TPF (AID L _) h5 (fun l a=>by
   change (l⊗ₜ[F](1:Jv K F A))*((1:L)⊗ₜ[F]bc ((1:F)⊗ₜ[K]a))=((1:L)⊗ₜ[F]bc ((1:F)⊗ₜ[K]a))*(l⊗ₜ[F](1:Jv K F A))
   simp only[TMT,mul_one,one_mul])
 have h7 : ∀ t:L⊗[K]A,h4 (h6 t)=t:=by
  intro t
  induction t using TPI with
  | zero=>simp
  | tmul l a =>
   have hb:h6 (l⊗ₜ[K]a)=l⊗ₜ[F]bc ((1:F)⊗ₜ[K]a):=by change (l⊗ₜ[F](1:Jv K F A))*((1:L)⊗ₜ[F]bc ((1:F)⊗ₜ[K]a))=_;rw[TMT,mul_one,one_mul]
   rw[hb];change (l⊗ₜ[K](1:A))*h2 (bc ((1:F)⊗ₜ[K]a))=l⊗ₜ[K]a;rw[h3,map_one,TMT,mul_one,one_mul]
  | add t1 t2 ih₁ ih₂ => rw[map_add,map_add,ih₁,ih₂]
 have h8 : ∀ t:L⊗[F]Jv K F A,h6 (h4 t)=t:=by
  intro t
  induction t using TPI with
  | zero=>simp
  | tmul l x =>
   obtain ⟨x',rfl⟩:=bc.surjective x
   induction x' using TPI with
   | zero=>rw[map_zero,TPTZ,map_zero,map_zero]
   | tmul f a =>
    have hf:h4 (l⊗ₜ[F]bc (f⊗ₜ[K]a))=(l*AM F L f)⊗ₜ[K]a:=by change (l⊗ₜ[K](1:A))*h2 (bc (f⊗ₜ[K]a))=_;rw[h3,TMT,one_mul]
    rw[hf]
    have hb:h6 ((l*AM F L f)⊗ₜ[K]a)=(l*AM F L f)⊗ₜ[F]bc ((1:F)⊗ₜ[K]a):=by change ((l*AM F L f)⊗ₜ[F](1:Jv K F A))*((1:L)⊗ₜ[F]bc ((1:F)⊗ₜ[K]a))=_;rw[TMT,mul_one,one_mul]
    rw[hb]
    have h9:l*AM F L f=f•l:=by rw[ASD,mul_comm]
    rw[h9,TPS,<-map_smul,TPS',smul_eq_mul,mul_one]
   | add x1 x2 ih₁ ih₂ => rw[map_add,TPTA,map_add,map_add,ih₁,ih₂]
  | add t1 t2 ih₁ ih₂ => rw[map_add,map_add,ih₁,ih₂]
 exact AEH h4 h6 (AHE h7) (AHE h8)
private def k3 (K F A B:Type)[Fld K][Fld F][Alg K F][Ring A][Alg K A][Ring B][Alg K B]:(F⊗[K](A⊗[K]B))≃ₐ[F](Jv K F A⊗[F]Jv K F B):=by
 let h0:=k1 K F A;let h2:=k1 K F B;let : Alg K (Jv K F A⊗[F]Jv K F B):=Algebra.compHom _ (AM K F);have : IST K F (Jv K F A⊗[F]Jv K F B):=IsScalarTower.of_algebraMap_eq' rfl;let h3:A→ₐ[K](Jv K F A⊗[F]Jv K F B) :=
  {
   toFun:=fun a=>h0 ((1:F)⊗ₜ[K]a)⊗ₜ[F](1:Jv K F B)
   map_one':=rfl
   map_mul':=fun a1 a2=>by
    rw[TMT,mul_one,<-map_mul,TMT,one_mul]
   map_zero':=by rw[TPTZ,map_zero,TPZT]
   map_add':=fun a1 a2=>by
    rw[TPTA,map_add,TPAT]
   commutes':=fun c=>by
    have h1:((1:F)⊗ₜ[K]AM K A c:F⊗[K]A)=AM K F c•((1:F)⊗ₜ[K](1:A):F⊗[K]A):=by rw[ASM,TPTS,algebraMap_smul]
    rw[h1,map_smul,<-TPS'];change AM K F c•(1:Jv K F A⊗[F]Jv K F B)=AM F (Jv K F A⊗[F]Jv K F B) (AM K F c)
    exact (ASM (AM K F c)).symm }
 let h4:B→ₐ[K](Jv K F A⊗[F]Jv K F B) :=
  {
   toFun:=fun b=>(1:Jv K F A)⊗ₜ[F]h2 ((1:F)⊗ₜ[K]b)
   map_one':=rfl
   map_mul':=fun b1 b2=>by
    rw[TMT,one_mul,<-map_mul,TMT,one_mul]
   map_zero':=by rw[TPTZ,map_zero,TPTZ]
   map_add':=fun b1 b2=>by
    rw[TPTA,map_add,TPTA]
   commutes':=fun c=>by
    have h1:((1:F)⊗ₜ[K]AM K B c:F⊗[K]B)=AM K F c•((1:F)⊗ₜ[K](1:B):F⊗[K]B):=by rw[ASM,TPTS,algebraMap_smul]
    rw[h1,map_smul,TPTS];change AM K F c•(1:Jv K F A⊗[F]Jv K F B)=AM F (Jv K F A⊗[F]Jv K F B) (AM K F c)
    exact (ASM (AM K F c)).symm }
 let h5:(A⊗[K]B)→ₐ[K](Jv K F A⊗[F]Jv K F B):=TPF h3 h4 (fun a b=>by
   change (h0 ((1:F)⊗ₜ[K]a)⊗ₜ[F](1:Jv K F B))*((1:Jv K F A)⊗ₜ[F]h2 ((1:F)⊗ₜ[K]b))=((1:Jv K F A)⊗ₜ[F]h2 ((1:F)⊗ₜ[K]b))*(h0 ((1:F)⊗ₜ[K]a)⊗ₜ[F](1:Jv K F B))
   simp only[TMT,mul_one,one_mul])
 let h6:(F⊗[K](A⊗[K]B))→ₐ[F](Jv K F A⊗[F]Jv K F B):=TPF (AID F _) h5 (fun f x=>ACM f (h5 x));let h7:(F⊗[K]A)→ₐ[F](F⊗[K](A⊗[K]B)):=TPF (AID F _) (TPR.comp TPL) (fun f a=>ACM f _);let h8:(F⊗[K]B)→ₐ[F](F⊗[K](A⊗[K]B)):=TPF (AID F _) (TPR.comp TPR) (fun f b=>ACM f _);let h9:Jv K F A→ₐ[F](F⊗[K](A⊗[K]B)):=h7.comp h0.symm.toAlgHom;let ha:Jv K F B→ₐ[F](F⊗[K](A⊗[K]B)):=h8.comp h2.symm.toAlgHom
 have hc : ∀ (f:F) (a:A),h9 (h0 (f⊗ₜ[K]a))=f⊗ₜ[K](a⊗ₜ[K](1:B)):=by intro f a;change h7 (h0.symm (h0 (f⊗ₜ[K]a)))=_;rw[AESA];change (f⊗ₜ[K](1:A⊗[K]B))*((1:F)⊗ₜ[K](a⊗ₜ[K](1:B)))=_;rw[TMT,mul_one,one_mul]
 have hd : ∀ (f:F) (b:B),ha (h2 (f⊗ₜ[K]b))=f⊗ₜ[K]((1:A)⊗ₜ[K]b):=by intro f b;change h8 (h2.symm (h2 (f⊗ₜ[K]b)))=_;rw[AESA];change (f⊗ₜ[K](1:A⊗[K]B))*((1:F)⊗ₜ[K]((1:A)⊗ₜ[K]b))=_;rw[TMT,mul_one,one_mul]
 let he:(Jv K F A⊗[F]Jv K F B)→ₐ[F](F⊗[K](A⊗[K]B)):=TPF h9 ha (fun x y=>by
   obtain ⟨x',rfl⟩:=h0.surjective x;obtain ⟨y',rfl⟩:=h2.surjective y
   induction x' using TPI with
   | zero=>rw[map_zero,map_zero];exact CZL _
   | tmul f1 a =>
    induction y' using TPI with
    | zero=>rw[map_zero,map_zero];exact CZR _
    | tmul f2 b=>rw[hc,hd];change (f1⊗ₜ[K](a⊗ₜ[K](1:B)))*(f2⊗ₜ[K]((1:A)⊗ₜ[K]b))=(f2⊗ₜ[K]((1:A)⊗ₜ[K]b))*(f1⊗ₜ[K](a⊗ₜ[K](1:B)));simp only[TMT,mul_one,one_mul,mul_comm f1 f2]
    | add y1 y2 ih₁ ih₂ => rw[map_add,map_add];exact ih₁.add_right ih₂
   | add x1 x2 ih₁ ih₂ => rw[map_add,map_add];exact ih₁.add_left ih₂)
 have hg : ∀ t:Jv K F A⊗[F]Jv K F B,h6 (he t)=t:=by
  intro t
  induction t using TPI with
  | zero=>simp
  | tmul x y =>
   obtain ⟨x',rfl⟩:=h0.surjective x;obtain ⟨y',rfl⟩:=h2.surjective y
   induction x' using TPI with
   | zero=>rw[map_zero,TPZT,map_zero,map_zero]
   | tmul f1 a =>
    induction y' using TPI with
    | zero=>rw[map_zero,TPTZ,map_zero,map_zero]
    | tmul f2 b =>
     have hb:he (h0 (f1⊗ₜ[K]a)⊗ₜ[F]h2 (f2⊗ₜ[K]b))=(f1*f2)⊗ₜ[K](a⊗ₜ[K]b):=by change h9 (h0 (f1⊗ₜ[K]a))*ha (h2 (f2⊗ₜ[K]b))=_;rw[hc,hd];simp only[TMT,mul_one,one_mul]
     rw[hb]
     have hf:h6 ((f1*f2)⊗ₜ[K](a⊗ₜ[K]b))=(f1*f2)•(h0 ((1:F)⊗ₜ[K]a)⊗ₜ[F]h2 ((1:F)⊗ₜ[K]b)):=by change AM F _ (f1*f2)*((h0 ((1:F)⊗ₜ[K]a)⊗ₜ[F](1:Jv K F B))*((1:Jv K F A)⊗ₜ[F]h2 ((1:F)⊗ₜ[K]b)))=_;rw[TMT,mul_one,one_mul,<-ASD]
     rw[hf,mul_smul,<-TPTS,TPS',<-map_smul,<-map_smul,TPS',TPS',smul_eq_mul,smul_eq_mul,mul_one,mul_one]
    | add y1 y2 ih₁ ih₂ => rw[map_add,TPTA,map_add,map_add,ih₁,ih₂]
   | add x1 x2 ih₁ ih₂ => rw[map_add,TPAT,map_add,map_add,ih₁,ih₂]
  | add t1 t2 ih₁ ih₂ => rw[map_add,map_add,ih₁,ih₂]
 have hh : ∀ t:F⊗[K](A⊗[K]B),he (h6 t)=t:=by
  intro t
  induction t using TPI with
  | zero=>simp
  | tmul f z =>
   induction z using TPI with
   | zero=>rw[TPTZ,map_zero,map_zero]
   | tmul a b =>
    have hf:h6 (f⊗ₜ[K](a⊗ₜ[K]b))=f•(h0 ((1:F)⊗ₜ[K]a)⊗ₜ[F]h2 ((1:F)⊗ₜ[K]b)):=by change AM F _ f*((h0 ((1:F)⊗ₜ[K]a)⊗ₜ[F](1:Jv K F B))*((1:Jv K F A)⊗ₜ[F]h2 ((1:F)⊗ₜ[K]b)))=_;rw[TMT,mul_one,one_mul,<-ASD]
    rw[hf,map_smul];change f•(h9 (h0 ((1:F)⊗ₜ[K]a))*ha (h2 ((1:F)⊗ₜ[K]b)))=f⊗ₜ[K](a⊗ₜ[K]b);rw[hc,hd];simp only[TMT,mul_one,one_mul,TPS',smul_eq_mul]
   | add z1 z2 ih₁ ih₂ => rw[TPTA,map_add,map_add,ih₁,ih₂]
  | add t1 t2 ih₁ ih₂ => rw[map_add,map_add,ih₁,ih₂]
 exact AEH h6 he (AHE hg) (AHE hh)
private lemma k4 {L:Type*}[Fld L](y:L) : ∀ k:ℕ,1 ≤ k->((PX-PC y)^k).coeff (k-1) = -(k:L)*y
 | 0,hk=>by omega
 | 1,_=>by simp
 | k+2,_=>by
  have ih:((PX-PC y)^(k+1)).coeff k = -(((k+1:ℕ):L))*y:=k4 y (k+1) (Nat.succ_pos k);have h0:((PX-PC y)^(k+1)).Monic:=(Polynomial.monic_X_sub_C y).pow (k+1)
  have h1:((PX-PC y)^(k+1)).natDegree=k+1:=by rw[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  have h2:((PX-PC y)^(k+1)).coeff (k+1)=1:=by have hl:((PX-PC y)^(k+1)).leadingCoeff=1:=h0.leadingCoeff;rwa[Polynomial.leadingCoeff,h1] at hl
  change ((PX-PC y)^(k+2)).coeff (k+1) = -(((k+2:ℕ):L))*y;rw[pow_succ,mul_sub,Polynomial.coeff_sub,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,ih,h2,one_mul]
  push_cast
  ring
lemma k5 (p:ℕ)[FP p](K L:Type)[Fld K][ChP K p][Fld L][Alg K L](y:L) (c:K) (hy:y^p=AM K L c) (hy_gen:IAD K ({y} : Set L) = ⊤) (hy_not:y ∉ SRG (AM K L)):MFR K L=p:=by
 have : ChP L p:=charP_of_injective_algebraMap (AM K L).injective p;have h2:0<p:=(FOT:p.Prime).pos;let fK:Polynomial K:=PX^p-PC c;have h3:fK.Monic:=Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr h2))
 have h4:IsIntegral K y:=by
  refine ⟨fK,h3,?_⟩
  simp[fK,hy]
 have h5:minpoly K y∣fK:=minpoly.dvd K y (by simp[fK,hy])
 have h6:fK.map (AM K L)=(PX-PC y)^p:=by have : ChP (Polynomial L) p:=Polynomial.charP;rw[sub_pow_char,<-Polynomial.C_pow,hy];simp[fK]
 have h7:(minpoly K y).map (AM K L)∣(PX-PC y)^p:=by rw[<-h6];exact Polynomial.map_dvd (AM K L) h5
 have h8:Prime (PX-PC y):=Polynomial.prime_X_sub_C y;obtain ⟨k,hkp,hassoc⟩:=(dvd_prime_pow h8 p).mp h7;have h9:((minpoly K y).map (AM K L)).Monic:=(minpoly.monic h4).map (AM K L);have ha:((PX-PC y)^k).Monic:=(Polynomial.monic_X_sub_C y).pow k;have hb:(minpoly K y).map (AM K L)=(PX-PC y)^k:=Polynomial.eq_of_monic_of_associated h9 ha hassoc
 have hc:(minpoly K y).natDegree=k:=by have h1:((minpoly K y).map (AM K L)).natDegree=(minpoly K y).natDegree:=Polynomial.natDegree_map_eq_of_injective (AM K L).injective _;rw[<-h1,hb,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have hd:1 ≤ k:=by rw[<-hc];exact minpoly.natDegree_pos h4
 have he:k=p:=by
  by_contra hne
  have hf:k<p:=lt_of_le_of_ne hkp hne
  have hg:AM K L ((minpoly K y).coeff (k-1)) = -(k:L)*y:=by rw[<-Polynomial.coeff_map,hb,k4 y k hd]
  have hh:(k:K)≠0:=by intro h0;have hi:p∣k:=(CharP.cast_eq_zero_iff K p k).mp h0;have hj:p ≤ k:=Nat.le_of_dvd (by omega) hi;omega
  apply hy_not
  refine ⟨-(k:K)⁻¹ * (minpoly K y).coeff (k-1),?_⟩
  rw[map_mul,map_neg,map_inv₀,map_natCast,hg]
  have hk:(k:L)≠0:=by rw[<-map_natCast (AM K L)];exact (map_ne_zero (AM K L)).mpr hh
  field_simp [hk]
 have hl:MFR K (IAD K ({y} : Set L))=MFR K L:=by rw[hy_gen];exact IntermediateField.finrank_top'
 rw[<-hl,IAD.finrank h4,hc,he]
lemma k6 (p:ℕ)[FP p](K L:Type)[Fld K][ChP K p][Fld L][Alg K L](y1:L) (c:K) (hy₁ : y1^p=AM K L c) : ∀ z:IAD K ({y1} : Set L),∃ k:K,(z:L)^p=AM K L k:=by
 have : ChP L p:=charP_of_injective_algebraMap (AM K L).injective p;let S:IntermediateField K L :=
  {
   carrier:={ x:L | x^p∈SRG (AM K L) }
   add_mem':=by
    rintro a b ⟨ka,hka⟩ ⟨kb,hkb⟩
    exact ⟨ka+kb,by rw[add_pow_char,map_add,hka,hkb]⟩
   zero_mem':=⟨0,by rw[zero_pow (FOT:p.Prime).ne_zero,map_zero]⟩
   mul_mem':=by
    rintro a b ⟨ka,hka⟩ ⟨kb,hkb⟩
    exact ⟨ka*kb,by rw[mul_pow,map_mul,hka,hkb]⟩
   one_mem':=⟨1,by rw[one_pow,map_one]⟩
   inv_mem':=by
    rintro a ⟨ka,hka⟩
    exact ⟨ka⁻¹,by rw[inv_pow,map_inv₀,hka]⟩
   algebraMap_mem':=fun k=>⟨k^p,by rw[map_pow]⟩ }
 have h0:IAD K ({y1} : Set L) ≤ S:=by
  rw[IntermediateField.adjoin_le_iff]
  rintro x rfl
  exact ⟨c,hy₁.symm⟩
 intro z;obtain ⟨k,hk⟩:=h0 z.2;exact ⟨k,hk.symm⟩
set_option maxHeartbeats 800000 in
lemma k7 (p:ℕ)[FP p](K:Type)[Fld K][ChP K p](A:Type)[Ring A][Alg K A][ISR A][AIC K A][FDi K A](b:Kˣ) (L:Type)[Fld L][Alg K L](y:L) (hy:y^p=AM K L (b:K)) (hy_gen:IAD K ({y} : Set L) = ⊤) (hsplit:BE L (L⊗[K]A) L) : ∃ ω : TW p 1 K,BE K A (CP p 1 K ω b):=by
 have h3:0<p:=(FOT:p.Prime).pos;have h4:p.Prime:=FOT
 by_cases hyK:y∈SRG (AM K L)
 .
  obtain ⟨k,hk⟩:=hyK
  have h5:IAD K ({y} : Set L) = ⊥ := by
   rw[eq_bot_iff,IntermediateField.adjoin_le_iff]
   rintro x rfl
   exact IntermediateField.mem_bot.mpr ⟨k,hk⟩
  have h6:FSUR (AM K L):=by
   intro x
   have hx:x∈(⊥ : IntermediateField K L):=by rw[<-h5,hy_gen];trivial
   exact (IntermediateField.mem_bot.mp hx)
  have h7:BE K A K:=BrauerEquiv.of_split_by_surjective h6 hsplit;exact ⟨0,h7.trans (Jq p 1 K b).symm⟩
 .
  have h8:MFR K L=p:=k5 p K L y (b:K) hy hy_gen hyK;have : FDi K L:=Module.finite_of_finrank_pos (by omega);have : ChP L p:=charP_of_injective_algebraMap (AM K L).injective p;have : IsArtinianRing A:=IsArtinianRing.of_finite K A;obtain ⟨n,hn,D,hD_div,hD_alg,hD_fin,⟨eWA⟩⟩:=IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A;let : DivisionRing D:=hD_div;let : Alg K D:=hD_alg;let : FDi K D:=hD_fin;have h9:0<n:=Nat.pos_of_ne_zero hn.out;have hb:BE K A D:=(BEO ⟨eWA⟩).trans (BEM K D n h9)
  have hd:AIC K D:=by
   refine ⟨fun x hx => ?_⟩
   have hf:AIC K (Mat (Fin n) (Fin n) D):=by
    refine ⟨fun M hM => ?_⟩
    have hA:=(AIC.mem_center_iff K).mp (show eWA.symm M∈SCN K A by
     rw[SMC];intro a;have:=SMC.mp hM (eWA a);apply eWA.injective
     simpa[map_mul] using this)
    obtain ⟨c,hc⟩:=hA;rw[Algebra.mem_bot]
    refine ⟨c,?_⟩
    have:=congr_arg eWA hc;simpa[AlgEquiv.commutes] using this.symm
   have hg:Matrix.diagonal (fun _:Fin n=>x)∈SCN K (Mat (Fin n) (Fin n) D):=by rw[SMC];intro M;ext i j;simp only[Matrix.diagonal_mul,Matrix.mul_diagonal];exact SMC.mp hx (M i j)
   obtain ⟨c,hc⟩:=(AIC.mem_center_iff K).mp hg;rw[Algebra.mem_bot]
   refine ⟨c,?_⟩
   have hh:=congr_arg (fun M:Mat (Fin n) (Fin n) D=>M ⟨0,h9⟩ ⟨0,h9⟩) hc;simpa[MAD,MDA] using hh.symm
  have : ISR (L⊗[K]D):=isSimpleRing_baseChange K L D;have : AIC L (L⊗[K]D):=isCentral_baseChange K L D
  have : FDi L (L⊗[K]D):=by let bD:=MFB K D;exact MFOB (bD.baseChange L)
  have hi:BE L (L⊗[K]D) L:=(hb.baseChange L).symm.trans hsplit;obtain ⟨d,hd_pos,⟨eLD⟩⟩:=BrauerEquiv.split_algEquiv_matrix hi
  have hj:MFR K D=d^2:=by
   let bD:=MFB K D
   have h1:MFR L (L⊗[K]D)=MFR K D:=by rw[Module.finrank_eq_card_basis (bD.baseChange L),Fintype.card_fin]
   have h2:=eLD.toLinearEquiv.finrank_eq;rw[h1,Module.finrank_matrix,Fintype.card_fin,MFS,mul_one,<-sq] at h2;exact h2
  let V:=Fin d->L;let hl:D→+*Module.End L V :=
   {
    toFun:=fun a=>Matrix.mulVecLin (eLD ((1:L)⊗ₜ[K]a))
    map_one':=by apply LinearMap.ext;intro v;ext i;change Matrix.mulVec (eLD ((1:L)⊗ₜ[K](1:D))) v i=v i;have h1:(1:L)⊗ₜ[K](1:D)=(1:L⊗[K]D):=rfl;rw[h1,map_one,Matrix.one_mulVec]
    map_mul':=fun a1 a2=>by
     apply LinearMap.ext;intro v;ext i;change Matrix.mulVec (eLD ((1:L)⊗ₜ[K](a1*a2))) v i=Matrix.mulVec (eLD ((1:L)⊗ₜ[K]a1)) (Matrix.mulVec (eLD ((1:L)⊗ₜ[K]a2)) v) i
     have hm:(1:L)⊗ₜ[K](a1*a2)=((1:L)⊗ₜ[K]a1)*((1:L)⊗ₜ[K]a2):=by rw[TMT,one_mul]
     rw[hm,map_mul,Matrix.mulVec_mulVec]
    map_zero':=by apply LinearMap.ext;intro v;ext i;change Matrix.mulVec (eLD ((1:L)⊗ₜ[K](0:D))) v i=0;rw[TPTZ,map_zero,Matrix.zero_mulVec];rfl
    map_add':=fun a1 a2=>by
     apply LinearMap.ext;intro v;ext i;change Matrix.mulVec (eLD ((1:L)⊗ₜ[K](a1+a2))) v i=Matrix.mulVec (eLD ((1:L)⊗ₜ[K]a1)) v i+Matrix.mulVec (eLD ((1:L)⊗ₜ[K]a2)) v i
     rw[TPTA,map_add,Matrix.add_mulVec];rfl }
  let ho:Module D V:=Module.compHom V hl
  have hp : ∀ (l:L) (a:D) (v:V),l•(ho.smul a v)=ho.smul a (l•v):=fun l a v=>(map_smul (hl a) l v).symm
  have hq : @IST K D V _ ho.toSMul _:=by
   refine ⟨fun c a v => ?_⟩
   change Matrix.mulVec (eLD ((1:L)⊗ₜ[K](c•a))) v=c•Matrix.mulVec (eLD ((1:L)⊗ₜ[K]a)) v
   have h1:(1:L)⊗ₜ[K](c•a)=AM K L c•((1:L)⊗ₜ[K]a):=by rw[TPTS,algebraMap_smul]
   rw[h1,map_smul];ext i;simp[Matrix.mulVec,dotProduct,FMS,ASD,mul_assoc]
  have hr:MFR K V=d*p:=by rw[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,h8]
  have ht : @Module.Finite D V _ _ ho:=by let : Module D V:=ho;have : IST K D V:=hq;exact MFOR K D V
  let k := @MFR D V _ _ ho
  have hv:d*p=k*d^2:=by
   let : Module D V:=ho;have : IST K D V:=hq;have : Module.Finite D V:=ht;let hw:=MFB D V;let hz:V≃ₗ[K](Fin k->D) :=
    {
     toFun:=hw.equivFun
     invFun:=hw.equivFun.symm
     left_inv:=hw.equivFun.left_inv
     right_inv:=hw.equivFun.right_inv
     map_add':=hw.equivFun.map_add
     map_smul':=fun c v=>by
      change hw.equivFun (c•v)=c•hw.equivFun v
      rw[<-algebraMap_smul D c v,map_smul,algebraMap_smul] }
   have h1:=hz.finrank_eq;rw[hr,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,hj] at h1;exact h1
  have u0:d∣p:=by
   refine ⟨k,?_⟩
   have h1:d*p=d*(d*k):=by rw[hv];ring
   exact NMLq hd_pos h1
  rcases (Nat.dvd_prime h4).mp u0 with hd1 | hdp
  .
   subst hd1
   have u1:MFR K D=1:=by simpa using hj
   have u2:FBIJ (AID K D):=by
    have u3:FINJ (AID K D):=(AM K D).injective
    have u4:MFR K K=MFR K D:=by rw[MFS,u1]
    exact ⟨u3,(BIJF (f:=(AID K D).toLinearMap) u4).mp u3⟩
   let u5:D≃ₐ[K]K:=(AEB (AID K D) u2).symm;exact ⟨0,hb.trans ((BEO ⟨u5⟩).trans (Jq p 1 K b).symm)⟩
  .
   subst d
   have u6:k=1:=by
    have h1:p*p*1=p*p*k:=by
     have : p*p=k*p^2:=hv
     linarith [sq p]
    exact (NMLq (Nat.mul_pos h3 h3) h1).symm
   let u7:V:=fun _=>1
   have u8:u7≠0:=fun h=>one_ne_zero (congr_fun h ⟨0,h3⟩)
   let : Module D V:=ho;have : IST K D V:=hq;have : Module.Finite D V:=ht;let u9:D→ₗ[D]V:=LinearMap.toSpanSingleton D V u7
   have ua:FINJ u9:=by rw[injective_iff_map_eq_zero];intro a ha;change a•u7=0 at ha;exact (smul_eq_zero.mp ha).resolve_right u8
   have ub:FSUR u9:=by
    have u4:MFR D D=MFR D V:=by rw[MFS];exact u6.symm
    exact (BIJF (f:=u9) u4).mp ua
   let uc:D≃ₗ[D]V:=LEB u9 ⟨ua,ub⟩
   have ud : ∀ a:D,uc a=a•u7:=fun _=>rfl
   let ue:L->D:=fun l=>uc.symm (l•u7)
   have uf : ∀ l:L,ue l•u7=l•u7:=fun l=>uc.apply_symm_apply (l•u7)
   let ug:L→ₐ[K]D :=
    {
     toFun:=ue
     map_one':=by apply ua;change ue 1•u7=(1:D)•u7;rw[uf,one_smul,one_smul]
     map_mul':=fun l1 l2=>by
      apply ua;change ue (l1*l2)•u7=(ue l1*ue l2)•u7;rw[uf,mul_comm l1 l2,mul_smul,<-uf l1];have uh:l2•(ue l1•u7)=ue l1•(l2•u7):=hp l2 (ue l1) u7;rw[uh,<-uf l2,<-mul_smul]
     map_zero':=by apply ua;change ue 0•u7=(0:D)•u7;rw[uf,zero_smul,zero_smul]
     map_add':=fun l1 l2=>by
      apply ua;change ue (l1+l2)•u7=(ue l1+ue l2)•u7;rw[uf,add_smul,add_smul,uf,uf]
     commutes':=fun c=>by
      apply ua;change ue (AM K L c)•u7=AM K D c•u7
      rw[uf,algebraMap_smul,algebraMap_smul] }
   have ui:FINJ ug:=ug.toRingHom.injective;let uj:Module L D:=Module.compHom D ug.toRingHom
   have uk : @IST K L D _ uj.toSMul _:=by
    refine ⟨fun c l a => ?_⟩
    change ug (c•l)*a=c•(ug l*a);rw[map_smul,smul_mul_assoc]
   have ul : @MFR L D _ _ uj=p:=by let : Module L D:=uj;have : IST K L D:=uk;have : Module.Finite L D:=MFOR K L D;have um:=MFM K L D;rw[h8,hj,sq] at um;exact NMLq h3 um
   let z:D:=ug y
   have un:z^p=AM K D (b:K):=by rw[<-map_pow,hy,ug.commutes]
   have uo:z≠0:=by
    intro hz0
    have h0:AM K D (b:K)=0:=by rw[<-un,hz0,zero_pow h4.ne_zero]
    exact b.ne_zero ((map_eq_zero_iff (AM K D) (AM K D).injective).mp h0)
   have up : ∀ a:D,z*a=a*z↔∀ l:L,ug l*a=a*ug l:=by
    intro a;constructor
    .
     intro hza
     let C:IntermediateField K L :=
      {
       carrier:={ l:L | ug l*a=a*ug l }
       add_mem':=fun {l1 l2} h1 h2=>by
        change ug (l1+l2)*a=a*ug (l1+l2);rw[map_add,add_mul,mul_add,h1,h2]
       zero_mem':=by change ug 0*a=a*ug 0;simp
       mul_mem':=fun {l1 l2} h1 h2=>by
        change ug (l1*l2)*a=a*ug (l1*l2);rw[map_mul,mul_assoc,h2,<-mul_assoc,h1,mul_assoc]
       one_mem':=by change ug 1*a=a*ug 1;simp
       inv_mem':=fun {l} h1=>by
        change ug l⁻¹ * a=a*ug l⁻¹
        by_cases hℓ : l=0
        . subst hℓ;simp
        .
         have uq:ug l≠0:=(map_ne_zero ug).mpr hℓ
         have ur:ug l⁻¹ = (ug l)⁻¹ := map_inv₀ ug.toRingHom l;rw[ur]
         calc
          (ug l)⁻¹ * a=(ug l)⁻¹ * (a*(ug l*(ug l)⁻¹)):=by
            rw[mul_inv_cancel₀ uq,mul_one]
          _=(ug l)⁻¹ * ((a*ug l)*(ug l)⁻¹):=by rw[mul_assoc]
          _=(ug l)⁻¹ * ((ug l*a)*(ug l)⁻¹):=by rw[h1]
          _=((ug l)⁻¹ * ug l)*a*(ug l)⁻¹ := by simp only[mul_assoc]
          _=a*(ug l)⁻¹ := by rw[inv_mul_cancel₀ uq,one_mul]
       algebraMap_mem':=fun c=>by
        change ug (AM K L c)*a=a*ug (AM K L c)
        rw[ug.commutes,ACM] }
     have us:C = ⊤ := by
      rw[eq_top_iff,<-hy_gen,IntermediateField.adjoin_le_iff]
      rintro x rfl
      exact hza
     intro l
     have : l∈C:=by rw[us];trivial
     exact this
    . intro hall;exact hall y
   have ut : ∀ (S:Subalgebra K D),(∀ s∈S,s⁻¹∈S)->(∀ l:L,ug l∈S)->(∀ s∈S,s∈SRG ug)∨(∀ a:D,a∈S):=by
    intro S hS_inv hS_L;let : DivisionRing S :=
     {
      inv:=fun s=>⟨s.1⁻¹,hS_inv s.1 s.2⟩
      mul_inv_cancel:=fun s hs=>SEX (mul_inv_cancel₀ (fun h=>hs (SEX h)))
      inv_zero:=SEX inv_zero
      nnqsmul:=_
      qsmul:=_ }
    have uu:FDi K S:=inferInstance;let uv:Module L S:=Module.compHom S
      {
       toFun:=fun l=>⟨ug l,hS_L l⟩
       map_one':=SEX (map_one ug)
       map_mul':=fun _ _=>SEX (map_mul ug _ _)
       map_zero':=SEX (map_zero ug)
       map_add':=fun _ _=>SEX (map_add ug _ _) }
    have uw : @IST K L S _ uv.toSMul _:=by
     refine ⟨fun c l s=>SEX ?_⟩
     change ug (c•l)*s.1=c•(ug l*s.1);rw[map_smul,smul_mul_assoc]
    let ux:Module S D :=
     {
      smul:=fun s a=>s.1*a
      one_smul:=fun a=>one_mul a
      mul_smul:=fun s1 s2 a=>mul_assoc s1.1 s2.1 a
      smul_zero:=fun s=>mul_zero s.1
      smul_add:=fun s a1 a2=>mul_add s.1 a1 a2
      add_smul:=fun s1 s2 a=>add_mul s1.1 s2.1 a
      zero_smul:=fun a=>zero_mul a }
    have uy : @IST K S D _ ux.toSMul _:=by
     refine ⟨fun c s a => ?_⟩
     change (c•s.1)*a=c•(s.1*a);rw[smul_mul_assoc]
    have uz:MFR K L * @MFR L S _ _ uv=MFR K S:=by let : Module L S:=uv;have : IST K L S:=uw;have : Module.Finite L S:=MFOR K L S;exact MFM K L S
    have w0:MFR K S * @MFR S D _ _ ux=MFR K D:=by
     let : Module S D:=ux;have : IST K S D:=uy;have : Module.Finite S D:=MFOR K S D;let w1:=MFB S D;let u5:D≃ₗ[K](Fin (MFR S D)->S) :=
      {
       toFun:=w1.equivFun
       invFun:=w1.equivFun.symm
       left_inv:=w1.equivFun.left_inv
       right_inv:=w1.equivFun.right_inv
       map_add':=w1.equivFun.map_add
       map_smul':=fun c a=>by
        change w1.equivFun (c•a)=c•w1.equivFun a
        rw[<-algebraMap_smul S c a,map_smul,algebraMap_smul] }
     have h1:=u5.finrank_eq;rw[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at h1;exact h1.symm
    let d1 := @MFR L S _ _ uv;let d2 := @MFR S D _ _ ux
    have w2:d1*d2=p:=by
     have h1:p*(d1*d2)=p*p:=by
      calc
       p*(d1*d2)=(p*d1)*d2:=(mul_assoc p d1 d2).symm
       _=MFR K S*d2:=by rw[<-h8,uz]
       _=p*p:=by rw[w0,hj,sq]
     exact NMLq h3 h1
    have w3:d1∣p:=⟨d2,w2.symm⟩
    rcases (Nat.dvd_prime h4).mp w3 with hd1 | hd1
    .
     left
     have w4:MFR K S=p:=by rw[<-uz,h8];change p*d1=p;rw[hd1,mul_one]
     let w5:L→ₗ[K]S :=
      {
       toFun:=fun l=>⟨ug l,hS_L l⟩
       map_add':=fun _ _=>SEX (map_add ug _ _)
       map_smul':=fun _ _=>SEX (map_smul ug _ _) }
     have w6:FINJ w5:=fun l1 l2 h=>ui (congr_arg Subtype.val h)
     have w7:FSUR w5:=(BIJF (f:=w5) (by rw[h8,w4])).mp w6;intro s hs;obtain ⟨l,hℓ⟩:=w7 ⟨s,hs⟩;exact ⟨l,congr_arg Subtype.val hℓ⟩
    .
     right
     have w4:MFR K S=p^2:=by rw[<-uz,h8];change p*d1=p^2;rw[hd1,sq]
     have us:S.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (by rw[hj];exact w4);intro a
     have : a∈S.toSubmodule:=by rw[us];trivial
     exact this
   let w8:Subalgebra K D :=
    {
     carrier:={ a:D | ∀ l:L,ug l*a=a*ug l }
     mul_mem':=fun {a b'} ha hb' l=>by rw[<-mul_assoc,ha,mul_assoc,hb',<-mul_assoc]
     one_mem':=fun l=>by simp
     add_mem':=fun {a b'} ha hb' l=>by rw[mul_add,add_mul,ha,hb']
     zero_mem':=fun l=>by simp
     algebraMap_mem':=fun c l=>(ACM c (ug l)).symm }
   have w9 : ∀ s∈w8,s⁻¹∈w8:=by
    intro s hs l
    by_cases hs0:s=0
    . subst hs0;simp
    .
     calc ug l*s⁻¹ = (s⁻¹ * s)*(ug l*s⁻¹):=by rw[inv_mul_cancel₀ hs0,one_mul]
      _=s⁻¹ * ((s*ug l)*s⁻¹):=by simp only[mul_assoc]
      _=s⁻¹ * ((ug l*s)*s⁻¹):=by rw[hs l]
      _=s⁻¹ * ug l*(s*s⁻¹):=by simp only[mul_assoc]
      _=s⁻¹ * ug l:=by rw[mul_inv_cancel₀ hs0,mul_one]
   have wa : ∀ l:L,ug l∈w8:=fun l1 l2=>by
    rw[<-map_mul,<-map_mul,mul_comm]
   have wb : ∀ a:D,a∈w8↔a∈SRG ug:=by
    rcases ut w8 w9 wa with hsmall | hall
    .
     intro a
     exact ⟨hsmall a,by rintro ⟨l,rfl⟩;exact wa l⟩
    .
     exfalso
     have wc : ∀ l:L,ug l∈SCN K D:=fun l=>by
      rw[SMC];intro a;exact (hall a l).symm
     have wd:FSUR (AM K L):=by intro l;obtain ⟨c,hc⟩:=(AIC.mem_center_iff K).mp (wc l);exact ⟨c,ui (by rw[ug.commutes];exact hc.symm)⟩
     have we:MFR K L=1:=by let wf:=AEB (AID K L) ⟨(AM K L).injective,wd⟩;rw[<-wf.toLinearEquiv.finrank_eq,MFS]
     have : 1<p:=h4.one_lt;omega
   let : Module L D:=uj;have : IST K L D:=uk;have : FDi L D:=MFOR K L D;let wg:Module.End L D :=
    {
     toFun:=fun a=>z*a*z⁻¹
     map_add':=fun a1 a2=>by rw[mul_add,add_mul]
     map_smul':=fun l a=>by
      change z*(ug l*a)*z⁻¹ = ug l*(z*a*z⁻¹)
      have wh:z*ug l=ug l*z:=by change ug y*ug l=ug l*ug y;rw[<-map_mul,<-map_mul,mul_comm]
      rw[<-mul_assoc,wh]
      simp only[mul_assoc] }
   have wi : ∀ (n:ℕ) (a:D),(wg^n) a=z^n*a*(z⁻¹)^n:=by
    intro n
    induction n with
    | zero=>intro a;simp
    | succ n ih=>intro a;rw[pow_succ',MEM,ih];change z*(z^n*a*z⁻¹ ^ n)*z⁻¹ = z^(n+1)*a*z⁻¹ ^ (n+1);rw[pow_succ' z n,pow_succ z⁻¹ n];simp only[mul_assoc]
   have wj:wg^p=1:=by
    ext a;rw[wi,MEO,un,ACM,mul_assoc]
    have wk:Commute z z⁻¹ := by
     show z*z⁻¹ = z⁻¹ * z
     rw[mul_inv_cancel₀ uo,inv_mul_cancel₀ uo]
    have ur:AM K D (b:K)*(z⁻¹)^p=1:=by rw[<-un,<-wk.mul_pow,mul_inv_cancel₀ uo,one_pow]
    rw[ur,mul_one]
   let T:Module.End L D:=wg-1
   have wl:T^p=0:=by
    have : ChP (Polynomial L) p:=Polynomial.charP
    have wm:((PX-1:Polynomial L)^p)=PX^p-1:=by rw[sub_pow_char,one_pow]
    have wn:=congr_arg (PAE (R:=L) wg) wm;simp only[map_pow,map_sub,Polynomial.aeval_X,map_one,wj,sub_self] at wn;exact wn
   have wo : ∀ a:D,a∈LKR T↔a∈SRG ug:=by
    intro a;rw[LMK];change z*a*z⁻¹ - a=0↔a∈SRG ug;rw[sub_eq_zero,<-wb,show a∈w8↔∀ l:L,ug l*a=a*ug l from Iff.rfl,<-up];constructor
    .
     intro h
     calc
      z*a=(z*a*z⁻¹)*z:=by rw[mul_assoc,inv_mul_cancel₀ uo,mul_one]
      _=a*z:=by rw[h]
    .
     intro h
     calc
      z*a*z⁻¹ = a*z*z⁻¹ := by rw[h]
      _=a:=by rw[mul_assoc,mul_inv_cancel₀ uo,mul_one]
   have wp:MFR L (LKR T)=1:=by
    let wq:L≃ₗ[L]LKR T :=
     {
      toFun:=fun l=>⟨ug l,(wo (ug l)).mpr ⟨l,rfl⟩⟩
      invFun:=fun a=>Classical.choose ((wo a.1).mp a.2)
      left_inv:=fun l=>ui (Classical.choose_spec ((wo (ug l)).mp
       ((wo (ug l)).mpr ⟨l,rfl⟩)))
      right_inv:=fun a=>SEX (Classical.choose_spec ((wo a.1).mp a.2))
      map_add':=fun l1 l2=>SEX (map_add ug l1 l2)
      map_smul':=fun l1 l2=>SEX (map_mul ug l1 l2) }
    rw[<-wq.finrank_eq,MFS]
   have wr : ∀ j:ℕ,MFR L (LKR (T^j)) ≤ j:=by
    intro j
    induction j with
    | zero=>rw[pow_zero];have h5:LKR (1:Module.End L D) = ⊥ := LinearMap.ker_id;rw[h5,finrank_bot]
    | succ j ih =>
     let ws:LKR (T^(j+1))→ₗ[L]LKR (T^j) :=
      {
       toFun:=fun a=>⟨T a.1,by
        rw[LMK]
        have h2 : ∀ v:D,(T^j) (T v)=(T^(j+1)) v:=fun v=>by
         rw[pow_succ T j];rfl
        rw[h2 a.1]
        exact LMK.mp a.2⟩
       map_add':=fun a1 a2=>SEX (map_add T a1.1 a2.1)
       map_smul':=fun l a=>SEX (map_smul T l a.1) }
     have wt:MFR L (LKR ws) ≤ MFR L (LKR T):=by
      let wu:LKR ws→ₗ[L]LKR T :=
       {
        toFun:=fun a=>⟨a.1.1,by
         rw[LMK]
         exact congr_arg Subtype.val (LMK.mp a.2)⟩
        map_add':=fun _ _=>rfl
        map_smul':=fun _ _=>rfl }
      have wv:FINJ wu:=by intro a1 a2 h;have ww:(wu a1).1=(wu a2).1:=congr_arg Subtype.val h;exact SEX (SEX ww)
      exact LFLI wv
     have wx:=LRNK ws;have wy:MFR L (LRG ws) ≤ MFR L (LKR (T^j)):=SFL _;omega
   have wz:T^(p-1)≠0:=by
    intro h0
    have us:LKR (T^(p-1)) = ⊤ := by rw[h0,LinearMap.ker_zero]
    have g0:=wr (p-1);rw[us,finrank_top,ul] at g0;omega
   have g1 : ∃ w:D,(T^(p-1)) w≠0:=by
    by_contra hall;push Not at hall
    exact wz (LinearMap.ext hall)
   obtain ⟨w,hw_ne⟩:=g1
   have g2:(T^(p-1)) w∈LKR T:=by rw[LMK,<-MEM,<-pow_succ',NSA h3,wl,LinearMap.zero_apply]
   obtain ⟨l,hℓ⟩:=(wo _).mp g2
   have g3:l≠0:=fun h0=>hw_ne (by rw[<-hℓ,h0,map_zero])
   have g4:2 ≤ p:=h4.two_le;let x:D:=ug l⁻¹ * (T^(p-2)) w
   have g5:T x=1:=by
    have h1:x=l⁻¹•(T^(p-2)) w:=rfl;rw[h1,map_smul]
    have g6:p-2+1=p-1:=by omega
    have h2:T ((T^(p-2)) w)=(T^(p-1)) w:=by rw[<-MEM,<-pow_succ',g6]
    rw[h2,<-hℓ];change ug l⁻¹ * ug l=1;rw[<-map_mul,inv_mul_cancel₀ g3,map_one]
   have g7:z*x*z⁻¹ = x+1:=by have : z*x*z⁻¹ - x=1:=g5;exact eq_add_of_sub_eq' this
   have g8:z*x=(x+1)*z:=by
    calc
     z*x=(z*x*z⁻¹)*z:=by rw[mul_assoc,inv_mul_cancel₀ uo,mul_one]
     _=(x+1)*z:=by rw[g7]
   let c':D:=x^p-x
   have g9:z*c'=c'*z:=by
    have ga : ∀ k:ℕ,z*x^k*z⁻¹ = (x+1)^k:=by
     intro k
     induction k with
     | zero=>simp[mul_inv_cancel₀ uo]
     | succ k ih =>
      calc
       z*x^(k+1)*z⁻¹ = (z*x^k*z⁻¹)*(z*x*z⁻¹):=by
         rw[pow_succ];simp only[mul_assoc,inv_mul_cancel_left₀ uo]
       _=(x+1)^(k+1):=by rw[ih,g7,pow_succ]
    have gb:(x+1)^p=x^p+1:=by
     have : ChP (Polynomial K) p:=Polynomial.charP
     have wm:((PX+1:Polynomial K)^p)=PX^p+1:=by rw[add_pow_char,one_pow]
     have wn:=congr_arg (PAE (R:=K) x) wm;simpa using wn
    have gc:z*c'*z⁻¹ = c':=by simp only[c',mul_sub,sub_mul,ga p,g7,gb];abel
    calc
     z*c'=(z*c'*z⁻¹)*z:=by rw[mul_assoc,inv_mul_cancel₀ uo,mul_one]
     _=c'*z:=by rw[gc]
   have gd:c'∈SRG ug:=(wb c').mp ((up c').mp g9);let ge:Subalgebra K D :=
    {
     carrier:={ a:D | a*c'=c'*a }
     mul_mem':=fun {a1 a2} h1 h2=>by
      change a1*a2*c'=c'*(a1*a2);change a1*c'=c'*a1 at h1;change a2*c'=c'*a2 at h2;rw[mul_assoc,h2,<-mul_assoc,h1,mul_assoc]
     one_mem':=by change 1*c'=c'*1;simp
     add_mem':=fun {a1 a2} h1 h2=>by
      change (a1+a2)*c'=c'*(a1+a2);change a1*c'=c'*a1 at h1;change a2*c'=c'*a2 at h2;rw[add_mul,mul_add,h1,h2]
     zero_mem':=by change 0*c'=c'*0;simp
     algebraMap_mem':=fun r=>ACM r c' }
   have gf : ∀ s∈ge,s⁻¹∈ge:=by
    intro s hs
    by_cases hs0:s=0
    . subst hs0;simp[ge]
    .
     change s⁻¹ * c'=c'*s⁻¹
     calc
      s⁻¹ * c'=s⁻¹ * (c'*(s*s⁻¹)):=by rw[mul_inv_cancel₀ hs0,mul_one]
      _=s⁻¹ * ((c'*s)*s⁻¹):=by rw[mul_assoc]
      _=s⁻¹ * ((s*c')*s⁻¹):=by rw[hs]
      _=(s⁻¹ * s)*c'*s⁻¹ := by simp only[mul_assoc]
      _=c'*s⁻¹ := by rw[inv_mul_cancel₀ hs0,one_mul]
   have gg : ∀ l':L,ug l'∈ge:=by intro l';obtain ⟨ℓc,hℓc⟩:=gd;change ug l'*c'=c'*ug l';rw[<-hℓc,<-map_mul,<-map_mul,mul_comm]
   have gh:x∈ge:=by change x*(x^p-x)=(x^p-x)*x;rw[mul_sub,sub_mul,<-pow_succ',<-pow_succ]
   have gi:x ∉ SRG ug:=by intro hxL;have h0:T x=0:=LMK.mp ((wo x).mpr hxL);rw[g5] at h0;exact one_ne_zero h0
   have gj:c'∈SCN K D:=by
    rcases ut ge gf gg with hsmall | hall
    . exact absurd (hsmall x gh) gi
    .
     rw[SMC]
     intro a;exact hall a
   obtain ⟨c,hc⟩:=(AIC.mem_center_iff K).mp gj;let ω : TW p 1 K:=TWM p ![c]
   let KX:=AAD K ({x} : Set D)
   have gk : ∀ a1 a2:KX,a1*a2=a2*a1:=by
    intro a1 a2;apply SEX
    have gl : ∀ u∈KX,u*x=x*u:=by
     intro u hu
     refine AAI (fun y hy => ?_) (fun r=>ACM r x) (fun u1x u2x _ _ h1 h2=>by rw[add_mul,mul_add,h1,h2]) (fun u1x u2x _ _ h1 h2=>by rw[mul_assoc,h2,<-mul_assoc,h1,mul_assoc]) hu
     rcases Set.mem_singleton_iff.mp hy with rfl;rfl
    have gm : ∀ u∈KX,u*a2.1=a2.1*u:=by
     intro u hu
     refine AAI (fun y hy => ?_) (fun r=>ACM r a2.1) (fun u1x u2x _ _ h1 h2=>by rw[add_mul,mul_add,h1,h2]) (fun u1x u2x _ _ h1 h2=>by rw[mul_assoc,h2,<-mul_assoc,h1,mul_assoc]) hu
     rcases Set.mem_singleton_iff.mp hy with rfl
     exact (gl a2.1 a2.2).symm
    exact gm a1.1 a1.2
   let : CR KX:={ (inferInstance:Ring KX) with mul_comm:=gk }
   have : ChP KX p:=charP_of_injective_algebraMap (AM K KX).injective p;let xK:KX:=⟨x,AAS (SMS x)⟩;let vx:TW p 1 KX:=TWM p ![xK]
   have gn:WF p 1 KX vx-vx=WM p 1 (AM K KX) ω := by ext i;fin_cases i;change ((WF p 1 KX vx-vx).coeff 0).1=((WM p 1 (AM K KX) ω).coeff 0).1;rw[Jt,q5,q0];simpa[vx,ω,xK,c'] using hc
   let go:AW p 1 K ω→ₐ[K]KX:=Qs p vx gn;let gp:AW p 1 K ω→ₐ[K]D:=KX.val.comp go
   have gq:(Qe p 1 K ω).coeff 0=Qi p 0 K ω := by change (Qe p (0+1) K ω).coeff (Fin.last 0)=Qi p 0 K ω;rw[Qj,qx,qm,zero_add (Qi p 0 K ω)]
   have gr:gp (Qi p 0 K ω)=x:=by have gs:=congr_arg (fun t=>t.coeff 0) (Qt p vx gn);simp only[q0,gq,vx,TWCM,Matrix.cons_val_zero] at gs;exact congr_arg Subtype.val gs
   have gt:Qv p 1 K ω (Qi p 0 K ω)=Qi p 0 K ω + 1:=by have gs:=congr_arg (fun t=>t.coeff 0) (Qw p 1 K ω);rw[q0,gq,Js,gq,Ju] at gs;exact gs
   have wh : ∀ e:AW p 1 K ω,z*gp e=gp (Qv p 1 K ω e)*z:=by
    have gu:(Qg p 0 K ω).Monic:=Q8 p _;let pb:Module.Basis (Fin (ARPB gu).dim) K (AW p 1 K ω):=(ARPB gu).basis
    have gv : ∀ k:ℕ,z*gp (Qi p 0 K ω ^ k)=gp (Qv p 1 K ω (Qi p 0 K ω ^ k))*z:=by
     intro k;rw[map_pow,map_pow,map_pow,gt,map_add,map_one,gr]
     induction k with
     | zero=>simp
     | succ k ih=>rw[pow_succ,pow_succ,<-mul_assoc,ih,mul_assoc,g8,<-mul_assoc]
    intro e;have he:e = ∑ k,pb.repr e k•pb k:=(pb.sum_repr e).symm
    conv_lhs=>rw[he]
    conv_rhs=>rw[he]
    rw[map_sum,map_sum,map_sum,FMS,FSM]
    refine FSC rfl fun k _ => ?_
    have gw:pb k=Qi p 0 K ω ^ k.val:=by change (ARPB gu).basis k=ARR (Qg p 0 K ω)^k.val;rw[PBEP];rfl
    rw[map_smul,map_smul,map_smul,mul_smul_comm,smul_mul_assoc,gw,gv]
   have gx:z^(p^1)=AM K D (b:K):=by rw[pow_one];exact un
   let F:CP p 1 K ω b→ₐ[K]D:=J7 p 1 gp z wh gx;have u3:FINJ F:=F.toRingHom.injective
   have u4:MFR K (CP p 1 K ω b)=MFR K D:=by rw[finrank_cyclicPAlg,pow_one,hj]
   have h6:FSUR F:=(BIJF (f:=F.toLinearMap) u4).mp u3;exact ⟨ω,hb.trans (BEO ⟨(AEB F ⟨u3,h6⟩).symm⟩)⟩
theorem albert_cyclicity (p:ℕ)[Fact p.Prime](m:ℕ) (K:Type)[Field K][CharP K p](A:Type)[Ring A][Algebra K A][IsSimpleRing A][Algebra.IsCentral K A][FiniteDimensional K A](b:Kˣ) (L:Type)[Field L][Algebra K L](y:L) (hy:y^(p^m)=algebraMap K L (b:K)) (hy_gen:IntermediateField.adjoin K ({y} : Set L) = ⊤) (hsplit:BrauerEquiv L (L⊗[K]A) L) : ∃ w:TruncatedWittVector p m K,BrauerEquiv K A (CyclicPAlg p m K w b):=by
 induction m generalizing K A b L y with
 | zero =>
  rw[pow_zero,pow_one] at hy
  have h4:IAD K ({y} : Set L) = ⊥ := by
   rw[eq_bot_iff,IntermediateField.adjoin_le_iff]
   rintro x rfl
   exact IntermediateField.mem_bot.mpr ⟨(b:K),hy.symm⟩
  have h5:FSUR (AM K L):=by
   intro x
   have hx:x∈(⊥ : IntermediateField K L):=by rw[<-h4,hy_gen];trivial
   exact IntermediateField.mem_bot.mp hx
  have h6:BE K A K:=BrauerEquiv.of_split_by_surjective h5 hsplit;exact ⟨0,h6.trans (Jq p 0 K b).symm⟩
 | succ m ih =>
  cases m with
  | zero=>rw[pow_one] at hy;exact k7 p K A b L y hy hy_gen hsplit
  | succ m =>
   let h7:L:=y^(p^(m+1))
   have h8:h7^p=AM K L (b:K):=by dsimp only [h7];rw[<-pow_mul,<-pow_succ];exact hy
   let h9:=IAD K ({h7} : Set L)
   have : ChP h9 p:=charP_of_injective_algebraMap (AM K h9).injective p;let ha:h9:=⟨h7,IntermediateField.subset_adjoin K _ (SMS h7)⟩
   have hb:ha≠0:=by
    intro h0;have hc:h7=0:=congr_arg Subtype.val h0
    have hd:AM K L (b:K)=0:=by rw[<-h8,hc,zero_pow (FOT:p.Prime).ne_zero]
    exact b.ne_zero ((map_eq_zero_iff (AM K L) (AM K L).injective).mp hd)
   let he:h9ˣ := UM0 ha hb
   have hf:he^p=Units.map (AM K h9).toMonoidHom b:=by apply UEX;apply SEX;change h7^p=AM K L (b:K);exact h8
   have hg:y^(p^(m+1))=AM h9 L (he:h9):=rfl
   have hh:IAD h9 ({y} : Set L) = ⊤ := by
    rw[eq_top_iff];intro x _
    have hi:IAD K ({y} : Set L) ≤ (IAD h9 ({y} : Set L)).restrictScalars K:=by rw[IntermediateField.adjoin_le_iff];intro t ht;rw[Set.mem_singleton_iff.mp ht];exact IntermediateField.subset_adjoin h9 _ (SMS y)
    have hx:x∈IAD K ({y} : Set L):=by rw[hy_gen];trivial
    exact hi hx
   have hj:BE L (L⊗[h9]Jv K h9 A) L:=(BEO ⟨k2 K h9 L A⟩).trans hsplit;obtain ⟨w',hω'⟩:=ih h9 (Jv K h9 A) he L y hg hh hj
   have hl : ∀ z:h9,∃ k:K,z^p=AM K h9 k:=by intro z;obtain ⟨k,hk⟩:=k6 p K L h7 (b:K) h8 z;exact ⟨k,SEX hk⟩
   choose ηFun hηFun using fun i:Fin (m+1)=>hl (w'.coeff i)
   let hm:TW p (m+1) K:=TWM p ηFun
   have hn:WF p (m+1) h9 w'=WM p (m+1) (AM K h9) hm:=by ext i;apply congr_arg Subtype.val;simp only[q5,q0,hm,TWCM];exact hηFun i
   let ho:TW p (m+2) K:=qk p (m+1) hm
   have hp:BE h9 (Jv K h9 (CP p (m+2) K ho b)) (Jv K h9 A):=by
    have h1:BE h9 (Jv K h9 (CP p (m+2) K ho b)) (CP p (m+2) h9 (WM p (m+2) (AM K h9) ho) (he^p)):=by rw[hf];exact BEO ⟨cyclicPAlgBaseChange p (m+2) K h9 ho b⟩
    have hq:TWT (NLS (m+1)) (WM p (m+2) (AM K h9) ho)=WM p (m+1) (AM K h9) hm:=by rw[q3,qn]
    have h2:BE h9 (CP p (m+2) h9 (WM p (m+2) (AM K h9) ho) (he^p)) (CP p (m+1) h9 (WM p (m+1) (AM K h9) hm) he):=by rw[<-hq];exact Jn p (m+1) h9 (WM p (m+2) (AM K h9) ho) he
    have h3:BE h9 (CP p (m+1) h9 (WM p (m+1) (AM K h9) hm) he) (CP p (m+1) h9 w' he):=by rw[<-hn];exact Jl p (m+1) h9 w' he
    exact h1.trans (h2.trans (h3.trans hω'.symm))
   let hr:=CP p (m+2) K (-ho) b;let hs:=A⊗[K]hr;have : ISR hs:=isSimpleRing_tensorProduct K A hr;have : AIC K hs:=isCentral_tensorProduct K A hr;have : FDi K hs:=inferInstance
   have hu:BE h9 (h9⊗[K]hs) h9:=by
    have hv:BE K (CP p (m+2) K ho b⊗[K]hr) K:=by have hw:=cyclicPAlg_add_left p (m+2) K ho (-ho) b;rw[add_neg_cancel] at hw;exact hw.trans (Jq p (m+2) K b)
    exact (BEO ⟨k3 K h9 A hr⟩).trans <| (BET hp.symm (BrauerEquiv.refl h9 _)).trans <| (BEO ⟨(k3 K h9 _ hr).symm⟩).trans <| (hv.baseChange h9).trans (BEO ⟨Algebra.TensorProduct.rid K h9 h9⟩)
   have hz:ha^p=AM K h9 (b:K):=SEX h8
   have u0:IAD K ({ha} : Set h9) = ⊤ := by
    rw[eq_top_iff];intro z _
    let S':IntermediateField K L:=(IAD K ({ha} : Set h9)).map h9.val
    have hi:h9 ≤ S':=by
     rw[IntermediateField.adjoin_le_iff]
     rintro x rfl
     exact ⟨ha,IntermediateField.subset_adjoin K _ (SMS ha),rfl⟩
    obtain ⟨z',hz',hval⟩:=hi z.2;have u1:z'=z:=SEX hval;rwa[<-u1]
   obtain ⟨w1,hω₁⟩:=k7 p K hs b h9 ha hz u0 hu;obtain ⟨e1,hη₁⟩:=Jr p K b (m+1) w1
   refine ⟨e1+ho,?_⟩
   have u2:BE K (A⊗[K]hr) (CP p (m+2) K e1 b):=hω₁.trans hη₁.symm
   have hL:BE K ((A⊗[K]hr)⊗[K]CP p (m+2) K ho b) A:=by
    have u3:BE K (hr⊗[K]CP p (m+2) K ho b) K:=by have hw:=cyclicPAlg_add_left p (m+2) K (-ho) ho b;rw[neg_add_cancel] at hw;exact hw.trans (Jq p (m+2) K b)
    exact (BrauerEquiv.tensor_assoc K A hr _).trans <| (BET (BrauerEquiv.refl K A) u3).trans (BE1 K A)
   have hR:BE K (CP p (m+2) K e1 b⊗[K]CP p (m+2) K ho b) (CP p (m+2) K (e1+ho) b):=cyclicPAlg_add_left p (m+2) K e1 ho b;exact hL.symm.trans ((BET u2 (BrauerEquiv.refl K _)).trans hR)
private lemma k8 {p n:ℕ}[FP p]{R:Type*}[CR R](x y:TW p (n+1) R):(x+y).coeff 0=x.coeff 0+y.coeff 0:=by obtain ⟨X,rfl⟩:=WVTS (p:=p) (n+1) R x;obtain ⟨Y,rfl⟩:=WVTS (p:=p) (n+1) R y;rw[<-map_add,WVCT,WVCT,WVCT];exact WVA0 X Y
private lemma k9 {p n:ℕ}[FP p]{R:Type*}[CR R](x y:TW p (n+1) R):(x-y).coeff 0=x.coeff 0-y.coeff 0 :=
 eq_sub_of_add_eq (by rw[<-k8,sub_add_cancel])
private lemma kc {p n:ℕ}[FP p]{R:Type*}[CR R](k:ℕ) (x:TW p (n+1) R):(k•x).coeff 0=k•x.coeff 0:=by
 induction k with
 | zero=>simp
 | succ k ih=>rw[succ_nsmul,succ_nsmul,k8,ih]
private lemma kd {p n:ℕ}[FP p]{R:Type*}[CR R]{ix:Type*}(s:Finset ix) (f:ix->TW p (n+1) R):(∑ i∈s,f i).coeff 0 = ∑ i∈s,(f i).coeff 0:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>rw[FSIn ha,FSIn ha,k8,ih]
private lemma ke (p:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p 0 K) (b:Kˣ):BE K (CP p 0 K w b) K:=by
 have h1:MFR K (CP p 0 K w b)=1:=by rw[finrank_cyclicPAlg];simp
 have h0:FBIJ (AID K (CP p 0 K w b)):=by
  have h2:FINJ (AID K (CP p 0 K w b)):=(AM K _).injective
  have h3:MFR K K=MFR K (CP p 0 K w b):=by rw[MFS,h1]
  exact ⟨h2,(BIJF (f:=(AID K (CP p 0 K w b)).toLinearMap) h3).mp h2⟩
 exact BEO ⟨(AEB (AID K _) h0).symm⟩
private lemma kf (p n:ℕ)[FP p](K:Type)[Fld K][ChP K p](w1 w2:TW p n K) (b:Kˣ) (h1:BE K (CP p n K w1 b) K) (h2:BE K (CP p n K w2 b) K):BE K (CP p n K (w1+w2) b) K :=
 (cyclicPAlg_add_left p n K w1 w2 b).symm.trans <|
  (BET h1 h2).trans (BE1 K K)
private lemma kg (p n:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p n K) (b:Kˣ) (k:ℕ) (h:BE K (CP p n K w b) K):BE K (CP p n K (k•w) b) K:=by
 induction k with
 | zero=>rw[zero_smul];exact Jq p n K b
 | succ k ih=>rw[succ_nsmul];exact kf p n K (k•w) w b ih h
private lemma kh (p n:ℕ)[FP p](K:Type)[Fld K][ChP K p]{ix:Type*}(s:Finset ix) (f:ix->TW p n K) (b:Kˣ) (h : ∀ i∈s,BE K (CP p n K (f i) b) K):BE K (CP p n K (∑ i∈s,f i) b) K:=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw[FSEm];exact Jq p n K b
 | insert a s ha ih=>rw[FSIn ha];exact kf p n K (f a) (∑ i∈s,f i) b (h a (Finset.mem_insert_self a s)) (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
private lemma ki (p n:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p n K) (b1 b2:Kˣ) (h1:BE K (CP p n K w b1) K) (h2:BE K (CP p n K w b2) K):BE K (CP p n K w (b1*b2)) K :=
 (Jk p n K w b1 b2).symm.trans <|
  (BET h1 h2).trans (BE1 K K)
private lemma kj (p n:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p n K) (b:Kˣ) (u:ℕ) (h:BE K (CP p n K w b) K):BE K (CP p n K w (b^u)) K:=by
 induction u with
 | zero=>rw[pow_zero];have h0:0<p^n:=pow_pos (FOT:p.Prime).pos n;obtain ⟨e⟩:=Jd p n K w;exact (BEO ⟨e⟩).trans (BEM K K (p^n) h0)
 | succ u ih=>rw[pow_succ];exact ki p n K w (b^u) b ih h
private lemma kk (p n:ℕ)[FP p](K:Type)[Fld K][ChP K p](w:TW p n K) (b:Kˣ) (s:ℕ):BE K (CP p n K ((WF p n K)^[s] w) b) (CP p n K w b):=by
 induction s with
 | zero=>exact BrauerEquiv.refl K _
 | succ s ih=>rw[Function.iterate_succ_apply'];exact (Jl p n K ((WF p n K)^[s] w) b).trans ih
private lemma kl (p:ℕ)[FP p] : ∀ (n:ℕ),(∀ k ≤ n,∀ (F:Type)[Fld F][ChP F p](u:Fˣ),BE F (CP p k F (WT p k F (u:F)) u) F)->∀ (A:TW p n (Polynomial (ZM p))),(∀ i:Fin n,(A.coeff i).eval 0=0)->∀ (F:Type)[Fld F][ChP F p](t:Fˣ),BE F (CP p n F (WM p n (PE2H (j8 p F) (t:F)) A) t) F
 | 0,_,_,_,F,_,_,t=>ke p F _ t
 | n+1,ih_teich,A,hA0,F,_,_,t=>by
  have hp_prime:p.Prime:=FOT;let ev:Polynomial (ZM p)→+*F:=PE2H (j8 p F) (t:F);let P:Polynomial (ZM p):=A.coeff 0;have h2:P.coeff 0=0:=(PC0E P).trans (hA0 0);let B:TW p (n+1) (Polynomial (ZM p)) := ∑ e∈P.support,(P.coeff e).val•WT p (n+1) (Polynomial (ZM p)) (PX^e)
  have h3:B.coeff 0=P:=by
   simp only[B,kd,kc,qf]
   conv_rhs=>rw[P.as_sum_support_C_mul_X_pow]
   refine FSC rfl fun e _ => ?_
   rw[nsmul_eq_mul,<-Polynomial.C_eq_natCast,ZMV]
  have h4:(A-B).coeff 0=0:=by rw[k9,h3,sub_self]
  obtain ⟨A',hA'⟩:=qb p n (Polynomial (ZM p)) (A-B) h4
  have h5 : ∀ i:Fin n,(A'.coeff i).eval 0=0:=by
   have h6:WM p (n+1) (PEH 0) A=0:=by ext i;rw[q0,PCEH,hA0 i];simp
   have h7:WM p (n+1) (PEH 0) B=0:=by
    simp only[B,map_sum,map_nsmul,qh,PCEH]
    refine FSZ fun e he => ?_
    have h8:e≠0:=by intro h0;subst h0;exact (PMSI.mp he) h2
    rw[PEPw,PEX,zero_pow h8,qe,smul_zero]
   have h9:WV p n (ZM p) (WM p n (PEH 0) A')=0:=by rw[<-qc,hA',map_sub,h6,h7,sub_self]
   have h0:WM p n (PEH 0) A'=0:=qa p n (ZM p) (by rw[h9,map_zero]);intro i;have hi:=congr_arg (fun z=>z.coeff i) h0;simpa[PCEH] using hi
  have ha:A=B+WV p n (Polynomial (ZM p)) A':=by rw[hA',add_sub_cancel]
  rw[ha,map_add,qc];apply kf p (n+1) F _ _ t
  .
   have hb:WM p (n+1) ev B = ∑ e∈P.support,(P.coeff e).val•WT p (n+1) F (ev (PX^e)):=by simp only[B,map_sum,map_nsmul,qh]
   change BE F (CP p (n+1) F (WM p (n+1) ev B) t) F;rw[hb];apply kh p (n+1) F P.support _ t;intro e he
   have h8:e≠0:=by intro h0;subst h0;exact (PMSI.mp he) h2
   apply kg p (n+1) F _ t
   have hc:ev (PX^e)=(t:F)^e:=by rw[map_pow];simp only[ev,PCE2,PE2X]
   rw[hc];let s:=padicValNat p e;let d:=e / p^s;have hd:p^s∣e:=pow_padicValNat_dvd;have hf:e=p^s*d:=(Nat.mul_div_cancel' hd).symm
   have hg : ¬ (p∣d):=by
    intro hpd;obtain ⟨q,hq⟩:=hpd
    have hh:p^(s+1)∣e:=by
     refine ⟨q,?_⟩
     rw[hf,hq,pow_succ,mul_assoc]
    have hj:s+1 ≤ padicValNat p e:=(padicValNat_dvd_iff_le h8).mp hh;omega
   have hl:Nat.Coprime p d:=hp_prime.coprime_iff_not_dvd.mpr hg;have hm:Nat.Coprime d (p^(n+1)):=hl.symm.pow_right (n+1)
   have hn : ∀ (r:ℕ) (x:F),(WF p (n+1) F)^[r] (WT p (n+1) F x)=WT p (n+1) F (x^(p^r)):=by
    intro r
    induction r with
    | zero=>intro x;simp
    | succ r ih=>intro x;rw[Function.iterate_succ_apply',ih,qi,<-pow_mul,<-pow_succ]
   have ho:WT p (n+1) F ((t:F)^e)=(WF p (n+1) F)^[s] (WT p (n+1) F ((t^d:Fˣ):F)):=by rw[hn,UVP,<-pow_mul,mul_comm d,<-hf]
   rw[ho]
   refine (kk p (n+1) F _ t s).trans ?_
   have : NeZero (p^(n+1)):=⟨pow_ne_zero (n+1) hp_prime.ne_zero⟩;let du:(ZM (p^(n+1)))ˣ := ZMUC d hm;let u:ℕ:=((du⁻¹ : (ZM (p^(n+1)))ˣ):ZM (p^(n+1))).val
   have hp:((d*u:ℕ):ZM (p^(n+1)))=1:=by rw[NCM,<-ZMCU d hm,show (u:ZM (p^(n+1)))=((du⁻¹ : (ZM (p^(n+1)))ˣ):ZM (p^(n+1))) from ZMV _,<-UVM,mul_inv_cancel,UV1]
   have hr:1 ≤ d*u:=by
    by_contra h0
    have hs:d*u=0:=by omega
    rw[hs,NC0] at hp;have ht:1<p^(n+1):=one_lt_pow₀ hp_prime.one_lt (NS0 n);have : Nontrivial (ZM (p^(n+1))):=ZMNT.mpr (by omega);exact zero_ne_one hp
   have hu:p^(n+1)∣d*u-1:=by
    rw[<-ZMN0]
    have hv:((d*u-1:ℕ):ZM (p^(n+1)))+1=((d*u:ℕ):ZM (p^(n+1))):=by
     have h1:((d*u-1+1:ℕ):ZM (p^(n+1)))=((d*u:ℕ):ZM (p^(n+1))):=by rw[NSA hr]
     simpa[NCA] using h1
    rw[hp] at hv;exact add_right_cancel (hv.trans (zero_add 1).symm)
   obtain ⟨q,hq⟩:=hu
   have hw:d*u=p^(n+1)*q+1:=by omega
   have hx:(t^d)^u=(t^q)^(p^(n+1))*t:=by rw[<-pow_mul,<-pow_mul,hw,pow_add,pow_one,mul_comm q]
   have hy:BE F (CP p (n+1) F (WT p (n+1) F ((t^d:Fˣ):F)) (t^d)) F:=ih_teich (n+1) (le_refl _) F (t^d);have hz:BE F (CP p (n+1) F (WT p (n+1) F ((t^d:Fˣ):F)) ((t^d)^u)) F:=kj p (n+1) F _ (t^d) u hy;rw[hx] at hz;obtain ⟨ePow⟩:=cyclicPAlg_mul_pow_equiv p (n+1) F (WT p (n+1) F ((t^d:Fˣ):F)) t (t^q);exact (BEO ⟨ePow.symm⟩).trans hz
  .
   exact (Jm p n F _ t).trans (kl p n (fun k hk=>ih_teich k (le_trans hk (NLS n))) A' h5 F t)
private lemma km (p:ℕ)[FP p](K:Type)[Fld K][ChP K p](b:K):let w:TW p 1 K:=WT p 1 K b
  ANM K ((Qe p 1 K w).coeff 0)=b:=by
 intro w;let h0:=AW p 1 K w;let h2:h0:=(Qe p 1 K w).coeff 0
 have h3:h2^p-h2=AM K h0 b:=by have h:=congr_arg (fun z=>z.coeff 0) (Qq p 1 K w);rw[Jt,q5,q0,qf] at h;exact h
 have h4 : ∀ k:ℕ,((Qv p 1 K w)^k) h2=h2+(k:h0):=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih =>
   rw[pow_succ',AEM,ih,map_add,map_natCast]
   have h1:Qv p 1 K w h2=h2+1:=by have h:=congr_arg (fun z=>z.coeff 0) (Qw p 1 K w);rw[q0,Js,Ju] at h;exact h
   rw[h1,Nat.cast_succ,add_assoc,add_comm (1:h0)]
 apply (AM K h0).injective;rw[Jo]
 have h5:(∏ k:Fin (p^1),((Qv p 1 K w)^k.val) h2) = ∏ c:ZM p,(h2+(c.val:h0)):=by
  have : NeZero p:=⟨(FOT:p.Prime).ne_zero⟩;let h6:Fin (p^1) ≃ ZM p :=
   {
    toFun:=fun k=>(k.val:ZM p)
    invFun:=fun c=>⟨c.val,by rw[pow_one];exact ZML c⟩
    left_inv:=fun k=>Fin.ext (by
     have hk:k.val<p:=by simpa[pow_one] using k.isLt
     exact ZMNL hk)
    right_inv:=fun c=>ZMV c }
  refine FPE h6 _ _ fun k => ?_
  rw[h4];congr 1
  have hk:k.val<p:=by simpa[pow_one] using k.isLt
  have h7:(h6 k).val=k.val:=ZMNL hk;rw[h7]
 rw[h5]
 have h8 : ∀ c:ZM p,(c.val:h0)=j8 p h0 c:=by intro c;rw[<-map_natCast (j8 p h0),ZMV]
 simp_rw[h8];rw[ja p h2,h3]
set_option maxHeartbeats 800000 in
theorem cyclicPAlg_teich_self_split (p:ℕ)[Fact p.Prime](m:ℕ) (K:Type)[Field K][CharP K p](b:Kˣ):BrauerEquiv K (CyclicPAlg p m K (wittTeich p m K (b:K)) b) K:=by
 induction m using Nat.strong_induction_on generalizing K b with
 | h m ih =>
  match m with
  | 0=>exact ke p K _ b
  | 1 =>
   by_cases hroot : ∃ u1:K,u1^p-u1=(b:K)
   .
    obtain ⟨u1,hx₀⟩:=hroot
    let v:TW p 1 K:=TWM p ![u1]
    have hv:WF p 1 K v-v=WT p 1 K (b:K):=by ext i;fin_cases i;change (WF p 1 K v-v).coeff 0=(WT p 1 K (b:K)).coeff 0;rw[Jt,q5,qf];exact hx₀
    let h4:=cyclicPAlgSplit p 1 K (WT p 1 K (b:K)) v b hv;have h5:0<p^1:=pow_pos (FOT:p.Prime).pos 1;exact (BEO ⟨h4⟩).trans (BEM K K (p^1) h5)
   .
    push Not at hroot
    have hF:IsField (AW p 1 K (WT p 1 K (b:K))):=je p 0 K (WT p 1 K (b:K)) (fun a=>by
      rw[qf]
      exact hroot a)
    rw[Jp p 1 K (WT p 1 K (b:K)) b hF];exact ⟨(Qe p 1 K (WT p 1 K (b:K))).coeff 0,km p K (b:K)⟩
  | m+2 =>
   have h6:p.Prime:=FOT;let R:=Polynomial (ZM p);have : ChP R p:=Polynomial.charP;let h7:TW p (m+2) R:=WT p (m+2) R (PX^p-PX)-(WF p (m+2) R (WT p (m+2) R PX)-WT p (m+2) R PX)
   have h8:h7.coeff 0=0:=by simp only[h7,k9,qf,q5,sub_self]
   obtain ⟨A_poly,hA_poly⟩:=qb p (m+1) R h7 h8
   have h9 : ∀ i:Fin (m+1),(A_poly.coeff i).eval 0=0:=by
    have hb:WM p (m+2) (PEH 0) h7=0:=by
     have hd:PEH (0:ZM p) PX=0:=by simp
     have hf:PEH (0:ZM p) (PX^p-PX)=0:=by simp[zero_pow h6.ne_zero]
     simp only[h7,map_sub,q6,qh];rw[<-map_sub,hf,hd,qe,map_zero,sub_self,sub_self]
    have hg:WV p (m+1) (ZM p) (WM p (m+1) (PEH 0) A_poly)=0:=by rw[<-qc,hA_poly,hb]
    have h0:WM p (m+1) (PEH 0) A_poly=0:=qa p (m+1) (ZM p) (by rw[hg,map_zero]);intro i;have hi:=congr_arg (fun z=>z.coeff i) h0;rw[q0] at hi;exact hi.trans (by simp)
   have hh : ∀ (F:Type) [Fld F] [ChP F p] (t:F),WT p (m+2) F (t^p-t)=(WF p (m+2) F (WT p (m+2) F t)-WT p (m+2) F t)+WV p (m+1) F (WM p (m+1) (PE2H (j8 p F) t) A_poly):=by
    intro F _ _ t;let ev:R→+*F:=PE2H (j8 p F) t;have hj:=congr_arg (WM p (m+2) ev) hA_poly;rw[qc] at hj;simp only[h7,map_sub,q6,qh] at hj;have hl:ev PX=t:=PE2X (j8 p F) t
    have hm:ev (PX^p)=t^p:=by rw[map_pow,hl]
    rw[hm,hl] at hj;exact eq_add_of_sub_eq' hj.symm
   have hn : ∀ (F:Type) [Fld F] [ChP F p] (t:Fˣ),BE F (CP p (m+1) F (WM p (m+1) (PE2H (j8 p F) (t:F)) A_poly) t) F:=by intro F _ _ t;exact kl p (m+1) (fun k hk F' _ _ u=>ih k (by omega) F' u) A_poly h9 F t
   by_cases hroot : ∃ u1:K,u1^p-u1=(b:K)
   .
    obtain ⟨u1,hx₀⟩:=hroot;have : NeZero p:=⟨h6.ne_zero⟩
    have ho:(∏ c:ZM p,(u1+j8 p K c))=(b:K):=by rw[ja p u1,hx₀]
    have hp : ∀ c:ZM p,u1+j8 p K c≠0:=by intro c h0;have hq:(∏ c':ZM p,(u1+j8 p K c'))=0:=FPZ (FMU c) h0;rw[ho] at hq;exact b.ne_zero hq
    let t:ZM p->Kˣ := fun c=>UM0 (u1+j8 p K c) (hp c)
    have hr:(∏ c:ZM p,t c)=b:=by apply UEX;change (Units.coeHom K) (∏ c:ZM p,t c)=(b:K);rw[map_prod];exact ho
    have hs : ∀ c:ZM p,(t c:K)^p-(t c:K)=(b:K):=by intro c;change (u1+j8 p K c)^p-(u1+j8 p K c)=(b:K);rw[add_pow_char,<-map_pow,ZMP,<-hx₀];ring
    have ht : ∀ c:ZM p,BE K (CP p (m+2) K (WT p (m+2) K (b:K)) (t c)) K:=by
     intro c;rw[<-hs c,hh K (t c:K)];apply kf p (m+2) K _ _ (t c)
     .
      let hu:=cyclicPAlgSplit p (m+2) K _ (WT p (m+2) K (t c:K)) (t c) rfl
      have h5:0<p^(m+2):=pow_pos h6.pos (m+2);exact (BEO ⟨hu⟩).trans (BEM K K (p^(m+2)) h5)
     . exact (Jm p (m+1) K _ (t c)).trans (hn K (t c))
    have hw : ∀ s:Finset (ZM p),BE K (CP p (m+2) K (WT p (m+2) K (b:K)) (∏ c∈s,t c)) K:=by
     intro s
     classical
     induction s using Finset.induction_on with
     | empty=>rw[FPEm];obtain ⟨e⟩:=Jd p (m+2) K (WT p (m+2) K (b:K));have h5:0<p^(m+2):=pow_pos h6.pos (m+2);exact (BEO ⟨e⟩).trans (BEM K K (p^(m+2)) h5)
     | insert a s ha ihs=>rw[FPIn ha];exact ki p (m+2) K _ (t a) (∏ c∈s,t c) (ht a) ihs
    have hx:=hw Finset.univ;rwa[hr] at hx
   .
    push Not at hroot
    have hy:IsField (AW p 1 K (WT p 1 K (b:K))):=je p 0 K (WT p 1 K (b:K)) (fun a=>by
      rw[qf];exact hroot a)
    have hz:IsField (AW p (m+2) K (WT p (m+2) K (b:K))):=je p (m+1) K (WT p (m+2) K (b:K)) (fun a=>by
      rw[qf];exact hroot a)
    let u0:=AW p 1 K (WT p 1 K (b:K));let E:=AW p (m+2) K (WT p (m+2) K (b:K));let : Fld u0:=hy.toField;let : Fld E:=hz.toField;let u1:u0:=(Qe p 1 K (WT p 1 K (b:K))).coeff 0
    have u2:u1^p-u1=AM K u0 (b:K):=by have h:=congr_arg (fun z=>z.coeff 0) (Qq p 1 K (WT p 1 K (b:K)));rw[Jt,q5,q0,qf] at h;exact h
    have u3:u1≠0:=by intro h0;rw[h0,zero_pow h6.ne_zero,sub_self] at u2;exact b.ne_zero ((map_eq_zero_iff (AM K u0) (AM K u0).injective).mp u2.symm)
    let u4:u0ˣ := UM0 u1 u3;have u5:ANM K u1=(b:K):=km p K (b:K)
    have u6:1 ≤ m+2:=by omega
    let u7:TW p 1 E:=TWT u6 (Qe p (m+2) K (WT p (m+2) K (b:K)))
    have u8:WF p 1 E u7-u7=WM p 1 (AM K E) (WT p 1 K (b:K)):=by have h:=congr_arg (TWT u6) (Qq p (m+2) K (WT p (m+2) K (b:K)));rw[map_sub,q7,q3,qj] at h;exact h
    let u9:u0→ₐ[K]E:=Qs p u7 u8
    have ua:u9 u1=(Qe p (m+2) K (WT p (m+2) K (b:K))).coeff 0:=by have h:=congr_arg (fun z=>z.coeff 0) (Qt p u7 u8);simpa[u7,u1,TWCT] using h
    let : Alg u0 E:=u9.toRingHom.toAlgebra;have : IST K u0 E:=ISTO (fun c=>(u9.commutes c).symm);let ub:TW p (m+1) u0:=WM p (m+1) (PE2H (j8 p u0) u1) A_poly
    have uc:WM p (m+2) (AM K u0) (WT p (m+2) K (b:K))=(WF p (m+2) u0 (WT p (m+2) u0 u1)-WT p (m+2) u0 u1)+WV p (m+1) u0 ub:=by rw[qh,<-u2];exact hh u0 u1
    let y:TW p (m+2) E:=Qe p (m+2) K (WT p (m+2) K (b:K))-WT p (m+2) E (u9 u1)
    have ud:y.coeff 0=0:=by rw[k9,qf,ua,sub_self]
    obtain ⟨v,hv_eq⟩:=qb p (m+1) E y ud
    have ue:WF p (m+1) E v-v=WM p (m+1) (AM u0 E) ub:=by
     apply qa p (m+1) E;rw[map_sub,<-qd,hv_eq,<-qc]
     have h1:WF p (m+2) E y-y=WM p (m+2) (AM K E) (WT p (m+2) K (b:K))-(WF p (m+2) E (WT p (m+2) E (u9 u1))-WT p (m+2) E (u9 u1)):=by simp only[y,map_sub];rw[sub_sub_sub_comm,Qq]
     rw[h1];have h2:=congr_arg (WM p (m+2) (AM u0 E)) uc;rw[<-q2,<-ISTE K u0 E,map_add,map_sub,q6] at h2
     have h3:WM p (m+2) (AM u0 E) (WT p (m+2) u0 u1)=WT p (m+2) E (u9 u1):=by rw[qh];rfl
     rw[h3] at h2;rw[h2,add_sub_cancel_left]
    let uf:AW p (m+1) u0 ub→ₐ[u0]E:=Qs p v ue
    have ug:FSUR uf:=by
     let uh:Subalgebra K E :=
      {
       carrier:=SRG uf
       mul_mem':=fun {x1 x2} hx₁ hx₂ => by
        rcases hx₁ with ⟨a1,rfl⟩
        rcases hx₂ with ⟨a2,rfl⟩
        exact ⟨a1*a2,map_mul uf a1 a2⟩
       one_mem':=⟨1,map_one uf⟩
       add_mem':=fun {x1 x2} hx₁ hx₂ => by
        rcases hx₁ with ⟨a1,rfl⟩
        rcases hx₂ with ⟨a2,rfl⟩
        exact ⟨a1+a2,map_add uf a1 a2⟩
       zero_mem':=⟨0,map_zero uf⟩
       algebraMap_mem':=fun c=>⟨AM u0 _ (AM K u0 c),by
        rw[uf.commutes,<-ISTA K u0 E]⟩ }
     have ui:u9 u1∈uh:=⟨AM u0 _ u1,uf.commutes u1⟩
     have uj : ∀ i:Fin (m+1),v.coeff i∈uh:=by
      intro i
      refine ⟨(Qe p (m+1) u0 ub).coeff i,?_⟩
      have h:=congr_arg (fun z=>z.coeff i) (Qt p v ue);simpa using h
     have : ChP uh p:=charP_of_injective_algebraMap (AM K uh).injective p;let vR:TW p (m+1) uh:=TWM p (fun i=>⟨v.coeff i,uj i⟩);let xR:uh:=⟨u9 u1,ui⟩;let uk:TW p (m+2) uh:=WV p (m+1) uh vR+WT p (m+2) uh xR
     have ul:WM p (m+2) uh.val.toRingHom uk=Qe p (m+2) K (WT p (m+2) K (b:K)):=by
      rw[map_add,qc,qh]
      have um:WM p (m+1) uh.val.toRingHom vR=v:=by ext i;simp[vR]
      rw[um,hv_eq];change (Qe p (m+2) K (WT p (m+2) K (b:K))-WT p (m+2) E (u9 u1))+WT p (m+2) E (u9 u1)=_;exact sub_add_cancel _ _
     have un:WF p (m+2) uh uk-uk=WM p (m+2) (AM K uh) (WT p (m+2) K (b:K)):=by apply q4 p (m+2) (f:=uh.val.toRingHom) Subtype.val_injective;rw[map_sub,q6,ul,Qq,<-q2];rfl
     let uo:E→ₐ[K]uh:=Qs p uk un
     have up:uh.val.comp uo=AHI K E:=by apply Qu p;have hc:(uh.val.comp uo).toRingHom=uh.val.toRingHom.comp uo.toRingHom:=rfl;rw[hc,q2,Qt,ul];exact (q1 p (m+2) E (Qe p (m+2) K (WT p (m+2) K (b:K)))).symm
     intro e;have he:uh.val (uo e)=e:=congr_arg (fun f=>f e) up;obtain ⟨a,ha⟩:=(uo e).2;exact ⟨a,ha.trans he⟩
    have : FDi u0 E:=MFOR K u0 E
    have uq:MFR u0 E=p^(m+1):=by have ur:=MFM K u0 E;rw[Qn,Qn,pow_one,pow_succ'] at ur;exact NMLq h6.pos ur
    have us:FINJ uf:=(BIJF (f:=uf.toLinearMap) (by rw[Qn,uq])).mpr ug;let eE:AW p (m+1) u0 ub≃ₐ[u0]E:=AEB uf ⟨us,ug⟩;have ut:IsField (AW p (m+1) u0 ub):=MulEquiv.isField hz eE.toRingEquiv.toMulEquiv;have uu:BE u0 (CP p (m+1) u0 ub u4) u0:=hn u0 u4;obtain ⟨g',hγ'⟩:=(Jp p (m+1) u0 ub u4 ut).mp uu;let uv:E:=eE g'
    have uw:ANM u0 uv=u1:=by have h1:ANM u0 (eE g')=ANM u0 g':=ANAE eE g';rw[h1];exact hγ'
    have ux:ANM K uv=(b:K):=by rw[<-ANMN (S:=u0),uw,u5]
    exact (Jp p (m+2) K (WT p (m+2) K (b:K)) b hz).mpr ⟨uv,ux⟩
end
end Palgebra.Mod3


namespace Palgebra.Final
open scoped TensorProduct

private lemma wittMap_eq_mod3 (p m : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : TruncatedWittVector p m R) :
    Palgebra.Mod2.wittMap p m f x = Palgebra.Mod3.wittMap p m f x := by
  ext i
  rw [Palgebra.Mod2.wittMap_coeff]
  rfl

private lemma wittFrob_eq_mod3 (p m : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]
    (x : TruncatedWittVector p m R) :
    Palgebra.Mod2.wittFrob p m R x = Palgebra.Mod3.wittFrob p m R x := by
  ext i
  rw [Palgebra.Mod2.wittFrob_coeff]
  exact (Palgebra.Mod3.q5 p m R x i).symm

private lemma wittTeich_eq_mod3 (p m : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] (a : R) :
    Palgebra.Mod2.wittTeich p m R a = Palgebra.Mod3.wittTeich p m R a :=
  rfl

set_option maxHeartbeats 400000 in
theorem backward_direction (p : ℕ) [hp : Fact p.Prime] (R K A : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p]
    [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A]
    (m : ℕ) (hdim : Module.finrank K A = (p ^ m) ^ 2)
    (h : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
        Palgebra.Mod1.IsTotallyRamifiedMaximal R K A L ∧ IsPurelyInseparable K L) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
      Palgebra.Mod1.IsTotallyRamifiedMaximal R K A L ∧ IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L) := by
  by_cases hm : m = 0
  · subst hm
    have htrK : Palgebra.Mod1.TotallyRamified R K := by
      intro x hx
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
      exact ⟨a, Or.inl (sub_eq_zero.mpr ha.symm)⟩
    have hcycK : IsCyclic (K ≃ₐ[K] K) :=
      ⟨⟨1, fun g => ⟨0, by ext x; simpa using (g.commutes x).symm⟩⟩⟩
    exact ⟨K, inferInstance, Algebra.id K, inferInstance, inferInstance,
      ⟨⟨Algebra.ofId K A⟩, inferInstance, by simp [hdim], htrK⟩, IsGalois.self K, hcycK⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    rcases h with ⟨L, hLF, hKL, hRL, hTower, ⟨hembL, hfinL, hdimL, htrL⟩, hpiL⟩
    let : Field L := hLF
    let : Algebra K L := hKL
    let : Algebra R L := hRL
    have : IsScalarTower R K L := hTower
    have : FiniteDimensional K L := hfinL
    have hdegL : Module.finrank K L = p ^ m :=
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) (hdimL.trans hdim)
    obtain ⟨y, b₀, hb₀_ne, hy_pow, hb₀_norm, hy_gen⟩ :=
      Palgebra.Mod1.totallyRamified_purelyInseparable_exists_gen R K (L := L) hdegL htrL hpiL
    let b : Kˣ := Units.mk0 b₀ hb₀_ne
    have hsplitL : Palgebra.Mod3.BrauerEquiv L (L ⊗[K] A) L := by
      obtain ⟨eL⟩ := Palgebra.Mod1.splits_of_embed K A L hdim hdegL hembL
      exact (Palgebra.Mod3.BrauerEquiv.of_algEquiv ⟨eL⟩).trans
        (Palgebra.Mod3.BrauerEquiv.matrix_left L L (p ^ m) (pow_pos hp.out.pos m))
    obtain ⟨ω, hA_eq⟩ := Palgebra.Mod3.albert_cyclicity p m K A b L y hy_pow hy_gen hsplitL
    let : NontriviallyNormedField K := Palgebra.Mod1.dvrNormedField R K
    have : CompleteSpace K := Palgebra.Mod1.dvrNorm_completeSpace R K
    obtain ⟨C, hC⟩ := Palgebra.Mod2.wild_domination_lemma p m hm_pos K
      (Palgebra.Mod1.dvrNorm_isNonarchimedean R K)
      (fun _ hx => Palgebra.Mod1.dvrNorm_eq_zpow R K hx) ω
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hπK_ne : algebraMap R K π ≠ 0 :=
      fun h0 => hπ.ne_zero (IsFractionRing.injective R K (by simpa using h0))
    let πu : Kˣ := Units.mk0 (algebraMap R K π) hπK_ne
    let s : ℕ := C + 1
    let N : ℕ := p ^ m * s - 1
    have hpm_ge2 : 2 ≤ p ^ m := by
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm_pos
    have hN_add : N + 1 = p ^ m * s :=
      Nat.sub_add_cancel (by nlinarith [show 1 ≤ s by omega])
    have hN_not_dvd : ¬ p ∣ N := by
      intro hd
      have h1 : p ∣ p ^ m * s := dvd_mul_of_dvd_left (dvd_pow_self p hm) s
      have h2 : p ∣ 1 := (Nat.dvd_add_right hd).mp (hN_add ▸ h1)
      exact hp.out.not_dvd_one h2
    have hN_gt : p ^ m * C < N := by
      have : p ^ m * s = p ^ m * C + p ^ m := by dsimp [s]; ring
      omega
    let c_u : Kˣ := (πu⁻¹) ^ s
    let b' : Kˣ := c_u ^ (p ^ m) * b
    have hb'_norm : ‖(b' : K)‖ = (2 : ℝ) ^ (N : ℤ) := by
      have hπn : ‖algebraMap R K π‖ = (2 : ℝ)⁻¹ := Palgebra.Mod1.dvrNorm_uniformizer R K hπ
      have hbn : ‖(b : K)‖ = (2 : ℝ)⁻¹ := (hb₀_norm π hπ).trans hπn
      have hcn : ‖(c_u : K)‖ = (2 : ℝ) ^ s := by
        simp [c_u, πu, hπn]
      have h1 : ‖(b' : K)‖ = (2 : ℝ) ^ (s * p ^ m) * (2 : ℝ)⁻¹ := by
        simp [b', hcn, hbn, ← pow_mul]
      rw [h1, ← zpow_natCast (2 : ℝ) (s * p ^ m), ← zpow_neg_one (2 : ℝ),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      have hmul : s * p ^ m = N + 1 := by rw [mul_comm]; exact hN_add.symm
      rw [hmul]; push_cast; ring
    obtain ⟨x, hx_eq, hE_fin, hE_rank, hE_gal, hE_cyc, θ, hθ_ne, hθ_pow⟩ :=
      hC (b' : K) N b'.ne_zero hb'_norm hN_not_dvd hN_gt
    let E := IntermediateField.adjoin K (Set.range (fun i : Fin m => x.coeff i))
    let : Algebra R E := Algebra.compHom E (algebraMap R K)
    have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : FiniteDimensional K E := hE_fin
    have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
    have hθ_val : @spectralNorm K (Palgebra.Mod1.dvrNormedField R K).toNormedField E _ _ θ ^ (p ^ m) =
        @norm K (Palgebra.Mod1.dvrNormedField R K).toNorm (algebraMap R K π) ^ N := by
      rw [hθ_pow, Palgebra.Mod1.dvrNorm_uniformizer R K hπ, inv_pow, zpow_neg, zpow_natCast]
    have hE_tr : Palgebra.Mod1.TotallyRamified R E :=
      (Palgebra.Mod1.finrank_and_totallyRamified_of_coprime_val R K (L := E)
        hE_rank.le hN_not_dvd hθ_ne hπ hθ_val).2
    let xE : TruncatedWittVector p m E :=
      TruncatedWittVector.mk p (fun i => ⟨x.coeff i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩)
    have hxE_eq : Palgebra.Mod3.wittFrob p m E xE - xE =
        Palgebra.Mod3.wittMap p m (algebraMap K E) (ω + Palgebra.Mod3.wittTeich p m K (b' : K)) := by
      apply Palgebra.Mod2.wM_ij p m (algebraMap E (AlgebraicClosure K)).injective
      have hmap_xE : Palgebra.Mod2.wittMap p m (algebraMap E (AlgebraicClosure K)) xE = x := by
        ext i; rw [Palgebra.Mod2.wittMap_coeff]; rfl
      rw [← wittFrob_eq_mod3, ← wittMap_eq_mod3, ← wittTeich_eq_mod3, map_sub,
        Palgebra.Mod2.wittMap_wittFrob, hmap_xE, hx_eq, Palgebra.Mod2.wM_ca]
      rfl
    let η : TruncatedWittVector p m K := ω + Palgebra.Mod3.wittTeich p m K (b' : K)
    have hA_eta : Palgebra.Mod3.BrauerEquiv K A (Palgebra.Mod3.CyclicPAlg p m K η b') := by
      have h1 : Palgebra.Mod3.BrauerEquiv K (Palgebra.Mod3.CyclicPAlg p m K ω b)
          (Palgebra.Mod3.CyclicPAlg p m K ω b') :=
        (Palgebra.Mod3.BrauerEquiv.of_algEquiv
          (Palgebra.Mod3.cyclicPAlg_mul_pow_equiv p m K ω b c_u)).symm
      have h2 : Palgebra.Mod3.BrauerEquiv K (Palgebra.Mod3.CyclicPAlg p m K ω b')
          (Palgebra.Mod3.CyclicPAlg p m K ω b' ⊗[K]
            Palgebra.Mod3.CyclicPAlg p m K (Palgebra.Mod3.wittTeich p m K (b' : K)) b') :=
        (Palgebra.Mod3.BrauerEquiv.tensor_one_right K _).symm.trans
          (Palgebra.Mod3.BrauerEquiv.tensor_congr (Palgebra.Mod3.BrauerEquiv.refl K _)
            (Palgebra.Mod3.cyclicPAlg_teich_self_split p m K b').symm)
      exact hA_eq.trans (h1.trans (h2.trans
        (Palgebra.Mod3.cyclicPAlg_add_left p m K ω (Palgebra.Mod3.wittTeich p m K (b' : K)) b')))
    have hsplitE : Palgebra.Mod1.BrauerEquiv E (E ⊗[K] A) E := by
      have hbc := hA_eta.baseChange E
      have hcp := Palgebra.Mod3.BrauerEquiv.of_algEquiv
        ⟨(Palgebra.Mod3.cyclicPAlgBaseChange p m K E η b').trans
          (Palgebra.Mod3.cyclicPAlgSplit p m E
            (Palgebra.Mod3.wittMap p m (algebraMap K E) η) xE
            (Units.map (algebraMap K E).toMonoidHom b') hxE_eq)⟩
      exact hbc.trans (hcp.trans
        (Palgebra.Mod3.BrauerEquiv.matrix_left E E (p ^ m) (pow_pos hp.out.pos m)))
    have hembE : Nonempty (E →ₐ[K] A) :=
      Palgebra.Mod1.embed_of_splits K A E hdim hE_rank hsplitE
    exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨hembE, hE_fin, by rw [hE_rank, hdim], hE_tr⟩, hE_gal, hE_cyc⟩

end Palgebra.Final

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10829_c2.main := by
  intro p _ R K A _ _ _ _ _ _ _ _ _ _ _ _ _ m hdim
  exact ⟨Palgebra.Mod1.forward_direction p R K A m hdim,
    Palgebra.Final.backward_direction p R K A m hdim⟩
