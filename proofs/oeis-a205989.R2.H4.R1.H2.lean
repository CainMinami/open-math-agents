import OMAReductions.R_oeis_a205989_R2_H4_R1
import Mathlib

/-!
# The analytic consequence of the one-sided prime estimate

Private Wilson A205989 step for Justin Dehorty. The Number Rosette
argument uses this input only through zero location and prime weights.
Analytic proofs selected and adapted with changes from Sernau's
lsernau/abc-lean, 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
following Alpöge, Anonymous and Claude, Apache License 2.0.
The section comments identify the upstream source files. The analytic
argument is prior work. This application isolates it from the proof of
the bound, expressing both sides with the pinned Mathlib definitions.
-/

-- 0  Definitions.NumberField.Radical
section
open Module Real NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)
namespace NumberField
noncomputable def truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ᶠ v ∈ S, v.logNorm) / finrank ℚ K
end NumberField
end

-- 1  Lib.NumberField.House.MeanLogNorm
section
open Module Real
open scoped BigOperators
namespace NumberField
variable {F : Type*} [Field F] [NumberField F]
noncomputable def normalizedLogAbsNorm (x : F) : ℝ := log |(Algebra.norm ℚ x : ℝ)| / finrank ℚ F
@[simp]
theorem normalizedLogAbsNorm_natCast (n : ℕ) : normalizedLogAbsNorm (n : F) = log n := by
  simp [normalizedLogAbsNorm, Algebra.norm_natCast, finrank_pos.ne']
end NumberField
end

-- 2  Lib.Valuation.Congruence
section
namespace Valuation
section Elements
variable {R K Γ ι : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ) {r : Γ}
theorem map_natCast_le_of_dvd {m n : ℕ} (dvd : m ∣ n) : v n ≤ v m := by
  simpa using (integer.integers v).le_of_dvd (Nat.cast_dvd_cast dvd)
end Elements
end Valuation
end

-- 3  Lib.Valuation.Discrete.Basic
section
open WithZero
namespace Valuation
variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K}
def ord (x : K) : ℤ := -log (v x)
@[simp] theorem ord_zero : v.ord 0 = 0 := by simp [ord]
@[simp] theorem ord_one : v.ord 1 = 0 := by simp [ord]
theorem ord_mul (hx : x ≠ 0) (hy : y ≠ 0) : v.ord (x * y) = v.ord x + v.ord y := by
  simp [ord, log_mul, hx, hy, add_comm]
theorem apply_eq_exp_neg_ord (hx : x ≠ 0) : v x = exp (-v.ord x) := by
  rw [ord, neg_neg, exp_log (v.ne_zero_iff.mpr hx)]
theorem le_ord_iff (hx : x ≠ 0) {n : ℤ} : n ≤ v.ord x ↔ v x ≤ exp (-n) := by
  rw [v.apply_eq_exp_neg_ord hx, exp_le_exp, neg_le_neg_iff]
theorem ord_le_ord_iff (hx : x ≠ 0) (hy : y ≠ 0) : v.ord x ≤ v.ord y ↔ v y ≤ v x := by
  rw [v.le_ord_iff hy, ← v.apply_eq_exp_neg_ord hx]
theorem ord_nonneg_iff : 0 ≤ v.ord x ↔ v x ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · rw [v.le_ord_iff hx, neg_zero, exp_zero]
theorem ord_eq_zero_iff (hx : x ≠ 0) : v.ord x = 0 ↔ v x = 1 := by
  rw [v.apply_eq_exp_neg_ord hx, exp_eq_one, neg_eq_zero]
end Valuation
end

-- 4  Lib.Valuation.Discrete.Dedekind
section
open Module Function nonZeroDivisors
namespace IsDedekindDomain.HeightOneSpectrum
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)
noncomputable abbrev ord (x : K) : ℤ := (v.valuation K).ord x
theorem valuation_eq_exp_neg_ord {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-v.ord x) := Valuation.apply_eq_exp_neg_ord _ hx
theorem le_ord_iff {x : K} (hx : x ≠ 0) {n : ℤ} :
    n ≤ v.ord x ↔ v.valuation K x ≤ WithZero.exp (-n) := Valuation.le_ord_iff _ hx
theorem ord_nonneg_iff {x : K} : 0 ≤ v.ord x ↔ v.valuation K x ≤ 1 := Valuation.ord_nonneg_iff _
theorem ord_eq_zero_iff {x : K} (hx : x ≠ 0) : v.ord x = 0 ↔ v.valuation K x = 1 :=
  Valuation.ord_eq_zero_iff _ hx
theorem ord_algebraMap_nonneg (a : R) : 0 ≤ v.ord (algebraMap R K a) :=
  v.ord_nonneg_iff.2 (v.valuation_le_one a)
theorem le_ord_iff_mem_pow {a : R} (ha : a ≠ 0) {e : ℕ} :
    e ≤ v.ord (algebraMap R K a) ↔ a ∈ v.asIdeal ^ e := by
  rw [v.le_ord_iff (by simpa), valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
theorem ord_eq_count (x : K) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have ha : a ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero hx
  rw [FractionalIdeal.count_well_defined K v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx)
    (a := b) (J := .span {a}) (by simp [div_eq_inv_mul])]
  simp [Valuation.ord, valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg (nonZeroDivisors.coe_ne_zero b), neg_add_eq_sub]
open FractionalIdeal in
theorem _root_.FractionalIdeal.le_iff_forall_count_le {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) : I ≤ J ↔ ∀ v : HeightOneSpectrum R, count K v J ≤ count K v I := by
  refine ⟨fun le v ↦ count_mono K v hI le, fun le ↦ (div_le_one₀ hJ.bot_lt).1 ?_⟩
  have nonneg (v) : 0 ≤ count K v (I / J) := by simp [div_eq_mul_inv, count_mul, count_inv, *]
  rw [← finprod_heightOneSpectrum_factorization' K (div_ne_zero hI hJ)]
  refine finprod_induction (· ≤ 1) le_rfl (fun _ _ ↦ mul_le_one') fun v ↦ ?_
  exact zpow_le_one₀ (coeIdeal_ne_zero.2 v.ne_bot).bot_lt coeIdeal_le_one (nonneg v)
theorem count_le_ord {I : FractionalIdeal R⁰ K} {x : K} (hxI : x ∈ I)
    (hx : x ≠ 0) : FractionalIdeal.count K v I ≤ v.ord x := by
  rw [v.ord_eq_count]
  exact FractionalIdeal.count_mono K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (by simpa)
theorem _root_.FractionalIdeal.mem_iff_forall_valuation_le {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    {x : K} : x ∈ I ↔ ∀ v : HeightOneSpectrum R, v.valuation K x ≤ .exp (-I.count K v) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [I.zero_mem]
  rw [← I.spanSingleton_le_iff_mem, FractionalIdeal.le_iff_forall_count_le (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) hI]
  simp only [← ord_eq_count, le_ord_iff _ hx]
variable (K) in
theorem _root_.FractionalIdeal.exists_count_eq {n : HeightOneSpectrum R → ℤ}
    (hn : HasFiniteSupport n) :
    ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ ∀ v, FractionalIdeal.count K v I = n v :=
  ⟨∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ n v,
    finprod_ne_zero fun v ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot),
    fun v ↦ FractionalIdeal.count_finprod K v n hn⟩
theorem hasFiniteSupport_ord (x : K) :
    HasFiniteSupport fun v : HeightOneSpectrum R ↦ v.ord x := by
  simp only [ord_eq_count]
  exact FractionalIdeal.finite_factors _
theorem finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite :=
  Set.Finite.subset (hasFiniteSupport_ord x) fun v hv ↦ (v.ord_eq_zero_iff hx).not.mpr hv
end IsDedekindDomain.HeightOneSpectrum
end

-- 5  Lib.NumberField.Order
section
open Module Function Real
namespace Function.HasFiniteSupport
variable {α : Type*}
theorem intCast {f : α → ℤ} (hf : HasFiniteSupport f) : HasFiniteSupport fun a ↦ (f a : ℝ) :=
  hf.fun_comp (by simp)
end Function.HasFiniteSupport
open NumberField IsDedekindDomain
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace IsDedekindDomain.HeightOneSpectrum
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
noncomputable def p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)
theorem logNorm_pos : 0 < v.logNorm :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
theorem prime_p : v.p.Prime :=
  CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)
omit [NumberField K] in
theorem natCast_mem_iff {n : ℕ} : (n : 𝓞 K) ∈ v.asIdeal ↔ v.p ∣ n := by
  rw [p, ← ringChar.spec, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
instance liesOver_span_p : v.asIdeal.LiesOver (Ideal.span {(v.p : ℤ)}) := by
  rw [p, Ideal.ringChar_quot]
  exact Int.liesOver_span_absNorm v.asIdeal
theorem logNorm_eq_inertiaDeg_mul : v.logNorm = v.asIdeal.inertiaDeg ℤ * log v.p := by
  rw [logNorm, ← Ideal.pow_inertiaDeg v.p v.asIdeal, Nat.cast_pow, log_pow]
theorem valuation_natCast_eq_one_iff {n : ℕ} : v.valuation K n = 1 ↔ ¬v.p ∣ n := by
  rw [← map_natCast (algebraMap (𝓞 K) K), valuation_eq_one_iff_notMem, natCast_mem_iff]
instance liesOver_under : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
omit [NumberField K] [NumberField L] in
variable (L) in
theorem bijOn_asIdeal_primesOver :
    Set.BijOn asIdeal {w | w.under (𝓞 K) = v} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨?maps, asIdeal_injective.injOn, fun P ⟨prime, above⟩ ↦ ?onto⟩
  case maps =>
    rintro w rfl
    exact ⟨w.isPrime, inferInstance⟩
  case onto =>
    exact ⟨⟨P, prime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
      HeightOneSpectrum.ext above.over.symm, rfl⟩
variable (L) in
theorem finite_setOf_under_eq : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v}.Finite :=
  (v.bijOn_asIdeal_primesOver L).finite_iff_finite.2 (Algebra.QuasiFinite.finite_primesOver _)
variable (L) in
theorem sum_ramificationIdx_mul_inertiaDeg : ∑ w ∈ (v.finite_setOf_under_eq L).toFinset,
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  have := (v.finite_setOf_under_eq L).fintype
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).fintype
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← v.asIdeal.sum_ramification_inertia_eq_finrank (𝓞 L),
    ← (v.bijOn_asIdeal_primesOver L).equiv.sum_comp]
  exact Finset.sum_subtype _ (by simp) _
variable (L) in
theorem _root_.NumberField.sum_ramificationIdx_mul_logNorm :
    ∑ w ∈ (v.finite_setOf_under_eq L).toFinset, w.asIdeal.ramificationIdx (𝓞 K) * w.logNorm =
      finrank K L * v.logNorm := by
  rw [← v.sum_ramificationIdx_mul_inertiaDeg L, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain rfl : w.under (𝓞 K) = v := by simpa using hw
  simp [logNorm, ← (w.asIdeal.under (𝓞 K)).absNorm_pow_inertiaDeg w.asIdeal, mul_assoc]
omit [NumberField K] [NumberField L] in
variable (L) in
theorem _root_.NumberField.under_surjective :
    Surjective fun w : HeightOneSpectrum (𝓞 L) ↦ w.under (𝓞 K) := fun v ↦
  have ⟨_, above⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 L)
  ((v.bijOn_asIdeal_primesOver L).surjOn above).imp fun _ ↦ And.left
instance _root_.NumberField.infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 K)) :=
  .of_surjective _ (Rat.HeightOneSpectrum.primesEquiv.surjective.comp (under_surjective (K := ℚ) K))
omit [NumberField K] [NumberField L] in
@[simp] theorem p_under : (w.under (𝓞 K)).p = w.p := by
  simp [p, Ideal.ringChar_quot]
theorem ord_natCast_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    v.ord (a : K) ≤ v.ord (b : K) :=
  (Valuation.ord_le_ord_iff _ (mod_cast ne_zero_of_dvd_ne_zero hb hab) (mod_cast hb)).2
    (Valuation.map_natCast_le_of_dvd _ hab)
end IsDedekindDomain.HeightOneSpectrum
namespace NumberField
noncomputable def primeAverage (b : HeightOneSpectrum (𝓞 K) → ℝ) : ℝ :=
  (∑ᶠ v, b v * v.logNorm) / finrank ℚ K
section PrimeAverage
variable {a b : HeightOneSpectrum (𝓞 K) → ℝ}
theorem primeAverage_mono (hab : ∀ v, a v ≤ b v) (ha : HasFiniteSupport a := by fun_prop)
    (hb : HasFiniteSupport b := by fun_prop) : primeAverage a ≤ primeAverage b := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  let S := (ha.union hb).toFinset
  have left : support (fun v ↦ a v * v.logNorm) ⊆ (S : Set _) := by
    intro v h
    simp only [S, Set.Finite.coe_toFinset, Set.mem_union]
    exact .inl (left_ne_zero_of_mul h)
  have right : support (fun v ↦ b v * v.logNorm) ⊆ (S : Set _) := by
    intro v h
    simp only [S, Set.Finite.coe_toFinset, Set.mem_union]
    exact .inr (left_ne_zero_of_mul h)
  rw [finsum_eq_sum_of_support_subset _ left, finsum_eq_sum_of_support_subset _ right]
  exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hab v) v.logNorm_pos.le
theorem finsum_count_mul_logNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), I.count K v * v.logNorm = log (FractionalIdeal.absNorm I) := by
  obtain rfl | hI := eq_or_ne I 0
  · simp [FractionalIdeal.count_zero]
  obtain ⟨S, hS⟩ : ∃ S : Finset _, ∀ v, v ∈ S ↔ I.count K v ≠ 0 :=
    Set.Finite.exists_finset I.finite_factors
  have factors : ∏ v ∈ S, (v.asIdeal : FractionalIdeal _ K) ^ I.count K v = I := by
    rw [← finprod_eq_prod_of_mulSupport_subset, I.finprod_heightOneSpectrum_factorization' K hI]
    exact mulSupport_subset_iff'.2 (by simp +contextual [hS])
  rw [finsum_eq_sum_of_support_subset (s := S) _ (support_subset_iff'.2 (by simp +contextual [hS]))]
  have h := congr(log (FractionalIdeal.absNorm $factors))
  simp [FractionalIdeal.coeIdeal_absNorm] at h
  rw [log_prod] at h
  · simpa [Real.log_zpow, HeightOneSpectrum.logNorm] using h
  · intro v _
    exact zpow_ne_zero _ (by exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
theorem primeAverage_count (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ FractionalIdeal.count K v I) =
      log (FractionalIdeal.absNorm I) / finrank ℚ K := by
  rw [primeAverage, finsum_count_mul_logNorm]
theorem primeAverage_ord (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord x) = normalizedLogAbsNorm x := by
  simp only [HeightOneSpectrum.ord_eq_count]
  rw [primeAverage_count, FractionalIdeal.absNorm_span_singleton, Rat.cast_abs,
    normalizedLogAbsNorm]
theorem primeAverage_ord_natCast (n : ℕ) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ v.ord (n : K)) = log n := by
  rw [primeAverage_ord, normalizedLogAbsNorm_natCast]
variable (K) in
abbrev primesDividing (m : ℕ) : Set (HeightOneSpectrum (𝓞 K)) := {v | v.p ∣ m}
theorem finite_setOf_p_dvd {n : ℕ} (hn : n ≠ 0) : (primesDividing K n).Finite := by
  simpa [HeightOneSpectrum.valuation_natCast_eq_one_iff] using
    HeightOneSpectrum.finite_setOf_valuation_ne_one (R := 𝓞 K) (K := K) (Nat.cast_ne_zero.2 hn)
end PrimeAverage
section TruncatedCount
variable {S T : Set (HeightOneSpectrum (𝓞 K))}
theorem truncatedCount_eq_primeAverage :
    truncatedCount S = primeAverage (S.indicator fun _ ↦ 1) := by
  simp only [truncatedCount, primeAverage, finsum_mem_def, ← Set.indicator_mul_left, one_mul]
theorem finrank_mul_truncatedCount : finrank ℚ K * truncatedCount S = ∑ᶠ v ∈ S, v.logNorm :=
  mul_div_cancel₀ _ (mod_cast finrank_pos.ne')
theorem truncatedCount_le_log_of_p_dvd {n : ℕ} (hn : n ≠ 0)
    (dvd : ∀ v ∈ S, v.p ∣ n) : truncatedCount S ≤ log n := by
  have finite : S.Finite := (finite_setOf_p_dvd hn).subset dvd
  rw [truncatedCount_eq_primeAverage, ← primeAverage_ord_natCast (K := K)]
  refine primeAverage_mono (Set.indicator_le' (fun v hv ↦ ?_) fun v _ ↦ ?_)
    (finite.subset Set.support_indicator_subset)
    ((HeightOneSpectrum.hasFiniteSupport_ord (n:K)).intCast)
  · exact mod_cast (v.le_ord_iff_mem_pow (K := K) (e := 1) (Nat.cast_ne_zero.2 hn)).2
      (by simpa [v.natCast_mem_iff] using dvd v hv)
  · exact mod_cast v.ord_algebraMap_nonneg (K := K) n
end TruncatedCount
end NumberField
end

-- 6  Lib.NumberField.Galois.ConjugatePrimes
section
open IsDedekindDomain NumberField
open scoped Pointwise
instance IsDedekindDomain.HeightOneSpectrum.instMulAction {R G : Type*} [CommRing R]
    [IsDedekindDomain R] [Group G] [MulSemiringAction G R] : MulAction G (HeightOneSpectrum R) where
  smul g v := ⟨g • v.asIdeal, inferInstance, by simpa using (MulAction.injective g).ne v.ne_bot⟩
  one_smul v := HeightOneSpectrum.ext (one_smul G v.asIdeal)
  mul_smul g h v := HeightOneSpectrum.ext (mul_smul g h v.asIdeal)
namespace NumberField
variable {K L G : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Group G]
  [MulSemiringAction G L] (g : G) (w : HeightOneSpectrum (𝓞 L))
theorem asIdeal_smul : (g • w).asIdeal = g • w.asIdeal := rfl
@[simp] theorem p_smul : (g • w).p = w.p := by
  simp [HeightOneSpectrum.p, Ideal.ringChar_quot, asIdeal_smul]
@[simp] theorem logNorm_smul : (g • w).logNorm = w.logNorm := by
  simp [HeightOneSpectrum.logNorm_eq_inertiaDeg_mul, asIdeal_smul, Ideal.inertiaDeg_smul]
theorem exists_smul_eq_of_under_eq [Finite G] [IsGaloisGroup G K L] {w w' : HeightOneSpectrum (𝓞 L)}
    (eq : w.under (𝓞 K) = w'.under (𝓞 K)) : ∃ g : G, g • w = w' :=
  (Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) G w.asIdeal w'.asIdeal
    congr(($eq).asIdeal)).imp fun _ hg => HeightOneSpectrum.ext hg.symm
end NumberField
end

-- 7  Lib.NumberField.Place.Average
section
open Module Function Real IsDedekindDomain
open scoped BigOperators
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem InfinitePlace.sum_comp_mk_eq_sum_mult_mul (g : InfinitePlace K → ℝ) :
    ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) = ∑ v : InfinitePlace K, v.mult * g v := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]
end NumberField
end

-- 8  Lib.Field.Transcendence.AlgebraicIndependent
section
open Cardinal Set
variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
instance {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance
variable (R A) in
theorem Algebra.IsAlgebraic.countable [IsDomain R] [IsDomain A] [Module.IsTorsionFree R A]
    [Countable R] [Algebra.IsAlgebraic R A] : Countable A :=
  countable_univ_iff.1 <| (Algebraic.countable R A).mono fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a
end

-- 9  Lib.Field.Automorphism.Complex
section
open Cardinal IntermediateField Set
instance Algebra.IsAlgebraic.countable_of_rat (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Countable K :=
  Algebra.IsAlgebraic.countable ℚ K
end

-- 10  Lib.NumberField.Place.ValuationRing
section
open Module Function Real IsDedekindDomain NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace IsDedekindDomain.HeightOneSpectrum
variable [Algebra K L]
variable (K) in
theorem card_inertia (G : Type*) [Group G] [Finite G] [MulSemiringAction G L]
    [IsGaloisGroup G K L] (w : HeightOneSpectrum (𝓞 L)) :
    Nat.card (w.asIdeal.inertia G) = w.asIdeal.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (w.asIdeal.under (𝓞 K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal G]
end IsDedekindDomain.HeightOneSpectrum
end

-- 11  Lib.Port433.Exp
section
namespace MeasureTheory
open Set Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem integral_comp_exp (g : ℝ → E) :
    ∫ x, exp x • g (exp x) = ∫ y in Ioi 0, g y := by
  symm
  rw [← range_exp, ← image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
theorem integrable_comp_exp (g : ℝ → E) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
end MeasureTheory
end

-- 12  Lib.Analysis.Mellin.Basic
section
open Complex MeasureTheory Set
open scoped ENNReal
theorem MeasureTheory.integrable_tsum_of_summable_integral_norm {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] [NormedAddCommGroup E] [CompleteSpace E] {F : ι → α → E}
    (integrable : ∀ i, Integrable (F i) μ) (summable : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨.tsum fun i => (integrable i).aestronglyMeasurable, ?_⟩
  calc ∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ
      ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ := lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum fun i => (integrable i).aestronglyMeasurable.enorm
    _ = ∑' i, ENNReal.ofReal (∫ x, ‖F i x‖ ∂μ) :=
        tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (integrable i)).symm
    _ < ⊤ := summable.tsum_ofReal_lt_top
theorem MeasureTheory.Integrable.tsum_mul_comp_sub {ι : Type*} [Countable ι] {W : ℝ → ℂ}
    (hW : Integrable W) {a : ι → ℂ} (ha : Summable a) (v : ι → ℝ) :
    (Integrable fun u => ∑' i, a i * W (v i - u)) ∧
      ∫ u, ∑' i, a i * W (v i - u) = (∑' i, a i) * ∫ u, W u := by
  have integrable (i) := (hW.comp_sub_left (v i)).const_mul (a i)
  have summable : Summable fun i => ∫ u, ‖a i * W (v i - u)‖ := by
    simpa [integral_const_mul, integral_sub_left_eq_self (‖W ·‖)] using ha.norm.mul_right _
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  simp [← integral_tsum_of_summable_integral_norm integrable summable, integral_const_mul,
    integral_sub_left_eq_self, tsum_mul_right]
section Unfolding
variable {G α : Type*} [AddGroup G] [Countable G] [AddAction G α] [MeasurableSpace α]
  [MeasurableConstVAdd G α]
theorem Measurable.exists_tsum_vadd_eq_one {f : α → ℝ} (hf : Measurable f)
    (summable : ∀ x, Summable fun g : G => f (g +ᵥ x)) (ne : ∀ x, ∃ g : G, f (g +ᵥ x) ≠ 0) :
    ∃ h : α → ℝ≥0∞, Measurable h ∧ ∀ x, ∑' g : G, h ((-g) +ᵥ x) = 1 := by
  let Ω (x) := ∑' g : G, ‖f (g +ᵥ x)‖ₑ
  let h (x) := ‖f x‖ₑ * (Ω x)⁻¹
  have invariant (g : G) (x) : Ω (g +ᵥ x) = Ω x := by
    simp [Ω, add_vadd, ← (Equiv.addRight g).tsum_eq fun g => ‖f (g +ᵥ x)‖ₑ]
  refine ⟨h, hf.enorm.mul (Measurable.tsum (by fun_prop)).inv,
    fun x => ((Equiv.neg G).tsum_eq fun g => h (g +ᵥ x)).trans ?_⟩
  simp only [h, invariant, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (by simpa using ne x)
    (tsum_enorm_ne_top_iff_summable_norm.2 (summable x).norm)
variable {ι : Type*} [Countable ι] (T : ι → α ≃ᵐ α) {μ : Measure α}
  (preserving : ∀ i, MeasurePreserving (T i) μ μ) {h : α → ℝ≥0∞} (hh : Measurable h)
  (unity : ∀ x, ∑' i, h ((T i).symm x) = 1)
include preserving hh unity
theorem MeasureTheory.Measure.sum_map_withDensity :
    sum (fun i => (μ.withDensity h).map (T i)) = μ := by
  ext s hs
  have translate (i) : (μ.withDensity h).map (T i) s = ∫⁻ x in s, h ((T i).symm x) ∂μ := by
    rw [← (preserving i).setLIntegral_comp_preimage hs (by fun_prop), (T i).map_apply,
      withDensity_apply _ ((T i).measurable hs)]
    simp
  calc _ = ∑' i, ∫⁻ x in s, h ((T i).symm x) ∂μ := by simp [Measure.sum_apply _ hs, translate]
    _ = ∫⁻ x in s, ∑' i, h ((T i).symm x) ∂μ := (lintegral_tsum (by fun_prop)).symm
    _ = μ s := by simp [unity]
theorem MeasureTheory.Integrable.tsum_comp_withDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : α → E} (hf : Integrable f μ) :
    Integrable (fun x => ∑' i, f (T i x)) (μ.withDensity h) ∧
      ∫ x, ∑' i, f (T i x) ∂μ.withDensity h = ∫ x, f x ∂μ := by
  set ρ := μ.withDensity h
  have tiling : .sum (fun i => ρ.map (T i)) = μ :=
    Measure.sum_map_withDensity T preserving hh unity
  rw [← tiling] at hf ⊢
  obtain ⟨integrable, summable⟩ :
      (∀ i, Integrable (fun x => f (T i x)) ρ) ∧ Summable fun i => ∫ x, ‖f (T i x)‖ ∂ρ := by
    simpa [integrable_sum_measure_iff, integrable_map_equiv, integral_map_equiv] using! hf
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  simp [← integral_tsum_of_summable_integral_norm integrable summable, integral_sum_measure hf,
    integral_map_equiv]
end Unfolding
section Quotient
variable {Γ A : Type*} [AddCommGroup Γ] [AddCommGroup A] (p : Γ →+ A)
noncomputable def AddMonoidHom.periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : A → E) : A ⧸ p.range → E :=
  Quotient.lift (fun a => ∑' γ, g (p γ + a)) fun a b same => by
    obtain ⟨γ, eq⟩ := QuotientAddGroup.leftRel_apply.1 same
    simp [← (Equiv.addRight γ).tsum_eq fun γ => g (p γ + a), eq, add_assoc]
theorem AddMonoidHom.periodize_mul (g : A → ℂ) (F : A ⧸ p.range → ℂ) :
    p.periodize (fun a => g a * F a) = p.periodize g * F :=
  funext <| Quotient.ind fun a => by
    simp [periodize, tsum_mul_right, (QuotientAddGroup.eq_zero_iff _).2, QuotientAddGroup.mk]
variable [MeasurableSpace A] [MeasurableAdd A] [MeasurableNeg A] {H : AddSubgroup A}
open QuotientAddGroup (measurable_coe)
instance : MeasurableAdd (A ⧸ H) where
  measurable_const_add := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_const_add b))
  measurable_add_const := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_add_const b))
instance : MeasurableNeg (A ⧸ H) :=
  ⟨measurable_from_quotient.2 (measurable_coe.comp measurable_neg)⟩
theorem AddMonoidHom.exists_invariant_measure_integral_periodize [Countable Γ] (μ : Measure A)
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f : A → ℝ} (hf : Measurable f)
    (summable : ∀ a, Summable fun γ => f (p γ + a)) (ne : ∀ a, ∃ γ, f (p γ + a) ≠ 0) :
    ∃ ν : Measure (A ⧸ p.range), ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧
      ∀ g : A → ℂ, Measurable g → Integrable g μ →
        Integrable (p.periodize g) ν ∧ ∫ x, p.periodize g x ∂ν = ∫ a, g a ∂μ := by
  let : AddAction Γ A := .compHom A p
  have : MeasurableConstVAdd Γ A := ⟨fun γ => measurable_const_add (p γ)⟩
  have preserving (γ) := measurePreserving_add_left μ (p γ)
  obtain ⟨h, hh, unity : ∀ a, ∑' γ, h (p (-γ) + a) = 1⟩ := hf.exists_tsum_vadd_eq_one summable ne
  let ρ := μ.withDensity h
  let ν : Measure (A ⧸ p.range) := ρ.map (↑)
  have reflect (b : A) : MeasurePreserving ((b : A ⧸ p.range) - ·) ν ν := by
    refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
    let g (a : A) := h a * F a
    have translates (a : A) : F a = ∑' γ, g (p (-γ) + a) := by
      simp [g, (QuotientAddGroup.eq_zero_iff _).2, ENNReal.tsum_mul_right, unity, -map_neg]
    calc ∫⁻ x, F x ∂ν.map ((b : A ⧸ p.range) - ·)
      _ = ∫⁻ a, F (b - a : A) ∂ρ := by
          rw [lintegral_map hF (by fun_prop), lintegral_map (by fun_prop) measurable_coe]
          rfl
      _ = ∫⁻ a, ∑' γ, g (b - (p γ + a)) ∂ρ := by
          simp only [translates, map_neg, neg_add_eq_sub, sub_add_eq_sub_sub_swap]
      _ = ∫⁻ a, g (b - a) ∂μ := by
          rw [lintegral_tsum (by fun_prop),
            ← Measure.sum_map_withDensity .vadd preserving hh unity, lintegral_sum_measure]
          exact tsum_congr fun γ => (lintegral_map_equiv (g <| b - ·) (.vadd γ)).symm
      _ = ∫⁻ a, g a ∂μ := lintegral_sub_left_eq_self ..
      _ = ∫⁻ x, F x ∂ν := by
          rw [lintegral_map hF measurable_coe,
            lintegral_withDensity_eq_lintegral_mul μ hh (by fun_prop)]
          rfl
  have neg : MeasurePreserving Neg.neg ν ν := by simpa using reflect 0
  have add (b : A) : ν.map ((b : A ⧸ p.range) + ·) = ν := by
    simpa [Function.comp_def] using ((reflect b).comp neg).map_eq
  refine ⟨ν, ⟨Quotient.ind add⟩, ⟨neg.map_eq⟩, fun g hg integrable => ?_⟩
  have measurable : AEStronglyMeasurable (p.periodize g) ν :=
    (measurable_from_quotient.2 (.tsum (by fun_prop))).aestronglyMeasurable
  rw [integrable_map_measure measurable (by fun_prop), integral_map (by fun_prop) measurable]
  exact integrable.tsum_comp_withDensity .vadd preserving hh unity
end Quotient
theorem mellin_comp_exp (f : ℝ → ℂ) (z : ℂ) :
    (MellinConvergent f z ↔ Integrable fun x : ℝ => f x.exp * exp (z * x)) ∧
      mellin f z = ∫ x : ℝ, f x.exp * exp (z * x) := by
  have integrand (x : ℝ) : x.exp • (x.exp : ℂ) ^ (z - 1) • f x.exp = f x.exp * exp (z * x) := by
    rw [cpow_def_of_ne_zero (by simp), ← ofReal_log x.exp_nonneg, Real.log_exp]
    simp [mul_sub, exp_sub, mul_comm z, field]
  simp only [MellinConvergent, mellin, ← integrable_comp_exp, ← integral_comp_exp, integrand,
    and_self]
variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {X : α → ℝ} {φ : α → ℂ} {s : ℂ} {a b : ℝ}
theorem Complex.hasDerivAt_integral_of_norm_le {F : ℂ → α → ℂ}
    (entire : ∀ u, Differentiable ℂ (F · u)) (hF : ∀ z, AEStronglyMeasurable (F z) ν)
    {B : α → ℝ} (hB : Integrable B ν) {U : Set ℂ} (hU : U ∈ nhds s)
    (le : ∀ᵐ u ∂ν, ∀ z ∈ U, ‖F z u‖ ≤ B u) :
    Integrable (fun u => deriv (F · u) s) ν ∧
      HasDerivAt (∫ u, F · u ∂ν) (∫ u, deriv (F · u) s ∂ν) s := by
  let F' (z u) := deriv (F · u) z
  have hF' : AEStronglyMeasurable (F' s) ν :=
    aestronglyMeasurable_of_tendsto_ae _ (fun z => ((hF z).sub (hF s)).const_smul (z - s)⁻¹)
      (.of_forall fun u => (entire u s).hasDerivAt.tendsto_slope)
  obtain ⟨r, pos, inside⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have cauchy : ∀ᵐ u ∂ν, ∀ z ∈ Metric.ball s (r / 2), ‖F' z u‖ ≤ B u / (r / 2) := by
    filter_upwards [le] with u le z hz
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos pos) (entire u).diffContOnCl
      fun w (hw : dist w z = r / 2) => le w (inside ?_)
    grw [Metric.mem_closedBall, dist_triangle w z s, hw, Metric.mem_ball.1 hz, add_halves]
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s (half_pos pos))
    (.of_forall hF) (hB.mono' (hF s) (le.mono fun u le => le s (mem_of_mem_nhds hU))) hF' cauchy
    (hB.div_const _) (.of_forall fun u z _ => (entire u z).hasDerivAt)
theorem Complex.convexOn_norm_mul_exp (c : ℂ) (t : ℝ) :
    ConvexOn ℝ univ fun σ : ℝ => ‖c * exp (σ * t)‖ := by
  simpa [norm_exp] using (convexOn_exp.comp_linearMap (.mulRight ℝ t)).smul (norm_nonneg c)
theorem norm_integral_mul_exp_le {φ : α → ℝ} (nonneg : ∀ u, 0 ≤ φ u)
    (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Icc a b) :
    ‖∫ u, φ u * exp (s * X u) ∂ν‖ ≤
      max (∫ u, φ u * exp (a * X u) ∂ν).re (∫ u, φ u * exp (b * X u) ∂ν).re := by
  obtain ⟨p, q, hp, hq, one, eq⟩ := Icc_subset_segment hs
  let F (z : ℂ) (u) := ‖φ u * exp (z * X u)‖
  have convex (u) : F s u ≤ p * F a u + q * F b u := by
    simpa [F, norm_exp, ← eq] using (convexOn_norm_mul_exp (φ u) (X u)).2 trivial trivial hp hq one
  have positive (t : ℝ) : ∫ u, φ u * exp (t * X u) ∂ν = ∫ u, F t u ∂ν := by
    simp [F, ← integral_complex_ofReal, norm_exp, abs_of_nonneg, nonneg]
  have left := ha.norm.const_mul p
  have right := hb.norm.const_mul q
  grw [norm_integral_le_of_norm_le (left.add right) (.of_forall convex), integral_add' left right,
    integral_const_mul, integral_const_mul, positive, positive]
  exact Convex.combo_le_max _ _ hp hq one
variable (hX : Measurable X)
include hX
theorem aestronglyMeasurable_of_mul_exp (hφ : Integrable (fun u => φ u * exp (s * X u)) ν) :
    AEStronglyMeasurable φ ν := by
  simpa [mul_assoc, ← exp_add] using hφ.1.fun_mul (g := fun u => exp (-(s * X u))) (by fun_prop)
theorem hasDerivAt_integral_mul_exp (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Ioo a b) :
    Integrable (fun u => X u * φ u * exp (s * X u)) ν ∧
      HasDerivAt (fun s => ∫ u, φ u * exp (s * X u) ∂ν) (∫ u, X u * φ u * exp (s * X u) ∂ν) s := by
  have measurable : AEStronglyMeasurable φ ν := aestronglyMeasurable_of_mul_exp hX ha
  let F (z : ℂ) (u) := φ u * exp (z * X u)
  have dominated (u z) (hz : z.re ∈ Icc a b) : ‖F z u‖ ≤ max ‖F a u‖ ‖F b u‖ := by
    simpa [F, norm_exp] using
      (convexOn_norm_mul_exp (φ u) (X u)).le_max_of_mem_Icc trivial trivial hz
  have derivative (u) : deriv (F · u) s = X u * φ u * exp (s * X u) := by simp [F, field]
  simpa only [derivative] using hasDerivAt_integral_of_norm_le (F := F) (by fun_prop) (by fun_prop)
    (ha.norm.sup hb.norm) (continuous_re.continuousAt (Icc_mem_nhds hs.1 hs.2))
    (.of_forall dominated)
theorem differentiable_integral_mul_exp
    (right : ∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp (s * X u)) ν)
    (left : ∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp ((1 - s) * X u)) ν) :
    Differentiable ℂ fun s => ∫ u, φ u * exp (s * X u) ∂ν := by
  intro s
  obtain ⟨b, large, strip⟩ : ∃ b > 1, s.re ∈ Ioo (1 - b) b := ⟨|s.re| + 2, by grind⟩
  exact (hasDerivAt_integral_mul_exp hX (by simpa using left b large) (right b large)
    strip).2.differentiableAt
end

-- 13  Lib.Complex.Holomorphic.LogDerivBound
section
open Filter Metric Topology
theorem Differentiable.meromorphic {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z => (hf.analyticAt z).meromorphicAt
theorem Differentiable.meromorphicOrderAt_eq_zero_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ : ℂ} : meromorphicOrderAt f ρ = 0 ↔ f ρ ≠ 0 :=
  (hf.analyticAt ρ).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
protected theorem Differentiable.dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope
    (Filter.univ_mem : Set.univ ∈ 𝓝 c)).mpr hf.differentiableOn)
theorem Complex.sub_one_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
  ne_zero_of_re_pos (by simpa)
theorem MeromorphicOn.eq_of_eqOn_one_lt_re {f g : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hU : IsPreconnected U) (mem : 2 ∈ U)
    (eq : ∀ s : ℂ, 1 < s.re → f s = g s) {ρ : ℂ} (hρ : ρ ∈ U) (left : AnalyticAt ℂ f ρ)
    (right : AnalyticAt ℂ g ρ) : f ρ = g ρ := by
  have near : f =ᶠ[𝓝 2] g :=
    (Complex.continuous_re.continuousAt.eventually_const_lt (by simp)).mono eq
  have top : meromorphicOrderAt (f - g) ρ = ⊤ := by
    by_contra finite
    exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected hU hρ mem finite
      (meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin_of_mem_nhds (eventuallyEq_iff_sub.1 near)))
  simpa [top, sub_eq_zero] using
    (left.sub right).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
theorem ContinuousAt.tendsto_sub_mul_zero {g : ℂ → ℂ} {ρ : ℂ} (hg : ContinuousAt g ρ) (U : Set ℂ) :
    Tendsto (fun s => (s - ρ) * g s) (𝓝[U] ρ) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by simpa using (tendsto_id.sub_const ρ).mul hg
theorem logDeriv_sub_zpow_mul {g : ℂ → ℂ} {ρ s : ℂ} (n : ℤ) (apart : s - ρ ≠ 0)
    (hg : DifferentiableAt ℂ g s) (ne : g s ≠ 0) :
    logDeriv (fun z => (z - ρ) ^ n * g z) s = n / (s - ρ) + logDeriv g s := by
  rw [logDeriv_mul (f := fun z => (z - ρ) ^ n) s (zpow_ne_zero n apart) ne
    (by fun_prop (disch := exact .inl apart)) hg, logDeriv_fun_zpow (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]
theorem tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f ρ) (order : meromorphicOrderAt f ρ = n) :
    Tendsto (fun s => (s - ρ) * logDeriv f s) (𝓝[≠] ρ) (𝓝 n) := by
  obtain ⟨g, hg, ne, eq : f =ᶠ[𝓝[≠] ρ] fun s => (s - ρ) ^ n * g s⟩ :=
    (meromorphicOrderAt_eq_int_iff hf).1 order
  have regular : ContinuousAt (logDeriv g) ρ := (hg.deriv.div hg ne).continuousAt
  refine tendsto_sub_nhds_zero_iff.1 ((regular.tendsto_sub_mul_zero _).congr' ?_)
  filter_upwards [logDeriv_congr_nhdsNE eq, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne ne))] with s eq hs ⟨analytic, ne⟩
  have apart : s - ρ ≠ 0 := sub_ne_zero.2 hs
  rw [eq, logDeriv_sub_zpow_mul n apart analytic.differentiableAt ne]
  field
end

-- 14  Lib.Analysis.Mellin.Laplace
section
open Complex Filter MeasureTheory Metric Set Topology
variable {f g : ℝ → ℂ} {F G K : ℂ → ℂ} {s ρ a c : ℂ} {β : ℝ}
noncomputable def laplace (f : ℝ → ℂ) (s : ℂ) : ℂ := ∫ u in Ioi 0, f u * exp (-(s * u))
def HasLaplace (f : ℝ → ℂ) (s a : ℂ) : Prop :=
  IntegrableOn (fun u => f u * exp (-(s * u))) (Ioi 0) ∧ laplace f s = a
theorem laplace_const_mul_exp (c : ℂ) (hs : ρ.re < s.re) :
    HasLaplace (fun u => c * exp (ρ * u)) s (c / (s - ρ)) := by
  have neg : (ρ - s).re < 0 := by simpa
  have integrand (u : ℝ) : c * exp (ρ * u) * exp (-(s * u)) = c * exp ((ρ - s) * u) := by
    rw [mul_assoc, ← exp_add, sub_mul, sub_eq_add_neg]
  simp only [HasLaplace, laplace, integrand]
  refine ⟨(integrableOn_exp_mul_complex_Ioi neg 0).const_mul c, ?_⟩
  simp [integral_const_mul, integral_exp_mul_complex_Ioi neg, ← inv_neg, div_eq_mul_inv]
theorem norm_laplace_le (hf : Measurable f) (le : ∀ u > 0, ‖f u‖ ≤ (g u).re)
    (hg : HasLaplace g s.re c) : HasLaplace f s (laplace f s) ∧ ‖laplace f s‖ ≤ ‖c‖ := by
  have dominated := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi fun u (pos : 0 < u) =>
    calc ‖f u * exp (-(s * u))‖ ≤ (g u).re * ‖exp (-(s * u))‖ := by grw [norm_mul, le u pos]
      _ = (g u * exp (-(s.re * u))).re := by simp [norm_exp, exp_re, exp_im]
  refine ⟨⟨hg.1.re.mono' (by fun_prop) dominated, rfl⟩, ?_⟩
  calc ‖laplace f s‖ ≤ c.re :=
        hg.2 ▸ (norm_integral_le_of_norm_le hg.1.re dominated).trans_eq (integral_re hg.1)
    _ ≤ ‖c‖ := re_le_norm _
theorem laplace_neg_mul (eq : ∀ s : ℂ, β < s.re → HasLaplace f s (F s)) (hs : β < s.re) :
    DifferentiableAt ℂ F s ∧ HasLaplace (fun u => -u * f u) s (deriv F s) := by
  obtain ⟨x, lt, lt_re⟩ := exists_between hs
  have converges {y : ℝ} (hy : β < y) :
      IntegrableOn (fun u => f u * exp (y * (-u : ℝ))) (Ioi 0) := by
    simpa using (eq y hy).1
  obtain ⟨integrable, derivative⟩ : IntegrableOn (fun u => -u * f u * exp (-(s * u))) (Ioi 0) ∧
      HasDerivAt (laplace f) (laplace (fun u => -u * f u) s) s := by
    simpa only [ofReal_neg, mul_neg] using! hasDerivAt_integral_mul_exp measurable_neg
      (converges lt) (converges (hs.trans (lt_add_one _))) ⟨lt_re, lt_add_one _⟩
  have near : F =ᶠ[𝓝 s] laplace f :=
    (continuous_re.continuousAt.eventually_const_lt hs).mono fun z hz => (eq z hz).2.symm
  exact ⟨near.differentiableAt_iff.2 derivative.differentiableAt, integrable,
    (near.deriv_eq.trans derivative.deriv).symm⟩
theorem laplace_neg_pow_mul (eq : ∀ s : ℂ, β < s.re → HasLaplace f s (F s)) (hs : β < s.re)
    (n : ℕ) : HasLaplace (fun u => (-u) ^ n * f u) s (iteratedDeriv n F s) := by
  induction n generalizing s with
  | zero => simpa using eq s hs
  | succ n ih =>
    simpa only [iteratedDeriv_succ, pow_succ', mul_assoc] using
      (laplace_neg_mul (fun z hz => ih hz) hs).2
open scoped ComplexOrder Nat in
theorem hasLaplace_of_nonneg (nonneg : ∀ u > 0, 0 ≤ f u)
    (eq : ∀ s : ℂ, β < s.re → HasLaplace f s (F s)) {a r x : ℝ} (ha : β < a)
    (hF : DifferentiableOn ℂ F (ball a r)) (hx : a - r < x) : HasLaplace f x (F x) := by
  obtain right | left := lt_or_ge a x
  · exact eq x (ha.trans right)
  let M (n : ℕ) (u : ℝ) := ((x - a) * -u) ^ n / n ! * (f u * exp (-(a * u)))
  have expand (u : ℝ) : f u * exp (-(x * u)) = ∑' n, M n u := by
    rw [tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq, ← exp_eq_exp_ℂ,
      mul_left_comm, ← exp_add]
    ring_nf
  have M_nonneg (n u) (pos : 0 < u) : 0 ≤ M n u := by
    have : 0 ≤ (x - a) * -u := by nlinarith
    refine mul_nonneg ?_ (mul_nonneg (nonneg u pos) ?_) <;> exact_mod_cast by positivity
  have moment (n) : IntegrableOn (M n) (Ioi 0) ∧
      ∫ u in Ioi 0, M n u = (x - a) ^ n / n ! * iteratedDeriv n F a := by
    obtain ⟨integrable, value⟩ := laplace_neg_pow_mul (s := a) eq ha n
    simpa only [M, mul_pow, mul_div_right_comm, mul_assoc, integral_const_mul, ← value, laplace,
      and_true] using! integrable.const_mul ((x - a) ^ n / n !)
  choose integrable value using moment
  have inside : (x : ℂ) ∈ ball (a : ℂ) r :=
    (isometry_ofReal.dist_eq ..).trans_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
  have taylor : HasSum (fun n => ∫ u in Ioi 0, M n u) (F x) := by
    simpa [value, div_eq_inv_mul, mul_assoc] using hasSum_taylorSeries_on_ball hF inside
  have summable : Summable fun n => ∫ u in Ioi 0, ‖M n u‖ := by
    refine summable_ofReal.1 (taylor.summable.congr fun n => .trans ?_ integral_complex_ofReal)
    exact setIntegral_congr_fun measurableSet_Ioi fun u pos =>
      eq_coe_norm_of_nonneg (M_nonneg n u pos)
  simp only [HasLaplace, laplace, expand]
  exact ⟨integrable_tsum_of_summable_integral_norm integrable summable,
    (hasSum_integral_of_summable_integral_norm integrable summable).unique taylor⟩
structure HasTemperedLaplace (f : ℝ → ℂ) (β : ℝ) : Prop where
  converges (s : ℂ) (hs : β < s.re) : HasLaplace f s (laplace f s)
  exists_bound : ∃ A, ∀ s : ℂ, s.re ∈ Ioc β (β + 1) → ‖laplace f s‖ * (s.re - β) ^ 2 ≤ A
theorem HasTemperedLaplace.analyticOnNhd (hf : HasTemperedLaplace f β) :
    AnalyticOnNhd ℂ (laplace f) {s | β < s.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (laplace_neg_mul hf.converges hs).1.differentiableWithinAt) (isOpen_re_gt β)
def HasLaplaceSingularPart (f : ℝ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ J, AnalyticOnNhd ℂ J {s | 0 < s.re} ∧ ∀ s : ℂ, 1 < s.re → HasLaplace f s (F s + J s)
namespace HasLaplaceSingularPart
theorem congr :
    HasLaplaceSingularPart f F → (∀ s : ℂ, 1 < s.re → F s = G s) → HasLaplaceSingularPart f G
  | ⟨J, hJ, hf⟩, eq => ⟨J, hJ, fun s hs => eq s hs ▸ hf s hs⟩
theorem add_mul (c : ℂ) : HasLaplaceSingularPart f F → HasLaplaceSingularPart g G →
    HasLaplaceSingularPart (fun u => f u + c * g u) fun s => F s + c * G s
  | ⟨I, hI, hf⟩, ⟨J, hJ, hg⟩ => by
    refine ⟨fun s => I s + c * J s, hI.add (analyticOnNhd_const.mul hJ), fun s hs => ?_⟩
    obtain ⟨⟨f_conv, f_value⟩, g_conv, g_value⟩ := And.intro (hf s hs) (hg s hs)
    have linear : laplace (fun u => f u + c * g u) s = laplace f s + c * laplace g s := by
      simp only [laplace, _root_.add_mul, mul_assoc, integral_add f_conv (g_conv.const_mul c),
        integral_const_mul]
    refine ⟨by simpa only [_root_.add_mul, mul_assoc] using! f_conv.add (g_conv.const_mul c), ?_⟩
    rw [linear, f_value, g_value]
    ring
theorem one : HasLaplaceSingularPart 1 0 :=
  ⟨(·⁻¹), fun _ hs => analyticAt_inv (ne_zero_of_re_pos hs),
    fun s hs => by simpa using! laplace_const_mul_exp (ρ := 0) 1 (one_pos.trans hs)⟩
theorem const_mul_exp (hK : Differentiable ℂ K) :
    HasLaplaceSingularPart (fun u => K 1 * exp u) fun s => K s / (s - 1) := by
  refine ⟨-dslope K 1, fun s _ => ((hK.dslope 1).analyticAt s).neg, fun s hs => ?_⟩
  have ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  simpa [dslope_of_ne K ne, slope_def_field, sub_div] using
    laplace_const_mul_exp (ρ := 1) (K 1) hs
theorem const_mul_mul_exp (c : ℂ) (hρ : ρ.re ≤ 1) :
    HasLaplaceSingularPart (fun u => c * u * exp (ρ * u)) fun s => c / (s - ρ) ^ 2 := by
  refine ⟨0, analyticOnNhd_const, fun s hs => ?_⟩
  simpa [deriv_comp_sub_const, div_eq_mul_inv, mul_left_comm c, mul_assoc] using
    (laplace_neg_mul (fun z hz => laplace_const_mul_exp (-c) hz) (hρ.trans_lt hs)).2
open scoped ComplexOrder in
theorem hasTemperedLaplace (hg : HasLaplaceSingularPart g G) (hβ : β ∈ Ioc 0 1)
    (hG : AnalyticOnNhd ℂ G (closedBall (β + 1 : ℝ) 1)) (hf : Measurable f) {C : ℂ}
    (le : ∀ u > 0, ‖f u‖ ≤ C * u * exp (β * u) + c * g u) : HasTemperedLaplace f β := by
  let b (u : ℝ) := C * u * exp (β * u) + c * g u
  obtain ⟨J, hJ, sum⟩ : HasLaplaceSingularPart b fun s => C / (s - β) ^ 2 + c * G s :=
    (const_mul_mul_exp (ρ := β) C hβ.2).add_mul c hg
  let H (s : ℂ) := C + (c * G s + J s) * (s - β) ^ 2
  have transform (s : ℂ) (hs : 1 < s.re) : HasLaplace b s (H s / (s - β) ^ 2) := by
    convert sum s hs using 1
    field [H, ne_zero_of_re_pos (s := s - β) (by simpa using hβ.2.trans_lt hs)]
  have hH : AnalyticOnNhd ℂ H (closedBall (β + 1 : ℝ) 1) := fun z hz => by
    have right : β ≤ z.re := by
      simpa [add_comm] using (re_le_norm _).trans (mem_closedBall_iff_norm'.1 hz)
    have : AnalyticAt ℂ G z := hG z hz
    have : AnalyticAt ℂ J z := hJ z (hβ.1.trans_le right)
    fun_prop
  have off_pole (z : ℂ) (hz : z ∈ ball ((β + 1 : ℝ) : ℂ) 1) : z ≠ β := fun eq => by simp [eq] at hz
  have holomorphic : DifferentiableOn ℂ (fun z => H z / (z - β) ^ 2) (ball (β + 1 : ℝ) 1) :=
    (hH.differentiableOn.mono ball_subset_closedBall).fun_div (by fun_prop) fun z hz =>
      pow_ne_zero 2 (sub_ne_zero.2 (off_pole z hz))
  have nonneg (u) (pos : 0 < u) : 0 ≤ b u := (le u pos).trans' (by simp)
  have landau {x : ℝ} (hx : β < x) : HasLaplace b x (H x / (x - β) ^ 2) :=
    hasLaplace_of_nonneg nonneg transform (lt_add_of_pos_left 1 hβ.1) holomorphic (by simpa)
  have dominated (s : ℂ) (hs : β < s.re) :
      HasLaplace f s (laplace f s) ∧ ‖laplace f s‖ ≤ ‖H s.re / (s.re - β) ^ 2‖ :=
    norm_laplace_le hf (fun u pos => (le u pos).1) (landau hs)
  obtain ⟨A, bounded⟩ := (isCompact_closedBall ..).exists_bound_of_continuousOn hH.continuousOn
  refine ⟨fun s hs => (dominated s hs).1, A, fun s ⟨hs, near⟩ => ?_⟩
  have inside : dist (s.re : ℂ) (β + 1 : ℝ) ≤ 1 :=
    (isometry_ofReal.dist_eq ..).trans_le (abs_le.2 ⟨by linarith, by linarith⟩)
  calc ‖laplace f s‖ * (s.re - β) ^ 2
    _ ≤ ‖H s.re / (s.re - β) ^ 2‖ * (s.re - β) ^ 2 := by grw [(dominated s hs).2]
    _ = ‖H s.re‖ := by simp [← ofReal_sub, sub_eq_zero, hs.ne']
    _ ≤ A := bounded _ inside
theorem tendsto_sub_mul_laplace (hf : HasLaplaceSingularPart f F) (hβ : β ∈ Ioc 0 1)
    (holomorphic : AnalyticOnNhd ℂ (laplace f) {s | β < s.re}) (hF : Meromorphic F) (hρ : β ≤ ρ.re)
    (residue : Tendsto (fun s => (s - ρ) * F s) (𝓝[≠] ρ) (𝓝 c)) :
    Tendsto (fun s => (s - ρ) * laplace f s) (𝓝[{s | ρ.re < s.re}] ρ) (𝓝 c) := by
  obtain ⟨J, hJ, eq⟩ := hf
  have continues {z} (hz : β < z.re) (analytic : AnalyticAt ℂ F z) : laplace f z = F z + J z :=
    holomorphic.meromorphicOn.eq_of_eqOn_one_lt_re
      (hF.meromorphicOn.add (hJ.mono fun _ => hβ.1.trans).meromorphicOn)
      (convex_halfSpace_re_gt β).isPreconnected (hβ.2.trans_lt one_lt_two) (fun s hs => (eq s hs).2)
      hz (holomorphic z hz) (analytic.add (hJ z (hβ.1.trans hz)))
  have right : 𝓝[{s | ρ.re < s.re}] ρ ≤ 𝓝[≠] ρ := nhdsWithin_mono ρ (by simp)
  have sum : Tendsto (fun s => (s - ρ) * (F s + J s)) (𝓝[≠] ρ) (𝓝 c) := by
    simpa [mul_add] using
      residue.add ((hJ ρ (hβ.1.trans_le hρ)).continuousAt.tendsto_sub_mul_zero _)
  refine (sum.mono_left right).congr' ?_
  filter_upwards [self_mem_nhdsWithin, right (hF ρ).eventually_analyticAt] with s hs analytic
  rw [continues (hρ.trans_lt hs) analytic]
end HasLaplaceSingularPart
end

-- 15  Lib.NumberField.Ideal.Count
section
open Module
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem exists_mk0_eq_and_absNorm_le_natAbs_discr (C : ClassGroup (𝓞 K)) :
    ∃ I, ClassGroup.mk0 I = C ∧ Ideal.absNorm I.1 ≤ (discr K).natAbs := by
  obtain ⟨I, hI, norm_le⟩ := exists_ideal_in_class_of_norm_le C
  have two_mul_le := (InfinitePlace.card_add_two_mul_card_eq_rank K).le
  generalize InfinitePlace.nrComplexPlaces K = s at *
  generalize finrank ℚ K = n at *
  have factorial_le : 2 ^ s * n.factorial ≤ n ^ n := by
    obtain ⟨r, rfl⟩ : ∃ r, n = s + r := ⟨n - s, by omega⟩
    grw [← Nat.factorial_mul_ascFactorial, Nat.factorial_le_pow, Nat.ascFactorial_le_pow_add,
      ← mul_assoc, ← mul_pow, show 2 * s ≤ s + r by omega, pow_add]
  have sqrt_le : √|(discr K : ℝ)| ≤ |(discr K : ℝ)| :=
    Real.sqrt_le_self_iff.2 (.inr (mod_cast Int.one_le_abs (discr_ne_zero K)))
  have pi_le : 4 / Real.pi ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.two_le_pi])
  refine ⟨I, hI, (Nat.cast_le (α := ℝ)).1 ?_⟩
  calc (Ideal.absNorm I.1 : ℝ) ≤ 2 ^ s * n.factorial / n ^ n * |(discr K : ℝ)| := by
        grw [norm_le, sqrt_le, pi_le, mul_div_assoc, mul_assoc]
    _ ≤ (discr K).natAbs := by
        grw [div_le_one_of_le₀ (mod_cast factorial_le) (by positivity)]
        simp [Nat.cast_natAbs]
open IsDedekindDomain FractionalIdeal in
theorem exists_ord_sub_mem_Icc {n : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n.HasFiniteSupport) :
    ∃ m ∈ Set.Ioc 0 (discr K).natAbs, ∃ x ≠ (0 : K), ∀ v,
      v.ord x - n v ∈ Set.Icc 0 (v.ord (m : K)) := by
  obtain ⟨I, hI, count_eq⟩ := exists_count_eq K hn
  obtain ⟨J, class_eq, le⟩ := exists_mk0_eq_and_absNorm_le_natAbs_discr (.mk K (.mk0 I hI))⁻¹
  have hJ := (coeIdeal_ne_zero (K := K)).2 (nonZeroDivisors.coe_ne_zero J)
  have pos := Ideal.absNorm_pos_of_nonZeroDivisors J
  obtain ⟨x, eq⟩ : ∃ x, coeIdeal J * I = spanSingleton _ x := by
    rw [eq_inv_iff_mul_eq_one, ← ClassGroup.mk_mk0 K, ← map_mul] at class_eq
    simpa [← isPrincipal_iff] using ClassGroup.mk_eq_one_iff.1 class_eq
  have ne : x ≠ 0 := fun zero ↦ by simp [zero, hI, hJ] at eq
  refine ⟨_, ⟨pos, le⟩, x, ne, fun v ↦ ?_⟩
  rw [v.ord_eq_count x, ← eq, count_mul K v hJ hI, count_eq, add_sub_cancel_right]
  exact ⟨count_coe_nonneg K v J.1,
    v.count_le_ord (mem_coeIdeal_of_mem _ J.1.absNorm_mem) (mod_cast pos.ne')⟩
end NumberField
end

-- 16  Lib.LinearAlgebra.PositiveForm.Basic
section
open Filter Topology
open scoped ComplexOrder MatrixOrder
namespace Matrix
variable {m n R : Type*} [Fintype m] [Fintype n]
section OrderedRing
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]
theorem PosSemidef.dotProduct_mulVec_sq_le {Q : Matrix n n R} (hQ : Q.PosSemidef) (u v : n → R) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  classical
  have symm : Q.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hQ.isHermitian)
  simpa only [toBilin'_apply'] using Q.toBilin'.apply_sq_le_of_symm
    (fun w ↦ by simpa [toBilin'_apply'] using hQ.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v
end OrderedRing
section Inverse
variable [DecidableEq n] {Q : Matrix n n ℝ}
theorem PosDef.mulVec_inv_mulVec (hQ : Q.PosDef) (v : n → ℝ) : Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]
theorem PosDef.dotProduct_sq_le_inv_mul (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [hQ.mulVec_inv_mulVec, dotProduct_comm _ v, mul_comm]
    using hQ.posSemidef.dotProduct_mulVec_sq_le x (Q⁻¹ *ᵥ v)
theorem PosDef.dotProduct_mulVec_le_trace_mul {N : Matrix n n ℝ} (hQ : Q.PosDef) (hN : N.PosSemidef)
    (x : n → ℝ) : x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [sq]
        rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by grw [hQ.dotProduct_sq_le_inv_mul (B _) x]
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
        rw [← Finset.sum_mul, ← Matrix.mul_assoc, trace_mul_comm]
        rfl
end Inverse
theorem PosDef.exists_pos_mul_dotProduct_self_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  obtain ⟨c, pos, small⟩ := exists_pos_mul_lt one_pos Q⁻¹.trace
  refine ⟨c, pos, fun v ↦ ?_⟩
  have le : v ⬝ᵥ v ≤ Q⁻¹.trace * (v ⬝ᵥ Q *ᵥ v) := by
    simpa using hQ.dotProduct_mulVec_le_trace_mul .one v
  grw [le, ← mul_assoc, mul_comm c, small, one_mul]
  exact hQ.posSemidef.dotProduct_mulVec_nonneg v
end Matrix
end

-- 17  Lib.Analysis.Fourier.Torus
section
open Complex Matrix MeasureTheory
open scoped FourierTransform Real
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace TorusFourier
open UnitAddTorus
variable {F : (ι → ℝ) → ℂ}
def IsPeriodic {β : Type} (F : (ι → ℝ) → β) : Prop :=
  ∀ n : ι → ℤ, Function.Periodic F (Int.cast ∘ n)
def coeff (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : ℂ :=
  ∫ t in Set.Icc (0 : ι → ℝ) 1, 𝐞 (-∑ i, n i * t i) * F t
theorem mFourier_coe (n : ι → ℤ) (t : ι → ℝ) :
    mFourier n (fun i ↦ t i) = 𝐞 (∑ i, n i * t i) := by
  simp [mFourier, Real.fourierChar_apply, mul_comm _ I, Finset.mul_sum, exp_sum, mul_assoc]
theorem isPeriodic_fourierChar (n : ι → ℤ) :
    IsPeriodic fun t : ι → ℝ ↦ (𝐞 (-∑ i, n i * t i) : ℂ) := fun m t ↦ by
  simp only [AddChar.map_neg_eq_inv, Circle.coe_inv, ← mFourier_coe]
  simp
omit [Fintype ι] in
theorem IsPeriodic.exists_eq_comp {β : Type} {F : (ι → ℝ) → β} (periodic : IsPeriodic F) :
    ∃ G : UnitAddTorus ι → β, F = fun t ↦ G fun i ↦ t i := by
  have : Nonempty β := ⟨F 0⟩
  refine (Function.factorsThrough_iff (f := fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle)) F).1
    fun x y eq ↦ ?_
  have integral (i : ι) : ∃ n : ℤ, (n : ℝ) = -x i + y i := by
    simpa [AddSubgroup.mem_zmultiples_iff] using QuotientAddGroup.eq.1 (congrFun eq i)
  choose n hn using integral
  simpa [Pi.add_def, hn] using (periodic n x).symm
omit [Fintype ι] in
theorem isOpenQuotientMap_coe : IsOpenQuotientMap fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle) :=
  .piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
section Integral
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem integral_cube_eq_integral_torus (G : UnitAddTorus ι → E) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, G (fun i ↦ t i) =
      ∫ x, G x ∂.pi fun _ ↦ AddCircle.haarAddCircle := by
  refine (setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc).symm.trans ?_
  simpa [Set.pi, volume_pi] using! (integral_preimage G 0).symm
theorem _root_.Real.integral_cube_tsum_translate [CompleteSpace E] {f : (ι → ℝ) → E}
    (hf : Integrable f) :
    ∫ x in Set.Icc (0 : ι → ℝ) 1, ∑' n : ι → ℤ, f (fun i => x i + n i) = ∫ x, f x := by
  classical
  let cube : Set (ι → ℝ) := .pi .univ fun _ => .Ico 0 1
  have measurable : MeasurableSet cube := .univ_pi fun _ => measurableSet_Ico
  let T (n : ι → ℤ) := MeasurableEquiv.addRight fun i => (n i : ℝ)
  have mem_iff (x n) : (T n).symm x ∈ cube ↔ n = fun i => ⌊x i⌋ := by
    simp [T, cube, funext_iff, eq_comm (a := n _), Int.floor_eq_iff, add_comm (1 : ℝ)]
  have unfolding : ∫ x in cube, ∑' n, f (T n x) = ∫ x, f x := by
    simpa only [withDensity_indicator_one measurable] using
      (hf.tsum_comp_withDensity T (fun _ => measurePreserving_add_right _ _)
        (measurable_one.indicator measurable) (by simp [Set.indicator_apply, mem_iff])).2
  exact (setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc).symm.trans unfolding
end Integral
theorem coeff_comp_coe (G : UnitAddTorus ι → ℂ) :
    coeff (fun t ↦ G fun i ↦ t i) = mFourierCoeff G := funext fun n ↦ by
  simpa [coeff, mFourier_coe] using! integral_cube_eq_integral_torus fun x ↦ mFourier (-n) x * G x
theorem IsPeriodic.hasSum_coeff (periodic : IsPeriodic F) (hF : Continuous F)
    (summable : Summable (coeff F)) (t : ι → ℝ) :
    HasSum (fun n ↦ coeff F n * 𝐞 (∑ i, n i * t i)) (F t) := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  have continuous : Continuous G := isOpenQuotientMap_coe.continuous_comp_iff.1 hF
  rw [coeff_comp_coe] at summable ⊢
  simpa [mFourier_coe] using
    hasSum_mFourier_series_apply_of_summable (f := ⟨G, continuous⟩) summable fun i ↦ t i
end TorusFourier
end
end

-- 18  Lib.NumberField.House.Bounds
section
open Module
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {B : ℝ}
theorem ratCast_trace_eq_sum (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ τ : K →+* ℂ, τ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm
end NumberField
end

-- 19  Lib.ClassField.RayClass
section
open IsDedekindDomain Ideal Module
open scoped nonZeroDivisors
namespace NumberField
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
abbrev Divisor := HeightOneSpectrum (𝓞 K) →₀ ℤ
namespace Divisor
noncomputable def principal : Additive Kˣ →+ Divisor K where
  toFun x := .ofSupportFinite (fun v => v.ord (x.toMul : K))
    (HeightOneSpectrum.hasFiniteSupport_ord _)
  map_zero' := Finsupp.ext fun _ => Valuation.ord_one _
  map_add' x y := Finsupp.ext fun _ => Valuation.ord_mul _ x.toMul.ne_zero y.toMul.ne_zero
variable {K}
@[simp] theorem principal_apply (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    principal K (.ofMul x) v = v.ord (x : K) := rfl
section OfIdeal
open FractionalIdeal
variable {𝔞 𝔟 : FractionalIdeal (𝓞 K)⁰ K} {a : Divisor K}
noncomputable def ofIdeal (𝔟 : FractionalIdeal (𝓞 K)⁰ K) : Divisor K :=
  .ofSupportFinite (𝔟.count K ·) 𝔟.finite_factors
theorem ofIdeal_apply (v : HeightOneSpectrum (𝓞 K)) : ofIdeal 𝔟 v = 𝔟.count K v := rfl
theorem ofIdeal_mul (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal (𝔞 * 𝔟) = ofIdeal 𝔞 + ofIdeal 𝔟 :=
  Finsupp.ext fun v => count_mul K v h𝔞 h𝔟
theorem ofIdeal_inv : ofIdeal 𝔟⁻¹ = -ofIdeal 𝔟 := Finsupp.ext fun v => count_inv K v 𝔟
@[simp] theorem ofIdeal_one : ofIdeal (1 : FractionalIdeal (𝓞 K)⁰ K) = 0 :=
  Finsupp.ext (count_one K)
@[simp] theorem ofIdeal_asIdeal (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal (K := K) v.asIdeal = .single v 1 := by
  classical
  ext w
  rw [ofIdeal_apply, count_maximal, Finsupp.single_apply]
theorem principal_eq_ofIdeal (x : Kˣ) :
    principal K (.ofMul x) = ofIdeal (spanSingleton _ (x : K)) :=
  Finsupp.ext fun v => v.ord_eq_count _
theorem ofIdeal_le_ofIdeal (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal 𝔞 ≤ ofIdeal 𝔟 ↔ 𝔟 ≤ 𝔞 :=
  (le_iff_forall_count_le h𝔟 h𝔞).symm
theorem ofIdeal_inj (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal 𝔞 = ofIdeal 𝔟 ↔ 𝔞 = 𝔟 := by
  rw [le_antisymm_iff, ofIdeal_le_ofIdeal h𝔞 h𝔟, ofIdeal_le_ofIdeal h𝔟 h𝔞, ge_antisymm_iff]
noncomputable def sections (a : Divisor K) : FractionalIdeal (𝓞 K)⁰ K := (-a).prod (·.asIdeal ^ ·)
@[simp] theorem sections_ne_zero : sections a ≠ 0 := by
  simp [sections, zpow_ne_zero, HeightOneSpectrum.ne_bot]
@[simp] theorem zero_mem_sections : 0 ∈ sections a := zero_mem _
@[simp] theorem ofIdeal_sections : ofIdeal (sections a) = -a :=
  Finsupp.ext fun v => count_finsuppProd K v _
theorem mem_sections {x : K} :
    x ∈ sections a ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ .exp (a v) := by
  simp [mem_iff_forall_valuation_le, ← ofIdeal_apply]
theorem coe_mem_sections {x : Additive Kˣ} : ↑x.toMul ∈ sections a ↔ 0 ≤ principal K x + a :=
  mem_sections.trans <| forall_congr' fun v => by
    rw [v.valuation_eq_exp_neg_ord x.toMul.ne_zero, WithZero.exp_le_exp]
    exact neg_le_iff_add_nonneg'
theorem bijOn_ofIdeal : Set.BijOn (fun I : Ideal (𝓞 K) => ofIdeal (K := K) I) {⊥}ᶜ (.Ici 0) := by
  refine ⟨fun I _ v => count_coe_nonneg K v I, fun I hI J hJ eq => ?_, fun a effective => ?_⟩
  · exact coeIdeal_injective ((ofIdeal_inj (coeIdeal_ne_zero.2 hI) (coeIdeal_ne_zero.2 hJ)).1 eq)
  ·
    have integral : sections (-a) ≤ 1 := by simpa [← ofIdeal_le_ofIdeal]
    obtain ⟨I, eq⟩ := le_one_iff_exists_coeIdeal.1 integral
    exact ⟨I, by simp [← coeIdeal_ne_zero (K := K), eq], by simp [eq]⟩
end OfIdeal
instance : Countable (HeightOneSpectrum (𝓞 K)) :=
  have : Countable (Ideal (𝓞 K)) :=
    Set.Countable.of_preimage_singleton fun n =>
      (Ideal.finite_setOfPred_absNorm_eq n).countable
  HeightOneSpectrum.asIdeal_injective.countable
noncomputable def degree : Divisor K →+ ℝ := Finsupp.weight fun v => v.logNorm
theorem degree_ofIdeal (𝔟 : FractionalIdeal (𝓞 K)⁰ K) :
    degree (ofIdeal 𝔟) = Real.log 𝔟.absNorm := by
  rw [← finsum_count_mul_logNorm, finsum_eq_sum_of_support_subset (s := (ofIdeal 𝔟).support)]
  · simp [degree, Finsupp.weight_apply, Finsupp.sum, ofIdeal_apply]
  · exact Function.support_subset_iff'.2 (by simp +contextual [ofIdeal_apply])
theorem degree_principal (x : Additive Kˣ) :
    degree (principal K x) = Real.log (|Algebra.norm ℚ (x.toMul : K)| : ℚ) := by
  simpa [degree_ofIdeal] using congr(degree $(principal_eq_ofIdeal x.toMul))
variable {S : Set (HeightOneSpectrum (𝓞 K))} {c m : ℕ}
theorem exists_principal_add_nonneg (a : Divisor K) : ∃ x, 0 ≤ principal K x + a ∧
    ∀ v, (principal K x + a) v ≤ v.ord ((discr K).natAbs.factorial : K) := by
  obtain ⟨m, ⟨pos, le⟩, x, ne, order⟩ := exists_ord_sub_mem_Icc (-a).hasFiniteSupport
  refine ⟨.ofMul (.mk0 x ne), fun v => by simpa using (order v).1, fun v => ?_⟩
  grw [← v.ord_natCast_le_of_dvd (by positivity) (Nat.dvd_factorial pos le)]
  simpa using (order v).2
end Divisor
end NumberField
end

-- 20  Lib.Analysis.SumBounds
section
open Finset
namespace Real
theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith
end Real
open MeasureTheory in
theorem RCLike.hasSum_pi_prod {𝕜 L κ : Type*} [RCLike 𝕜] [Fintype L] [Countable κ] {f : L → κ → 𝕜}
    {s : L → 𝕜} (hf : ∀ l, HasSum (f l) (s l)) :
    HasSum (fun n : L → κ ↦ ∏ l, f l (n l)) (∏ l, s l) := by
  let _ : MeasurableSpace κ := ⊤
  have count : Measure.pi (fun _ : L ↦ .count) = (.count : Measure (L → κ)) :=
    Measure.ext_of_singleton fun n ↦ by simp
  have integrable (l) : Integrable (f l) .count := integrable_count_iff.2 (hf l).summable.norm
  have product : Integrable (fun n : L → κ ↦ ∏ l, f l (n l)) .count :=
    count ▸ .fintype_prod integrable
  rw [(integrable_count_iff.1 product).of_norm.hasSum_iff]
  simpa [count, integral_countable, product, integrable, (hf _).tsum_eq] using
    integral_fintype_prod_eq_prod f (μ := fun _ ↦ .count)
theorem Real.exists_hasSum_pi_prod_le (ι : Type*) {κ : Type*} [Fintype ι] [Countable κ] {g : κ → ℝ}
    {B} (nonneg : 0 ≤ g) (sum_le : ∀ t, ∑ k ∈ t, g k ≤ B) :
    ∃ G ≤ B ^ Fintype.card ι, HasSum (fun n : ι → κ ↦ ∏ i, g (n i)) G := by
  refine ⟨_, ?_, RCLike.hasSum_pi_prod fun _ ↦ (summable_of_sum_le nonneg sum_le).hasSum⟩
  grw [prod_const, Real.tsum_le_of_sum_le nonneg sum_le, card_univ]
  exact tsum_nonneg nonneg
end

-- 21  Lib.Analysis.Fourier.GaussianSum
section
open Matrix Real
variable {ι : Type*} [Fintype ι]
noncomputable def Matrix.gaussian (Q : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := rexp (-π * (u ⬝ᵥ Q *ᵥ u))
theorem Real.exists_summable_gaussian_translate_le {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∑' n, b n ≤ (exp ((c + s) ^ 2 / (4 * s) + s * R) * (1 + 2 / s)) ^ Fintype.card ι ∧
      ∀ {Q : Matrix ι ι ℝ}, (∀ v, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v) →
        ∀ (n : ι → ℤ) (x : ι → ℝ), ‖x‖ ≤ R →
          exp (c * ∑ i, |x i + n i|) * Q.gaussian (fun i ↦ x i + n i) ≤ b n := by
  set A := (c + s) ^ 2 / (4 * s)
  have parabola (u : ℝ) : c * |u| - π * s * u ^ 2 ≤ A - s * |u| := by
    grw [le_sub_iff_add_le, le_div_iff₀ (by positivity), ← sq_abs u, ← two_le_pi]
    linarith [sq_nonneg (2 * s * |u| - (c + s)), sq_nonneg (s * |u|)]
  obtain ⟨G, G_le, geometric⟩ :=
    exists_hasSum_pi_prod_le ι (fun _ ↦ by positivity) (sum_exp_neg_pow_natAbs_le hs)
  have product := geometric.mul_left (exp (A + s * R) ^ Fintype.card ι)
  refine ⟨_, product.summable, by grw [product.tsum_eq, G_le, mul_pow], fun long n x hx => ?_⟩
  grw [gaussian, neg_mul, ← long, ← exp_add, ← sub_eq_add_neg]
  simp only [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib, exp_sum, ← exp_nat_mul, ← exp_add, dotProduct]
  gcongr with i
  have triangle : ((n i).natAbs : ℝ) ≤ |x i + n i| + R := by
    grw [← hx, ← norm_le_pi_norm x i]
    simpa using abs_sub (x i + n i) (x i)
  linear_combination parabola (x i + n i) + s * triangle
open Complex MeasureTheory
variable [DecidableEq ι]
open scoped FourierTransform MatrixOrder in
theorem Matrix.PosDef.integral_fourierChar_mul_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (y : ι → ℝ) :
    ∫ x, 𝐞 (-∑ i, y i * x i) * (Q.gaussian x : ℂ) = (√Q.det : ℂ)⁻¹ * Q⁻¹.gaussian y := by
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 hQ.isUnit y
  have dual : Q⁻¹.gaussian (Q *ᵥ u) = Q.gaussian u := by
    simp [gaussian, hQ.det_pos.ne', dotProduct_comm]
  obtain ⟨P, rfl : Q = Pᵀ * P⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  have det_ne : P.det ≠ 0 := by simpa using hQ.det_pos
  have form (x z : ι → ℝ) : x ⬝ᵥ (Pᵀ * P) *ᵥ z = ∑ i, (P *ᵥ x) i * (P *ᵥ z) i := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  let c (i) : ℂ := -2 * π * I * (P *ᵥ u) i
  let h (v : ι → ℝ) := cexp (-π * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)
  calc _ = ∫ x, h (P *ᵥ x) := by
        simp_rw [← dotProduct.eq_1, dotProduct_comm (_ *ᵥ u), gaussian, form]
        simp [fourierChar_apply, h, c, ← Complex.exp_add, Finset.mul_sum, sq, mul_comm,
          mul_left_comm, mul_assoc]
    _ = ∫ v, h v ∂volume.map (toLin' P) := (integral_map (by fun_prop) (by fun_prop)).symm
    _ = |P.det⁻¹| * cexp ((∑ i, c i ^ 2) / (4 * π)) := by
        rw [map_matrix_volume_pi_eq_smul_volume_pi det_ne, integral_smul_measure,
          GaussianFourier.integral_cexp_neg_mul_sum_add pi_pos]
        simp
    _ = _ := by
        rw [dual]
        simp [gaussian, form, Real.sqrt_sq_eq_abs, c, mul_pow, ← Finset.mul_sum, ← sq, det_ne]
        congr 1
        field
theorem Matrix.PosDef.integral_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    ∫ u, Q.gaussian u = (√Q.det)⁻¹ := by
  simpa [gaussian, ← ofReal_inj, ← integral_complex_ofReal] using
    hQ.integral_fourierChar_mul_gaussian 0
theorem Matrix.PosDef.integrable_gaussian {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    Integrable Q.gaussian :=
  .of_integral_ne_zero (hQ.integral_gaussian.trans_ne (by positivity [hQ.det_pos]))
end

-- 22  Lib.Analysis.Fourier.Poisson
section
open Matrix MeasureTheory TorusFourier
open scoped FourierTransform
namespace Real
variable {ι : Type*} [Fintype ι]
theorem poisson_summation {f : (ι → ℝ) → ℂ} (hf : Continuous f) (integrable : Integrable f)
    (uniform : SummableLocallyUniformly fun (n : ι → ℤ) (x : ι → ℝ) ↦ f fun i ↦ x i + n i)
    {g : (ι → ℤ) → ℂ}
    (transform : ∀ m : ι → ℤ, ∫ x : ι → ℝ, 𝐞 (-∑ i, m i * x i) * f x = g m)
    (summable : Summable g) (a : ι → ℝ) :
    HasSum (fun m ↦ g m * 𝐞 (∑ i, m i * a i)) (∑' n : ι → ℤ, f fun i ↦ a i + n i) := by
  let F (x : ι → ℝ) := ∑' n : ι → ℤ, f fun i ↦ x i + n i
  have periodic : IsPeriodic F := fun m x ↦ by
    simpa [F, add_assoc] using (Equiv.addLeft m).tsum_eq fun n ↦ f fun i ↦ x i + n i
  have continuous : Continuous F :=
    uniform.hasSumLocallyUniformly.continuous (.of_forall fun _ ↦ by fun_prop)
  obtain rfl : coeff F = g := funext fun m ↦ by
    have character (x : ι → ℝ) (n : ι → ℤ) :
        (𝐞 (-∑ i, m i * (x i + n i)) : ℂ) = 𝐞 (-∑ i, m i * x i) := isPeriodic_fourierChar m n x
    have twisted : Integrable fun x : ι → ℝ ↦ 𝐞 (-∑ i, m i * x i) * f x :=
      integrable.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (c := 1)
        (Filter.Eventually.of_forall fun x => (Circle.norm_coe (𝐞 (-∑ i, m i * x i))).le)
    rw [← transform, ← integral_cube_tsum_translate twisted]
    simp only [F, coeff, character, tsum_mul_left]
  exact periodic.hasSum_coeff continuous summable a
end Real
namespace Matrix.PosDef
open Real
variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
include hQ
theorem summableLocallyUniformly_gaussian : SummableLocallyUniformly
    fun (n : ι → ℤ) (x : ι → ℝ) ↦ (Q.gaussian fun i ↦ x i + n i : ℂ) := by
  obtain ⟨s, pos, long⟩ := hQ.exists_pos_mul_dotProduct_self_le
  refine summableLocallyUniformly_iff_hasSumLocallyUniformly.2
    (hasSumLocallyUniformly_of_forall_compact fun K hK ↦ ?_)
  obtain ⟨R, bounded⟩ := hK.isBounded.exists_norm_le
  obtain ⟨b, hb, -, le⟩ := exists_summable_gaussian_translate_le (ι := ι) pos 0 R
  refine .of_norm_le_summable hb fun n x hx ↦ ?_
  simpa [gaussian, Complex.norm_exp] using le long n x (bounded x hx)
theorem exists_hasSum_gaussian [DecidableEq ι] (a : ι → ℝ) :
    ∃ S R : ℝ, HasSum (fun n : ι → ℤ ↦ Q.gaussian fun i ↦ a i + n i) S ∧
      HasSum (fun n : ι → ℤ ↦ Q⁻¹.gaussian fun i ↦ n i) R ∧
      |S - (√Q.det)⁻¹| ≤ (√Q.det)⁻¹ * (R - 1) := by
  have uniform := hQ.summableLocallyUniformly_gaussian
  obtain ⟨S, hS⟩ : Summable fun n : ι → ℤ ↦ Q.gaussian fun i ↦ a i + n i :=
    mod_cast uniform.summable
  obtain ⟨R, hR⟩ : Summable fun n : ι → ℤ ↦ Q⁻¹.gaussian fun i ↦ n i := by
    simpa using hQ.inv.summableLocallyUniformly_gaussian.summable (x := 0)
  have poisson := poisson_summation (by fun_prop [gaussian]) hQ.integrable_gaussian.ofReal uniform
    (fun _ ↦ hQ.integral_fourierChar_mul_gaussian _) (.mul_left _ (mod_cast hR.summable)) a
  let t (m : ι → ℤ) : ℂ := (√Q.det : ℂ)⁻¹ * Q⁻¹.gaussian (fun i ↦ m i) * 𝐞 (∑ i, m i * a i)
  have series : HasSum t S := by simpa [t, ← Complex.ofReal_tsum, hS.tsum_eq] using poisson
  have norms : HasSum (‖t ·‖) ((√Q.det)⁻¹ * R) := by
    have weight (m : ι → ℤ) : ‖(𝐞 (∑ i, m i * a i) : ℂ)‖ = 1 := Circle.norm_coe _
    have each (m : ι → ℤ) : ‖t m‖ = (√Q.det)⁻¹ * Q⁻¹.gaussian (fun i ↦ m i) := by
      unfold t
      rw [norm_mul,weight,mul_one]
      simp [gaussian, Complex.norm_exp, abs_of_nonneg]
    simp_rw [each]
    exact hR.mul_left _
  have rest : ‖S - t 0‖ ≤ (√Q.det)⁻¹ * R - ‖t 0‖ :=
    (hasSum_ite_sub_hasSum series 0).norm_le_of_bounded (hasSum_ite_sub_hasSum norms 0)
      fun m ↦ by split_ifs <;> simp
  have origin : t 0 = ((√Q.det)⁻¹ : ℝ) := by simp [t, gaussian, ← Pi.zero_def]
  rw [origin, Complex.norm_of_nonneg (by positivity), ← mul_sub_one] at rest
  exact ⟨S, R, hS, hR, mod_cast rest⟩
end Matrix.PosDef
end

-- 23  Lib.LFunction.Hecke.GammaFactor
section
open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped Real
namespace NumberField
variable (K : Type*) [Field K] [NumberField K]
noncomputable abbrev sqrtDiscrPow (s : ℂ) : ℂ := exp (s * Real.log √|(discr K : ℝ)|)
noncomputable def dedekindGammaFactor (s : ℂ) : ℂ := sqrtDiscrPow K s *
  (Gammaℝ s ^ Fintype.card (InfinitePlace K) * Gammaℝ (s + 1) ^ nrComplexPlaces K)
theorem dedekindGammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    dedekindGammaFactor K s ≠ 0 := by
  simp [dedekindGammaFactor, Gammaℝ_ne_zero_of_re_pos, hs, add_pos]
theorem differentiable_inv_dedekindGammaFactor :
    Differentiable ℂ fun s => (dedekindGammaFactor K s)⁻¹ := by
  simp only [dedekindGammaFactor, mul_inv, ← inv_pow, ← exp_neg]
  exact .mul (by fun_prop) <|
    (differentiable_Gammaℝ_inv.pow _).mul ((differentiable_Gammaℝ_inv.comp (by fun_prop)).pow _)
theorem dedekindGammaFactor_zero : dedekindGammaFactor K 0 = 0 := by
  simp [dedekindGammaFactor, Gammaℝ_def]
end NumberField
end

-- 24  Lib.LFunction.Hecke.Gaussian
section
open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped ComplexConjugate Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] (u : InfinitePlace K → ℝ) (x : K)
noncomputable def minkowskiEmbedding : K →+ EuclideanSpace ℂ (K →+* ℂ) :=
  .mk' (fun x => .toLp 2 fun φ => Real.exp (-u (.mk φ)) * φ x) fun _ _ => by
    ext
    simp [mul_add]
theorem norm_sq_minkowskiEmbedding :
    ‖minkowskiEmbedding u x‖ ^ 2 = ∑ w, w.mult * (Real.exp (-u w) * w x) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, minkowskiEmbedding, ← sum_comp_mk_eq_sum_mult_mul, norm_exp]
noncomputable def minkowskiGaussian : ℝ := Real.exp (-π * ‖minkowskiEmbedding u x‖ ^ 2)
@[simp] theorem minkowskiGaussian_zero : minkowskiGaussian u 0 = 1 := by simp [minkowskiGaussian]
section Matrix
open Matrix
variable (b : (K →+* ℂ) → K)
theorem map_gram : letI M := of fun i φ => minkowskiEmbedding u (b i) φ
    (gram ℝ (minkowskiEmbedding u ∘ b)).map (↑) = M * Mᴴ := by
  ext i j
  let z := ∑ φ, minkowskiEmbedding u (b i) φ * conj (minkowskiEmbedding u (b j) φ)
  have real : conj z = z := by
    rw [map_sum, ← star_involutive.bijective.sum_comp]
    simp [z, minkowskiEmbedding, RingHom.star_apply, ← exp_conj]
  calc _ = (z.re : ℂ) := by simp [z, PiLp.inner_apply, mul_comm]
    _ = z := conj_eq_iff_re.1 real
variable [DecidableEq (K →+* ℂ)]
theorem sqrt_det_gram : √(gram ℝ (minkowskiEmbedding u ∘ b)).det =
    Real.exp (-∑ w, w.mult * u w) * √|(Algebra.discr ℚ b : ℝ)| := by
  let M₀ := Algebra.embeddingsMatrixReindex ℚ ℂ b (RingHom.equivRatAlgHom K ℂ)
  let M := of fun i φ => minkowskiEmbedding u (b i) φ
  have square : |(Algebra.discr ℚ b : ℝ)| = ‖M₀.det‖ ^ 2 := by
    rw [← norm_pow, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, eq_ratCast,
      norm_ratCast]
  have det_eq : (gram ℝ (minkowskiEmbedding u ∘ b)).det = ‖M.det‖ ^ 2 := ofReal_injective <|
    calc _ = (M * Mᴴ).det := (ofRealHom.map_det _).trans (congrArg det (map_gram u b))
      _ = _ := by simp [mul_conj']
  have dilation : M.det = Real.exp (-∑ w, w.mult * u w) * M₀.det :=
    calc _ = (∏ φ, Real.exp (-u (.mk φ)) : ℂ) * M₀.det := det_mul_row _ M₀
      _ = _ := by simp [← sum_comp_mk_eq_sum_mult_mul, ← exp_sum]
  simp [det_eq, square, dilation, Real.sqrt_sq_eq_abs, -ofReal_exp]
variable (b : Basis (K →+* ℂ) ℚ K)
theorem gram_mul_gram_traceDual :
    gram ℝ (minkowskiEmbedding u ∘ b) * gram ℝ (minkowskiEmbedding (-u) ∘ b.traceDual) = 1 := by
  let M := of fun i φ => minkowskiEmbedding u (b i) φ
  let M' := of fun i φ => minkowskiEmbedding (-u) (b.traceDual i) φ
  have dual : M * M'ᵀ = 1 := by
    ext i j
    calc _ = ∑ φ : K →+* ℂ, φ (b i * b.traceDual j) := Fintype.sum_congr _ _ fun φ => by
          simp [M, M', minkowskiEmbedding, exp_neg, field]
      _ = _ := by
          simp [← ratCast_trace_eq_sum, Basis.trace_mul_traceDual, Matrix.one_apply,
            apply_ite Rat.cast, -map_mul]
  refine map_injective ofReal_injective ?_
  calc _ = M * Mᴴ * (M' * M'ᴴ)ᵀ := by
        rw [← map_gram, ← map_gram, ← transpose_map, ← conjTranspose_eq_transpose_of_trivial,
          isHermitian_gram]
        exact Matrix.map_mul (f := ofRealHom)
    _ = M * (M'ᵀ * M)ᴴ * M'ᵀ := by
        simp [mul_assoc, conjTranspose_transpose, transpose_conjTranspose]
    _ = _ := by simp [mul_eq_one_comm.1 dual, dual]
theorem posDef_gram : (gram ℝ (minkowskiEmbedding u ∘ b)).PosDef :=
  (posSemidef_gram ℝ _).posDef_iff_isUnit.2 (.of_mul_eq_one _ (gram_mul_gram_traceDual u b))
omit [DecidableEq (K →+* ℂ)]
theorem minkowskiGaussian_eq_gaussian_gram :
    minkowskiGaussian u x = (gram ℝ (minkowskiEmbedding u ∘ b)).gaussian fun i => b.repr x i := by
  have coordinates :
      ∑ i, (b.repr x i : ℝ) • minkowskiEmbedding u (b i) = minkowskiEmbedding u x := by
    simp only [Rat.cast_smul_eq_qsmul, ← map_rat_smul, ← map_sum, b.sum_repr]
  rw [minkowskiGaussian, ← real_inner_self_eq_norm_sq, ← coordinates]
  exact congrArg (fun t => Real.exp (-π * t)) (star_dotProduct_gram_mulVec ..).symm
open Classical Submodule in
theorem hasSum_minkowskiGaussian_coset (z : K) {S : ℝ}
    (series : HasSum (fun n : (K →+* ℂ) → ℤ =>
      (gram ℝ (minkowskiEmbedding u ∘ b)).gaussian fun i => b.repr z i + n i) S) :
    HasSum (fun x => if x - z ∈ span ℤ (Set.range b) then minkowskiGaussian u x else 0) S := by
  let e (n : (K →+* ℂ) → ℤ) := z + ∑ i, n i • b i
  have injective : e.Injective := (add_right_injective z).comp
    (b.linearIndependent.restrict_scalars' ℤ).fintypeLinearCombination_injective
  have mem_iff (x) : x - z ∈ span ℤ (Set.range b) ↔ x ∈ Set.range e := by
    simp [e, mem_span_range_iff_exists_fun, eq_sub_iff_add_eq']
  have coordinates (n i) : b.repr (e n) i = b.repr z i + n i := by
    simp [e, Finsupp.single_apply, -zsmul_eq_mul]
  rw [← injective.hasSum_iff fun x off => if_neg (mt (mem_iff x).1 off)]
  simpa [Function.comp_def, mem_iff, minkowskiGaussian_eq_gaussian_gram u _ b, coordinates]
    using series
end Matrix
theorem integral_exp_mul_exp {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    ∫ u : ℝ, Real.exp (-(c * Real.exp (-u) ^ 2)) * exp (-(z * u)) =
      2⁻¹ * (c ^ (-z / 2) * Gamma (z / 2)) := by
  let e (t : ℝ) : ℂ := Real.exp (-t)
  calc _ = mellin (fun y => e (c * y ^ (-2 : ℝ))) (-z) := by simp [mellin_comp_exp, e, exp_neg]
    _ = 2⁻¹ * (c ^ (-z / 2) * mellin e (z / 2)) := by
        rw [mellin_comp_rpow (e <| c * ·), mellin_comp_mul_left e _ hc]
        simp [neg_div, div_neg]
    _ = _ := by rw [Gamma_eq_integral (by simpa), GammaIntegral_eq_mellin]
variable (K) in
theorem integral_minkowskiGaussian_mul_exp {s : ℂ} (hs : 0 < s.re) :
    ∫ u : InfinitePlace K → ℝ, minkowskiGaussian u 1 *
      exp (s * (Real.log √|(discr K : ℝ)| - (∑ w, w.mult * u w : ℝ))) =
      2⁻¹ ^ finrank ℚ K * dedekindGammaFactor K s := by
  classical
  let g (w : InfinitePlace K) (t : ℝ) : ℂ :=
    Real.exp (-(w.mult * π * Real.exp (-t) ^ 2)) * exp (-(w.mult * s * t))
  have euler (w) : ∫ t, g w t =
      2⁻¹ ^ w.mult * (Gammaℝ s * if w.IsComplex then Gammaℝ (s + 1) else 1) := by
    rw [integral_exp_mul_exp (by positivity [w.mult_pos]) (by simp [hs, w.mult_pos])]
    obtain real | complex := w.isReal_or_isComplex
    · simp [real.mult_eq_one, not_isComplex_iff_isReal.2 real, Gammaℝ_def]
    · simp [complex.mult_eq_two, complex, Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def, neg_div, field]
  calc _ = exp (s * Real.log √|(discr K : ℝ)|) * ∏ w, ∫ t, g w t := by
        rw [← integral_fintype_prod_volume_eq_prod, ← integral_const_mul]
        refine congrArg _ (funext fun u => ?_)
        simp [g, minkowskiGaussian, norm_sq_minkowskiEmbedding, ← exp_sum, ← exp_add, mul_sub,
          Finset.mul_sum, Finset.sum_add_distrib]
        ring_nf
    _ = _ := by
        simp only [euler, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
        simp [dedekindGammaFactor, Finset.prod_ite, nrComplexPlaces, Fintype.card_subtype,
          mul_left_comm]
end NumberField
end

-- 25  Lib.LFunction.Hecke.ArakelovClassGroup
section
open MeasureTheory Module NumberField.Divisor NumberField.InfinitePlace
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
variable (K) in
abbrev ArakelovDivisor := Divisor K × (InfinitePlace K → ℝ)
instance : MeasurableSpace (Divisor K) := ⊤
instance : MeasurableAdd (ArakelovDivisor K) where
  measurable_const_add D := (measurable_const_add D.1).prodMap (measurable_const_add D.2)
  measurable_add_const D := (measurable_add_const D.1).prodMap (measurable_add_const D.2)
instance : MeasurableNeg (ArakelovDivisor K) := ⟨measurable_neg.prodMap measurable_neg⟩
variable (K) in
noncomputable abbrev ArakelovDivisor.haar : Measure (ArakelovDivisor K) :=
  .prod .count ((2 ^ finrank ℚ K : NNReal) • volume)
instance : (ArakelovDivisor.haar K).IsNegInvariant := ⟨((Measure.measurePreserving_neg _).prod
  ((Measure.measurePreserving_neg _).smul_measure _)).map_eq⟩
variable (K) in
noncomputable def ArakelovDivisor.principal : Additive Kˣ →+ ArakelovDivisor K :=
  (Divisor.principal K).prod <|
    -.mk' (fun x w => Real.log (w x.toMul)) fun _ _ => funext fun _ => by simp [Real.log_mul]
variable (K) in
abbrev ArakelovClassGroup := ArakelovDivisor K ⧸ (ArakelovDivisor.principal K).range
namespace ArakelovClassGroup
variable (D : ArakelovClassGroup K)
noncomputable def degree : ArakelovClassGroup K →+ ℝ :=
  let dilation : (InfinitePlace K → ℝ) →+ ℝ :=
    .mk' (fun u => ∑ w, w.mult * u w) (by simp [mul_add, Finset.sum_add_distrib])
  QuotientAddGroup.lift _ (Divisor.degree.coprod dilation) <| by
    rintro _ ⟨x, rfl⟩
    simp [ArakelovDivisor.principal, degree_principal, dilation, ← prod_eq_abs_norm, Real.log_prod,
      -Rat.cast_abs]
theorem degree_mk (E : ArakelovDivisor K) :
    degree (K := K) E = E.1.degree + ∑ w, w.mult * E.2 w := rfl
theorem exists_degree_mk_eq (a : Divisor K) (t : ℝ) :
    ∃ E : ArakelovDivisor K, E.1 = a ∧ degree (K := K) E = t :=
  ⟨(a, fun _ => (t - a.degree) / finrank ℚ K), rfl, by simp [degree_mk, ← Finset.sum_mul,
    ← Nat.cast_sum, sum_mult_eq, mul_div_cancel₀, finrank_pos.ne']⟩
noncomputable def logCovolume : ℝ := Real.log √|(discr K : ℝ)| - degree D
theorem measurable_logCovolume : Measurable (logCovolume (K := K)) := by
  refine .const_sub (measurable_from_quotient.2 ?_) _
  change Measurable fun E : ArakelovDivisor K => E.1.degree + ∑ w, w.mult * E.2 w
  fun_prop
variable (K) in
noncomputable def canonical : ArakelovClassGroup K :=
  QuotientAddGroup.mk (ofIdeal (differentIdeal ℤ (𝓞 K)), 0)
@[simp] theorem logCovolume_canonical_sub : (canonical K - D).logCovolume = -D.logCovolume := by
  have degree_eq : degree (canonical K) = Real.log |(discr K : ℝ)| := by
    simp [canonical, degree_mk, degree_ofIdeal, FractionalIdeal.coeIdeal_absNorm,
      absNorm_differentIdeal K]
  rw [logCovolume, logCovolume, map_sub, degree_eq, Real.log_sqrt (abs_nonneg _)]
  ring
end ArakelovClassGroup
end NumberField
end

-- 26  Lib.LFunction.LogSeries
section
open ArithmeticFunction Asymptotics Complex Filter
namespace LSeries
variable {a : ℕ → ℂ} {s : ℂ}
theorem isBigO_vonMangoldt_of_le {a : ℕ → ℝ} {c : ℝ} (nonneg : ∀ n, 0 ≤ a n)
    (le : ∀ n, a n ≤ c * Λ n) : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ :=
  .of_const_mul_right <| .of_norm_le fun n => (Complex.norm_of_nonneg (nonneg n)).trans_le (le n)
theorem eq_zero_of_isBigO_vonMangoldt (ha : a =O[⊤] ⇑Λ) {n : ℕ} (hn : ¬ IsPrimePow n) : a n = 0 :=
  eventually_top.1 ha.eq_zero_imp n (vonMangoldt_eq_zero_iff.2 hn)
theorem _root_.Complex.norm_natCast_cpow_neg_lt_one {n : ℕ} (hn : 1 < n) (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s)‖ < 1 :=
  (norm_natCast_cpow_of_pos hn.pos _).trans_lt <|
    Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hn) (neg_neg_of_pos hs)
theorem term_eq_mul_exp {n : ℕ} (hn : n ≠ 0) : term a s n = a n * exp (-(s * Real.log n)) := by
  rw [term_of_ne_zero hn, cpow_def_of_ne_zero (mod_cast hn), div_eq_mul_inv, ← exp_neg,
    natCast_log, mul_comm s]
theorem _root_.LSeriesSummable.of_isBigO {b : ℕ → ℂ} (hb : LSeriesSummable b s)
    (ha : a =O[atTop] b) : LSeriesSummable a s := by
  have term_eq (c : ℕ → ℂ) (n) : c n * term 1 s n = term c s n := by simp [term, div_eq_mul_inv]
  exact summable_of_isBigO_nat' hb ((ha.mul (isBigO_refl ..)).congr (term_eq a) (term_eq b))
theorem _root_.LSeriesSummable_of_isBigO_vonMangoldt (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    LSeriesSummable a s :=
  (LSeriesSummable_vonMangoldt hs).of_isBigO (isBigO_ofReal_right.2 (ha.mono le_top))
theorem abscissaOfAbsConv_lt_re (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) : abscissaOfAbsConv a < s.re :=
  (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun x => LSeriesSummable_of_isBigO_vonMangoldt (s := x) ha).trans_lt (mod_cast hs)
theorem _root_.LSeriesSummable.div_log (ha : LSeriesSummable a s) :
    LSeriesSummable (fun n => a n / Real.log n) s := by
  refine ha.of_isBigO (.of_bound' ?_)
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n one_le_log
  rw [norm_div, norm_real]
  exact div_le_self (norm_nonneg _) (one_le_log.trans (Real.le_norm_self _))
variable (a s) in
noncomputable def ofLogDeriv : ℂ := exp (LSeries (fun n => a n / Real.log n) s)
@[simp] theorem ofLogDeriv_ne_zero : ofLogDeriv a s ≠ 0 := exp_ne_zero _
theorem one_le_norm_ofLogDeriv_mul {a : ℕ → ℝ} (ha : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ)
    (nonneg : ∀ n, 0 ≤ a n) {x : ℝ} (hx : 1 < x) (t : ℝ) :
    letI L := ofLogDeriv (a ·)
    1 ≤ ‖L x ^ 3 * L (x + t * I) ^ 4 * L (x + 2 * t * I)‖ := by
  let b (n : ℕ) : ℂ := a n / Real.log n
  let c (n : ℕ) : ℝ := a n / Real.log n * Real.exp (-(x * Real.log n))
  let θ (n : ℕ) := Real.log n * t
  have term_eq (j : ℝ) (n) : (term b (x + j * t * I) n).re = c n * Real.cos (j * θ n) := by
    obtain rfl | pos := n.eq_zero_or_pos
    · simp [c]
    · simp [term_eq_mul_exp pos.ne', b, c, θ, -natCast_log, exp_re, ← ofReal_div, mul_assoc,
        mul_left_comm j, mul_comm t]
  have series (j : ℝ) :
      HasSum (fun n => c n * Real.cos (j * θ n)) (LSeries b (x + j * t * I)).re :=
    funext (term_eq j) ▸ hasSum_re
      (LSeriesSummable_of_isBigO_vonMangoldt ha (by simpa)).div_log.hasSum
  have term_nonneg (n : ℕ) :
      0 ≤ 3 * c n + 4 * (c n * Real.cos (θ n)) + c n * Real.cos (2 * θ n) :=
    calc 0 ≤ c n * (2 * (1 + Real.cos (θ n)) ^ 2) := by positivity [nonneg n]
      _ = _ := by
          rw [Real.cos_two_mul]
          ring
  have total :
      0 ≤ (3 * LSeries b x + 4 * LSeries b (x + t * I) + LSeries b (x + 2 * t * I)).re :=
    HasSum.nonneg term_nonneg <| by
      simpa using (((series 0).mul_left 3).add ((series 1).mul_left 4)).add (series 2)
  simpa only [ofLogDeriv, ← exp_nat_mul, ← exp_add, norm_exp, Real.one_le_exp_iff] using! total
theorem hasDerivAt_ofLogDeriv (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    HasDerivAt (ofLogDeriv a) (ofLogDeriv a s * -LSeries a s) s := by
  have vanishes {n : ℕ} (zero : (Real.log n : ℂ) = 0) : a n = 0 :=
    eq_zero_of_isBigO_vonMangoldt ha fun power =>
      (Real.log_pos (mod_cast power.one_lt)).ne' (mod_cast zero)
  have logMul_eq : logMul (fun n => a n / Real.log n) = a :=
    funext fun n => by rw [logMul, ← natCast_log, mul_div_cancel_of_imp' vanishes]
  have abscissa : abscissaOfAbsConv (fun n => a n / Real.log n) < s.re := by
    rw [← abscissaOfAbsConv_logMul, logMul_eq]
    exact abscissaOfAbsConv_lt_re ha hs
  have derivative := LSeries_hasDerivAt abscissa
  rw [logMul_eq] at derivative
  exact derivative.cexp
theorem logDeriv_eq_of_eq_pow_mul_ofLogDeriv {f : ℂ → ℂ} {m : ℕ} (ha : a =O[⊤] ⇑Λ)
    (eq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ m * ofLogDeriv a s) (hs : 1 < s.re) :
    logDeriv f s = m / (s - 1) - LSeries a s := by
  have derivative := hasDerivAt_ofLogDeriv ha hs
  have near : f =ᶠ[nhds s] fun s => (s - 1) ^ (m : ℤ) * ofLogDeriv a s :=
    (continuous_re.continuousAt.eventually_const_lt hs).mono eq
  rw [(logDeriv_congr_nhds near).eq_of_nhds, logDeriv_sub_zpow_mul m
    (sub_one_ne_zero_of_one_lt_re hs) derivative.differentiableAt (by simp)]
  simp [logDeriv_apply, derivative.deriv, field, sub_eq_add_neg]
end LSeries
end

-- 27  Lib.LFunction.Dedekind.VonMangoldt
section
open ArithmeticFunction Asymptotics IsDedekindDomain Module Complex
namespace NumberField
variable (F : Type*) [Field F] [NumberField F]
theorem finite_setOf_absNorm_pow_eq (n : ℕ) :
    {x : HeightOneSpectrum (𝓞 F) × ℕ+ | Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) = n}.Finite := by
  refine ((Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n).prod
    ((Set.finite_Iic n).preimage PNat.coe_injective.injOn)).subset ?_
  rintro ⟨v, j⟩ rfl
  exact ⟨Nat.le_self_pow j.ne_zero _, (Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm v)).le⟩
noncomputable def primePowersOfNorm (n : ℕ) : Finset (HeightOneSpectrum (𝓞 F) × ℕ+) :=
  (finite_setOf_absNorm_pow_eq F n).toFinset
variable {F}
@[simp] theorem mem_primePowersOfNorm {n : ℕ} {x : HeightOneSpectrum (𝓞 F) × ℕ+} :
    x ∈ primePowersOfNorm F n ↔ Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) = n :=
  Set.Finite.mem_toFinset _
theorem injOn_fst_primePowersOfNorm (n : ℕ) :
    Set.InjOn Prod.fst (primePowersOfNorm F n : Set (HeightOneSpectrum (𝓞 F) × ℕ+)) := by
  rintro ⟨v, j⟩ hj ⟨w, k⟩ hk (rfl : v = w)
  exact Prod.ext rfl <| PNat.eq <| Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm v) <|
    (mem_primePowersOfNorm.1 hj).trans (mem_primePowersOfNorm.1 hk).symm
theorem exists_p_pow_eq (v : HeightOneSpectrum (𝓞 F)) :
    ∃ f > 0, v.p ^ f = Ideal.absNorm v.asIdeal :=
  ⟨_, v.asIdeal.inertiaDeg_pos ℤ, Ideal.pow_inertiaDeg ..⟩
theorem finsum_logNorm_le {n : ℕ} {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, ∃ i > 0, v.p ^ i = n) : ∑ᶠ v ∈ S, v.logNorm ≤ finrank ℚ F * Λ n := by
  obtain rfl | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · simp [mul_nonneg]
  obtain ⟨i, hi, rfl⟩ := hS v hv
  have dvd (w) (hw : w ∈ S) : w.p ∣ v.p :=
    have ⟨k, hk, eq⟩ := hS w hw
    w.prime_p.dvd_of_dvd_pow (eq ▸ dvd_pow_self _ hk.ne')
  rw [← finrank_mul_truncatedCount, vonMangoldt_apply_pow hi.ne',
    vonMangoldt_apply_prime v.prime_p]
  grw [truncatedCount_le_log_of_p_dvd v.prime_p.ne_zero dvd]
variable (F)
noncomputable def vonMangoldt (n : ℕ) : ℝ := ∑ x ∈ primePowersOfNorm F n, x.1.logNorm
theorem vonMangoldt_nonneg (n : ℕ) : 0 ≤ vonMangoldt F n :=
  Finset.sum_nonneg fun x _ => x.1.logNorm_pos.le
theorem vonMangoldt_le (n : ℕ) : vonMangoldt F n ≤ finrank ℚ F * Λ n := by
  rw [vonMangoldt, ← finsum_mem_coe_finset, ← finsum_mem_image (injOn_fst_primePowersOfNorm n)]
  refine finsum_logNorm_le (Set.forall_mem_image.2 fun ⟨v, j⟩ hx => ?_)
  obtain ⟨f, pos, norm_eq⟩ := exists_p_pow_eq v
  exact ⟨f * j, mul_pos pos j.pos, by rw [pow_mul, norm_eq, mem_primePowersOfNorm.1 hx]⟩
theorem isBigO_vonMangoldt : (fun n => (vonMangoldt F n : ℂ)) =O[⊤] ⇑Λ :=
  LSeries.isBigO_vonMangoldt_of_le (vonMangoldt_nonneg F) (vonMangoldt_le F)
variable {F} {t : HeightOneSpectrum (𝓞 F) → ℕ → ℂ}
variable (t) in
noncomputable def weightedVonMangoldt (n : ℕ) : ℂ :=
  ∑ x ∈ primePowersOfNorm F n, t x.1 x.2 * x.1.logNorm
theorem weightedVonMangoldt_one :
    weightedVonMangoldt (F := F) (fun _ _ => 1) = fun n => ↑(vonMangoldt F n) := by
  ext
  simp [weightedVonMangoldt, vonMangoldt]
theorem isBigO_weightedVonMangoldt {C : ℝ} (ht : ∀ v j, ‖t v j‖ ≤ C) :
    weightedVonMangoldt t =O[⊤] ⇑Λ := by
  refine .trans (.of_bound C (.of_forall fun n => ?_)) (isBigO_vonMangoldt F)
  rw [Complex.norm_of_nonneg (vonMangoldt_nonneg F n), vonMangoldt, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun x _ => ?_
  have := x.1.logNorm_pos.le
  grw [norm_mul, Complex.norm_of_nonneg this, ht]
end NumberField
end

-- 28  Lib.LFunction.Hecke.Series
section
open Complex Filter IsDedekindDomain Module
open scoped Classical
theorem Finsupp.hasProd_inv_one_sub_of_hasSum {ι : Type*} [Countable ι] [Infinite ι]
    {c : (ι →₀ ℤ) → ℂ} {L : ℂ} (hL : HasSum (fun a : Set.Ici (0 : ι →₀ ℤ) => c a) L)
    (map_zero : c 0 = 1) (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) :
    HasProd (fun w => (1 - c (single w 1))⁻¹) L := by
  let P := {q : ℕ | q.Prime}
  obtain ⟨p⟩ : Nonempty (ι ≃ P) := inferInstanceAs (Nonempty (ι ≃ Nat.Primes))
  let d (n : ℕ) : ι →₀ ℤ :=
    (equivCongrLeft p.symm (n.factorization.subtypeDomain _)).mapRange (↑) rfl
  let E := (Nat.factorizationEquiv.trans (restrictSupportEquiv P ℕ)).trans (equivCongrLeft p.symm)
  have nonneg (n) : 0 ≤ d n := fun _ => Nat.cast_nonneg _
  have bijOn : Set.BijOn d (.Ioi 0) (.Ici 0) := by
    refine ⟨fun n _ => nonneg n, fun m hm n hn eq => ?_, fun a ha => ?_⟩
    · exact Subtype.mk.inj <| E.injective (a₁ := ⟨m, hm⟩) (a₂ := ⟨n, hn⟩) <|
        mapRange_injective _ _ Nat.cast_injective eq
    · obtain ⟨n, eq⟩ := E.surjective (a.mapRange Int.toNat rfl)
      exact ⟨n, n.2, ext fun w => congr(($eq w : ℤ)).trans (Int.toNat_of_nonneg (ha w))⟩
  have mul {m n} (hm : 0 < m) (hn : 0 < n) : d (m * n) = d m + d n := by
    ext
    simp [d, hm.ne', hn.ne']
  let f : ℕ →*₀ ℂ :=
    { toFun := (Set.Ioi 0).indicator (c ∘ d)
      map_zero' := by simp
      map_one' := by simp [d, map_zero]
      map_mul' m n := by by_cases 0 < m <;> by_cases 0 < n <;> simp [*] }
  have series : HasSum f L := hasSum_subtype_iff_indicator.1 ((bijOn.equiv d).hasSum_iff.2 hL)
  have prime (w) : f (p w) = c (single w 1) := by
    refine (Set.indicator_of_mem (p w).2.pos _).trans (congrArg c (ext fun v => ?_))
    simp [d, (p w).2.factorization, single_apply, Subtype.val_inj]
  simpa only [← prime, series.tsum_eq] using! p.hasProd_iff.2
    (EulerProduct.eulerProduct_completely_multiplicative_hasProd series.summable.norm)
theorem hasSum_LSeries_sum {α : Type*} {N : α → ℕ} {F : ℕ → Finset α}
    (mem_iff : ∀ {n x}, x ∈ F n ↔ N x = n) (w : α → ℂ) {s : ℂ} (hs : s ≠ 0)
    (summable : LSeriesSummable (fun n => ∑ x ∈ F n, ‖w x‖) s) :
    HasSum (fun x => w x / (N x : ℂ) ^ s) (LSeries (fun n => ∑ x ∈ F n, w x) s) := by
  set u := fun x => w x / (N x : ℂ) ^ s
  have term_eq (n) : LSeries.term (fun n => ∑ x ∈ F n, w x) s n = ∑ x ∈ F n, u x := by
    rw [LSeries.term_of_ne_zero' hs, Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [← mem_iff.1 mem]
  have norm_eq (n) : ‖LSeries.term (fun n => ∑ x ∈ F n, ‖w x‖) s n‖ = ∑ x ∈ F n, ‖u x‖ := by
    rw [LSeries.term_of_ne_zero' hs, norm_div, ← ofReal_sum, Complex.norm_of_nonneg (by positivity),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun x mem => by rw [norm_div, mem_iff.1 mem]
  have converges : Summable u := .of_norm <|
    (summable_partition (s := (F ·)) (fun _ => norm_nonneg _) (by simp [mem_iff])).2
      ⟨fun n => (F n).summable (‖u ·‖),
        by simpa [norm_eq, Finset.sum_attach _ (‖u ·‖)] using summable.norm⟩
  have fibre (n) : N ⁻¹' {n} = F n := by ext; simp [mem_iff]
  rw [converges.hasSum_iff, ← (converges.hasSum.tsum_fiberwise N).tsum_eq]
  exact tsum_congr fun n => by rw [term_eq, fibre, Finset.tsum_subtype']
namespace NumberField
open Divisor
variable {K : Type*} [Field K] [NumberField K]
variable (K) in
theorem lSeriesSummable_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
  obtain ⟨σ, ne_zero : (σ - 1) * dedekindZeta K σ ≠ 0, -, le⟩ :=
    (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and (Ioc_mem_nhdsGT hs)).exists
  refine .of_re_le_re (s := σ) le ?_
  by_contra diverges
  exact right_ne_zero_of_mul ne_zero (LSeries.eq_zero_of_not_LSeriesSummable _ _ diverges)
variable (K) in
theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℂ) ^ (-s)) (dedekindZeta K s) := by
  let F (n : ℕ) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset
  have card_eq (n) : Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} = (F n).card :=
    Nat.subtype_card _ fun _ => Set.Finite.mem_toFinset _
  have summable : LSeriesSummable (fun n => ∑ I ∈ F n, ‖(1 : ℂ)‖) s := by
    simpa [card_eq] using lSeriesSummable_dedekindZeta K hs
  simpa [dedekindZeta, card_eq, cpow_neg] using hasSum_LSeries_sum (F := F)
    (Set.Finite.mem_toFinset _) (fun _ => 1) (ne_zero_of_one_lt_re hs) summable
theorem hasProd_ofLogDeriv_weightedVonMangoldt {t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ} {C : ℝ}
    (ht : ∀ v (j : ℕ), ‖t v j‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => exp (∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j))
      (LSeries.ofLogDeriv (weightedVonMangoldt t) s) := by
  have coeff (t : HeightOneSpectrum (𝓞 K) → ℕ → ℂ) (n : ℕ) :
      weightedVonMangoldt t n / Real.log n = ∑ x ∈ primePowersOfNorm K n, t x.1 x.2 / x.2 := by
    rw [weightedVonMangoldt, Finset.sum_div]
    refine Finset.sum_congr rfl fun x mem => ?_
    rw [← mem_primePowersOfNorm.1 mem, Nat.cast_pow, Real.log_pow, ← HeightOneSpectrum.logNorm]
    push_cast
    exact mul_div_mul_right _ _ (mod_cast x.1.logNorm_pos.ne')
  have absolute : LSeriesSummable (fun n => weightedVonMangoldt (‖t · ·‖) n / Real.log n) s :=
    (LSeriesSummable_of_isBigO_vonMangoldt
      (isBigO_weightedVonMangoldt (C := C) (by simpa using ht)) hs).div_log
  let u (x : HeightOneSpectrum (𝓞 K) × ℕ+) :=
    t x.1 x.2 / x.2 / ((Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) : ℕ) : ℂ) ^ s
  have pairs : HasSum u (LSeries (fun n => weightedVonMangoldt t n / Real.log n) s) := by
    simp only [coeff] at absolute ⊢
    exact hasSum_LSeries_sum mem_primePowersOfNorm _ (ne_zero_of_one_lt_re hs)
      (by simpa using absolute)
  have local_eq (v) : ∑' j : ℕ, t v j * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ j / j =
      ∑' j : ℕ+, u (v, j) := by
    rw [← tsum_pnat_eq_tsum_of_eq_zero (by simp)]
    exact tsum_congr fun j => by
      simp [u, ← natCast_cpow_natCast_mul, cpow_nat_mul, cpow_neg, field]
  simp only [local_eq, LSeries.ofLogDeriv]
  exact (pairs.prod_fiberwise fun v => (pairs.summable.prod_factor v).hasSum).cexp
theorem exp_neg_mul_degree {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (s : ℂ) :
    exp (-(s * degree (ofIdeal (K := K) I))) = (Ideal.absNorm I : ℂ) ^ (-s) := by
  have ne : (Ideal.absNorm I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  rw [cpow_def_of_ne_zero ne]
  simp [degree_ofIdeal, FractionalIdeal.coeIdeal_absNorm, mul_comm]
variable (K) in
theorem hasSum_exp_neg_mul_degree_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Set.Ici (0 : Divisor K) => exp (-(s * degree a.1))) (dedekindZeta K s) := by
  have ideals := (hasSum_subtype_iff_of_support_subset (s := {⊥}ᶜ)
    (by simp [ne_zero_of_one_lt_re hs])).2 (hasSum_dedekindZeta K hs)
  exact (bijOn_ofIdeal.equiv _).hasSum_iff.1 (ideals.congr_fun fun I => exp_neg_mul_degree I.2 s)
theorem hasSum_ofLogDeriv_weightedVonMangoldt {c : Divisor K → ℂ} (hc : ∀ a, ‖c a‖ ≤ 1)
    (map_zero : c 0 = 1)
    (map_add : ∀ {a b}, 0 ≤ a → 0 ≤ b → c (a + b) = c a * c b) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Set.Ici (0 : Divisor K) => c a * exp (-(s * degree a.1)))
      (LSeries.ofLogDeriv (weightedVonMangoldt fun v j => c (.single v 1) ^ j) s) := by
  let f (a) := c a * exp (-(s * degree a))
  have summable : Summable fun a : Set.Ici (0 : Divisor K) => f a :=
    (hasSum_exp_neg_mul_degree_dedekindZeta K hs).summable.norm.of_norm_bounded fun a => by
      simp [f, hc]
  let t (v) := c (.single v 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have euler : HasProd (fun v => (1 - t v)⁻¹) (∑' a : Set.Ici (0 : Divisor K), f a) := by
    simpa [f, t, ← exp_neg_mul_degree (HeightOneSpectrum.ne_bot _)] using
      Finsupp.hasProd_inv_one_sub_of_hasSum summable.hasSum (by simp [f, map_zero]) fun ha hb => by
        simp [f, map_add ha hb, mul_add, exp_add, field]
  have local_factor (v) : (1 - t v)⁻¹ = exp (∑' j : ℕ, t v ^ j / j) := by
    have small : ‖t v‖ < 1 := by
      grw [norm_mul, hc, one_mul,
        norm_natCast_cpow_neg_lt_one (HeightOneSpectrum.one_lt_absNorm v) (one_pos.trans hs)]
    rw [(hasSum_taylorSeries_neg_log small).tsum_eq, exp_neg,
      exp_log (isUnit_one_sub_of_norm_lt_one small).ne_zero]
  simp only [local_factor, t, mul_pow] at euler
  exact summable.hasSum_iff.2 <| euler.unique <| hasProd_ofLogDeriv_weightedVonMangoldt (C := 1)
    (fun v j => by grw [norm_pow, hc, one_pow]) hs
variable (K) in
theorem dedekindZeta_eq_ofLogDeriv_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = LSeries.ofLogDeriv (vonMangoldt K ·) s :=
  (hasSum_exp_neg_mul_degree_dedekindZeta K hs).unique <| by
    simpa [weightedVonMangoldt_one] using
      hasSum_ofLogDeriv_weightedVonMangoldt (K := K) (c := 1) (by simp) rfl (by simp) hs
end NumberField
end

-- 29  Lib.LFunction.Hecke.Theta
section
open Complex Matrix MeasureTheory Module NumberField.Divisor Submodule
open scoped Classical
namespace NumberField.ArakelovClassGroup
variable {K : Type*} [Field K] [NumberField K] (E : ArakelovDivisor K)
  (D : ArakelovClassGroup K)
noncomputable def effectivity : ℝ := if 0 ≤ E.1 then minkowskiGaussian E.2 1 else 0
theorem measurable_effectivity : Measurable (effectivity (K := K)) := by
  refine measurable_from_prod_countable_right fun _ => ?_
  simp only [effectivity, minkowskiGaussian, norm_sq_minkowskiEmbedding]
  split_ifs <;> fun_prop
noncomputable def theta : ArakelovClassGroup K → ℝ :=
  (ArakelovDivisor.principal K).periodize effectivity
theorem theta_nonneg : 0 ≤ theta D :=
  D.inductionOn fun _ => tsum_nonneg fun _ => ite_nonneg (Real.exp_nonneg _) le_rfl
noncomputable def dualTheta : ℝ := Real.exp (-D.logCovolume) * theta (canonical K - D)
theorem dualTheta_nonneg : 0 ≤ dualTheta D := mul_nonneg (Real.exp_nonneg _) (theta_nonneg _)
theorem effectivity_principal_add (x : Additive Kˣ) : effectivity (.principal K x + E) =
    if ↑x.toMul ∈ sections E.1 then minkowskiGaussian E.2 x.toMul else 0 := by
  refine if_congr coe_mem_sections.symm ?_ rfl
  simp [minkowskiGaussian, norm_sq_minkowskiEmbedding, ArakelovDivisor.principal, Real.exp_add,
    Real.exp_log (InfinitePlace.pos_iff.2 x.toMul.ne_zero), mul_comm]
omit [NumberField K] in
theorem _root_.HasSum.units {f : K → ℝ} {T : ℝ} (hf : HasSum f T) :
    HasSum (fun x : Additive Kˣ => f x.toMul) (T - f 0) :=
  unitsEquivNeZero.hasSum_iff.2 ((hasSum_singleton 0 f).hasSum_iff_compl.1 hf)
theorem hasSum_effectivity {T : ℝ}
    (lattice : HasSum (fun x => if x ∈ sections E.1 then minkowskiGaussian E.2 x else 0) T) :
    HasSum (fun x => effectivity (.principal K x + E)) (T - 1) := by
  simpa [effectivity_principal_add] using lattice.units
open FractionalIdeal nonZeroDivisors
theorem exists_basis_discr_eq_absNorm_sq_mul_discr (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : Basis (K →+* ℂ) ℚ K,
      (I.val : Submodule (𝓞 K) K).restrictScalars ℤ = span ℤ (Set.range b) ∧
      Algebra.discr ℚ b = I.val.absNorm ^ 2 * discr K := by
  let e := (integralBasis K).indexEquiv (basisOfFractionalIdeal K I)
  let b := (basisOfFractionalIdeal K I).reindex e.symm
  refine ⟨b.reindex (equivReindex K).symm,
    Submodule.ext fun _ => by simpa [b] using (mem_span_basisOfFractionalIdeal K).symm, ?_⟩
  calc _ = (integralBasis K).det b ^ 2 * discr K := by
        rw [Basis.coe_reindex, Algebra.discr_reindex, coe_discr, Basis.det_apply,
          ← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
    _ = _ := by rw [← sq_abs, det_basisOfFractionalIdeal_eq_absNorm]
theorem exists_basis : ∃ b : Basis (K →+* ℂ) ℚ K,
    (∀ x, x ∈ sections E.1 ↔ x ∈ span ℤ (Set.range b)) ∧
    (∀ x, x ∈ sections (ofIdeal (differentIdeal ℤ (𝓞 K)) - E.1) ↔
      x ∈ span ℤ (Set.range b.traceDual)) ∧
    √(Matrix.gram ℝ (minkowskiEmbedding E.2 ∘ b)).det = Real.exp (logCovolume (K := K) E) := by
  set I := sections E.1
  have hI : I ≠ 0 := sections_ne_zero
  obtain ⟨b, span_eq, discr_eq⟩ := exists_basis_discr_eq_absNorm_sq_mul_discr (.mk0 I hI)
  have dual_eq : sections (ofIdeal (differentIdeal ℤ (𝓞 K)) - E.1) = I.dual ℤ ℚ := by
    simp [← ofIdeal_inj, dual_eq_mul_inv ℤ ℚ I, coeIdeal_differentIdeal ℤ ℚ K, ofIdeal_mul,
      ofIdeal_inv, I, add_comm]
  have norm_eq : I.absNorm = Real.exp (-E.1.degree) := by
    rw [← map_neg, ← ofIdeal_sections, degree_ofIdeal,
      Real.exp_log (mod_cast (absNorm_nonneg _).lt_of_ne' (by simp))]
  refine ⟨b, fun x => by rw [← span_eq]; rfl, fun x => ?_, ?_⟩
  · rw [dual_eq, ← traceDual_span_of_basis ℤ _ b span_eq, Units.val_mk0,
      ← coe_dual ℤ ℚ hI]
    rfl
  ·
    rw [sqrt_det_gram, discr_eq]
    simp [norm_eq, logCovolume, degree_mk, sub_eq_add_neg, Real.exp_add, Real.exp_log,
      discr_ne_zero, abs_mul, Real.sqrt_sq, Real.exp_nonneg]
    ring
theorem poisson_summation_gaussian_coset_le (z : K) : ∃ T : ℝ,
    HasSum (fun x => if x - z ∈ sections E.1 then minkowskiGaussian E.2 x else 0) T ∧
    |T - Real.exp (-logCovolume (K := K) E)| ≤ dualTheta (K := K) E := by
  obtain ⟨b, mem_iff, mem_dual_iff, det_eq⟩ := exists_basis E
  obtain ⟨S, R, hS, hR, poisson⟩ := (posDef_gram E.2 b).exists_hasSum_gaussian (b.repr z ·)
  rw [inv_eq_right_inv (gram_mul_gram_traceDual E.2 b)] at hR
  have theta_eq : theta (K := K) (canonical K - E) = R - 1 :=
    HasSum.tsum_eq <| hasSum_effectivity (_ - E) <| by
      simpa [mem_dual_iff] using
        hasSum_minkowskiGaussian_coset (-E.2) b.traceDual 0 (by simpa using hR)
  simp only [mem_iff]
  exact ⟨S, hasSum_minkowskiGaussian_coset E.2 b z hS,
    by rwa [dualTheta, theta_eq, Real.exp_neg, ← det_eq]⟩
theorem theta_add_one : theta D + 1 = dualTheta D + Real.exp (-D.logCovolume) := by
  have le (D : ArakelovClassGroup K) : theta D + 1 ≤ dualTheta D + Real.exp (-D.logCovolume) := by
    obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective D
    obtain ⟨T, lattice, close⟩ := poisson_summation_gaussian_coset_le E 0
    have sum_eq : theta (K := K) E = T - 1 :=
      (hasSum_effectivity E (by simpa using lattice)).tsum_eq
    linarith [le_of_abs_le close]
  refine (le D).antisymm ?_
  simpa [dualTheta, Real.exp_neg, ← mul_add_one, inv_mul_le_iff₀, Real.exp_pos]
    using le (canonical K - D)
theorem integral_effectivity_mul_exp {c : Divisor K → ℂ} {s L : ℂ} (hs : 0 < s.re)
    (series : HasSum (fun a : Set.Ici (0 : Divisor K) => c a * exp (-(s * a.1.degree))) L) :
    let g (D : ArakelovDivisor K) := c D.1 * effectivity D * exp (s * logCovolume (K := K) D)
    Integrable g (ArakelovDivisor.haar K) ∧
      ∫ D, g D ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * L := by
  intro g
  let b := fun a => if 0 ≤ a then c a * exp (-(s * a.degree)) else 0
  replace series : HasSum b L := (hasSum_subtype_iff_indicator (s := Set.Ici 0)).1 series
  let W (u : InfinitePlace K → ℝ) :=
    minkowskiGaussian u 1 * exp (s * (Real.log √|(discr K : ℝ)| - (∑ w, w.mult * u w : ℝ)))
  have product : g = fun D => b D.1 * W D.2 := funext fun ⟨a, u⟩ => by
    simp [g, b, W, effectivity, logCovolume, degree_mk, apply_ite ofReal, sub_eq_add_neg, mul_add,
      exp_add]
    ring_nf
  have counting : Integrable b .count := integrable_count_iff.2 series.summable.norm
  have mellin : ∫ u, W u = _ := integral_minkowskiGaussian_mul_exp K hs
  have gamma : Integrable W :=
    .of_integral_ne_zero (by simp [mellin, dedekindGammaFactor_ne_zero_of_re_pos K hs])
  rw [product, integral_prod_mul b W, integral_countable counting, integral_smul_nnreal_measure,
    mellin]
  exact ⟨counting.mul_prod gamma.smul_measure_nnreal,
    by simp [series.tsum_eq, NNReal.smul_def, mul_comm L]⟩
variable (K)
theorem exists_haar : ∃ ν : Measure (ArakelovClassGroup K),
    ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧
    ∀ g : ArakelovDivisor K → ℂ, Measurable g → Integrable g (ArakelovDivisor.haar K) →
      Integrable ((ArakelovDivisor.principal K).periodize g) ν ∧
        ∫ D, (ArakelovDivisor.principal K).periodize g D ∂ν = ∫ E, g E ∂ArakelovDivisor.haar K := by
  have : Countable (Additive Kˣ) := Units.val_injective.countable
  let p := ArakelovDivisor.principal K
  have summable (E) : Summable fun x => effectivity (p x + E) := by
    obtain ⟨_, lattice, -⟩ := poisson_summation_gaussian_coset_le E 0
    exact (hasSum_effectivity E (by simpa using lattice)).summable
  have positive (E) : ∃ x, effectivity (p x + E) ≠ 0 := by
    obtain ⟨x, effective : 0 ≤ (p x).1 + E.1, -⟩ := exists_principal_add_nonneg E.1
    exact ⟨x, by simp [effectivity, effective, minkowskiGaussian]⟩
  exact p.exists_invariant_measure_integral_periodize _ measurable_effectivity summable positive
noncomputable def haar : Measure (ArakelovClassGroup K) := (exists_haar K).choose
instance : (haar K).IsAddLeftInvariant := (exists_haar K).choose_spec.1
instance : (haar K).IsNegInvariant := (exists_haar K).choose_spec.2.1
variable {K} in
theorem integral_periodize {g : ArakelovDivisor K → ℂ} (hg : Measurable g)
    (integrable : Integrable g (ArakelovDivisor.haar K)) :
    Integrable ((ArakelovDivisor.principal K).periodize g) (haar K) ∧
      ∫ D, (ArakelovDivisor.principal K).periodize g D ∂haar K = ∫ E, g E ∂ArakelovDivisor.haar K :=
  (exists_haar K).choose_spec.2.2 g hg integrable
theorem hecke_integral_formula {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => theta D * exp (s * D.logCovolume)) (haar K) ∧
      ∫ D, theta D * exp (s * D.logCovolume) ∂haar K =
        dedekindGammaFactor K s * dedekindZeta K s := by
  let p := ArakelovDivisor.principal K
  let g (E : ArakelovDivisor K) := effectivity E * exp (s * logCovolume (K := K) E)
  have periodic : p.periodize g = fun D => theta D * exp (s * D.logCovolume) := by
    refine (p.periodize_mul (effectivity ·) (exp <| s * logCovolume ·)).trans ?_
    refine funext <| Quotient.ind fun E => ?_
    simpa using! (ofReal_tsum _).symm
  obtain ⟨integrable, eq⟩ : Integrable g (ArakelovDivisor.haar K) ∧
      ∫ E, g E ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * dedekindZeta K s := by
    simpa using integral_effectivity_mul_exp (c := 1) (one_pos.trans hs)
      (by simpa using hasSum_exp_neg_mul_degree_dedekindZeta K hs)
  rw [← periodic, ← eq]
  have hm : Measurable fun E : ArakelovDivisor K => logCovolume (K := K) E :=
    measurable_logCovolume.comp QuotientAddGroup.measurable_coe
  have he := measurable_effectivity (K := K)
  exact integral_periodize (by unfold g;fun_prop) integrable
noncomputable def volumeDegreeZero : NNReal := ((haar K).map logCovolume (.Icc 0 1)).toNNReal
theorem map_logCovolume_haar : (haar K).map logCovolume = volumeDegreeZero K • volume := by
  rw [volumeDegreeZero]
  set μ := (haar K).map logCovolume
  have : μ.IsAddLeftInvariant := ⟨fun t => by
    obtain ⟨E, -, eq⟩ := exists_degree_mk_eq (K := K) 0 (-t)
    have shift (D) : logCovolume (K := K) (E + D) = t + logCovolume D := by
      simp [logCovolume, eq]
      ring
    exact ((measurable_logCovolume.measurePreserving _).of_semiconj
      (measurePreserving_add_left (haar K) _) shift (by fun_prop)).map_eq⟩
  have finite : μ (.Ioo (-2) (-1)) < ⊤ := by
    rw [Measure.map_apply measurable_logCovolume measurableSet_Ioo]
    refine lt_of_le_of_lt (measure_mono ?_) <|
      (hecke_integral_formula K (s := 2) (by simp)).1.measure_norm_ge_lt_top (Real.exp_pos (2 * -2))
    rintro D ⟨lower, upper⟩
    have large : 1 ≤ theta D := by
      linarith [theta_add_one D, dualTheta_nonneg D, Real.add_one_le_exp (-D.logCovolume)]
    calc _ ≤ theta D * Real.exp (2 * D.logCovolume) := by grw [← large, ← lower, one_mul]
      _ = _ := by simp [norm_exp, abs_of_nonneg, theta_nonneg]
  have : IsFiniteMeasureOnCompacts μ :=
    ⟨fun _ => measure_lt_top_of_isCompact_of_isAddLeftInvariant _ isOpen_Ioo (by simp) finite.ne⟩
  rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  simp
end NumberField.ArakelovClassGroup
end

-- 30  Lib.LFunction.Dedekind.Completed
section
open Complex MeasureTheory NumberField.ArakelovClassGroup Set
theorem integrable_posPart_mul_exp_and_integral_eq {s : ℂ} (hs : 1 < s.re) :
    let P (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
    Integrable P ∧ ∫ t, P t = 1 / (s * (s - 1)) := by
  intro P
  have pos : 0 < s.re ∧ 0 < (s - 1).re := ⟨one_pos.trans hs, by simpa⟩
  have P_eq : P = (Iic 0).indicator fun t : ℝ => exp ((s - 1) * t) - exp (s * t) := by
    ext t
    obtain le | lt := le_or_gt t 0
    · simp [P, le, sub_mul, exp_sub, exp_neg, field]
    · simp [P, lt, lt.le]
  have first := integrableOn_exp_mul_complex_Iic pos.2 0
  have second := integrableOn_exp_mul_complex_Iic pos.1 0
  rw [P_eq]
  refine ⟨(first.sub second).integrable_indicator measurableSet_Iic, ?_⟩
  calc _ = 1 / (s - 1) - 1 / s := by
        rw [integral_indicator measurableSet_Iic, integral_sub first second]
        simp [integral_exp_mul_complex_Iic, pos, -sub_re]
    _ = _ := by field [ne_zero_of_re_pos pos.1, ne_zero_of_re_pos pos.2]
namespace NumberField
variable {F : Type*} [Field F] [NumberField F] (D : ArakelovClassGroup F)
noncomputable def truncatedTheta : ℝ := min (theta D) (dualTheta D)
theorem truncatedTheta_canonical_sub :
    truncatedTheta (canonical F - D) = Real.exp D.logCovolume * truncatedTheta D := by
  simp [truncatedTheta, dualTheta, mul_min_of_nonneg, Real.exp_nonneg, Real.exp_neg, min_comm]
theorem truncatedTheta_mul_exp_one_sub (s : ℂ) : truncatedTheta D * exp ((1 - s) * D.logCovolume) =
    truncatedTheta (canonical F - D) * exp (s * (canonical F - D).logCovolume) := by
  simp [truncatedTheta_canonical_sub, sub_mul, exp_sub, exp_neg, field]
theorem truncatedTheta_eq :
    truncatedTheta D = theta D - (Real.exp (-D.logCovolume) - 1)⁺ := by
  have reflected : dualTheta D = theta D - (Real.exp (-D.logCovolume) - 1) := by
    linarith [theta_add_one D]
  rw [truncatedTheta, reflected, posPart_def, sub_sup, sub_zero, min_comm]
variable (F)
noncomputable def completedDedekindZeta₀ (s : ℂ) : ℂ :=
  ∫ D, truncatedTheta D * exp (s * D.logCovolume) ∂haar F
theorem completedDedekindZeta₀_one_sub (s : ℂ) :
    completedDedekindZeta₀ F (1 - s) = completedDedekindZeta₀ F s := by
  simp only [completedDedekindZeta₀, truncatedTheta_mul_exp_one_sub]
  exact integral_sub_left_eq_self (fun D => truncatedTheta D * exp (s * D.logCovolume)) ..
theorem completedDedekindZeta₀_eq {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => truncatedTheta D * exp (s * D.logCovolume)) (haar F) ∧
      completedDedekindZeta₀ F s =
        dedekindGammaFactor F s * dedekindZeta F s - volumeDegreeZero F / (s * (s - 1)) := by
  let P (t : ℝ) := ((Real.exp (-t) - 1)⁺ : ℝ) * exp (s * t)
  obtain ⟨on_line : Integrable P volume, line : ∫ t, P t = 1 / (s * (s - 1))⟩ :=
    integrable_posPart_mul_exp_and_integral_eq hs
  have polar : Integrable P ((haar F).map logCovolume) :=
    map_logCovolume_haar F ▸ on_line.smul_measure_nnreal
  have poles : ∫ D, P D.logCovolume ∂haar F = volumeDegreeZero F / (s * (s - 1)) := by
    rw [← integral_map measurable_logCovolume.aemeasurable polar.1, map_logCovolume_haar, integral_smul_nnreal_measure,
      line, NNReal.smul_def, real_smul, mul_one_div]
  obtain ⟨integrable, hecke⟩ := hecke_integral_formula F hs
  replace polar := polar.comp_measurable measurable_logCovolume
  have integrand (D : ArakelovClassGroup F) : truncatedTheta D * exp (s * D.logCovolume) =
      theta D * exp (s * D.logCovolume) - P D.logCovolume := by
    rw [truncatedTheta_eq, ofReal_sub, sub_mul]
  simp only [completedDedekindZeta₀, integrand, ← hecke, ← poles]
  exact ⟨integrable.sub polar, integral_sub integrable polar⟩
theorem integrable_truncatedTheta_mul_exp_one_sub {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => truncatedTheta D * exp ((1 - s) * D.logCovolume)) (haar F) := by
  simp only [truncatedTheta_mul_exp_one_sub]
  exact (completedDedekindZeta₀_eq F hs).1.comp_sub_left (canonical F)
noncomputable def dedekindXi (s : ℂ) : ℂ :=
  s * (s - 1) * completedDedekindZeta₀ F s + volumeDegreeZero F
theorem differentiable_dedekindXi : Differentiable ℂ (dedekindXi F) := by
  have entire : Differentiable ℂ (completedDedekindZeta₀ F) :=
    differentiable_integral_mul_exp measurable_logCovolume
      (fun _ hs => (completedDedekindZeta₀_eq F hs).1)
      fun _ => integrable_truncatedTheta_mul_exp_one_sub F
  exact (Differentiable.mul (by fun_prop) entire).add_const _
theorem dedekindXi_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindXi F s = s * (s - 1) * (dedekindGammaFactor F s * dedekindZeta F s) := by
  rw [dedekindXi, (completedDedekindZeta₀_eq F hs).2]
  field [ne_zero_of_one_lt_re hs, sub_one_ne_zero_of_one_lt_re hs]
theorem dedekindXi_one_sub (s : ℂ) : dedekindXi F (1 - s) = dedekindXi F s := by
  simp only [dedekindXi, completedDedekindZeta₀_one_sub]
  ring
theorem norm_completedDedekindZeta₀_le {b : ℝ} (hb : 1 < b) {s : ℂ} (hs : s.re ∈ Icc (1 - b) b) :
    ‖completedDedekindZeta₀ F s‖ ≤ (completedDedekindZeta₀ F b).re := by
  have ends : ‖completedDedekindZeta₀ F s‖ ≤
      max (completedDedekindZeta₀ F (1 - b : ℝ)).re (completedDedekindZeta₀ F b).re :=
    norm_integral_mul_exp_le (fun D => le_min (theta_nonneg D) (dualTheta_nonneg D))
      (by simpa using integrable_truncatedTheta_mul_exp_one_sub F (s := b) hb)
      (completedDedekindZeta₀_eq F hb).1 hs
  simpa [completedDedekindZeta₀_one_sub] using ends
theorem norm_dedekindXi_sub_le {s : ℂ} {r : ℝ} (hs : ‖s - 1‖ ≤ r) (hr : r ≤ 3) :
    ‖dedekindXi F s - dedekindXi F 1‖ ≤
      (r + 1) * r / 12 * (‖dedekindXi F 4‖ - ‖dedekindXi F 1‖) := by
  let E := completedDedekindZeta₀ F
  have near : |s.re - 1| ≤ r := by simpa using (abs_re_le_norm _).trans hs
  have bound : ‖E s‖ ≤ (E 4).re := norm_completedDedekindZeta₀_le F (b := 4) (by simp) (by grind)
  have at_four : 12 * (E 4).re + volumeDegreeZero F ≤ ‖dedekindXi F 4‖ :=
    le_of_eq_of_le (by norm_num [dedekindXi, E]) (re_le_norm _)
  have factor : ‖s‖ ≤ r + 1 := by grw [norm_le_norm_sub_add s 1, hs, norm_one]
  calc _ = ‖s * (s - 1) * E s‖ := by simp [dedekindXi, E]
    _ ≤ (r + 1) * r * (E 4).re := norm_mul_le_of_le (norm_mul_le_of_le factor hs) bound
    _ ≤ _ := by
        have nonneg := (norm_nonneg _).trans hs
        grw [← at_four]
        simp [dedekindXi, field]
end NumberField
end

-- 31  Lib.LFunction.Dedekind.Zeros
section
open Complex Filter LSeries Module Topology
namespace NumberField
variable (F : Type*) [Field F] [NumberField F] {s : ℂ}
noncomputable def entireZeta : ℂ → ℂ :=
  dslope (fun s : ℂ => dedekindXi F s * (dedekindGammaFactor F s)⁻¹) 0
def RiemannHypothesis : Prop := ∀ s : ℂ, dedekindXi F s = 0 → s.re = 1 / 2
theorem differentiable_entireZeta : Differentiable ℂ (entireZeta F) :=
  ((differentiable_dedekindXi F).mul (differentiable_inv_dedekindGammaFactor F)).dslope 0
theorem entireZeta_eq_div (hs : s ≠ 0) :
    entireZeta F s = dedekindXi F s / (s * dedekindGammaFactor F s) := by
  simp [entireZeta, dslope_of_ne _ hs, slope_def_field, dedekindGammaFactor_zero, field]
variable {F} in
theorem dedekindXi_eq_zero_iff (hs : 0 < s.re) : dedekindXi F s = 0 ↔ entireZeta F s = 0 := by
  simp [entireZeta_eq_div, dedekindGammaFactor_ne_zero_of_re_pos F hs, ne_zero_of_re_pos hs]
theorem entireZeta_eq_sub_one_mul_dedekindZeta (hs : 1 < s.re) :
    entireZeta F s = (s - 1) * dedekindZeta F s := by
  have pos := one_pos.trans hs
  rw [entireZeta_eq_div F (ne_zero_of_re_pos pos), dedekindXi_eq F hs]
  field [ne_zero_of_re_pos pos, dedekindGammaFactor_ne_zero_of_re_pos F pos]
theorem entireZeta_eq_mul_exp (s : ℂ) (hs : 1 < s.re) :
    entireZeta F s = (s - 1) ^ 1 * ofLogDeriv (vonMangoldt F ·) s := by
  rw [entireZeta_eq_sub_one_mul_dedekindZeta F hs, dedekindZeta_eq_ofLogDeriv_vonMangoldt F hs,
    pow_one]
theorem entireZeta_one_ne_zero : entireZeta F 1 ≠ 0 := by
  have continuous : ContinuousWithinAt (fun x : ℝ => entireZeta F x) (Set.Ioi 1) 1 :=
    ((differentiable_entireZeta F).continuous.comp continuous_ofReal).continuousWithinAt
  have residue : entireZeta F 1 = dedekindZeta_residue F := tendsto_nhds_unique_of_eventuallyEq
    continuous (tendsto_sub_one_mul_dedekindZeta_nhdsGT F) <| eventually_nhdsWithin_of_forall
      fun x => entireZeta_eq_sub_one_mul_dedekindZeta F (s := x)
  simpa [residue] using dedekindZeta_residue_ne_zero F
theorem entireZeta_ne_zero (hs : 1 ≤ s.re) : entireZeta F s ≠ 0 := fun zero => by
  obtain lt | eq := hs.lt_or_eq
  · simp [entireZeta_eq_mul_exp F s lt, sub_one_ne_zero_of_one_lt_re lt] at zero
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, s = 1 + t * I := ⟨s.im, by simp [Complex.ext_iff, ← eq]⟩
  let f := entireZeta F
  let g := dslope f (1 + t * I)
  have hf : Continuous f := (differentiable_entireZeta F).continuous
  have hg : Continuous g := ((differentiable_entireZeta F).dslope _).continuous
  have bound (x : ℝ) (hx : 1 < x) : ‖(x + t * I - 1) ^ 4 * (x + 2 * t * I - 1)‖ ≤
      ‖(x - 1) * f x ^ 3 * g (x + t * I) ^ 4 * f (x + 2 * t * I)‖ := by
    let L := ofLogDeriv (vonMangoldt F ·)
    have value (z : ℂ) (hz : z.re = x) : f z = (z - 1) * L z := by
      simpa using entireZeta_eq_mul_exp F z (hx.trans_eq hz.symm)
    have slope : (x - 1) * g (x + t * I) = (x + t * I - 1) * L (x + t * I) := by
      simpa [f, zero, ← value] using sub_smul_dslope f (1 + t * I) (x + t * I)
    calc _ ≤ _ * ‖L x ^ 3 * L (x + t * I) ^ 4 * L (x + 2 * t * I)‖ :=
          le_mul_of_one_le_right (norm_nonneg _) <| one_le_norm_ofLogDeriv_mul
            (isBigO_vonMangoldt F) (vonMangoldt_nonneg F) hx t
      _ = _ := by
          rw [← norm_mul, value x rfl, value (x + 2 * t * I) (by simp)]
          grind
  have limit := le_on_closure (s := Set.Ioi 1) bound (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (x := 1) (by simp)
  obtain rfl : t = 0 := by simpa [-norm_mul, -Complex.norm_mul] using limit
  exact entireZeta_one_ne_zero F (by simpa using zero)
open scoped ComplexOrder in
theorem norm_dedekindZeta_le {x : ℝ} (hx : 1 < x) (le : x ≤ s.re) :
    ‖dedekindZeta F s‖ ≤ ‖dedekindZeta F x‖ := by
  have at_s : HasSum _ (dedekindZeta F s) :=
    (lSeriesSummable_dedekindZeta F (hx.trans_le le)).LSeriesHasSum
  have at_x : HasSum _ (dedekindZeta F x) := (lSeriesSummable_dedekindZeta F hx).LSeriesHasSum
  refine (at_s.norm_le_of_bounded (hasSum_re at_x) fun n => ?_).trans (re_le_norm _)
  exact (norm_term_le_of_re_le_re _ (s := x) le n).trans_eq
    (re_eq_norm.2 (term_nonneg (by positivity) x)).symm
theorem norm_dedekindXi_four_le {C : ℝ}
    (gamma : ‖dedekindGammaFactor F 4‖ ≤ C * ‖dedekindGammaFactor F 2‖) :
    ‖dedekindXi F 4‖ ≤ 6 * C * ‖dedekindXi F 2‖ :=
  calc _ = 12 * (‖dedekindGammaFactor F 4‖ * ‖dedekindZeta F 4‖) := by norm_num [dedekindXi_eq]
    _ ≤ 12 * (C * ‖dedekindGammaFactor F 2‖ * ‖dedekindZeta F (2 : ℝ)‖) := by
        grw [norm_dedekindZeta_le F one_lt_two (by norm_num), gamma]
    _ = _ := by
        norm_num [dedekindXi_eq]
        ring
theorem entireZeta_rat_ne_zero_of_mem_closedBall (hs : s ∈ Metric.closedBall (1 / 2 + 1) 1) :
    entireZeta ℚ s ≠ 0 := by
  let ξ := dedekindXi ℚ
  have right : 1 / 2 + 1 - s.re ≤ 1 := by
    simpa using (re_le_norm _).trans (mem_closedBall_iff_norm'.1 hs)
  have near : ‖s - 1‖ ≤ 2 := by
    grw [norm_sub_le_norm_sub_add_norm_sub s (1 / 2 + 1), mem_closedBall_iff_norm.1 hs]
    norm_num
  have pos : 0 < ‖ξ 1‖ := by simpa [ξ, dedekindXi_eq_zero_iff] using entireZeta_one_ne_zero ℚ
  have gamma : ‖dedekindGammaFactor ℚ 4‖ ≤ 1 / 3 * ‖dedekindGammaFactor ℚ 2‖ :=
    calc _ = 1 / Real.pi * ‖dedekindGammaFactor ℚ 2‖ := by
          simp [dedekindGammaFactor, sqrtDiscrPow, ← two_add_two_eq_four, Gammaℝ_add_two,
            abs_of_pos Real.pi_pos, field]
      _ ≤ _ := by grw [← Real.pi_gt_three]
  have growth : ‖ξ 4‖ ≤ 6 * (1 / 3) * ‖ξ 2‖ := norm_dedekindXi_four_le ℚ gamma
  have at_two : ‖ξ 2‖ - ‖ξ 1‖ ≤ (1 + 1) * 1 / 12 * (‖ξ 4‖ - ‖ξ 1‖) :=
    (norm_sub_norm_le ..).trans (norm_dedekindXi_sub_le ℚ (by norm_num) (by norm_num))
  have at_four : ‖ξ 4‖ ≤ 5 / 2 * ‖ξ 1‖ := by linarith [growth, at_two]
  have close : ‖ξ s - ξ 1‖ < ‖ξ 1‖ :=
    calc _ ≤ (2 + 1) * 2 / 12 * (‖ξ 4‖ - ‖ξ 1‖) := norm_dedekindXi_sub_le ℚ near (by norm_num)
      _ < _ := by linarith [at_four, pos]
  rw [Ne, ← dedekindXi_eq_zero_iff (by linarith)]
  exact fun zero => by simp [ξ, zero] at close
end NumberField
end

-- 32  Lib.Analysis.Mellin.Window
section
open MeasureTheory Set Complex
open scoped ComplexConjugate
namespace Mellin
noncomputable def correlation (f g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ μ in Ioi (0 : ℝ), f (y * μ) * g μ
variable {f g : ℝ → ℝ} {q s s' y : ℝ} {z : ℂ}
theorem support_correlation_subset {B : ℝ} (hf : f.support ⊆ Ioc 1 B) (hg : g.support ⊆ Ioc 1 B) :
    (correlation f g).support ⊆ Ioc 0 B := by
  intro y ne
  obtain ⟨μ, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
  obtain ⟨lower, upper⟩ : y * μ ∈ Ioc 1 B := hf (left_ne_zero_of_mul ne)
  have one_lt : 1 < μ := (hg (right_ne_zero_of_mul ne)).1
  have y_pos : 0 < y := pos_of_mul_pos_left (one_pos.trans lower) (by positivity)
  exact ⟨y_pos, by grw [← upper, ← one_lt, mul_one]⟩
noncomputable def trapezoid (q μ : ℝ) : ℝ := 2 * max (min 1 (q * μ⁻¹) - max (1 / 2) μ⁻¹) 0
noncomputable def autocorrelation (q : ℝ) : ℝ → ℝ := correlation (trapezoid q) (trapezoid q)
theorem measurable_trapezoid (q : ℝ) : Measurable (trapezoid q) := by
  unfold trapezoid
  fun_prop
theorem measurable_autocorrelation (q : ℝ) : Measurable (autocorrelation q) := by
  have integrand : StronglyMeasurable fun p : ℝ × ℝ =>
      trapezoid q (p.1 * p.2) * trapezoid q p.2 :=
    (((measurable_trapezoid q).comp (measurable_fst.mul measurable_snd)).mul
      ((measurable_trapezoid q).comp measurable_snd)).stronglyMeasurable
  exact integrand.integral_prod_right'.measurable
section Support
variable (hq : 0 < q)
include hq
theorem support_trapezoid_subset : (trapezoid q).support ⊆ Ioc 1 (2 * q) := by
  intro μ (ne : trapezoid q μ ≠ 0)
  have lt : max (1 / 2) μ⁻¹ < min 1 (q * μ⁻¹) := by
    contrapose! ne
    simp [trapezoid, -one_div, ne]
  have rises : μ⁻¹ < 1 := (le_max_right ..).trans_lt (lt.trans_le (min_le_left ..))
  have falls : 1 / 2 < q * μ⁻¹ := (le_max_left ..).trans_lt (lt.trans_le (min_le_right ..))
  have pos : 0 < μ := inv_pos.1 (by nlinarith)
  have upper : μ < 2 * q := by
    field_simp at falls
    exact falls
  exact ⟨(inv_lt_one₀ pos).1 rises, upper.le⟩
theorem support_autocorrelation_subset : (autocorrelation q).support ⊆ Ioc 0 (2 * q) :=
  support_correlation_subset (support_trapezoid_subset hq) (support_trapezoid_subset hq)
theorem autocorrelation_div_eq_zero {t : ℝ} (pos : 0 < t) {m : ℕ}
    (hm : m ∉ Finset.Iic ⌊2 * q * t⌋₊) : autocorrelation q (m / t) = 0 := by
  contrapose! hm
  simpa using Nat.le_floor ((div_le_iff₀ pos).1 (support_autocorrelation_subset hq hm).2)
end Support
theorem mellin_ofReal_one (f : ℝ → ℝ) : mellin (ofReal ∘ f) 1 = ∫ y in Ioi 0, f y := by
  simp [mellin, integral_complex_ofReal]
open scoped Convolution in
theorem hasMellin_correlation {a b : ℂ} (hf : HasMellin (ofReal ∘ f) z a)
    (hg : HasMellin (ofReal ∘ g) (1 - z) b) : HasMellin (ofReal ∘ correlation f g) z (a * b) := by
  let F (x : ℝ) := f x.exp * exp (z * x)
  let G (t : ℝ) := g t.exp * exp ((1 - z) * t)
  simp only [HasMellin, mellin_comp_exp] at hf hg
  obtain ⟨left : Integrable F volume, rfl⟩ := hf
  obtain ⟨right : Integrable G volume, rfl⟩ := hg
  have convolution_eq (x : ℝ) :
      correlation f g x.exp * exp (z * x) = ((G <| -·) ⋆[.mul ℝ ℂ] F) x := by
    rw [correlation, ← integral_comp_exp, ← integral_neg_eq_self, ← integral_complex_ofReal,
      ← integral_mul_const]
    congr with t
    simp [F, G, sub_eq_add_neg, Real.exp_add, mul_add, add_mul, exp_add, exp_neg, field]
  simp only [HasMellin, mellin_comp_exp, Function.comp, convolution_eq,
    integral_convolution _ right.comp_neg left, integral_neg_eq_self]
  exact ⟨right.comp_neg.integrable_convolution _ left, mul_comm ..⟩
theorem hasMellin_indicator_Ioc {a b : ℝ} (pos : 0 < a) (le : a ≤ b) (z : ℂ) :
    HasMellin (ofReal ∘ (Ioc a b).indicator 1) z (∫ t in a..b, (t : ℂ) ^ (z - 1)) := by
  let power (t : ℝ) := (t : ℂ) ^ (z - 1)
  have integrable : IntervalIntegrable power volume a b :=
    intervalIntegral.intervalIntegrable_cpow (.inr (notMem_uIcc_of_lt pos (pos.trans_le le)))
  have positive : Ioc a b ⊆ Ioi 0 := fun t ht => pos.trans ht.1
  have integrand (t) :
      power t • ofReal ((Ioc a b).indicator 1 t) = (Ioc a b).indicator power t := by
    simp [indicator, apply_ite ofReal]
  simp only [HasMellin, MellinConvergent, mellin, Function.comp, integrand, power,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 positive]
  exact ⟨(integrable.1.integrable_indicator measurableSet_Ioc).integrableOn,
    (intervalIntegral.integral_of_le le).symm⟩
theorem trapezoid_eq_correlation (pos : 0 < y) :
    trapezoid q y = 2 * correlation ((Ioc 1 q).indicator 1) ((Ioc (1 / 2) 1).indicator 1) y := by
  let S := Ioc (1 / 2) 1 ∩ Ioc y⁻¹ (q * y⁻¹)
  have positive : S ⊆ Ioi 0 := fun u ⟨mem, _⟩ => one_half_pos.trans mem.1
  have window (u) : y * u ∈ Ioc 1 q ↔ u ∈ Ioc y⁻¹ (q * y⁻¹) := by simp [field, mul_comm]
  have integrand (u) : (Ioc 1 q).indicator 1 (y * u) * (Ioc (1 / 2) 1).indicator 1 u =
      S.indicator (1 : ℝ → ℝ) u := by
    simp [S, indicator, window, ite_and, -mem_Ioc]
  have length : trapezoid q y = 2 * volume.real S := by simp [trapezoid, S, Ioc_inter_Ioc]
  simp only [length, correlation, integrand]
  rw [setIntegral_indicator (by measurability), inter_eq_right.2 positive]
  simp
variable (hq : 1 < q)
include hq
theorem hasMellin_trapezoid (z : ℂ) : HasMellin (ofReal ∘ trapezoid q) z
    (2 * ((∫ t in 1..q, (t : ℂ) ^ (z - 1)) * ∫ t in (1 / 2 : ℝ)..1, (t : ℂ) ^ (-z))) := by
  have product := hasMellin_correlation (hasMellin_indicator_Ioc one_pos hq.le z)
    (hasMellin_indicator_Ioc one_half_pos one_half_lt_one.le (1 - z))
  simpa [HasMellin, mellin_comp_exp, trapezoid_eq_correlation, Real.exp_pos, mul_assoc,
    integral_const_mul, integrable_const_mul_iff] using product
theorem hasMellin_autocorrelation (z : ℂ) : HasMellin (ofReal ∘ autocorrelation q) z
    (mellin (ofReal ∘ trapezoid q) z * mellin (ofReal ∘ trapezoid q) (1 - z)) :=
  hasMellin_correlation ⟨(hasMellin_trapezoid hq z).1, rfl⟩ ⟨(hasMellin_trapezoid hq _).1, rfl⟩
theorem differentiable_mellin_autocorrelation :
    Differentiable ℂ (mellin (ofReal ∘ autocorrelation q)) := by
  have integrable (z) : Integrable fun x : ℝ => autocorrelation q x.exp * exp (z * x) := by
    simpa [mellin_comp_exp] using (hasMellin_autocorrelation hq z).1
  rw [funext fun z => (mellin_comp_exp (ofReal ∘ autocorrelation q) z).2]
  exact differentiable_integral_mul_exp measurable_id (fun z _ => integrable z)
    fun z _ => integrable (1 - z)
omit hq in
theorem integral_cpow_ne_zero {a b : ℝ} (pos : 0 < a) (lt : a < b) (hz : 0 < z.re) :
    ∫ t in a..b, (t : ℂ) ^ (z - 1) ≠ 0 := fun zero => by
  have power : (b : ℂ) ^ z = a ^ z := by
    simpa [integral_cpow, hz, ne_zero_of_re_pos hz, sub_eq_zero] using zero
  exact (Real.rpow_lt_rpow pos.le lt hz).ne' <| by
    rw [← norm_cpow_eq_rpow_re_of_pos (pos.trans lt), power, norm_cpow_eq_rpow_re_of_pos pos]
theorem mellin_trapezoid_ne_zero (hz : z.re ∈ Ioo 0 1) : mellin (ofReal ∘ trapezoid q) z ≠ 0 := by
  have second := integral_cpow_ne_zero (z := 1 - z) one_half_pos one_half_lt_one (by simp [hz.2])
  simpa [(hasMellin_trapezoid hq z).2, integral_cpow_ne_zero one_pos hq hz.1] using second
theorem mellin_autocorrelation_ne_zero (hz : z.re ∈ Ioo 0 1) :
    mellin (ofReal ∘ autocorrelation q) z ≠ 0 :=
  (hasMellin_autocorrelation hq z).2.trans_ne <| mul_ne_zero (mellin_trapezoid_ne_zero hq hz)
    (mellin_trapezoid_ne_zero hq (by simp [hz.1, hz.2]))
end Mellin
end

-- 33  Lib.LFunction.PrimeError
section
open ArithmeticFunction Asymptotics Complex EulerProduct MeasureTheory Set Filter Mellin Topology
namespace LSeries
noncomputable abbrev roughPart {M : Type*} [Zero M] (Q : ℕ) (a : ℕ → M) : ℕ → M :=
  (Q + 1).smoothNumbersᶜ.indicator a
noncomputable def smoothedSum {𝕜 : Type*} [RCLike 𝕜] (q : ℝ) (a : ℕ → 𝕜) (x : ℝ) : 𝕜 :=
  ∑' m : ℕ, a m * autocorrelation q (m / x)
theorem measurable_smoothedSum {𝕜 : Type*} [RCLike 𝕜] (q : ℝ) (a : ℕ → 𝕜) :
    Measurable (smoothedSum q a) :=
  .tsum fun _i => measurable_const.mul (RCLike.continuous_ofReal.measurable.comp
    ((measurable_autocorrelation q).comp (measurable_const.div measurable_id)))
theorem smoothedSum_eq_sum {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    smoothedSum q a x = ∑ m ∈ .Iic ⌊2 * q * x⌋₊, a m * autocorrelation q (m / x) :=
  tsum_eq_sum fun m far => by simp [autocorrelation_div_eq_zero hq hx far]
variable {a : ℕ → ℂ} {q : ℝ} {Q : ℕ}
theorem integral_smoothedSum (hq : 1 < q) {z : ℂ} (hz : LSeriesSummable a z) :
    letI F (u : ℝ) := smoothedSum q a u.exp * exp (-(z * u))
    Integrable F ∧ ∫ u, F u = LSeries a z * mellin (ofReal ∘ autocorrelation q) z := by
  let W (x : ℝ) := autocorrelation q x.exp * exp (z * x)
  have term_eq (u : ℝ) (m : ℕ) :
      a m * autocorrelation q (m / u.exp) * exp (-(z * u)) = term a z m * W (Real.log m - u) := by
    obtain rfl | pos := m.eq_zero_or_pos
    · simp [Function.support_subset_iff'.1 (support_autocorrelation_subset (one_pos.trans hq))]
    simp [W, term_eq_mul_exp pos.ne', Real.exp_sub, Real.exp_log, pos, mul_sub, exp_sub, exp_neg,
      field]
  have integrable : Integrable W := by
    simpa [mellin_comp_exp] using (hasMellin_autocorrelation hq z).1
  simp only [smoothedSum, coe_algebraMap, ← tsum_mul_right, term_eq, mellin_comp_exp]
  exact integrable.tsum_mul_comp_sub hz (Real.log ·)
theorem smoothedSum_roughPart_eq_zero {𝕜 : Type*} [RCLike 𝕜] (a : ℕ → 𝕜) (hq : 1 < q)
    (hQ : (2 * q) ^ 2 ≤ Q) {u : ℝ} (hu : u ≤ (2 * q).log) :
    smoothedSum q (roughPart Q a) u.exp = 0 := by
  refine (tsum_congr fun m => ?_).trans tsum_zero
  by_cases weight : autocorrelation q (m / u.exp) = 0
  · simp [weight]
  obtain ⟨lower, upper⟩ : m / u.exp ∈ Ioc 0 (2 * q) :=
    support_autocorrelation_subset (one_pos.trans hq) weight
  have pos : 0 < m := by simpa [u.exp_pos] using lower
  have le := calc (m : ℝ)
    _ ≤ 2 * q * u.exp := (div_le_iff₀ u.exp_pos).1 upper
    _ ≤ Q := by grw [hu, Real.exp_log (by positivity), ← sq, hQ]
  simp [Nat.mem_smoothNumbers_of_lt pos (Nat.lt_add_one_of_le (mod_cast le))]
variable (ha : a =O[⊤] ⇑Λ)
include ha
theorem summable_indicator_smoothNumbers {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (Q.smoothNumbers.indicator a) s := by
  have ne : s ≠ 0 := ne_zero_of_re_pos hs
  let χ : ℕ →* ℂ := (riemannZetaSummandHom ne).toMonoidHom
  have euler : Summable fun m : Q.smoothNumbers => ‖χ m‖ :=
    (summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (norm_natCast_cpow_neg_lt_one ·.one_lt hs) Q).1
  have small (m : Q.smoothNumbers) : Λ m ≤ Q := by
    rw [vonMangoldt_apply]
    split_ifs with power
    · grw [Real.log_le_self (by simp),
        Nat.mem_smoothNumbers'.1 m.2 _ (Nat.minFac_prime power.ne_one) (Nat.minFac_dvd _)]
    · simp
  obtain ⟨C, pos, le⟩ := ha.exists_pos
  have series : Summable fun m : Q.smoothNumbers => a m * χ m :=
    (euler.mul_left (C * Q)).of_norm_bounded fun m => by
      grw [norm_mul, isBigOWith_top.1 le, Real.norm_of_nonneg vonMangoldt_nonneg, small m]
  refine ((summable_subtype_iff_indicator (f := a * ⇑χ)).1 series).congr fun m => ?_
  simp [χ, indicator, term_of_ne_zero', ne, cpow_neg, riemannZetaSummandHom, div_eq_mul_inv]
theorem hasLaplaceSingularPart_smoothedSum (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (fun u => smoothedSum q (roughPart Q a) u.exp)
      (mellin (ofReal ∘ autocorrelation q) * LSeries a) := by
  set b := roughPart Q a
  let K := mellin (ofReal ∘ autocorrelation q)
  let c := (Q + 1).smoothNumbers.indicator a
  have b_eq : b = a - c := indicator_compl ..
  have small : abscissaOfAbsConv c ≤ (0 : ℝ) := abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun y => summable_indicator_smoothNumbers (s := y) ha
  have analytic : AnalyticOnNhd ℂ (-K * LSeries c) {s | 0 < s.re} := fun s hs =>
    ((differentiable_mellin_autocorrelation hq).analyticAt s).neg.mul
      (LSeries_analyticOnNhd c s (small.trans_lt (mod_cast hs)))
  have vanishes (u : ℝ) (hu : u ≤ 0) : smoothedSum q b u.exp = 0 :=
    smoothedSum_roughPart_eq_zero a hq hQ (hu.trans (Real.log_nonneg (by linarith)))
  refine ⟨_, analytic, fun z hz => ?_⟩
  have all : LSeriesSummable a z := LSeriesSummable_of_isBigO_vonMangoldt ha hz
  have few : LSeriesSummable c z := summable_indicator_smoothNumbers ha (one_pos.trans hz)
  obtain ⟨integrable, integral_eq⟩ := integral_smoothedSum hq (b_eq ▸ all.sub few)
  refine ⟨integrable.integrableOn, ?_⟩
  calc _ = LSeries b z * K z := by
        rw [laplace, setIntegral_eq_integral_of_forall_compl_eq_zero
          (by simp +contextual [vanishes]),
          integral_eq]
    _ = _ := by
        simp [b_eq, LSeries_sub all few, K, mul_comm (mellin _ z), sub_mul, ← sub_eq_add_neg]
end LSeries
end

-- 34  Lib.NumberField.Galois.Inertia
section
open Module Function IsDedekindDomain NumberField
namespace NumberField
variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L] {σ : G} {n : ℕ}
  {Q : HeightOneSpectrum (𝓞 L)}
def ActsAsPow (σ : G) (n : ℕ) (Q : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ n ∈ Q.asIdeal
theorem ActsAsPow.pow (acts : ActsAsPow σ n Q) (j : ℕ) : ActsAsPow (σ ^ j) (n ^ j) Q := by
  intro x
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at acts ⊢
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, acts, map_pow, ih, ← map_pow, ← pow_mul, pow_succ]
end NumberField
end

-- 35  Lib.Port433.Inertia
section
open scoped Pointwise
namespace Ideal
open MulAction
variable {R S G G' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [Group G'] [MulSemiringAction G S] [MulSemiringAction G' R]
  (f : G →* G') (H : Subgroup G) [Finite H] [Algebra.IsInvariant R S H]
  (p : Ideal R) (q : Ideal S) [q.LiesOver p] [q.IsPrime]
theorem mem_inertia {I : Ideal S} {σ : G} : σ ∈ I.inertia G ↔ ∀ x, σ • x - x ∈ I :=
  Iff.rfl
theorem absNorm_eq_natCard [IsDedekindDomain R] [Module.Free ℤ R] (I : Ideal R) :
    absNorm I = Nat.card (R ⧸ I) := by
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
end Ideal
end

-- 36  Lib.LFunction.Artin.Frobenius
section
open ArithmeticFunction IsDedekindDomain Module
namespace NumberField
variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]
section ActsAsPow
variable {L} {φ σ τ : G} {n : ℕ} {Q : HeightOneSpectrum (𝓞 L)}
variable (G) in
theorem actsAsPow_arithFrobAt (R : Type*) [CommRing R] [IsDedekindDomain R] [Infinite R] [Module.Free ℤ R]
    [Algebra R (𝓞 L)] [Finite G] [IsGaloisGroup G R (𝓞 L)]
    (norm_eq : Ideal.absNorm (Q.asIdeal.under R) = n) :
    ActsAsPow (arithFrobAt R G Q.asIdeal) n Q := by
  rw [← norm_eq, Ideal.absNorm_eq_natCard]
  exact IsArithFrobAt.arithFrobAt R G Q.asIdeal
variable (G) in
theorem exists_actsAsPow [Finite G] [IsGaloisGroup G K L] {v} (under : Q.under (𝓞 K) = v) :
    ∃ φ : G, ActsAsPow φ (Ideal.absNorm v.asIdeal) Q :=
  ⟨_, actsAsPow_arithFrobAt G (𝓞 K) congr(Ideal.absNorm $(under).asIdeal)⟩
omit [NumberField L] in
theorem ActsAsPow.mul_iff_mem_inertia (hφ : ActsAsPow φ n Q) :
    ActsAsPow (τ * φ) n Q ↔ τ ∈ Q.asIdeal.inertia G := by
  rw [Ideal.mem_inertia, (MulAction.surjective φ).forall]
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at hφ ⊢
  simp only [mul_smul, hφ]
theorem actsAsPow_conj_iff : ActsAsPow (τ * σ * τ⁻¹) n (τ • Q) ↔ ActsAsPow σ n Q := by
  rw [ActsAsPow, (MulAction.surjective τ).forall]
  simp [ActsAsPow, asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul]
theorem ActsAsPow.dvd_of_pow_eq_absNorm [IsGaloisGroup G K L] {q f j : ℕ}
    (hσ : ActsAsPow σ (q ^ j) Q) (norm_eq : q ^ f = Ideal.absNorm (Q.under (𝓞 K)).asIdeal) :
    f ∣ j := by
  have hq : 1 < q := lt_of_pow_lt_pow_left₀ f q.zero_le <| by
    rw [one_pow, norm_eq]
    exact HeightOneSpectrum.one_lt_absNorm _
  set P := (Q.under (𝓞 K)).asIdeal
  let := Ideal.Quotient.field P
  have := Fintype.ofFinite (𝓞 K ⧸ P)
  have pow_eq (x : 𝓞 K ⧸ P) : x ^ q ^ j = x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, eq_comm, Ideal.Quotient.eq]
    simpa [P, smul_algebraMap] using hσ (algebraMap (𝓞 K) (𝓞 L) x)
  have dvd := (FiniteField.forall_pow_eq_one_iff (𝓞 K ⧸ P) (q ^ j - 1)).1 fun x => by
    rw [pow_sub x (Nat.one_le_pow _ _ hq.pos), pow_one, mul_inv_eq_one]
    exact Units.ext (pow_eq x)
  rw [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard, ← norm_eq,
    Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.sub_eq_zero_iff_le,
    ← pow_zero q, Nat.pow_le_pow_iff_right hq, Nat.le_zero] at dvd
  exact Nat.dvd_of_mod_eq_zero dvd
theorem ActsAsPow.exists_p_pow_eq_iff [IsGaloisGroup G K L] (hσ : ActsAsPow σ n Q) :
    (∃ i > 0, Q.p ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n := by
  obtain ⟨f, f_pos, norm_eq⟩ := exists_p_pow_eq (Q.under (𝓞 K))
  rw [HeightOneSpectrum.p_under] at norm_eq
  refine ⟨?_, fun ⟨j, eq⟩ => ⟨f * j, mul_pos f_pos j.pos, by rw [pow_mul, norm_eq, eq]⟩⟩
  rintro ⟨i, pos, rfl⟩
  obtain ⟨j, rfl⟩ : f ∣ i := hσ.dvd_of_pow_eq_absNorm norm_eq
  exact ⟨⟨j, Nat.pos_of_mul_pos_left pos⟩, by rw [pow_mul, norm_eq, PNat.mk_coe]⟩
end ActsAsPow
noncomputable def frobeniusVonMangoldt (σ : G) (n : ℕ) : ℝ :=
  ∑ᶠ Q ∈ {Q : HeightOneSpectrum (𝓞 L) | (∃ i > 0, Q.p ^ i = n) ∧ ActsAsPow σ n Q},
    Q.logNorm
theorem frobeniusVonMangoldt_nonneg (σ : G) (n : ℕ) : 0 ≤ frobeniusVonMangoldt L σ n :=
  finsum_nonneg fun Q => finsum_nonneg fun _ => Q.logNorm_pos.le
theorem frobeniusVonMangoldt_le (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n ≤ finrank ℚ L * Λ n :=
  finsum_logNorm_le fun _ => And.left
theorem frobeniusVonMangoldt_conj (σ τ : G) (n : ℕ) :
    frobeniusVonMangoldt L (τ * σ * τ⁻¹) n = frobeniusVonMangoldt L σ n := by
  rw [frobeniusVonMangoldt, frobeniusVonMangoldt, ← finsum_comp_equiv (MulAction.toPerm τ)]
  simp [actsAsPow_conj_iff]
variable (K) [IsGaloisGroup G K L]
open Classical in
theorem frobeniusVonMangoldt_eq_sum (σ : G) (n : ℕ) : frobeniusVonMangoldt L σ n =
    ∑ x ∈ primePowersOfNorm K n,
      ∑ Q ∈ (x.1.finite_setOf_under_eq L).toFinset with ActsAsPow σ n Q, Q.logNorm := by
  rw [frobeniusVonMangoldt, ← Finset.sum_biUnion ?disjoint]
  case disjoint =>
    refine fun x hx y hy ne => Finset.disjoint_left.2 fun Q hQx hQy => ?_
    have same_prime : x.1 = y.1 := by grind [Set.Finite.mem_toFinset]
    exact ne (injOn_fst_primePowersOfNorm n hx hy same_prime)
  refine finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ => ?_
  suffices ActsAsPow σ n Q → ((∃ i > 0, Q.p ^ i = n) ↔
      ∃ j : ℕ+, Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ (j : ℕ) = n) by simpa
  exact ActsAsPow.exists_p_pow_eq_iff
end NumberField
end

-- 37  Lib.Representation.Character
section
open Module
open scoped BigOperators Pointwise
def IsClassFun {G : Type*} [Group G] (χ : G → ℂ) : Prop := ∀ σ τ, χ (τ * σ * τ⁻¹) = χ σ
namespace Subgroup
variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
open Classical in
noncomputable def inducedClassFun (φ : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0
open Classical in
theorem inducedClassFun_eq_expect [Fintype H] (φ : H → ℂ) (g : G) :
    H.inducedClassFun φ g = ∑ x : G, 𝔼 h : H, if x * h * x⁻¹ = g then φ h else 0 := by
  rw [inducedClassFun, Finset.mul_sum]
  congr! 1 with x
  obtain ⟨y, rfl⟩ := (MulAut.conj x).surjective g
  by_cases mem : y ∈ H
  · lift y to H using mem
    simp [mul_assoc, NNRat.smul_def]
  · simp [mul_assoc, mem, ne_of_mem_of_not_mem (SetLike.coe_mem _) mem]
open Classical in
theorem expect_inducedClassFun_mul [Fintype H] (φ : H → ℂ) {θ : G → ℂ} (hθ : IsClassFun θ) :
    𝔼 g, H.inducedClassFun φ g * θ g = 𝔼 h : H, φ h * θ h := by
  simp only [inducedClassFun_eq_expect, Finset.sum_mul, Finset.expect_mul, Finset.expect_sum_comm,
    Finset.expect_comm (.univ (α := G))]
  simp [hθ _, ← Finset.mul_expect, NNRat.smul_def]
theorem expect_inducedClassFun [Fintype H] (φ : H → ℂ) : 𝔼 g, H.inducedClassFun φ g = 𝔼 h, φ h := by
  simpa using H.expect_inducedClassFun_mul φ (θ := 1) fun _ _ => rfl
end Subgroup
end

-- 38  Lib.LFunction.Artin.Basic
section
open IsDedekindDomain LSeries Module Complex
open scoped BigOperators
namespace NumberField
variable {K : Type*} (L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [Fintype G] [MulSemiringAction G L]
noncomputable def artinVonMangoldt (χ : G → ℂ) (n : ℕ) : ℂ :=
  𝔼 σ, χ σ * frobeniusVonMangoldt L σ n
noncomputable def artinLSeries (χ : G → ℂ) (s : ℂ) : ℂ := ofLogDeriv (artinVonMangoldt L χ) s
omit [Fintype G] in
theorem isBigO_frobeniusVonMangoldt (σ : G) :
    (fun n => (frobeniusVonMangoldt L σ n : ℂ)) =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  isBigO_vonMangoldt_of_le (frobeniusVonMangoldt_nonneg L σ) (frobeniusVonMangoldt_le L σ)
theorem isBigO_artinVonMangoldt (χ : G → ℂ) :
    artinVonMangoldt L χ =O[⊤] ⇑ArithmeticFunction.vonMangoldt :=
  (Asymptotics.IsBigO.fun_sum fun σ _ => (isBigO_frobeniusVonMangoldt L σ).const_mul_left (χ σ))
    |>.const_mul_left _ |>.congr_left fun _ => (NNRat.smul_def ..).symm
theorem artinLSeries_inducedClassFun (H : Subgroup G) [Fintype H] (φ : H → ℂ) :
    artinLSeries L (H.inducedClassFun φ) = artinLSeries L φ :=
  congrArg ofLogDeriv <| funext fun _ =>
    H.expect_inducedClassFun_mul φ fun σ τ => by rw [frobeniusVonMangoldt_conj]
variable (K) [IsGaloisGroup G K L]
set_option maxHeartbeats 550000 in
variable {K L} in
open Classical in
private theorem coset_at_prime {χ : G → ℂ} (hχ : IsClassFun χ)
    {P Q : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 K)}
    {φ : G} (hφ : ActsAsPow φ (Ideal.absNorm v.asIdeal) P)
    {j n : ℕ} (hn : Ideal.absNorm v.asIdeal ^ j = n)
    (above_eq : P.under (𝓞 K) = Q.under (𝓞 K)) :
    ∑ σ with ActsAsPow σ n Q, χ σ = Q.asIdeal.ramificationIdx (𝓞 K) *
      (𝔼 τ : P.asIdeal.inertia G, χ (τ * φ ^ j)) := by
  let I := P.asIdeal.inertia G
  obtain ⟨g, rfl⟩ : ∃ g : G, g • P = Q :=
    exists_smul_eq_of_under_eq (K := K) above_eq
  have card_eq : Nat.card I = (g • P).asIdeal.ramificationIdx (𝓞 K) := by
    rw [P.card_inertia K G, asIdeal_smul, Ideal.ramificationIdx_smul]
  let e : G ≃ G := (Equiv.mulRight (φ ^ j)).trans (MulAut.conj g).toEquiv
  have acts_iff (τ : G) : ActsAsPow (e τ) n (g • P) ↔ τ ∈ I :=
    actsAsPow_conj_iff.trans (hn ▸ (hφ.pow j).mul_iff_mem_inertia)
  calc ∑ σ with ActsAsPow σ n (g • P), χ σ
    _ = ∑ τ with τ ∈ I, χ (τ * φ ^ j) :=
        (Finset.sum_equiv e (by simp [acts_iff]) fun τ _ => (hχ _ g).symm).symm
    _ = ∑ τ : I, χ (τ * φ ^ j) := Finset.sum_subtype _ (by simp) _
    _ = _ := by rw [← Fintype.card_mul_expect, Fintype.card_eq_nat_card, card_eq]
set_option maxHeartbeats 400000 in
open Classical in
omit [Group G] in
private theorem sum_of_fibres {X : Type*} (T : Finset X) (act : G → X → Prop)
    (χ : G → ℂ) (wt : X → ℝ) (ram : X → ℕ) (t : ℂ) (N : ℝ)
    (each : ∀ Q ∈ T, ∑ σ with act σ Q, χ σ = ram Q * t)
    (total : (∑ Q ∈ T, ram Q * wt Q : ℝ) = (Nat.card G : ℝ) * N) :
    (∑ σ, ∑ Q ∈ T with act σ Q, χ σ * wt Q) = Nat.card G * (t * N) := by
  calc ∑ σ, ∑ Q ∈ T with act σ Q, χ σ * wt Q
    _ = ∑ Q ∈ T, (∑ σ with act σ Q, χ σ) * wt Q := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm' (by simp [and_comm])
    _ = t * (∑ Q ∈ T, ram Q * wt Q : ℝ) := by
      push_cast [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ => by rw [each Q hQ, mul_assoc, mul_left_comm]
    _ = Nat.card G * (t * N) := by rw [total];push_cast;ring
set_option maxHeartbeats 600000 in
variable {K L} in
open Classical in
private theorem weight_by_primes (χ : G → ℂ) (coeff : HeightOneSpectrum (𝓞 K) → ℕ → ℂ)
    (at_prime : ∀ (v : HeightOneSpectrum (𝓞 K)) (j n : ℕ), Ideal.absNorm v.asIdeal ^ j = n →
      ∀ Q : HeightOneSpectrum (𝓞 L), Q.under (𝓞 K) = v →
      ∑ σ with ActsAsPow σ n Q, χ σ = Q.asIdeal.ramificationIdx (𝓞 K) * coeff v j) :
    artinVonMangoldt L χ = weightedVonMangoldt coeff := by
  funext n
  rw [artinVonMangoldt, Fintype.expect_eq_sum_div_card, div_eq_iff (by simp), mul_comm,
    Fintype.card_eq_nat_card]
  simp only [frobeniusVonMangoldt_eq_sum K L, weightedVonMangoldt, Complex.ofReal_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hx => ?_
  have hn : Ideal.absNorm y.1.asIdeal ^ (y.2 : ℕ) = n := mem_primePowersOfNorm.1 hx
  refine sum_of_fibres (y.1.finite_setOf_under_eq L).toFinset
    (fun σ Q => ActsAsPow σ n Q) χ (fun Q => Q.logNorm)
    (fun Q => Q.asIdeal.ramificationIdx (𝓞 K)) (coeff y.1 y.2) y.1.logNorm ?_ ?_
  · intro Q hQ
    exact at_prime y.1 y.2 n hn Q (by simpa using hQ)
  rw [sum_ramificationIdx_mul_logNorm, IsGaloisGroup.card_eq_finrank G K L]
set_option maxHeartbeats 550000 in
variable {K L} in
open Classical in
theorem artinVonMangoldt_eq_weightedVonMangoldt {χ : G → ℂ} (hχ : IsClassFun χ)
    {P : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 L)} (under : ∀ v, (P v).under (𝓞 K) = v)
    {φ : HeightOneSpectrum (𝓞 K) → G} (hφ : ∀ v, ActsAsPow (φ v) (Ideal.absNorm v.asIdeal) (P v)) :
    artinVonMangoldt L χ =
      weightedVonMangoldt fun v j => 𝔼 τ : (P v).asIdeal.inertia G, χ (τ * φ v ^ j) := by
  apply weight_by_primes
  intro v j n hn Q above_eq
  exact coset_at_prime hχ (hφ v) hn ((under v).trans above_eq.symm)
theorem artinVonMangoldt_one :
    artinVonMangoldt L (fun _ : G => 1) = fun n => (vonMangoldt K n : ℂ) := by
  classical
  choose P under using under_surjective (K := K) L
  choose φ hφ using fun v => exists_actsAsPow G (under v)
  simpa [weightedVonMangoldt_one] using
    artinVonMangoldt_eq_weightedVonMangoldt (χ := fun _ => 1) (fun _ _ => rfl) under hφ
theorem artinLSeries_one {s : ℂ} (hs : 1 < s.re) :
    artinLSeries L (fun _ : G => 1) s = dedekindZeta K s := by
  rw [artinLSeries, artinVonMangoldt_one K, dedekindZeta_eq_ofLogDeriv_vonMangoldt K hs]
end NumberField
end

-- 39  Lib.LFunction.Artin.Completed
section
open Complex Finset LSeries Module
open scoped BigOperators
namespace NumberField
theorem artinLSeries_inducedClassFun_fixingSubgroup {E N : Type*} [Field E] [NumberField E]
    [Field N] [NumberField N] [Algebra ℚ N] [IsGalois ℚ N] (φ : E →+* N) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries N
    ((fixingSubgroup Gal(N/ℚ) (Set.range φ)).inducedClassFun 1) s = dedekindZeta E s := by
  algebraize [φ]
  set H := fixingSubgroup Gal(N/ℚ) (Set.range φ)
  have : Fintype H := .ofFinite _
  have : IsGaloisGroup H E N := IsGaloisGroup.of_isScalarTower Gal(N/ℚ) ℚ N E
  rw [artinLSeries_inducedClassFun]
  exact artinLSeries_one E N hs
end NumberField
end

-- 40  Lib.LFunction.Artin.OneSidedBound
section
open Complex Filter Finset LSeries Mellin Topology
open scoped BigOperators
namespace NumberField
variable {q : ℝ} {Q : ℕ} {L : Type} [Field L] [NumberField L]
variable (L) in
noncomputable def primeError (Q : ℕ) (q : ℝ) (σ : Gal(L/ℚ)) (u : ℝ) : ℝ :=
  (smoothedSum q (roughPart Q (frobeniusVonMangoldt L σ)) u.exp -
    (∫ y in Set.Ioi 0, autocorrelation q y) * (u.exp + 1)) / (u / 2).exp
variable (L) in
noncomputable def artinPrimeError (χ : Gal(L/ℚ) → ℂ) (Q : ℕ) (q u : ℝ) : ℂ :=
  𝔼 σ, χ σ * (primeError L Q q σ u * exp (u / 2))
theorem artinPrimeError_eq_smoothedSum_sub (χ : Gal(L/ℚ) → ℂ) (hq : 0 < q) (u : ℝ) :
    artinPrimeError L χ Q q u = smoothedSum q (roughPart Q (artinVonMangoldt L χ)) u.exp -
      (𝔼 σ, χ σ) * (mellin (ofReal ∘ autocorrelation q) 1 * (exp u + 1)) := by
  let a := roughPart Q (artinVonMangoldt L χ)
  let b (σ : Gal(L/ℚ)) := roughPart Q (frobeniusVonMangoldt L σ)
  let κ := mellin (ofReal ∘ autocorrelation q) 1
  have a_eq (m) : a m = 𝔼 σ, χ σ * b σ m := by
    by_cases mem : m ∈ (Q + 1).smoothNumbers <;> simp [a, b, mem, artinVonMangoldt]
  have termwise : smoothedSum q a u.exp = 𝔼 σ, χ σ * (smoothedSum q (b σ) u.exp : ℝ) := by
    simp [smoothedSum_eq_sum _ hq u.exp_pos, a_eq, mul_sum, expect_sum_comm, expect_mul, mul_assoc]
  have integral_eq : κ = ∫ y in Set.Ioi 0, autocorrelation q y := mellin_ofReal_one _
  calc _ = 𝔼 σ, (χ σ * (smoothedSum q (b σ) u.exp : ℝ) - χ σ * (κ * (exp u + 1))) := by
        simp [artinPrimeError, primeError, b, integral_eq, mul_sub]
    _ = _ := by rw [expect_sub_distrib, ← termwise, expect_mul]
variable (L) in
structure ContinuesArtinLSeries (χ : Gal(L/ℚ) → ℂ) (f : ℂ → ℂ) : Prop where
  meromorphic : Meromorphic f
  exists_eq : ∃ r : ℕ, 𝔼 σ, χ σ = r ∧ ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ r * artinLSeries L χ s
theorem ContinuesArtinLSeries.entireZeta (K : Type*) [Field K] [NumberField K] {χ : Gal(L/ℚ) → ℂ}
    (mean : 𝔼 σ, χ σ = 1) (eq : ∀ {s : ℂ}, 1 < s.re → artinLSeries L χ s = dedekindZeta K s) :
    ContinuesArtinLSeries L χ (entireZeta K) where
  meromorphic := (differentiable_entireZeta K).meromorphic
  exists_eq := ⟨1, mod_cast mean, fun s hs => by
    rw [entireZeta_eq_sub_one_mul_dedekindZeta K hs, eq hs, pow_one]⟩
theorem hasLaplaceSingularPart_artinPrimeError {χ : Gal(L/ℚ) → ℂ} {f : ℂ → ℂ}
    (hf : ContinuesArtinLSeries L χ f) (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q) :
    HasLaplaceSingularPart (artinPrimeError L χ Q q)
      (-mellin (ofReal ∘ autocorrelation q) * logDeriv f) := by
  obtain ⟨r, mean, eq⟩ := hf.exists_eq
  let a := roughPart Q (artinVonMangoldt L χ)
  let K := mellin (ofReal ∘ autocorrelation q)
  have split (u : ℝ) : artinPrimeError L χ Q q u =
      smoothedSum q a u.exp + -r * (K 1 * exp u) + -r * K 1 * 1 := by
    rw [artinPrimeError_eq_smoothedSum_sub χ (one_pos.trans hq), mean]
    ring
  let S := LSeries (artinVonMangoldt L χ)
  have series : HasLaplaceSingularPart (fun u => smoothedSum q a u.exp) (K * S) :=
    hasLaplaceSingularPart_smoothedSum (isBigO_artinVonMangoldt L χ) hq hQ
  have pole : HasLaplaceSingularPart (fun u => K 1 * exp u) fun s => K s / (s - 1) :=
    .const_mul_exp (differentiable_mellin_autocorrelation hq)
  rw [funext split]
  refine ((series.add_mul _ pole).add_mul _ .one).congr fun s hs => ?_
  calc K s * S s + -r * (K s / (s - 1)) + -r * K 1 * 0
    _ = -K s * (r / (s - 1) - S s) := by ring
    _ = -K s * logDeriv f s := by
        rw [logDeriv_eq_of_eq_pow_mul_ofLogDeriv (isBigO_artinVonMangoldt L χ) eq hs]
variable (L) in
structure HasOneSidedPrimeBound (Q : ℕ) (q : ℝ) : Prop where
  one_lt : 1 < q
  sq_le : (2 * q) ^ 2 ≤ Q
  exists_le : ∃ C ≥ 0, ∀ σ : Gal(L/ℚ), ∀ u > 0, primeError L Q q σ u ≤ C * u
variable [IsGalois ℚ L]
namespace HasOneSidedPrimeBound
variable (h : HasOneSidedPrimeBound L Q q)
include h
open scoped ComplexOrder in
theorem hasTemperedLaplace_artinPrimeError (χ : Gal(L/ℚ) → ℂ) :
    HasTemperedLaplace (artinPrimeError L χ Q q) (1 / 2) := by
  let e (σ : Gal(L/ℚ)) := primeError L Q q σ
  let E := artinPrimeError L (fun _ : Gal(L/ℚ) => 1) Q q
  obtain ⟨hq, hQ, C, hC, le : ∀ σ, ∀ u > 0, e σ u ≤ C * u⟩ := h
  have abs_le (u) (pos : u > 0) (σ) : |e σ u| ≤ 2 * C * u - e σ u :=
    abs_le'.2 ⟨by linarith [le σ u pos], by linarith [mul_nonneg hC pos.le]⟩
  let b (u : ℝ) := 𝔼 σ, ‖χ‖ * ((2 * C * u - e σ u) * Real.exp (u / 2))
  have norm_le (u : ℝ) (pos : u > 0) := calc ‖artinPrimeError L χ Q q u‖
    _ ≤ 𝔼 σ, ‖χ σ * (e σ u * exp (u / 2))‖ := RCLike.norm_expect_le (K := ℂ)
    _ = 𝔼 σ, ‖χ σ‖ * (|e σ u| * Real.exp (u / 2)) := by simp [norm_exp]
    _ ≤ b u := expect_le_expect fun σ _ => by grw [norm_le_pi_norm, abs_le u pos]
  have majorant (u : ℝ) (pos : u > 0) := calc (‖artinPrimeError L χ Q q u‖ : ℂ)
    _ ≤ b u := real_le_real.2 (norm_le u pos)
    _ = ‖χ‖ * (2 * C * u * exp (u / 2) - E u) := by
        simp [b, E, e, artinPrimeError, ← mul_expect, expect_sub_distrib, sub_mul]
    _ = ‖χ‖ * (2 * C) * u * exp ((1 / 2 : ℝ) * u) + -‖χ‖ * E u := by
        push_cast
        ring_nf
  let G := -mellin (ofReal ∘ autocorrelation q) * logDeriv (entireZeta ℚ)
  have zeta : HasLaplaceSingularPart E G :=
    hasLaplaceSingularPart_artinPrimeError (.entireZeta ℚ (by simp) (artinLSeries_one ℚ L)) hq hQ
  have entire (z) : AnalyticAt ℂ (entireZeta ℚ) z := (differentiable_entireZeta ℚ).analyticAt z
  have analytic : AnalyticOnNhd ℂ G (Metric.closedBall (1 / 2 + 1) 1) := fun z hz =>
    ((differentiable_mellin_autocorrelation hq).analyticAt z).neg.mul
      ((entire z).deriv.div (entire z) (entireZeta_rat_ne_zero_of_mem_closedBall hz))
  have measurable : Measurable (artinPrimeError L χ Q q) := by
    unfold artinPrimeError primeError Finset.expect
    have smooth (σ : Gal(L/ℚ)) := measurable_smoothedSum q (roughPart Q (frobeniusVonMangoldt L σ))
    fun_prop
  exact zeta.hasTemperedLaplace (β := 1 / 2) (C := ‖χ‖ * (2 * C)) (c := -‖χ‖) (by norm_num)
    (by simpa using analytic) measurable majorant
variable {χ : Gal(L/ℚ) → ℂ} {f : ℂ → ℂ} (hf : ContinuesArtinLSeries L χ f) {ρ : ℂ} {n : ℤ}
  (order : meromorphicOrderAt f ρ = n)
include hf order
theorem tendsto_sub_mul_laplace (hρ : 1 / 2 ≤ ρ.re) :
    Tendsto (fun s => (s - ρ) * laplace (artinPrimeError L χ Q q) s) (𝓝[{s | ρ.re < s.re}] ρ)
      (𝓝 (-mellin (ofReal ∘ autocorrelation q) ρ * n)) := by
  have entire := (differentiable_mellin_autocorrelation h.one_lt).neg
  refine (hasLaplaceSingularPart_artinPrimeError hf h.one_lt h.sq_le).tendsto_sub_mul_laplace
    (by norm_num) (h.hasTemperedLaplace_artinPrimeError χ).analyticOnNhd
    (entire.meromorphic.mul hf.meromorphic.logDeriv) hρ ?_
  simpa [mul_left_comm] using entire.continuous.continuousWithinAt.tendsto.mul
    (tendsto_sub_mul_logDeriv (hf.meromorphic ρ) order)
theorem order_eq_zero (hρ : ρ.re ∈ Set.Ioo (1 / 2) 1) : n = 0 := by
  have regular := (h.hasTemperedLaplace_artinPrimeError χ).analyticOnNhd ρ hρ.1
  have : (𝓝[{s | ρ.re < s.re}] ρ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by simp)
  simpa [mellin_autocorrelation_ne_zero h.one_lt ⟨one_half_pos.trans hρ.1, hρ.2⟩] using
    tendsto_nhds_unique (h.tendsto_sub_mul_laplace hf order hρ.1.le)
      (regular.continuousAt.tendsto_sub_mul_zero _)
end HasOneSidedPrimeBound
theorem RiemannHypothesis.of_hasOneSidedPrimeBound {K : Type*} [Field K] [NumberField K]
    (i : K →+* L) (bound : HasOneSidedPrimeBound L Q q) : RiemannHypothesis K := by
  suffices le : ∀ ρ, dedekindXi K ρ = 0 → ρ.re ≤ 1 / 2 from fun ρ zero => by
    linarith [le ρ zero, le (1 - ρ) ((dedekindXi_one_sub K ρ).trans zero), sub_re 1 ρ, one_re]
  intro ρ zero
  by_contra! lt
  rw [dedekindXi_eq_zero_iff (one_half_pos.trans lt)] at zero
  have lt_one : ρ.re < 1 := not_le.1 (entireZeta_ne_zero K · zero)
  classical
  let H := fixingSubgroup Gal(L/ℚ) (Set.range i)
  have continues : ContinuesArtinLSeries L (H.inducedClassFun 1) (entireZeta K) :=
    .entireZeta K ((H.expect_inducedClassFun 1).trans (by simp))
      (artinLSeries_inducedClassFun_fixingSubgroup i)
  have entire := differentiable_entireZeta K
  obtain ⟨n, order⟩ := WithTop.ne_top_iff_exists.1 <|
    continues.meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall.1
      ⟨1, by simp [entire.meromorphicOrderAt_eq_zero_iff.2 (entireZeta_one_ne_zero K)]⟩ ρ
  obtain rfl : n = 0 := bound.order_eq_zero continues order.symm ⟨lt, lt_one⟩
  exact entire.meromorphicOrderAt_eq_zero_iff.1 order.symm zero
end NumberField
end

-- 41  Theorems.Bridge.CyclotomicZeta
section
open ArithmeticFunction hiding vonMangoldt
open Complex IsDedekindDomain LSeries NumberField
namespace Theorems.Bridge
theorem eqOn_of_eq_of_one_lt_re {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.re ∧ s ≠ 1})
    (hg : DifferentiableOn ℂ g {s | 0 < s.re ∧ s ≠ 1}) (eq : ∀ s : ℂ, 1 < s.re → f s = g s) :
    Set.EqOn f g {s | 0 < s.re ∧ s ≠ 1} := by
  have isOpen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := (isOpen_re_gt 0).inter isOpen_ne
  have connected : IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    let φ (w : ℂ) : ℂ := Real.exp w.re + w.im * I
    convert (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected.image φ
      (by fun_prop) using 1
    ext s
    refine ⟨fun ⟨pos, ne⟩ ↦ ⟨Real.log s.re + s.im * I, ?_, ?_⟩, ?_⟩
    · simpa [Complex.ext_iff, pos.ne', show s.re ≠ -1 by linarith] using ne
    · simp [φ, Real.exp_log pos, -ofReal_exp]
    · rintro ⟨w, ne, rfl⟩
      simpa [φ, Complex.ext_iff, Real.exp_pos, -ofReal_exp] using ne
  have near_two : ∀ᶠ s : ℂ in nhds 2, 1 < s.re :=
    continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
  exact (hf.analyticOnNhd isOpen).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd isOpen)
    connected (by simp) (near_two.mono eq)
end Theorems.Bridge
end

open NumberField

theorem OMA.solution : OMA.R_oeis_a205989_R2_H4_R1.H2 := by
  intro L _ _ _ h K _ _ i ζ data s pos lt_one zero
  obtain ⟨q,hq,Q,hQ,C,cp,law⟩ := h
  have bound : NumberField.HasOneSidedPrimeBound L Q q := ⟨hq,hQ,C,cp,law⟩
  have loc := NumberField.RiemannHypothesis.of_hasOneSidedPrimeBound i bound
  have same : Set.EqOn (entireZeta K) (fun s ↦ (s-1)*ζ s) {s | 0 < s.re ∧ s ≠ 1} :=
    Theorems.Bridge.eqOn_of_eq_of_one_lt_re (differentiable_entireZeta K).differentiableOn
      (.mul (by fun_prop) (data.1.mono fun _ ↦ And.right))
      fun s hs ↦ by rw [entireZeta_eq_sub_one_mul_dedekindZeta K hs,data.2 s hs]
  exact loc s ((dedekindXi_eq_zero_iff pos).2
    (by simp [same ⟨pos, ne_of_apply_ne Complex.re lt_one.ne⟩, zero]))
