import OMAStatements.S_mo_360147

-- Reduction mo-360147.R1 of Spherical harmonics expansion
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_360147_R1

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
open OMA.S_mo_360147

-- Write M = 2^k. Each of H1 and H2 uses all harmonics in [M, 2M), sampled
-- at finitely many points with positive or zero weights. The Gram
-- tolerance is open so the tests pass to integrals by approximation.
-- A label selects a prefix at its point. The cost is the total weight
-- of selected points. No unknown function or limiting operation occurs
-- in these three estimates.

-- H1. Only prefixes ending at a boundary of a group of q degrees.
-- The active points with label b contribute up to degree q*b - 1.
-- At most about sqrt M distinct nonempty prefixes are relevant.
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    let s := (Finset.Ico (2^k : ℕ) (2^(k+1))).sigma fun l => Finset.Icc (-(l : ℤ)) l
    let I := ↥s
    let d := fun i : I => i.val.fst
    let B := fun i : I => Y (d i) i.val.snd
    let q := (2 : ℕ)^(k/2)
    ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ) (b : J → ℕ),
      (∀ a, 0 ≤ w a) →
      (∀ i j : I, ‖(∑ a, w a • (B j (x a) * conj (B i (x a)))) -
        (if i = j then 1 else 0)‖ < 1 / ((Fintype.card I : ℝ) + 1)) →
      (∑ i : I, ‖∑ a, w a • (if d i / q < b a then B i (x a) else 0)‖ ^ 2) ≤
        C * ∑ a, w a * (if b a = 0 then 0 else 1)

-- H2. Only one group of q consecutive degrees is tested at a time.
-- Labels in this group may stop anywhere inside it. Label zero skips
-- the point. The constant must be independent of the group.
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    let s := (Finset.Ico (2^k : ℕ) (2^(k+1))).sigma fun l => Finset.Icc (-(l : ℤ)) l
    let I := ↥s
    let d := fun i : I => i.val.fst
    let B := fun i : I => Y (d i) i.val.snd
    let q := (2 : ℕ)^(k/2)
    ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ) (t : ℕ) (r : J → ℕ),
      (∀ a, 0 ≤ w a) → (∀ a, r a = 0 ∨ r a / q = t) →
      (∀ i j : I, ‖(∑ a, w a • (B j (x a) * conj (B i (x a)))) -
        (if i = j then 1 else 0)‖ < 1 / ((Fintype.card I : ℝ) + 1)) →
      (∑ i : I with d i / q = t,
        ‖∑ a, w a • (if d i ≤ r a then B i (x a) else 0)‖ ^ 2) ≤
        C * ∑ a, w a * (if 2^k ≤ r a then 1 else 0)

-- H3. Localization of a convex average of the projection kernels.
-- The distance is the length along a latitude followed by a meridian.
-- One possible choice is normalized weights proportional to (z*(1-z))^4
-- with z = (n-M+1/2)/M. Only existence is needed here.
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
      (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w n) = 1 ∧
      ∀ p ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
      ∀ y ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
        ‖(∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p))‖ *
          (1 + (2:ℝ)^k * (|y.1 - p.1| + Real.sin p.1 * min |y.2 - p.2| (2*Real.pi - |y.2 - p.2|)))^3 ≤ C * (4:ℝ)^k

lemma harm_cont (l : ℕ) (m : ℤ) : Continuous (Y l m) := by
  unfold Y
  fun_prop

lemma chart_bound : sphereMeasure ≤
    volume.restrict (Set.Icc (0:ℝ) Real.pi ×ˢ Set.Icc (0:ℝ) (2 * Real.pi)) := by
  unfold sphereMeasure
  refine le_trans ?_ (Measure.restrict_mono (Set.prod_mono Set.Ioo_subset_Icc_self
    Set.Ioo_subset_Icc_self) (le_refl volume))
  refine Measure.le_intro fun s hs _ => ?_
  rw [withDensity_apply _ hs]
  calc
    _ ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂(volume.restrict
        (Set.Ioo (0:ℝ) Real.pi ×ˢ Set.Ioo (0:ℝ) (2 * Real.pi))) :=
      lintegral_mono fun p => ENNReal.ofReal_le_one.mpr (Real.sin_le_one p.1)
    _ = _ := by simp

lemma chart_finite : IsFiniteMeasure sphereMeasure := by
  constructor
  apply lt_of_le_of_lt (chart_bound _)
  rw [Measure.restrict_apply_univ]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top

lemma harm_mem (l : ℕ) (m : ℤ) : MemLp (Y l m) 2 sphereMeasure := by
  let := chart_finite
  have hk : IsCompact (Set.Icc (0:ℝ) Real.pi ×ˢ Set.Icc (0:ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (harm_cont l m).continuousOn
  refine MemLp.of_bound (harm_cont l m).aestronglyMeasurable C ?_
  apply ae_mono chart_bound
  filter_upwards [ae_restrict_mem hk.measurableSet] with p hp
  exact hC p hp

-- The energy in disjoint doubling intervals is summable by Bessel.
lemma coeff_lp (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 sphereMeasure) (l : ℕ) (m : ℤ) :
    inner ℂ ((harm_mem l m).toLp (Y l m)) (hf.toLp f) = coeff f l m := by
  rw [L2.inner_def, coeff]
  apply integral_congr_ae
  filter_upwards [(harm_mem l m).coeFn_toLp, hf.coeFn_toLp] with p hp hfp
  rw [hp,hfp]
  rfl

lemma block_bessel (ho : ∀ i j : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l),
    coeff (Y j.1 j.2) i.1 i.2 = if i = j then 1 else 0)
    (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 sphereMeasure) :
    Summable fun k : ℕ => ∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖coeff f l m‖ ^ 2 := by
  let v := fun i : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l) =>
    (harm_mem i.1 i.2).toLp (Y i.1 i.2)
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact (coeff_lp _ (harm_mem j.1 j.2) _ _).trans (ho i j)
  let e := fun l : ℕ => ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖coeff f l m‖ ^ 2
  refine summable_of_sum_range_le (c := ‖hf.toLp f‖^2) (fun _ => by positivity) ?_
  intro n
  have htel : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), e l =
      ∑ l ∈ Finset.Ico 1 (2^n), e l := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive e
        (by exact Nat.one_le_pow _ _ (by decide)) (by rw [pow_succ]; omega)]
  change (∑ k ∈ Finset.range n, ∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), e l) ≤ _
  rw [htel]
  let s := (Finset.Ico 1 (2^n : ℕ)).sigma (fun l => (Finset.Icc (-(l : ℤ)) l).attach)
  refine le_trans (le_of_eq ?_) (hv.sum_inner_products_le (s := s) (hf.toLp f))
  dsimp only [s]
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [v, coeff_lp, e]
  exact (Finset.sum_attach _ (fun m => ‖coeff f l m‖ ^ 2)).symm

-- At a point with a crossing, the indicators below select exactly the
-- degrees up to its last crossing. This also treats points with none.
lemma select_prefix (L U : ℕ) (t : ℝ) (g : ℕ → ℝ × ℝ → ℝ)
    (hg : ∀ l, Continuous (g l)) :
    ∃ E : ℕ → Set (ℝ × ℝ), Antitone E ∧ (∀ l, IsOpen (E l)) ∧
    E L = {p | ∃ n ∈ Finset.Ico L U, t < ∑ l ∈ Finset.Ico L (n+1), g l p} ∧
    ∀ p, (E L).indicator (fun _ => t) p ≤
      ∑ l ∈ Finset.Ico L U, (E l).indicator (g l) p := by
  classical
  let s := fun p => (Finset.Ico L U).filter fun n =>
    t < ∑ l ∈ Finset.Ico L (n+1), g l p
  let E := fun l => {p | ∃ n ∈ s p, l ≤ n}
  have ha : Antitone E := by
    intro i j hij p hp
    obtain ⟨n,hn,h⟩ := hp
    exact ⟨n,hn,hij.trans h⟩
  refine ⟨E, ha, ?_, ?_, ?_⟩
  · intro l
    have he : E l = ⋃ n ∈ (Finset.Ico L U).filter (l ≤ ·),
        {p | t < ∑ i ∈ Finset.Ico L (n+1), g i p} := by
      ext p
      simp only [E, s, Set.mem_ofPred_eq, Finset.mem_filter, Set.mem_iUnion]
      grind
    rw [he]
    exact isOpen_iUnion fun n => isOpen_iUnion fun _ =>
      isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => hg i)
  · ext p
    simp only [E, s, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_Ico]
    grind
  · intro p
    by_cases hp : p ∈ E L
    · rw [Set.indicator_of_mem hp]
      obtain ⟨n,hn,_⟩ := hp
      have hs : (s p).Nonempty := ⟨n,hn⟩
      let r := (s p).max' hs
      have hr : r ∈ s p := Finset.max'_mem _ hs
      obtain ⟨hrLU, hgt⟩ := Finset.mem_filter.mp hr
      have hru := (Finset.mem_Ico.mp hrLU).2
      have heq : (Finset.Ico L U).filter (fun l => p ∈ E l) = Finset.Ico L (r+1) := by
        ext l
        have iff' : p ∈ E l ↔ l ≤ r := by
          constructor
          · rintro ⟨j,hj,hl⟩
            exact hl.trans (Finset.le_max' _ _ hj)
          · exact fun h => ⟨r,hr,h⟩
        simp only [Finset.mem_filter, Finset.mem_Ico, iff']
        omega
      simp only [Set.indicator_apply]
      rw [← Finset.sum_filter (fun l => p ∈ E l) (fun l => g l p), heq]
      exact hgt.le
    · rw [Set.indicator_of_notMem hp, Finset.sum_eq_zero]
      intro i hi
      exact Set.indicator_of_notMem (fun h => hp (ha (Finset.mem_Ico.mp hi).1 h)) _

lemma shell_integral (f : ℝ × ℝ → ℂ) (l : ℕ) (u : ℂ) (hu : ‖u‖ = 1)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    Integrable (A.indicator (fun p => (∑ m ∈ Finset.Icc (-(l : ℤ)) l, (u * coeff f l m) * Y l m p).re)) sphereMeasure ∧
    (∫ p, A.indicator (fun p => (∑ m ∈ Finset.Icc (-(l : ℤ)) l, (u * coeff f l m) * Y l m p).re) p ∂sphereMeasure) ≤
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
        ‖coeff f l m‖ * ‖∫ p in A, Y l m p ∂sphereMeasure‖ := by
  let := chart_finite
  have hg (m : ℤ) : Integrable (fun p => (u * coeff f l m) * Y l m p) sphereMeasure :=
    ((harm_mem l m).integrable (by norm_num)).const_mul _
  have hsum := integrable_finsetSum (Finset.Icc (-(l : ℤ)) l) (fun m _ => hg m)
  refine ⟨hsum.re.indicator hA, ?_⟩
  rw [integral_indicator hA]
  have hreal := integral_re (μ := sphereMeasure.restrict A) hsum.integrableOn
  simp only [RCLike.re_to_complex] at hreal
  rw [hreal, integral_finsetSum _ (fun m _ => (hg m).integrableOn), Complex.re_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [integral_const_mul]
  refine le_trans (Complex.re_le_norm _) ?_
  rw [norm_mul, norm_mul, hu, one_mul]

lemma sum_pair (s : Finset ℕ) (a b : ℕ → ℤ → ℝ) :
    (∑ l ∈ s, ∑ m ∈ Finset.Icc (-(l : ℤ)) l, a l m * b l m)^2 ≤
    (∑ l ∈ s, ∑ m ∈ Finset.Icc (-(l : ℤ)) l, a l m ^ 2) *
    (∑ l ∈ s, ∑ m ∈ Finset.Icc (-(l : ℤ)) l, b l m ^ 2) := by
  let t := s.sigma (fun l => Finset.Icc (-(l : ℤ)) l)
  have h := Finset.sum_mul_sq_le_sq_mul_sq t (fun i => a i.1 i.2) (fun i => b i.1 i.2)
  simpa only [t, Finset.sum_sigma] using h

-- Test one real component. Pair the selected sum with the nested sets,
-- apply Cauchy-Schwarz in coefficient space and cancel one area factor.
lemma block_weak (f : ℝ × ℝ → ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (t C : ℝ) (ht : 0 < t) (hC : 0 < C)
    (htest : ∀ (k : ℕ) (E : ℕ → Set (ℝ × ℝ)), Antitone E → (∀ l, IsOpen (E l)) →
    (∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖∫ p in E l, Y l m p ∂sphereMeasure‖ ^ 2) ≤
    C * sphereMeasure.real (E (2^k))) (k : ℕ) :
    sphereMeasure.real {p | ∃ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      t < (u * (partialSum f n p - partialSum f (2^k-1) p)).re} ≤
      C / t^2 * (∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖coeff f l m‖ ^ 2) := by
  let := chart_finite
  let g := fun (l : ℕ) (p : ℝ × ℝ) => (∑ m ∈ Finset.Icc (-(l : ℤ)) l, (u * coeff f l m) * Y l m p).re
  have hg (l : ℕ) : Continuous (g l) := by
    unfold g
    exact Complex.continuous_re.comp (continuous_finsetSum (Finset.Icc (-(l : ℤ)) l)
      fun m _ => (continuous_const (y := u * coeff f l m)).mul (harm_cont l m))
  obtain ⟨E,ha,ho,he,hle⟩ := select_prefix (2^k) (2^(k+1)) t g hg
  have heq : {p | ∃ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      t < (u * (partialSum f n p - partialSum f (2^k-1) p)).re} = E (2^k) := by
    rw [he]
    ext p
    simp only [Set.mem_ofPred_eq]
    apply exists_congr
    intro n
    apply and_congr_right
    intro hn
    rw [Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le (Finset.mem_Ico.mp hn).1)]
    have hpos : 0 < (2^k : ℕ) := by positivity
    simp only [g, partialSum, Nat.sub_add_cancel hpos, mul_sub, Finset.mul_sum, ← mul_assoc,
      Complex.sub_re, Complex.re_sum]
  rw [heq]
  let s := Finset.Ico (2^k : ℕ) (2^(k+1))
  let a := fun (l : ℕ) (m : ℤ) => ‖coeff f l m‖
  let b := fun (l : ℕ) (m : ℤ) => ‖∫ p in E l, Y l m p ∂sphereMeasure‖
  let M := sphereMeasure.real (E (2^k))
  have hi (l : ℕ) : Integrable ((E l).indicator (g l)) sphereMeasure :=
    (shell_integral f l u hu _ (ho l).measurableSet).1
  have hbound : M*t ≤ ∑ l ∈ s, ∑ m ∈ Finset.Icc (-(l : ℤ)) l, a l m * b l m := by
    have hm := integral_mono ((integrable_const t).indicator (ho (2^k)).measurableSet)
      (integrable_finsetSum s (fun l _ => hi l)) hle
    rw [integral_indicator (ho (2^k)).measurableSet, setIntegral_const,
      smul_eq_mul, integral_finsetSum s (fun l _ => hi l)] at hm
    exact hm.trans (Finset.sum_le_sum fun l _ =>
      (shell_integral f l u hu _ (ho l).measurableSet).2)
  have hm : 0 ≤ M := measureReal_nonneg
  rcases hm.eq_or_lt with hzero | hpos
  · exact (show M = 0 from hzero.symm).le.trans (by positivity)
  have hs := (pow_le_pow_left₀ (mul_nonneg hm ht.le) hbound 2).trans (sum_pair s a b)
  have hfin := hs.trans (mul_le_mul_of_nonneg_left (htest k E ha ho) (by positivity))
  refine le_of_mul_le_mul_right ?_ (show 0 < M * t^2 by positivity)
  change M * (M * t^2) ≤ _
  rw [show M * (M * t^2) = (M*t)^2 by ring]
  refine hfin.trans_eq ?_
  dsimp only [M,a,s]
  field_simp

-- The exceptional areas sum over all intervals, with no log weight.
lemma block_tail (f : ℝ × ℝ → ℂ) (u : ℂ) (hu : ‖u‖ = 1)
    (t C : ℝ) (ht : 0 < t) (hC : 0 < C)
    (htest : ∀ (k : ℕ) (E : ℕ → Set (ℝ × ℝ)), Antitone E → (∀ l, IsOpen (E l)) →
    (∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖∫ p in E l, Y l m p ∂sphereMeasure‖ ^ 2) ≤
    C * sphereMeasure.real (E (2^k)))
    (hen : Summable fun k : ℕ => ∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖coeff f l m‖ ^ 2) :
    ∀ᵐ p ∂sphereMeasure, ∀ᶠ k : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      (u * (partialSum f n p - partialSum f (2^k-1) p)).re ≤ t := by
  let := chart_finite
  let A := fun k : ℕ => {p | ∃ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      t < (u * (partialSum f n p - partialSum f (2^k-1) p)).re}
  have hsum : Summable fun k => sphereMeasure.real (A k) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (block_weak f u hu t C ht hC htest) (hen.mul_left (C / t^2))
  have hfin : (∑' k, sphereMeasure (A k)) ≠ ∞ := by
    have heq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum
    simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at heq
    rw [← heq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with p hp
  filter_upwards [hp] with k hk
  exact fun n hn => le_of_not_gt fun h => hk ⟨n,hn,h⟩

-- Four directions and countably many thresholds suffice.
lemma ae_small_blocks (f : ℝ × ℝ → ℂ) (C : ℝ) (hC : 0 < C)
    (htest : ∀ (k : ℕ) (E : ℕ → Set (ℝ × ℝ)), Antitone E → (∀ l, IsOpen (E l)) →
    (∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖∫ p in E l, Y l m p ∂sphereMeasure‖ ^ 2) ≤
    C * sphereMeasure.real (E (2^k)))
    (hen : Summable fun k : ℕ => ∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖coeff f l m‖ ^ 2) :
    ∀ᵐ p ∂sphereMeasure, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ‖partialSum f n p - partialSum f (2^k-1) p‖ ≤ ε := by
  have h (u : ℂ) (hu : ‖u‖ = 1) :
      ∀ᵐ p ∂sphereMeasure, ∀ j : ℕ, ∀ᶠ k : ℕ in atTop,
        ∀ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
        (u * (partialSum f n p - partialSum f (2^k-1) p)).re ≤ 1 / ((j : ℝ) + 1) :=
    ae_all_iff.mpr fun j => block_tail f u hu _ C (by positivity) hC htest hen
  filter_upwards [h 1 (by simp), h (-1) (by simp), h Complex.I (by simp),
    h (-Complex.I) (by simp)] with p h₁ h₂ h₃ h₄
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (half_pos hε)
  filter_upwards [h₁ j, h₂ j, h₃ j, h₄ j] with k ha hb hc hd
  intro n hn
  let z := partialSum f n p - partialSum f (2^k-1) p
  have a : z.re ≤ ε/2 := by simpa [z] using (ha n hn).trans hj.le
  have b : -z.re ≤ ε/2 := by simpa [z] using (hb n hn).trans hj.le
  have c : -z.im ≤ ε/2 := by simpa only [Complex.I_mul_re] using (hc n hn).trans hj.le
  have d : z.im ≤ ε/2 := by
    simpa only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] using (hd n hn).trans hj.le
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [← add_halves ε]
  exact add_le_add (abs_le.mpr ⟨neg_le.mp b,a⟩) (abs_le.mpr ⟨neg_le.mp c,d⟩)

-- Each individual cutoff is close to any convex average in its interval.
lemma from_means (x : ℕ → ℂ) (z : ℂ)
    (w : ℕ → ℕ → ℝ) (hw : ∀ k n, 0 ≤ w k n)
    (htot : ∀ k, (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w k n) = 1)
    (ha : Tendsto (fun k : ℕ => ∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      (w k n : ℂ) * x n) atTop (𝓝 z))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∀ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), ‖x n - x (2^k-1)‖ ≤ ε) :
    Tendsto x atTop (𝓝 z) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1
    ((hb (ε/4) (by positivity)).and ((Metric.tendsto_nhds.mp ha) (ε/2) (by positivity)))
  refine ⟨2^K, fun n hn => ?_⟩
  let k := Nat.log 2 n
  have hk : K ≤ k := by
    simpa only [k,Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hn
  let s := Finset.Ico (2^k : ℕ) (2^(k+1))
  have hn' : n ∈ s := Finset.mem_Ico.mpr
    ⟨Nat.pow_log_le_self _ (by exact ne_of_gt (lt_of_lt_of_le (by positivity) hn)),
      Nat.lt_pow_succ_log_self (by decide) _⟩
  obtain ⟨h1,h2⟩ := hK k hk
  refine (dist_triangle (x n) (∑ i ∈ s, (w k i : ℂ) * x i) z).trans_lt ?_
  have h3 : dist (x n) (∑ i ∈ s, (w k i : ℂ) * x i) ≤ ε/2 := by
    have he : x n - (∑ i ∈ s, (w k i : ℂ) * x i) =
        ∑ i ∈ s, (w k i : ℂ) * (x n - x i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
        show (∑ i ∈ s, w k i) = 1 from htot k, Complex.ofReal_one, one_mul]
    rw [dist_eq_norm, he]
    calc
      _ ≤ ∑ i ∈ s, ‖(w k i : ℂ) * (x n - x i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, w k i * (ε/2) := Finset.sum_le_sum fun i hi => by
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw k i)]
        refine mul_le_mul_of_nonneg_left ?_ (hw k i)
        have ht := norm_sub_le_norm_sub_add_norm_sub (x n) (x (2^k-1)) (x i)
        have hr := h1 i hi
        have hl := h1 n hn'
        rw [norm_sub_rev (x (2^k-1)) (x i)] at ht
        linarith
      _ = _ := by rw [← Finset.sum_mul, show (∑ i ∈ s, w k i) = 1 from htot k, one_mul]
  exact (add_lt_add_of_le_of_lt h3 h2).trans_eq (add_halves ε)

lemma via_nests (ho : ∀ i j : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l),
    coeff (Y j.1 j.2) i.1 i.2 = if i = j then 1 else 0)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (E : ℕ → Set (ℝ × ℝ)), Antitone E → (∀ l, IsOpen (E l)) →
    (∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖∫ p in E l, Y l m p ∂sphereMeasure‖ ^ 2) ≤
    C * sphereMeasure.real (E (2^k)))
    (ha : ∀ f : ℝ × ℝ → ℂ, MemLp f 2 sphereMeasure →
    ∀ᵐ p ∂sphereMeasure, ∃ w : ℕ → ℕ → ℝ,
      (∀ k n, 0 ≤ w k n) ∧
      (∀ k, (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w k n) = 1) ∧
      Tendsto (fun k : ℕ => ∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
        (w k n : ℂ) * partialSum f n p) atTop (𝓝 (f p))) :
    ∀ f : ℝ × ℝ → ℂ, MemLp f 2 sphereMeasure →
      ∀ᵐ p ∂sphereMeasure, Tendsto (fun N => partialSum f N p) atTop (𝓝 (f p)) := by
  intro f hf
  obtain ⟨C,hC,ht⟩ := h
  filter_upwards [ha f hf, ae_small_blocks f C hC ht (block_bessel ho f hf)] with p hp hq
  obtain ⟨w,hw,htot,hwlim⟩ := hp
  exact from_means (fun n => partialSum f n p) (f p) w hw htot hwlim hq

-- Split at the last completed group. Each sample is charged to only one
-- group for the unfinished prefix. Different groups use disjoint degrees.
lemma coarse_fine {I J : Type} [Fintype I] [Fintype J]
    (d : I → ℕ) (q L : ℕ) (hL : 0 < L) (hd : ∀ i, L ≤ d i)
    (Y' : I → J → ℂ) (w : J → ℝ) (hw : ∀ a, 0 ≤ w a)
    (C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hc : ∀ b : J → ℕ,
      (∑ i : I, ‖∑ a, w a • (if d i / q < b a then Y' i a else 0)‖ ^ 2) ≤
        C * ∑ a, w a * (if b a = 0 then 0 else 1))
    (hf : ∀ (t : ℕ) (r : J → ℕ), (∀ a, r a = 0 ∨ r a / q = t) →
      (∑ i : I with d i / q = t,
        ‖∑ a, w a • (if d i ≤ r a then Y' i a else 0)‖ ^ 2) ≤
        D * ∑ a, w a * (if L ≤ r a then 1 else 0)) (r : J → ℕ) :
    (∑ i : I, ‖∑ a, w a • (if d i ≤ r a then Y' i a else 0)‖ ^ 2) ≤
        (2*C + 2*D) * ∑ a, w a * (if L ≤ r a then 1 else 0) := by
  classical
  let b := fun a => if L ≤ r a then r a / q else 0
  let cut := fun t a => if r a / q = t then r a else 0
  let mass := fun (s : J → ℕ) => ∑ a, w a * (if L ≤ s a then 1 else 0)
  let X := fun (s : J → ℕ) (i : I) => ∑ a, w a • (if d i ≤ s a then Y' i a else 0)
  let Z := fun i => ∑ a, w a • (if d i / q < b a then Y' i a else 0)
  have hdecomp (i : I) : X r i = Z i + X (cut (d i / q)) i := by
    dsimp only [X, Z]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← smul_add]
    have h₁ : d i ≤ r a → d i / q ≤ r a / q := fun h => Nat.div_le_div_right h
    have h₂ : r a ≤ d i → r a / q ≤ d i / q := fun h => Nat.div_le_div_right h
    have hi := hd i
    dsimp only [b,cut]
    by_cases h : d i ≤ r a
    · have := h₁ h
      split_ifs <;> first | exact False.elim (Nat.not_lt_zero _ (by assumption)) | omega | simp
    · have := h₂ (le_of_not_ge h)
      split_ifs <;> first | exact False.elim (Nat.not_lt_zero _ (by assumption)) | omega | simp
  have hzc : (∑ i, ‖Z i‖^2) ≤ C * mass r := by
    refine (hc b).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left ?_ (hw a)) hC.le)
    dsimp only [b]
    split_ifs <;> first | contradiction | norm_num
  let T := Finset.univ.image (fun i => d i / q)
  have hmass : (∑ t ∈ T, mass (cut t)) ≤ mass r := by
    dsimp only [mass]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    have he (t : ℕ) : w a * (if L ≤ cut t a then 1 else 0) =
        if r a / q = t then w a * (if L ≤ r a then 1 else 0) else 0 := by
      by_cases ht : r a / q = t <;> simp [ht, cut, hL.ne']
    simp_rw [he]
    rw [Finset.sum_ite_eq]
    split
    · exact le_rfl
    · exact mul_nonneg (hw a) (by split <;> simp)

  have hxf : (∑ i, ‖X (cut (d i / q)) i‖ ^ 2) ≤ D * mass r := by
    calc
      _ = ∑ t ∈ T, ∑ i : I with d i / q = t, ‖X (cut t) i‖ ^ 2 := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq_of_mem T (d i / q) (fun t => ‖X (cut t) i‖^2)
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      _ ≤ ∑ t ∈ T, D * mass (cut t) := by
        refine Finset.sum_le_sum fun t _ => hf t (cut t) ?_
        intro a
        dsimp only [cut]
        split
        · exact Or.inr (by assumption)
        · exact Or.inl rfl
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hmass hD.le
  calc
    _ ≤ ∑ i, (2 * ‖Z i‖^2 + 2 * ‖X (cut (d i / q)) i‖^2) := by
      change (∑ i, ‖X r i‖^2) ≤ _
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hdecomp]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖Z i‖ - ‖X (cut (d i / q)) i‖)]
    _ ≤ (2*C+2*D)*mass r := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith

set_option maxHeartbeats 500000 in
lemma join_grids (hc : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    let s := (Finset.Ico (2^k : ℕ) (2^(k+1))).sigma fun l => Finset.Icc (-(l : ℤ)) l
    let I := ↥s
    let d := fun i : I => i.val.fst
    let B := fun i : I => Y (d i) i.val.snd
    let q := (2 : ℕ)^(k/2)
    ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ) (b : J → ℕ),
      (∀ a, 0 ≤ w a) →
      (∀ i j : I, ‖(∑ a, w a • (B j (x a) * conj (B i (x a)))) -
        (if i = j then 1 else 0)‖ < 1 / ((Fintype.card I : ℝ) + 1)) →
      (∑ i : I, ‖∑ a, w a • (if d i / q < b a then B i (x a) else 0)‖ ^ 2) ≤
        C * ∑ a, w a * (if b a = 0 then 0 else 1))
    (hf : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    let s := (Finset.Ico (2^k : ℕ) (2^(k+1))).sigma fun l => Finset.Icc (-(l : ℤ)) l
    let I := ↥s
    let d := fun i : I => i.val.fst
    let B := fun i : I => Y (d i) i.val.snd
    let q := (2 : ℕ)^(k/2)
    ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ) (t : ℕ) (r : J → ℕ),
      (∀ a, 0 ≤ w a) → (∀ a, r a = 0 ∨ r a / q = t) →
      (∀ i j : I, ‖(∑ a, w a • (B j (x a) * conj (B i (x a)))) -
        (if i = j then 1 else 0)‖ < 1 / ((Fintype.card I : ℝ) + 1)) →
      (∑ i : I with d i / q = t,
        ‖∑ a, w a • (if d i ≤ r a then B i (x a) else 0)‖ ^ 2) ≤
        C * ∑ a, w a * (if 2^k ≤ r a then 1 else 0)) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    let s := (Finset.Ico (2^k : ℕ) (2^(k+1))).sigma fun l => Finset.Icc (-(l : ℤ)) l
    let I := ↥s
    let d := fun i : I => i.val.fst
    let B := fun i : I => Y (d i) i.val.snd
    ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ) (r : J → ℕ),
      (∀ a, 0 ≤ w a) → (∀ a, r a ≤ 2^(k+1)-1) →
      (∀ i j : I, ‖(∑ a, w a • (B j (x a) * conj (B i (x a)))) -
        (if i = j then 1 else 0)‖ < 1 / ((Fintype.card I : ℝ) + 1)) →
      (∑ i : I, ‖∑ a, w a • (if d i ≤ r a then B i (x a) else 0)‖ ^ 2) ≤
        C * ∑ a, w a * (if 2^k ≤ r a then 1 else 0) := by
  obtain ⟨C,hC,hc⟩ := hc
  obtain ⟨D,hD,hf⟩ := hf
  refine ⟨2*C + 2*D, by positivity, ?_⟩
  intro k s I d B J _ x w r hw _ hgram
  have hd (i : I) : 2^k ≤ d i :=
    (Finset.mem_Ico.mp (Finset.mem_sigma.mp i.property).1).1
  exact coarse_fine d (2^(k/2)) (2^k) (by positivity) hd (fun i a => B i (x a)) w hw
    C D hC hD (fun b => hc k J x w b hw hgram)
    (fun t r hr => hf k J x w t r hw hr hgram) r

-- A closed condition valid for all positive finite sums of values also
-- holds for the integral. The vector records every relevant moment at once.
lemma positive_quadrature {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (F : ℝ × ℝ → V) (hF : Integrable F sphereMeasure)
    (P : V → Prop) (hP : IsClosed {v | P v})
    (ht : ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ),
      (∀ a, 0 ≤ w a) → P (∑ a, w a • F (x a))) :
    P (∫ p, F p ∂sphereMeasure) := by
  let := chart_finite
  by_cases hzero : sphereMeasure = 0
  · simpa [hzero] using ht Empty (fun _ => (0,0)) (fun _ => 0) (by simp)
  let := NeZero.mk hzero
  let M := sphereMeasure.real Set.univ
  let s := Set.range fun p => M • F p
  have hsub : convexHull ℝ s ⊆ {v | P v} := by
    intro v hv
    obtain ⟨J,hJ,w,z,hw,_,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hv
    choose x hx using hz
    simp_rw [← hx, smul_smul]
    exact ht J x (fun j => w j * M) (fun j => mul_nonneg (hw j) measureReal_nonneg)
  have hav := (convex_convexHull ℝ s).closure.average_mem isClosed_closure
    (f := fun p => M • F p) (Eventually.of_forall fun p =>
      subset_closure (subset_convexHull ℝ s ⟨p, rfl⟩)) (hF.smul M)
  rw [average_eq, integral_smul, inv_smul_smul₀ measureReal_univ_ne_zero] at hav
  exact closure_minimal hsub hP hav

lemma last_label (E : ℕ → Set (ℝ × ℝ)) (ha : Antitone E) (x : ℝ × ℝ) (U : ℕ) :
    ∃ r ≤ U, ∀ l : ℕ, 0 < l → l ≤ U → (x ∈ E l ↔ l ≤ r) := by
  classical
  let P := fun n => x ∈ E n
  refine ⟨Nat.findGreatest P U, Nat.findGreatest_le U, fun l hl hU => ⟨?_,?_⟩⟩
  · exact fun hp => Nat.le_findGreatest hU hp
  · intro h
    obtain ⟨m,_,hm,hp⟩ := Nat.findGreatest_pos.mp (hl.trans_le h)
    exact ha h (Nat.findGreatest_spec hm hp)

-- Approximate the Gram matrix, nested moments and initial area jointly.
-- The strict tolerance gives openness of the premise in the finite test.
set_option maxHeartbeats 800000 in
lemma nested_quadrature (I : Type) [Fintype I] [DecidableEq I] (B : I → ℝ × ℝ → ℂ)
    (hb : ∀ i, MemLp (B i) 2 sphereMeasure)
    (ho : ∀ i j, (∫ p, B j p * conj (B i p) ∂sphereMeasure) = if i = j then 1 else 0)
    (L U : ℕ) (hL : 0 < L) (hU : L ≤ U) (d : I → ℕ) (hd : ∀ i, L ≤ d i ∧ d i ≤ U)
    (C : ℝ) (ht : ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ) (r : J → ℕ),
      (∀ a, 0 ≤ w a) → (∀ a, r a ≤ U) →
      (∀ i j : I, ‖(∑ a, w a • (B j (x a) * conj (B i (x a)))) -
        (if i = j then 1 else 0)‖ < 1 / ((Fintype.card I : ℝ) + 1)) →
      (∑ i : I, ‖∑ a, w a • (if d i ≤ r a then B i (x a) else 0)‖ ^ 2) ≤
        C * ∑ a, w a * (if L ≤ r a then 1 else 0))
    (E : ℕ → Set (ℝ × ℝ)) (ha : Antitone E) (he : ∀ l, IsOpen (E l)) :
    (∑ i, ‖∫ p in E (d i), B i p ∂sphereMeasure‖ ^ 2) ≤
      C * sphereMeasure.real (E L) := by
  classical
  let := chart_finite
  let G := fun (p : ℝ × ℝ) (i j : I) => B j p * conj (B i p)
  let A := fun (p : ℝ × ℝ) (i : I) => (E (d i)).indicator (B i) p
  let b := (E L).indicator (fun _ => (1 : ℝ))
  have hg (i j : I) : Integrable (fun p => G p i j) sphereMeasure :=
    (hb j).integrable_mul (hb i).star
  have hg' (i : I) : Integrable (fun p => G p i) sphereMeasure :=
    integrable_pi_iff.mpr (hg i)
  have hG : Integrable G sphereMeasure := integrable_pi_iff.mpr hg'
  have hi (i : I) : Integrable (fun p => A p i) sphereMeasure :=
    ((hb i).integrable (by norm_num)).indicator (he _).measurableSet
  have hA : Integrable A sphereMeasure := integrable_pi_iff.mpr hi
  have hB : Integrable b sphereMeasure := (integrable_const _).indicator (he _).measurableSet
  let P := fun v : (I → I → ℂ) × (I → ℂ) × ℝ =>
    (∀ i j : I, ‖v.1 i j - (if i = j then 1 else 0)‖ < 1 / ((Fintype.card I : ℝ) + 1)) →
    (∑ i, ‖v.2.1 i‖ ^ 2) ≤ C * v.2.2
  have hclosed : IsClosed {v | P v} := by
    apply isClosed_imp
    · simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      exact isOpen_lt (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have ht' : ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ),
      (∀ a, 0 ≤ w a) → P (∑ a, w a • (G (x a), A (x a), b (x a))) := by
    intro J _ x w hw
    choose r hr hiff using fun a => last_label E ha (x a) U
    have hie (a : J) (i : I) : A (x a) i = if d i ≤ r a then B i (x a) else 0 := by
      simp only [A, Set.indicator_apply, hiff a (d i) (hL.trans_le (hd i).1) (hd i).2]
    have hib (a : J) : b (x a) = if L ≤ r a then 1 else 0 := by
      simp only [b, Set.indicator_apply, hiff a L hL hU]
    simp only [P, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hie, hib]
    exact ht J x w r hw hr
  have hv := positive_quadrature _ (hG.prodMk (hA.prodMk hB)) P hclosed ht'
  rw [integral_pair hG (hA.prodMk hB), integral_pair hA hB] at hv
  have hgram (i j : I) : (∫ p, G p ∂sphereMeasure) i j = if i = j then 1 else 0 := by
    rw [eval_integral hg' i, eval_integral (hg i) j]
    exact ho i j
  have hvals (i : I) : (∫ p, A p ∂sphereMeasure) i = ∫ p in E (d i), B i p ∂sphereMeasure := by
    rw [eval_integral hi i]
    exact integral_indicator (he _).measurableSet
  have hbval : (∫ p, b p ∂sphereMeasure) = sphereMeasure.real (E L) := by
    simp only [b, integral_indicator (he L).measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  simp only [P, hgram, sub_self, norm_zero, hvals, hbval] at hv
  exact hv (fun _ _ => by positivity)

lemma band_transfer (ho : ∀ i j : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l),
    coeff (Y j.1 j.2) i.1 i.2 = if i = j then 1 else 0)
    (ht : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    let s := (Finset.Ico (2^k : ℕ) (2^(k+1))).sigma fun l => Finset.Icc (-(l : ℤ)) l
    let I := ↥s
    let d := fun i : I => i.val.fst
    let B := fun i : I => Y (d i) i.val.snd
    ∀ (J : Type) [Fintype J] (x : J → ℝ × ℝ) (w : J → ℝ) (r : J → ℕ),
      (∀ a, 0 ≤ w a) → (∀ a, r a ≤ 2^(k+1)-1) →
      (∀ i j : I, ‖(∑ a, w a • (B j (x a) * conj (B i (x a)))) -
        (if i = j then 1 else 0)‖ < 1 / ((Fintype.card I : ℝ) + 1)) →
      (∑ i : I, ‖∑ a, w a • (if d i ≤ r a then B i (x a) else 0)‖ ^ 2) ≤
        C * ∑ a, w a * (if 2^k ≤ r a then 1 else 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (E : ℕ → Set (ℝ × ℝ)), Antitone E → (∀ l, IsOpen (E l)) →
    (∑ l ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖∫ p in E l, Y l m p ∂sphereMeasure‖ ^ 2) ≤
    C * sphereMeasure.real (E (2^k)) := by
  obtain ⟨C,hC,ht⟩ := ht
  refine ⟨C,hC,?_⟩
  intro k E ha he
  let s := (Finset.Ico (2^k : ℕ) (2^(k+1))).sigma fun l => Finset.Icc (-(l : ℤ)) l
  let I := ↥s
  let d := fun i : I => i.val.fst
  let B := fun i : I => Y (d i) i.val.snd
  have hmem (i : I) : d i ∈ Finset.Ico (2^k : ℕ) (2^(k+1)) ∧
      i.val.snd ∈ Finset.Icc (-(d i : ℤ)) (d i) := Finset.mem_sigma.mp i.property
  let e := fun i : I => (⟨d i, ⟨i.val.snd, (hmem i).2⟩⟩ :
    Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l))
  have hinj : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (congrArg (fun v : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l) =>
      (⟨v.fst,v.snd.val⟩ : Σ _l : ℕ, ℤ)) hij)
  have horth : ∀ i j, (∫ p, B j p * conj (B i p) ∂sphereMeasure) =
      if i = j then 1 else 0 := by
    intro i j
    have h := ho (e i) (e j)
    simp only [hinj.eq_iff] at h
    exact h
  have hu : 2^k ≤ (2^(k+1) : ℕ)-1 := by
    have : 0 < (2^k : ℕ) := by positivity
    rw [pow_succ]
    omega
  have hd : ∀ i, 2^k ≤ d i ∧ d i ≤ 2^(k+1)-1 := by
    intro i
    obtain ⟨hi,hj⟩ := Finset.mem_Ico.mp (hmem i).1
    exact ⟨hi, Nat.le_sub_one_of_lt hj⟩
  have h := nested_quadrature I B (fun i => harm_mem _ _) horth _ _ (by positivity)
    hu d hd C (ht k) E ha he
  let z := fun i : Σ _l : ℕ, ℤ => ‖∫ p in E i.fst, Y i.fst i.snd p ∂sphereMeasure‖ ^ 2
  have hz : (∑ i : I, z i.val) = ∑ i ∈ s, z i := Finset.sum_attach _ z
  change (∑ i : I, z i.val) ≤ _ at h
  rw [hz] at h
  simpa only [s,z, Finset.sum_sigma] using h

-- For each interior point, wrapped distances control chart distances
-- with a constant depending on that point.
lemma chart_comparison (p : ℝ × ℝ) (hp : p ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
    dist y p ≤ B * (|y.1 - p.1| + Real.sin p.1 * min |y.2 - p.2| (2*Real.pi - |y.2 - p.2|)) := by
  let δ := min p.2 (2*Real.pi-p.2)
  have hδ : 0 < δ := lt_min hp.2.1 (sub_pos.mpr hp.2.2)
  have hs := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
  let A := 1 + 2*Real.pi / δ
  let B := 1 + A / Real.sin p.1
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA : 0 < A := by linarith
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,hb,?_⟩
  intro y hy
  let t := |y.2-p.2|
  let r := min t (2*Real.pi-t)
  have ht : t ≤ 2*Real.pi-δ := by
    apply abs_le.mpr
    have h1 : δ ≤ p.2 := min_le_left _ _
    have h2 : δ ≤ 2*Real.pi-p.2 := min_le_right _ _
    constructor <;> linarith [hy.2.1,hy.2.2]
  have ht0 : 0 ≤ t := abs_nonneg _
  have hr : 0 ≤ r := le_min ht0 (by linarith)
  have htr : t ≤ A*r := by
    rcases le_total t (2*Real.pi-t) with h|h
    · rw [show r = t from min_eq_left h]
      exact le_mul_of_one_le_left ht0 ha
    · rw [show r = 2*Real.pi-t from min_eq_right h]
      have hq : 2*Real.pi ≤ A*δ := by
        unfold A
        rw [add_mul, div_mul_cancel₀ _ hδ.ne']
        linarith
      exact (by linarith : t ≤ A*δ).trans (mul_le_mul_of_nonneg_left (by linarith) hA.le)
  have hab : A ≤ B*Real.sin p.1 := by
    unfold B
    rw [add_mul, div_mul_cancel₀ _ hs.ne']
    linarith
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  change max |y.1 - p.1| t ≤ B * (|y.1-p.1| + Real.sin p.1 * r)
  rw [mul_add, ← mul_assoc]
  have h₁ := le_mul_of_one_le_left (abs_nonneg (y.1-p.1)) hb
  have h₂ := htr.trans (mul_le_mul_of_nonneg_right hab hr)
  exact max_le (h₁.trans (le_add_of_nonneg_right (ht0.trans h₂)))
    (h₂.trans (le_add_of_nonneg_left ((abs_nonneg _).trans h₁)))

lemma kernel_chart (h : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
      (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w n) = 1 ∧
      ∀ p ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
      ∀ y ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
        ‖(∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p))‖ *
          (1 + (2:ℝ)^k * (|y.1 - p.1| + Real.sin p.1 * min |y.2 - p.2| (2*Real.pi - |y.2 - p.2|)))^3 ≤ C * (4:ℝ)^k) :
    ∀ p ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)), ∃ C : ℝ, 0 < C ∧
    ∀ k : ℕ, ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
      (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w n) = 1 ∧
      ∀ y ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
        ‖(∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p))‖ * (1 + (2:ℝ)^k * dist y p)^3 ≤ C * (4:ℝ)^k := by
  obtain ⟨C,hC,hk⟩ := h
  intro p hp
  obtain ⟨B,hB,hρ⟩ := chart_comparison p hp
  have hB0 : 0 < B := by linarith
  refine ⟨B^3*C, by positivity, fun k => ?_⟩
  obtain ⟨w,hw,htot,h⟩ := hk k
  refine ⟨w,hw,htot, fun y hy => ?_⟩
  let d := (|y.1 - p.1| + Real.sin p.1 * min |y.2 - p.2| (2*Real.pi - |y.2 - p.2|))
  have hd : 1 + (2:ℝ)^k * dist y p ≤ B * (1 + (2:ℝ)^k * d) := by
    have := mul_le_mul_of_nonneg_left (show dist y p ≤ B*d from hρ y hy)
      (show 0 ≤ (2:ℝ)^k by positivity)
    linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 3) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_left_comm, mul_assoc (B^3)]
  exact mul_le_mul_of_nonneg_left (h p hp y hy) (by positivity)

-- The chart density is at most one. Besicovitch differentiation then
-- controls the rescaled local oscillations of f.
lemma area_ball (p : ℝ × ℝ) (j : ℕ) :
    (4:ℝ)^j * sphereMeasure.real (Metric.closedBall p ((1/2:ℝ)^j)) ≤
      volume.real (Metric.ball (0 : ℝ × ℝ) 1) := by
  let B := Metric.closedBall p ((1/2:ℝ)^j)
  have h : sphereMeasure ≤ volume := chart_bound.trans Measure.restrict_le_self
  have hlt : volume B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hlt (h B)) (by positivity)) ?_
  rw [show B = Metric.closedBall p ((1/2:ℝ)^j) from rfl, Measure.addHaar_closedBall _ _ (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc, Module.finrank_prod,
    Module.finrank_self, pow_right_comm, ← mul_pow]
  norm_num [measureReal_def]

lemma scaled_differentiation (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 sphereMeasure) :
    ∀ᵐ p ∂sphereMeasure, Tendsto (fun j : ℕ => (4:ℝ)^j *
      ∫ y in Metric.closedBall p ((1/2:ℝ)^j), ‖f y - f p‖ ∂sphereMeasure) atTop (𝓝 0) := by
  let := chart_finite
  have ha := (Besicovitch.vitaliFamily sphereMeasure).ae_tendsto_average_norm_sub
    (hf.integrable (by norm_num)).locallyIntegrable
  filter_upwards [ha] with p hp
  have hr : Tendsto (fun j : ℕ => (1/2:ℝ)^j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num), Eventually.of_forall fun _ => Set.mem_Ioi.mpr (by positivity)⟩
  have h := hp.comp ((Besicovitch.tendsto_filterAt sphereMeasure p).comp hr)
  have hu := h.const_mul (volume.real (Metric.ball (0 : ℝ × ℝ) 1))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro j
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  intro j
  let B := Metric.closedBall p ((1/2:ℝ)^j)
  let g := fun y => ‖f y - f p‖
  let M := volume.real (Metric.ball (0 : ℝ × ℝ) 1)
  change (4:ℝ)^j * (∫ y in B, g y ∂sphereMeasure) ≤ M *
    (⨍ y in B, g y ∂sphereMeasure)
  rw [setAverage_eq, smul_eq_mul]
  by_cases hz : sphereMeasure B = 0
  · simp [hz,measureReal_def,Measure.restrict_eq_zero.mpr hz]
  have hne : 0 < sphereMeasure.real B :=
    ENNReal.toReal_pos hz (measure_ne_top _ _)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _)
  rw [← div_eq_mul_inv, le_div_iff₀ hne]
  exact area_ball p j

lemma chart_ae :
    ∀ᵐ p ∂sphereMeasure, p ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo))

lemma geo_decay (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (k+1), (1/2:ℝ)^(k-j) * b j)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb.norm.bddAbove_range
  let F := fun k i : ℕ => (1/2:ℝ)^i * (if i ≤ k then b (k-i) else 0)
  have hpt (i : ℕ) : Tendsto (fun k => F k i) atTop (𝓝 0) := by
    have h := (hb.comp (tendsto_sub_atTop_nat i)).const_mul ((1/2:ℝ)^i)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop i] with k hk
    simp only [F, if_pos hk,Function.comp_apply]
  have hdom : ∀ᶠ k in atTop, ∀ i, ‖F k i‖ ≤ (1/2:ℝ)^i * C := by
    refine Eventually.of_forall fun k i => ?_
    dsimp only [F]
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^i)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split
    · exact hC (Set.mem_range_self _)
    · rw [norm_zero]
      exact (norm_nonneg (b 0)).trans (hC (Set.mem_range_self 0))
  have ht := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => (0:ℝ))
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right C)
    hpt hdom
  rw [tsum_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [tsum_eq_sum (f := F k) (s := Finset.range (k+1)) (fun i hi => by
    simp only [Finset.mem_range] at hi
    simp [F, show ¬ i ≤ k by omega])]
  rw [← Finset.sum_range_reflect (fun j => (1/2:ℝ)^(k-j) * b j) (k+1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp [F,h,Nat.sub_sub_self h]

-- Majorize cubic decay by a geometric mixture of ball indicators.
lemma majorize_decay (k : ℕ) (x t C : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hc : 0 < C)
    (h : x * (1 + (2:ℝ)^k * t)^3 ≤ C * (4:ℝ)^k) :
    x ≤ 8*C * ((1/2:ℝ)^k + ∑ j ∈ Finset.range (k+1), (1/2:ℝ)^(k-j) *
          (if t ≤ (1/2:ℝ)^j then (4:ℝ)^j else 0)) := by
  let u := fun j : ℕ => (1/2:ℝ)^(k-j) * (if t ≤ (1/2:ℝ)^j then (4:ℝ)^j else 0)
  have hu (j : ℕ) (_ : j ∈ Finset.range (k+1)) : 0 ≤ u j := by
    dsimp only [u]
    split <;> positivity
  have hf : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  by_cases h0 : t ≤ (1/2:ℝ)^0
  · let j := Nat.findGreatest (fun i => t ≤ (1/2:ℝ)^i) k
    have hj : j ≤ k := Nat.findGreatest_le k
    have hjt : t ≤ (1/2:ℝ)^j := Nat.findGreatest_spec (P := fun i => t ≤ (1/2:ℝ)^i) (Nat.zero_le k) h0
    have hle := Finset.single_le_sum hu (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hle.trans (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k))) (by positivity))
    dsimp only [u]
    rw [if_pos hjt]
    have hlow : (2:ℝ)^k / (2 * (2:ℝ)^j) ≤ 1 + (2:ℝ)^k * t := by
      rcases hj.eq_or_lt with he|hlt
      · rw [he]
        refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [div_le_iff₀ (by positivity)]
        linarith [show 0 < (2:ℝ)^k by positivity]
      · have ha : ¬ t ≤ (1/2:ℝ)^(j+1) := Nat.findGreatest_is_greatest
          (P := fun i => t ≤ (1/2:ℝ)^i) (show j < j+1 by omega) hlt
        rw [one_div,inv_pow,pow_succ, mul_comm] at ha
        rw [div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left (le_of_not_ge ha) (by positivity)).trans
          (le_add_of_nonneg_left zero_le_one)
    have h1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow 3) hx).trans h
    rw [hf] at h1
    rw [show (4:ℝ)^j = ((2:ℝ)^j)^2 by rw [← pow_mul, Nat.mul_comm,pow_mul]; norm_num,
      one_div,inv_pow,pow_sub₀ _ (by norm_num) hj]
    field_simp at h1 ⊢
    linarith
  · have h1 : 1 < t := by simpa using h0
    have hlow : (2:ℝ)^k ≤ 1 + (2:ℝ)^k * t := by nlinarith [show 0 < (2:ℝ)^k by positivity]
    have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlow 3) hx).trans h
    rw [hf] at h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg hu)) (by positivity))
    rw [one_div,inv_pow]
    field_simp at h2 ⊢
    linarith

lemma ball_domination (p : ℝ × ℝ) (C : ℝ) (k : ℕ) (K : ℝ × ℝ → ℂ)
    (g : ℝ × ℝ → ℂ)
    (hg : Integrable g sphereMeasure)
    (hgk : Integrable (fun y => g y * K y) sphereMeasure)
    (hK : ∀ y ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)), ‖K y‖ ≤ C *
        ((1/2:ℝ)^k + ∑ j ∈ Finset.range (k+1), (1/2:ℝ)^(k-j) *
          (if dist y p ≤ (1/2:ℝ)^j then (4:ℝ)^j else 0))) :
    ‖∫ y, g y * K y ∂sphereMeasure‖ ≤ C *
      ((1/2:ℝ)^k * (∫ y, ‖g y‖ ∂sphereMeasure) +
        ∑ j ∈ Finset.range (k+1), (1/2:ℝ)^(k-j) * ((4:ℝ)^j *
          ∫ y in Metric.closedBall p ((1/2:ℝ)^j), ‖g y‖ ∂sphereMeasure)) := by
  classical
  let F := fun j : ℕ => (Metric.closedBall p ((1/2:ℝ)^j)).indicator (fun y => ‖g y‖)
  have hF (j : ℕ) : Integrable (fun y => (1/2:ℝ)^(k-j) * (4^j * F j y)) sphereMeasure :=
    ((hg.norm.indicator measurableSet_closedBall).const_mul _).const_mul _
  let S := Finset.range (k+1)
  have hI := integrable_finsetSum S (fun j _ => hF j)
  have hi := ((hg.norm.const_mul ((1/2:ℝ)^k)).add hI).const_mul C
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hgk.norm hi ?_).trans_eq ?_)
  · filter_upwards [chart_ae] with y hy
    rw [norm_mul, mul_comm]
    refine (mul_le_mul_of_nonneg_right (hK y hy) (norm_nonneg _)).trans_eq ?_
    rw [mul_assoc, add_mul, Finset.sum_mul]
    apply congrArg (C * ·)
    apply congrArg (((1/2:ℝ)^k * ‖g y‖) + ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [F, Set.indicator_apply, Metric.mem_closedBall, mul_assoc]
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hg.norm.const_mul _) hI, integral_const_mul,
      integral_finsetSum S (fun j _ => hF j)]
    apply congrArg (C * ·)
    refine congrArg (fun z : ℝ => ((1/2:ℝ)^k * ∫ y, ‖g y‖ ∂sphereMeasure) + z) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul]
    dsimp only [F]
    rw [integral_indicator measurableSet_closedBall]

-- Pairing the actual finite kernel gives the specified coefficients.
lemma kernel_eq (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 sphereMeasure) (p : ℝ × ℝ) (n : ℕ) :
    Integrable (fun y => f y * (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p)) sphereMeasure ∧
    (∫ y, f y * (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p) ∂sphereMeasure) =
      partialSum f n p := by
  have hi (l : ℕ) (m : ℤ) :
      Integrable (fun y => f y * conj (Y l m y) * Y l m p) sphereMeasure :=
    (hf.integrable_mul (harm_mem l m).star).mul_const _
  have hu (l : ℕ) := integrable_finsetSum (Finset.Icc (-(l : ℤ)) l) (fun m _ => hi l m)
  simp only [Finset.mul_sum, ← mul_assoc]
  refine ⟨integrable_finsetSum _ (fun l _ => hu l), ?_⟩
  rw [integral_finsetSum _ (fun l _ => hu l)]
  apply Finset.sum_congr rfl
  intro l _
  rw [integral_finsetSum _ (fun m _ => hi l m)]
  exact Finset.sum_congr rfl fun m _ => integral_mul_const _ _

lemma kernel_avg (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 sphereMeasure)
    (p : ℝ × ℝ) (k : ℕ) (w : ℕ → ℝ) :
    Integrable (fun y => f y * (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p))) sphereMeasure ∧
    (∫ y, f y * (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p)) ∂sphereMeasure) =
      ∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) * partialSum f n p := by
  let K := fun (n : ℕ) (y : ℝ × ℝ) => (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p)
  let s := Finset.Ico (2^k : ℕ) (2^(k+1))
  have h (y : ℝ × ℝ) : f y * ∑ n ∈ s, (w n : ℂ) * K n y =
      ∑ n ∈ s, (w n : ℂ) * (f y * K n y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _
  have hi (n : ℕ) : Integrable (fun y => (w n : ℂ) * (f y * K n y)) sphereMeasure :=
    (kernel_eq f hf p n).1.const_mul _
  change Integrable (fun y => f y * ∑ n ∈ s, (w n : ℂ) * K n y) sphereMeasure ∧
    (∫ y, f y * ∑ n ∈ s, (w n : ℂ) * K n y ∂sphereMeasure) = _
  simp_rw [h]
  refine ⟨integrable_finsetSum _ (fun n _ => hi n), ?_⟩
  rw [integral_finsetSum _ (fun n _ => hi n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul]
  exact congrArg _ (kernel_eq f hf p n).2

-- Reproduction of the constant harmonic fixes the mass of the kernel.
lemma kernel_mass (ho : ∀ i j : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l),
    coeff (Y j.1 j.2) i.1 i.2 = if i = j then 1 else 0) (p : ℝ × ℝ) (k : ℕ) (w : ℕ → ℝ)
    (hw : (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w n) = 1) :
    (∫ y, (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p)) ∂sphereMeasure) = 1 := by
  let z : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l) := ⟨0,⟨0,by simp⟩⟩
  have hc (n : ℕ) : partialSum (Y 0 0) n p = Y 0 0 p := by
    unfold partialSum
    rw [Finset.sum_eq_single_of_mem (0:ℕ) (by simp)]
    · have he : coeff (Y 0 0) 0 0 = 1 := by
        have h := ho z z
        rw [if_pos rfl] at h
        exact h
      simp [he]
    · intro l _ hl
      refine Finset.sum_eq_zero fun m hm => ?_
      have he : coeff (Y 0 0) l m = 0 := by
        have h := ho ⟨l,⟨m,hm⟩⟩ z
        rw [if_neg (fun h' => hl (congrArg Sigma.fst h'))] at h
        exact h
      rw [he,zero_mul]
  let b : ℂ := Real.sqrt (1 / (4 * Real.pi))
  have he (x : ℝ × ℝ) : Y 0 0 x = b := by simp [Y,legendreDeriv,b]
  have hb : b ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  have ha := (kernel_avg (Y 0 0) (harm_mem 0 0) p k w).2
  simp_rw [hc, he] at ha
  rw [integral_const_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one,
    one_mul] at ha
  exact mul_left_cancel₀ hb (ha.trans (mul_one _).symm)

lemma weighted_error (ho : ∀ i j : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l),
    coeff (Y j.1 j.2) i.1 i.2 = if i = j then 1 else 0) (f : ℝ × ℝ → ℂ)
    (hf : MemLp f 2 sphereMeasure) (p : ℝ × ℝ) (k : ℕ) (w : ℕ → ℝ)
    (hw : (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w n) = 1)
    (C : ℝ) (hK : ∀ y ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
        ‖(∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p))‖ ≤ C *
        ((1/2:ℝ)^k + ∑ j ∈ Finset.range (k+1), (1/2:ℝ)^(k-j) *
          (if dist y p ≤ (1/2:ℝ)^j then (4:ℝ)^j else 0))) :
    ‖(∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) * partialSum f n p) - f p‖ ≤ C *
      ((1/2:ℝ)^k * (∫ y, ‖f y - f p‖ ∂sphereMeasure) +
        ∑ j ∈ Finset.range (k+1), (1/2:ℝ)^(k-j) * ((4:ℝ)^j *
          ∫ y in Metric.closedBall p ((1/2:ℝ)^j), ‖f y - f p‖ ∂sphereMeasure)) := by
  let := chart_finite
  let K := fun y : ℝ × ℝ => (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p))
  obtain ⟨hi,he⟩ := kernel_avg f hf p k w
  have hc : Integrable (fun y => f p * K y) sphereMeasure :=
    (kernel_avg (fun _ => f p) (memLp_const _) p k w).1
  have hi' : Integrable (fun y => (f y - f p) * K y) sphereMeasure := by
    simp_rw [sub_mul]
    exact hi.sub hc
  have hv := ball_domination p C k K (fun y => f y - f p)
    ((hf.integrable (by norm_num)).sub (integrable_const _)) hi' hK
  simp_rw [sub_mul] at hv
  rw [integral_sub hi hc, he, integral_const_mul, show (∫ y, K y ∂sphereMeasure) = 1
    from kernel_mass ho p k w hw, mul_one] at hv
  exact hv

lemma smooth_means (ho : ∀ i j : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l),
    coeff (Y j.1 j.2) i.1 i.2 = if i = j then 1 else 0)
    (hh : ∀ p ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)), ∃ C : ℝ, 0 < C ∧
    ∀ k : ℕ, ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
      (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w n) = 1 ∧
      ∀ y ∈ (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
        ‖(∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), (w n : ℂ) *
          (∑ l ∈ Finset.range (n+1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
            conj (Y l m y) * Y l m p))‖ * (1 + (2:ℝ)^k * dist y p)^3 ≤ C * (4:ℝ)^k) :
    ∀ f : ℝ × ℝ → ℂ, MemLp f 2 sphereMeasure →
    ∀ᵐ p ∂sphereMeasure, ∃ w : ℕ → ℕ → ℝ,
      (∀ k n, 0 ≤ w k n) ∧
      (∀ k, (∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)), w k n) = 1) ∧
      Tendsto (fun k : ℕ => ∑ n ∈ Finset.Ico (2^k : ℕ) (2^(k+1)),
        (w k n : ℂ) * partialSum f n p) atTop (𝓝 (f p)) := by
  intro f hf
  filter_upwards [chart_ae, scaled_differentiation f hf] with p hp hd
  obtain ⟨C,hC,h⟩ := hh p hp
  choose w hw htot hh' using h
  refine ⟨w,hw,htot,?_⟩
  have hs := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (∫ y, ‖f y - f p‖ ∂sphereMeasure)).add (geo_decay _ hd)
  have hu := hs.const_mul (8*C)
  rw [zero_mul,zero_add,mul_zero] at hu
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hu ε hε
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have he := hN k hk
  rw [dist_zero_right,Real.norm_eq_abs] at he
  refine (weighted_error ho f hf p k (w k) (htot k) (8*C) ?_).trans_lt (lt_of_abs_lt he)
  exact fun y hy => majorize_decay k _ _ C (norm_nonneg _) dist_nonneg hC (hh' k y hy)

-- Orthogonality for the prescribed Rodrigues convention. The boundary
-- terms vanish because the total orders of the endpoint zeros suffice.
open Polynomial
lemma poly_step (p q : Polynomial ℝ) :
    (∫ x in (-1:ℝ)..1, (derivative p).eval x * q.eval x) =
      p.eval 1 * q.eval 1 - p.eval (-1) * q.eval (-1) -
        ∫ x in (-1:ℝ)..1, p.eval x * (derivative q).eval x := by
  simpa only [mul_comm] using intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (-1:ℝ)) (b := 1) q.continuous.continuousOn p.continuous.continuousOn
    (fun x _ => q.hasDerivAt x) (fun x _ => p.hasDerivAt x)
    ((derivative q).continuous.intervalIntegrable _ _)
    ((derivative p).continuous.intervalIntegrable _ _)

lemma repeat_step (p q : Polynomial ℝ) (n : ℕ)
    (h : ∀ i j, i + j + 1 = n → ∀ x : ℝ, x^2 = 1 →
      (derivative^[i] p).eval x * (derivative^[j] q).eval x = 0) :
    (∫ x in (-1:ℝ)..1, (derivative^[n] p).eval x * q.eval x) =
      (-1 : ℝ)^n * ∫ x in (-1:ℝ)..1, p.eval x * (derivative^[n] q).eval x := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    have h0 (x : ℝ) (hx : x^2 = 1) := h n 0 (by omega) x hx
    simp only [Function.iterate_zero_apply] at h0
    have h1 := ih (derivative q) (fun i j hij => h i (j+1) (by omega))
    rw [Function.iterate_succ_apply', poly_step,
      h0 1 (by norm_num), h0 (-1) (by norm_num), h1, Function.iterate_succ_apply, pow_succ]
    ring

lemma jet_zero (p q : Polynomial ℝ) (a : ℝ) (ha : p.eval a = 0)
    (l i : ℕ) (hi : i < l) : (derivative^[i] (p^l * q)).eval a = 0 := by
  induction i generalizing l q with
  | zero =>
    simp [ha,zero_pow (by omega : l ≠ 0)]
  | succ i ih =>
    cases l with
    | zero => omega
    | succ l =>
      have he : derivative (p^(l+1) * q) =
          p^l * (C ((↑(l+1 : ℕ)) : ℝ) * derivative p * q + p * derivative q) := by
        rw [derivative_mul, derivative_pow, Nat.add_sub_cancel, pow_succ]
        ring
      rw [Function.iterate_succ_apply, he]
      exact ih _ l (by omega)

-- Compute the top derivative after shifting derivatives off the higher degree.
lemma rod_data (n : ℕ) :
    (((X^2-1 : Polynomial ℝ)^n).natDegree = 2*n) ∧
    ((X^2-1 : Polynomial ℝ)^n).leadingCoeff = 1 := by
  rw [natDegree_pow, leadingCoeff_pow, ← map_one (C : ℝ →+* Polynomial ℝ),
    natDegree_X_pow_sub_C, leadingCoeff_X_pow_sub_C (by decide), one_pow]
  exact ⟨Nat.mul_comm _ _,rfl⟩

lemma rod_deg (n k : ℕ) (hk : k ≤ n) :
    let R := (X^2-1 : Polynomial ℝ)^k * derivative^[n+k] ((X^2-1 : Polynomial ℝ)^n)
    R.natDegree = n+k ∧ R.leadingCoeff = ((2*n).descFactorial (n+k) : ℝ) := by
  let p := (X^2-1 : Polynomial ℝ)^n
  let q := derivative^[n+k] p
  have hc : q.coeff (n-k) = ((2*n).descFactorial (n+k) : ℝ) := by
    rw [show q = derivative^[n+k] p from rfl, coeff_iterate_derivative, show n-k+(n+k)=2*n by omega,
      ← (show p.natDegree = 2*n from (rod_data n).1), coeff_natDegree,
      show p.leadingCoeff = 1 from (rod_data n).2, (rod_data n).1, nsmul_eq_mul,mul_one]
  have hp : (0:ℝ) < ((2*n).descFactorial (n+k) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show n+k ≤ 2*n by omega))
  have hqn : q.natDegree = n-k := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_iterate_derivative p (n+k)).trans ?_) ?_
    · rw [show p.natDegree = 2*n from (rod_data n).1]
      omega
    · exact hc.trans_ne hp.ne'
  have hq : q ≠ 0 := by
    intro hz
    rw [hz,coeff_zero] at hc
    exact hp.ne hc
  have hr : (X^2-1 : Polynomial ℝ)^k ≠ 0 := by
    intro hz
    have h := (rod_data k).2
    rw [hz,leadingCoeff_zero] at h
    exact zero_ne_one h
  dsimp only
  change ((_ * q).natDegree = _ ∧ (_ * q).leadingCoeff = _)
  rw [natDegree_mul hr hq, (rod_data k).1, hqn, leadingCoeff_mul, (rod_data k).2, one_mul]
  have hl : q.coeff q.natDegree = q.leadingCoeff := coeff_natDegree
  rw [hqn,hc] at hl
  exact ⟨by omega, hl.symm⟩

-- Integrating the derivative of X times the next power gives a recurrence.
lemma moment_rec (n : ℕ) :
    ((2:ℝ)*n+3) * (∫ x in (-1:ℝ)..1, (x^2-1)^(n+1)) +
    (2*n+2) * (∫ x in (-1:ℝ)..1, (x^2-1)^n) = 0 := by
  let p := (X : Polynomial ℝ) * (X^2 - 1)^(n+1)
  have hd (x : ℝ) : (derivative p).eval x =
      (2*n+3) * (x^2-1)^(n+1) + (2*n+2) * (x^2-1)^n := by
    simp only [p, derivative_mul, derivative_X, derivative_pow, derivative_sub, derivative_one,
      eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_zero, eval_C,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    norm_num
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _ => p.hasDerivAt x) ((derivative p).continuous.intervalIntegrable _ _)
  simp_rw [hd] at h
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simpa [p] using h

lemma moment_eval (n : ℕ) :
    (-1:ℝ)^n * ((2*n+1).factorial : ℝ) * (∫ x in (-1:ℝ)..1, (x^2-1)^n) =
      2 * ((2:ℝ)^n * (n.factorial : ℝ))^2 := by
  induction n with
  | zero => norm_num [intervalIntegral.integral_const]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, Nat.factorial_succ (2*n+1+1),
        Nat.factorial_succ (2*n+1), Nat.factorial_succ n, pow_succ, pow_succ]
    push_cast
    have hr := moment_rec n
    linear_combination
      4*((n:ℝ)+1)^2 * ih -
      (-1:ℝ)^n * ((2*n+1).factorial : ℝ) * (2*n+2) * hr

lemma top_part (p : Polynomial ℝ) (n : ℕ) (h : p.natDegree = n) :
    derivative^[n] p = C ((n.factorial : ℝ) * p.leadingCoeff) := by
  have he : (derivative^[n] p).natDegree = 0 := Nat.eq_zero_of_le_zero
    ((natDegree_iterate_derivative p n).trans (by omega))
  have hc : p.coeff n = p.leadingCoeff := h ▸ coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero he, coeff_iterate_derivative,zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, hc]

lemma legendre_inner_le (l n k : ℕ) (hn : n ≤ l) (hk : k ≤ n) :
    (∫ x in (-1:ℝ)..1, (1-x^2)^k * (legendreDeriv l k).eval x * (legendreDeriv n k).eval x) =
    if l = n then 2 / (2*(l:ℝ)+1) * ((l+k).factorial / ((l-k).factorial : ℝ)) else 0 := by
  let P := (X^2 - 1 : Polynomial ℝ)
  let Q := P^k * derivative^[n+k] (P^n)
  have hj : ∀ i j, i+j+1 = l+k → ∀ x : ℝ, x^2 = 1 →
      (derivative^[i] (P^l)).eval x * (derivative^[j] Q).eval x = 0 := by
    intro i j hij x hx
    have hp : P.eval x = 0 := by simp [P,hx]
    rcases lt_or_ge i l with h | h
    · have hz := jet_zero P 1 x hp l i h
      rw [mul_one] at hz
      rw [hz,zero_mul]
    · exact mul_eq_zero_of_right _ (jet_zero P _ x hp k j (by omega))
  have hstep := repeat_step (P^l) Q (l+k) hj
  let a := fun l : ℕ => 1 / ((2:ℝ)^l * l.factorial)
  have hfun (x : ℝ) : (1-x^2)^k * (legendreDeriv l k).eval x * (legendreDeriv n k).eval x =
      ((-1:ℝ)^k * a l * a n) * ((derivative^[l+k] (P^l)).eval x * Q.eval x) := by
    have h : 1-x^2 = (-1:ℝ)*(x^2-1) := by ring
    rw [h, mul_pow]
    simp only [legendreDeriv, Q, P, a, eval_mul, eval_C,eval_pow,eval_sub,eval_X,eval_one]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul, hstep]
  obtain ⟨hq,hlc⟩ := rod_deg n k hk
  change Q.natDegree = n+k at hq
  change Q.leadingCoeff = _ at hlc
  split
  · next h =>
      subst l
      rw [top_part Q _ hq, hlc]
      simp only [eval_C, P, eval_pow, eval_sub, eval_X, eval_one]
      rw [intervalIntegral.integral_mul_const, pow_add]
      have hf : ((n-k).factorial : ℝ) * ((2*n).descFactorial (n+k) : ℝ) =
          ((2*n).factorial : ℝ) := by
        have ht := Nat.factorial_mul_descFactorial (show n+k ≤ 2*n by omega)
        rw [show 2*n-(n+k) = n-k by omega] at ht
        exact_mod_cast ht
      have hr := moment_eval n
      rw [Nat.factorial_succ (2*n)] at hr
      push_cast at hr
      have hnz : ((n-k).factorial : ℝ) ≠ 0 := by positivity
      have hs : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
      rw [show ((2*n).descFactorial (n+k) : ℝ) =
        ((2*n).factorial : ℝ) / (n-k).factorial from (eq_div_iff hnz).mpr ((mul_comm _ _).trans hf)]
      dsimp only [a]
      field_simp
      linear_combination ((-1:ℝ)^k * (-1:ℝ)^k) * hr + (2 * ((2:ℝ)^n * n.factorial)^2) * hs
  · next h =>
      have hz : derivative^[l+k] Q = 0 := iterate_derivative_eq_zero (by omega)
      simp [hz]

lemma legendre_inner (l n k : ℕ) (hl : k ≤ l) (hn : k ≤ n) :
    (∫ x in (-1:ℝ)..1, (1-x^2)^k * (legendreDeriv l k).eval x * (legendreDeriv n k).eval x) =
    if l = n then 2 / (2*(l:ℝ)+1) * ((l+k).factorial / ((l-k).factorial : ℝ)) else 0 := by
  rcases le_or_gt n l with h|h
  · exact legendre_inner_le _ _ _ h hn
  · have he (x : ℝ) : (1-x^2)^k * (legendreDeriv l k).eval x * (legendreDeriv n k).eval x =
        (1-x^2)^k * (legendreDeriv n k).eval x * (legendreDeriv l k).eval x := by ring
    simp_rw [he]
    rw [legendre_inner_le n l k h.le hl, if_neg h.ne', if_neg h.ne]

-- Separate the angular integrals, including negative orders and the zero mode.
lemma azim (m : ℤ) :
    (∫ x in (0:ℝ)..(2*Real.pi), Complex.exp (Complex.I * m * x)) =
      if m = 0 then ((2*Real.pi:ℝ) : ℂ) else 0 := by
  split
  · next h =>
      subst m
      simp [intervalIntegral.integral_const, Complex.real_smul]
  · next h =>
      let c := Complex.I * m
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (c * t))
          (Complex.exp (c*x) * c) x := by
        simpa using (((hasDerivAt_id' x).ofReal_comp).const_mul c).cexp
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 2*Real.pi)
        (fun x _ => hd x) (by apply Continuous.intervalIntegrable; fun_prop)
      have hx : c * ((↑(2*Real.pi : ℝ)) : ℂ) = (m:ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [intervalIntegral.integral_mul_const,hx,Complex.exp_int_mul_two_pi_mul_I] at hh
      simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr h))

lemma polar_subst (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in (0:ℝ)..Real.pi, g (Real.cos x) * Real.sin x) = ∫ y in (-1:ℝ)..1, g y := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := Real.pi)
    (fun x _ => Real.hasDerivAt_cos x) (by fun_prop) hg
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg, Real.cos_pi,
    Real.cos_zero] at h
  rw [intervalIntegral.integral_symm (-1:ℝ) 1] at h
  exact neg_injective h

lemma prod_integrate (g : ℝ → ℝ) (h : ℝ → ℂ) :
    (∫ p, (g p.1 : ℂ) * h p.2 ∂sphereMeasure) =
      ((∫ x in (0:ℝ)..Real.pi, g x * Real.sin x : ℝ) : ℂ) *
      ∫ y in (0:ℝ)..2*Real.pi, h y := by
  rw [sphereMeasure, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let s := Set.Ioo (0:ℝ) Real.pi
  let t := Set.Ioo (0:ℝ) (2*Real.pi)
  trans ∫ p, ((g p.1 * Real.sin p.1 : ℝ) : ℂ) * h p.2
    ∂(volume.restrict (s ×ˢ t))
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hs : 0 ≤ Real.sin p.1 :=
      Real.sin_nonneg_of_mem_Icc (Set.Ioo_subset_Icc_self hp.1)
    rw [ENNReal.toReal_ofReal hs, Complex.real_smul, Complex.ofReal_mul]
    ring
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul (fun x => ((g x * Real.sin x : ℝ) : ℂ)) h, integral_complex_ofReal,
        intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*Real.pi by positivity),
        integral_Ioc_eq_integral_Ioo]

lemma split_integral (l n : ℕ) (m j : ℤ) :
    OMA.S_mo_360147.coeff (Y l m) n j =
      ((∫ x in (0:ℝ)..Real.pi,
        (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        ((l - m.natAbs).factorial / ((l + m.natAbs).factorial : ℝ))) * Real.sin x ^ m.natAbs *
        (legendreDeriv l m.natAbs).eval (Real.cos x)) *
        (Real.sqrt ((2 * (n : ℝ) + 1) / (4 * Real.pi) *
        ((n - j.natAbs).factorial / ((n + j.natAbs).factorial : ℝ))) * Real.sin x ^ j.natAbs *
        (legendreDeriv n j.natAbs).eval (Real.cos x)) * Real.sin x : ℝ) : ℂ) *
      (if m-j = 0 then ((2*Real.pi:ℝ) : ℂ) else 0) := by
  let a := fun (l k : ℕ) (x : ℝ) => (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        ((l - k).factorial / ((l + k).factorial : ℝ))) * Real.sin x ^ k *
        (legendreDeriv l k).eval (Real.cos x))
  rw [OMA.S_mo_360147.coeff, ← azim, ← prod_integrate
    (fun x => a l m.natAbs x * a n j.natAbs x) (fun y => Complex.exp (Complex.I * (m-j : ℤ) * y))]
  apply integral_congr_ae
  filter_upwards with p
  change ((a l m.natAbs p.1 : ℂ) * _) * conj ((a n j.natAbs p.1 : ℂ) * _) = _
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.ofReal_mul (a l m.natAbs p.1) (a n j.natAbs p.1)]
  simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_sub]
  have he : Complex.I * ((m : ℂ) - j) * p.2 = Complex.I * m * p.2 + -Complex.I * j * p.2 := by ring
  rw [he, Complex.exp_add]
  ring

lemma polar_weight (l n k : ℕ) (hl : k ≤ l) (hn : k ≤ n) :
    (∫ x in (0:ℝ)..Real.pi, (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        ((l - k).factorial / ((l + k).factorial : ℝ))) * Real.sin x ^ k *
        (legendreDeriv l k).eval (Real.cos x)) *
      (Real.sqrt ((2 * (n : ℝ) + 1) / (4 * Real.pi) *
        ((n - k).factorial / ((n + k).factorial : ℝ))) * Real.sin x ^ k *
        (legendreDeriv n k).eval (Real.cos x)) * Real.sin x) * (2*Real.pi) =
      if l = n then 1 else 0 := by
  let a := fun l : ℕ => Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        ((l - k).factorial / ((l + k).factorial : ℝ)))
  let g := fun x : ℝ => (1-x^2)^k * (legendreDeriv l k).eval x * (legendreDeriv n k).eval x
  have hg : Continuous g := by unfold g; fun_prop
  have he (x : ℝ) :
      (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        ((l - k).factorial / ((l + k).factorial : ℝ))) * Real.sin x ^ k *
        (legendreDeriv l k).eval (Real.cos x)) *
      (Real.sqrt ((2 * (n : ℝ) + 1) / (4 * Real.pi) *
        ((n - k).factorial / ((n + k).factorial : ℝ))) * Real.sin x ^ k *
        (legendreDeriv n k).eval (Real.cos x)) * Real.sin x =
      (a l * a n) * (g (Real.cos x) * Real.sin x) := by
    have hs : 1 - Real.cos x ^ 2 = Real.sin x * Real.sin x := by
      nlinarith [Real.sin_sq_add_cos_sq x]
    dsimp only [g,a]
    rw [hs,mul_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, polar_subst g hg]
  unfold g
  rw [legendre_inner l n k hl hn]
  split
  · next h =>
      subst n
      rw [← sq]
      dsimp only [a]
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      norm_num
  · ring

lemma harm_orth : ∀ i j : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l),
    OMA.S_mo_360147.coeff (Y j.1 j.2) i.1 i.2 = if i = j then 1 else 0 := by
  rintro ⟨n,⟨j,hj⟩⟩ ⟨l,⟨m,hm⟩⟩
  simp only [split_integral]
  obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
  obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hm
  by_cases h : m = j
  · subst j
    rw [if_pos (sub_self m), ← Complex.ofReal_mul, polar_weight _ _ _ (by omega) (by omega)]
    by_cases hl : l = n
    · subst n
      simp
    · have he : (⟨n,⟨m,hj⟩⟩ : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l)) ≠ ⟨l,⟨m,hm⟩⟩ :=
        fun h' => hl (congrArg Sigma.fst h').symm
      rw [if_neg hl, if_neg he, Complex.ofReal_zero]
  · have he : (⟨n,⟨j,hj⟩⟩ : Σ l : ℕ, ↥(Finset.Icc (-(l : ℤ)) l)) ≠ ⟨l,⟨m,hm⟩⟩ :=
      fun h' => h (congrArg (fun v => v.snd.val) h').symm
    rw [if_neg (sub_ne_zero.mpr h), if_neg he, mul_zero]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_360147.main := by
  intro h₁ h₂ h₃
  exact via_nests harm_orth (band_transfer harm_orth (join_grids h₁ h₂))
    (smooth_means harm_orth (kernel_chart h₃))

end OMA.R_mo_360147_R1
