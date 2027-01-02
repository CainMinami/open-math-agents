import OMAStatements.S_arxiv_1905_08515_c2
import Mathlib

/-!
Proof for the one-dimensional multiscale estimator with bounded noise. Upper bound: on a dyadic interval a function is within its variation
of its mean; choosing the level `2^j` near `(L/γ)^(2/(2β+3))` balances the two terms. Lower bound: a sine wave at that level.
-/

namespace TVRate

open OMA.S_arxiv_1905_08515_c2 Set MeasureTheory

lemma bv_int {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hv : eVariationOn h (Icc a b) ≠ ⊤) : IntervalIntegrable h volume a b := by
  obtain ⟨p, q, hp, hq, rfl⟩ := (BoundedVariationOn.locallyBoundedVariationOn hv).exists_monotoneOn_sub_monotoneOn
  rw [← uIcc_of_le hab] at hp hq
  exact hp.intervalIntegrable.sub hq.intervalIntegrable

/-- On an interval, `∫ |h|` is at most `|∫ h|` plus length times variation. -/
lemma cell {h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hv : eVariationOn h (Icc a b) ≠ ⊤) :
    ∫ t in a..b, |h t| ≤ |∫ t in a..b, h t| + (b - a) * (eVariationOn h (Icc a b)).toReal := by
  have hi := bv_int hab.le hv
  have hba : 0 < b - a := sub_pos.2 hab
  have key : ∀ t ∈ Icc a b, |h t| ≤ |∫ s in a..b, h s| / (b - a) + (eVariationOn h (Icc a b)).toReal := by
    intro t ht
    have h1 : ∫ s in a..b, (h t - h s) = (b - a) * h t - ∫ s in a..b, h s := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi]; simp
    have h2 : ‖∫ s in a..b, (h t - h s)‖ ≤ (eVariationOn h (Icc a b)).toReal * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        rw [uIoc_of_le hab.le] at hs
        exact BoundedVariationOn.dist_le hv ht ⟨hs.1.le, hs.2⟩
    rw [h1, abs_of_pos hba, Real.norm_eq_abs] at h2
    have h3 : (b - a) * |h t| ≤ |∫ s in a..b, h s| + (eVariationOn h (Icc a b)).toReal * (b - a) := by
      rw [← abs_of_pos hba, ← abs_mul, abs_of_pos hba]
      have := abs_sub_abs_le_abs_sub ((b - a) * h t) (∫ s in a..b, h s)
      linarith
    rw [div_add' _ _ _ hba.ne', le_div_iff₀ hba]; linarith
  have := intervalIntegral.integral_mono_on hab.le hi.abs intervalIntegrable_const key
  refine this.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp

lemma ev_sub (f g : ℝ → ℝ) (s : Set ℝ) : eVariationOn (fun t => g t - f t) s ≤ eVariationOn g s + eVariationOn f s := by
  refine iSup_le fun p => ?_
  calc ∑ i ∈ Finset.range p.1, edist (g (p.2.1 (i + 1)) - f (p.2.1 (i + 1))) (g (p.2.1 i) - f (p.2.1 i))
      ≤ ∑ i ∈ Finset.range p.1, (edist (g (p.2.1 (i + 1))) (g (p.2.1 i)) + edist (f (p.2.1 (i + 1))) (f (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => by
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [Real.dist_eq]
          have := abs_sub (g (p.2.1 (i + 1)) - g (p.2.1 i)) (f (p.2.1 (i + 1)) - f (p.2.1 i))
          refine (le_of_eq ?_).trans this; congr 1; ring
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add (eVariationOn.sum_le p.2.2.1 p.2.2.2) (eVariationOn.sum_le p.2.2.1 p.2.2.2)

/-- The one-level estimate. -/
lemma level {h : ℝ → ℝ} {V B : ℝ} (hV : 0 ≤ V) (hv : eVariationOn h (Icc 0 1) ≤ ENNReal.ofReal V) (j : ℕ)
    (hB : ∀ k : ℕ, k < 2 ^ j → |∫ t in ((k : ℝ) / 2 ^ j)..(((k : ℝ) + 1) / 2 ^ j), h t| ≤ B) :
    ∫ t in (0 : ℝ)..1, |h t| ≤ 2 ^ j * B + V / 2 ^ j := by
  have hN : (0 : ℝ) < 2 ^ j := by positivity
  set I : ℕ → ℝ := fun k => (k : ℝ) / 2 ^ j with hI
  have hmono : Monotone I := fun a b hab => div_le_div_of_nonneg_right (by exact_mod_cast hab) hN.le
  have I0 : I 0 = 0 := by simp [hI]
  have I1 : I (2 ^ j) = 1 := by simp [hI]
  have Is : ∀ k, I (k + 1) = ((k : ℝ) + 1) / 2 ^ j := fun k => by simp [hI]
  have hfin : eVariationOn h (Icc 0 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have sub : ∀ k : ℕ, k < 2 ^ j → Icc (I k) (I (k + 1)) ⊆ Icc 0 1 := fun k hk =>
    Icc_subset_Icc (I0 ▸ hmono (Nat.zero_le k)) (I1 ▸ hmono hk)
  have cf : ∀ k : ℕ, k < 2 ^ j → eVariationOn h (Icc (I k) (I (k + 1))) ≠ ⊤ := fun k hk =>
    ne_top_of_le_ne_top hfin (eVariationOn.mono _ (sub k hk))
  have lt : ∀ k, I k < I (k + 1) := fun k => by rw [Is]; exact div_lt_div_of_pos_right (by linarith) hN
  have len : ∀ k, I (k + 1) - I k = 1 / 2 ^ j := fun k => by rw [Is]; simp only [hI]; ring
  have s1 := intervalIntegral.sum_integral_adjacent_intervals (f := fun t => |h t|) (μ := volume) (a := I) (n := 2 ^ j)
    fun k hk => (bv_int (lt k).le (cf k hk)).abs
  rw [I0, I1] at s1
  have s2 := eVariationOn.sum' h hmono (n := 2 ^ j)
  rw [I0, I1] at s2
  have s3 : ∑ k ∈ Finset.range (2 ^ j), (eVariationOn h (Icc (I k) (I (k + 1)))).toReal ≤ V := by
    rw [← ENNReal.toReal_sum fun k hk => cf k (Finset.mem_range.1 hk), s2]
    exact ENNReal.toReal_le_of_le_ofReal hV hv
  rw [← s1]
  calc ∑ k ∈ Finset.range (2 ^ j), ∫ t in I k..I (k + 1), |h t|
      ≤ ∑ k ∈ Finset.range (2 ^ j), (B + 1 / 2 ^ j * (eVariationOn h (Icc (I k) (I (k + 1)))).toReal) := by
        refine Finset.sum_le_sum fun k hk => (cell (lt k) (cf k (Finset.mem_range.1 hk))).trans ?_
        rw [len]
        have := hB k (Finset.mem_range.1 hk)
        rw [← Is] at this
        linarith
    _ = 2 ^ j * B + 1 / 2 ^ j * ∑ k ∈ Finset.range (2 ^ j), (eVariationOn h (Icc (I k) (I (k + 1)))).toReal := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left s3 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ j)
        have e : V / 2 ^ j = 1 / 2 ^ j * V := by ring
        rw [e]; linarith

/-- The balancing scale `x = (L/γ)^(2/(2β+3))` and its dyadic neighbour. -/
lemma scale {β L γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hL : γ ≤ L) : ∃ x : ℝ, x = (L / γ) ^ (2 / (2 * β + 3)) ∧ 1 ≤ x ∧
    rate β L γ = L / x ∧ γ * x ^ (β + 1 / 2) = L / x ∧
    ∃ j : ℕ, x ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * x ∧ ∀ J : ℕ, x ≤ 2 ^ J → j ≤ J := by
  have hL0 : 0 < L := hγ.trans_le hL
  have hb : 0 < 2 * β + 3 := by linarith
  have hq : 0 < L / γ := by positivity
  set x := (L / γ) ^ (2 / (2 * β + 3)) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hq _
  have hx1 : 1 ≤ x := Real.one_le_rpow ((one_le_div hγ).2 hL) (by positivity)
  have e1 : rate β L γ = L / x := by
    rw [rate, eq_div_iff hx0.ne', hx, Real.div_rpow hL0.le hγ.le]
    have g0 := (Real.rpow_pos_of_pos hγ (2 / (2 * β + 3))).ne'
    field_simp
    rw [← Real.rpow_add hL0]
    have : (2 * β + 1) / (2 * β + 3) + 2 / (2 * β + 3) = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  have e2 : γ * x ^ (β + 1 / 2) = L / x := by
    rw [eq_div_iff hx0.ne', mul_assoc, ← Real.rpow_add_one hx0.ne', hx, ← Real.rpow_mul hq.le]
    have : 2 / (2 * β + 3) * (β + 1 / 2 + 1) = 1 := by field_simp; ring
    rw [this, Real.rpow_one]; field_simp
  have hex : ∃ j : ℕ, x ≤ 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt x (one_lt_two)
    exact ⟨j, hj.le⟩
  classical
  refine ⟨x, rfl, hx1, e1, e2, Nat.find hex, Nat.find_spec hex, ?_, fun J hJ => Nat.find_min' hex hJ⟩
  rcases h : Nat.find hex with _ | i
  · rw [pow_zero]; linarith
  · have := Nat.find_min hex (m := i) (by omega)
    push Not at this
    rw [pow_succ]; linarith

lemma upper {β L γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hL : γ ≤ L) (J : ℕ) (y : ℕ → ℕ → ℝ) (f g : ℝ → ℝ)
    (hJ : (L / γ) ^ (2 / (2 * β + 3)) ≤ 2 ^ J) (hf : eVariationOn f (Icc 0 1) ≤ ENNReal.ofReal L) (hy : Fits β γ J y f)
    (hg : IsTVEstimator β γ J y g) : ∫ t in (0 : ℝ)..1, |g t - f t| ≤ (2 ^ (β + 3 / 2) + 2) * rate β L γ := by
  have hL0 : 0 < L := hγ.trans_le hL
  obtain ⟨x, hx, hx1, e1, e2, j, j1, j2, j3⟩ := scale hβ hγ hL
  have hx0 : 0 < x := by linarith
  have hjJ := j3 J (hx ▸ hJ)
  have hgv := (hg.2 f hy).trans hf
  have hv : eVariationOn (fun t => g t - f t) (Icc 0 1) ≤ ENNReal.ofReal (2 * L) := by
    refine (ev_sub f g _).trans ((add_le_add hgv hf).trans ?_)
    rw [← ENNReal.ofReal_add hL0.le hL0.le, two_mul]
  have hN : (0 : ℝ) < 2 ^ j := by positivity
  have cellint : ∀ u : ℝ → ℝ, eVariationOn u (Icc 0 1) ≤ ENNReal.ofReal L → ∀ k : ℕ, k < 2 ^ j →
      IntervalIntegrable u volume ((k : ℝ) / 2 ^ j) (((k : ℝ) + 1) / 2 ^ j) := by
    intro u hu k hk
    have h1 : (k : ℝ) / 2 ^ j ≤ ((k : ℝ) + 1) / 2 ^ j := div_le_div_of_nonneg_right (by linarith) hN.le
    refine bv_int h1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((eVariationOn.mono _ (Icc_subset_Icc ?_ ?_)).trans hu))
    · positivity
    · rw [div_le_one hN]; exact_mod_cast hk
  have := level (h := fun t => g t - f t) (by linarith) hv j (B := 2 * (γ * ((2 : ℝ) ^ j) ^ (β - 1 / 2))) fun k hk => by
    rw [intervalIntegral.integral_sub (cellint g hgv k hk) (cellint f hf k hk)]
    have a := hg.1 j hjJ k hk
    have b := hy j hjJ k hk
    have c := abs_sub_le (∫ t in ((k : ℝ) / 2 ^ j)..(((k : ℝ) + 1) / 2 ^ j), g t) (y j k)
      (∫ t in ((k : ℝ) / 2 ^ j)..(((k : ℝ) + 1) / 2 ^ j), f t)
    rw [abs_sub_comm (y j k)] at c
    linarith
  refine this.trans ?_
  have t1 : (2 : ℝ) ^ j * (2 * (γ * ((2 : ℝ) ^ j) ^ (β - 1 / 2))) = 2 * (γ * ((2 : ℝ) ^ j) ^ (β + 1 / 2)) := by
    have : ((2 : ℝ) ^ j) ^ (β + 1 / 2) = ((2 : ℝ) ^ j) ^ (β - 1 / 2) * 2 ^ j := by
      rw [← Real.rpow_add_one hN.ne']; congr 1; ring
    rw [this]; ring
  have t2 : ((2 : ℝ) ^ j) ^ (β + 1 / 2) ≤ 2 ^ (β + 1 / 2) * x ^ (β + 1 / 2) := by
    rw [← Real.mul_rpow zero_le_two hx0.le]
    exact Real.rpow_le_rpow hN.le j2 (by linarith)
  have t3 : (2 : ℝ) ^ (β + 3 / 2) = 2 ^ (β + 1 / 2) * 2 := by
    rw [← Real.rpow_add_one two_ne_zero]; congr 1; ring
  have t4 : 2 * L / 2 ^ j ≤ 2 * (L / x) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_left (by linarith) hx0 j1
  rw [t1, e1, t3]
  have t5 := mul_le_mul_of_nonneg_left t2 hγ.le
  have t6 : γ * (2 ^ (β + 1 / 2) * x ^ (β + 1 / 2)) = 2 ^ (β + 1 / 2) * (L / x) := by rw [← e2]; ring
  rw [t6] at t5
  nlinarith

lemma lower {β L γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hL : γ ≤ L) :
    ∃ h : ℝ → ℝ, eVariationOn h (Icc 0 1) ≤ ENNReal.ofReal L ∧
      (∀ J, Fits β γ J (fun _ _ => 0) h ∧ Fits β γ J (fun _ _ => 0) (fun _ => 0)) ∧
      ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 1 →
        rate β L γ / (16 * Real.pi) ≤ max (∫ t in (0 : ℝ)..1, |g t - 0|) (∫ t in (0 : ℝ)..1, |g t - h t|) := by
  have hL0 : 0 < L := hγ.trans_le hL
  obtain ⟨x, hx, hx1, e1, e2, m, j1, j2, -⟩ := scale hβ hγ hL
  have hx0 : 0 < x := by linarith
  have hN : (0 : ℝ) < 2 ^ m := by positivity
  have hpi := Real.pi_pos
  set ω : ℝ := 2 ^ m * (2 * Real.pi) with hω
  have hω0 : 0 < ω := by positivity
  set a : ℝ := L / ω with ha
  have ha0 : 0 < a := by positivity
  have hc : Continuous fun t => a * Real.sin (ω * t) := by fun_prop
  have ax : a ≤ L / x := by
    refine div_le_div_of_nonneg_left hL0.le hx0 (j1.trans ?_)
    rw [hω]; nlinarith [Real.pi_gt_three]
  refine ⟨fun t => a * Real.sin (ω * t), ?_, fun J => ⟨fun j _ k _ => ?_, fun j _ k _ => ?_⟩, fun g hg => ?_⟩
  · have lip : LipschitzWith (Real.toNNReal L) fun t => a * Real.sin (ω * t) := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      rw [Real.coe_toNNReal _ hL0.le, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ha0]
      have h1 : |Real.sin (ω * s) - Real.sin (ω * t)| ≤ |ω * s - ω * t| := Real.abs_sin_sub_sin_le _ _
      rw [← mul_sub, abs_mul, abs_of_pos hω0] at h1
      calc a * |Real.sin (ω * s) - Real.sin (ω * t)| ≤ a * (ω * |s - t|) := mul_le_mul_of_nonneg_left h1 ha0.le
        _ = L * |s - t| := by rw [ha]; field_simp
    have := (lip.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := (id : ℝ → ℝ)) (s := Icc 0 1) fun _ _ => mem_univ _
    rw [eVariationOn_id_Icc] at this
    simpa [ENNReal.ofReal] using this
  · have hj0 : (0 : ℝ) < 2 ^ j := by positivity
    have rhs : 0 ≤ γ * ((2 : ℝ) ^ j) ^ (β - 1 / 2) := by positivity
    rw [sub_zero]
    rcases le_total j m with hjm | hjm
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjm
      have c1 : ∀ n : ℕ, Real.cos (ω * ((n : ℝ) / 2 ^ j)) = 1 := fun n => by
        have : ω * ((n : ℝ) / 2 ^ j) = ((n * 2 ^ i : ℕ) : ℝ) * (2 * Real.pi) := by
          rw [hω]; push_cast; field_simp; ring
        rw [this]; exact Real.cos_nat_mul_two_pi _
      have c2 := c1 (k + 1)
      rw [Nat.cast_add, Nat.cast_one] at c2
      have : ∫ t in ((k : ℝ) / 2 ^ j)..(((k : ℝ) + 1) / 2 ^ j), a * Real.sin (ω * t) = 0 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hω0.ne', integral_sin, c1, c2]
        simp
      rw [this, abs_zero]; exact rhs
    · have b1 : ‖∫ t in ((k : ℝ) / 2 ^ j)..(((k : ℝ) + 1) / 2 ^ j), a * Real.sin (ω * t)‖ ≤
          a * |((k : ℝ) + 1) / 2 ^ j - (k : ℝ) / 2 ^ j| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
          exact mul_le_of_le_one_right ha0.le (Real.abs_sin_le_one _)
      have b2 : ((k : ℝ) + 1) / 2 ^ j - (k : ℝ) / 2 ^ j = 1 / 2 ^ j := by ring
      rw [b2, abs_of_pos (by positivity), Real.norm_eq_abs] at b1
      refine b1.trans ?_
      have b3 : x ≤ 2 ^ j := j1.trans (pow_le_pow_right₀ one_le_two hjm)
      have b4 : a ≤ γ * ((2 : ℝ) ^ j) ^ (β + 1 / 2) :=
        ax.trans (e2 ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le b3 (by linarith)) hγ.le)
      have b5 : ((2 : ℝ) ^ j) ^ (β + 1 / 2) = ((2 : ℝ) ^ j) ^ (β - 1 / 2) * 2 ^ j := by
        rw [← Real.rpow_add_one hj0.ne']; congr 1; ring
      rw [mul_one_div, div_le_iff₀ hj0, mul_assoc, ← b5]; exact b4
  · have : 0 ≤ γ * ((2 : ℝ) ^ j) ^ (β - 1 / 2) := by positivity
    simpa using this
  · have hi : IntervalIntegrable (fun t => a * Real.sin (ω * t)) volume 0 1 := hc.intervalIntegrable _ _
    have i1 : a / 2 ≤ ∫ t in (0 : ℝ)..1, |a * Real.sin (ω * t)| := by
      have s1 : ∫ t in (0 : ℝ)..1, a * Real.sin (ω * t) ^ 2 = a / 2 := by
        have s0 : Real.sin ω = 0 := by
          have := Real.sin_nat_mul_pi (2 ^ m * 2)
          rw [hω, ← this]; push_cast; ring_nf
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hω0.ne',
          integral_sin_sq, mul_zero, mul_one, s0]
        simp; field_simp
      rw [← s1]
      refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _) hi.abs fun t _ => ?_
      rw [abs_mul, abs_of_pos ha0]
      refine mul_le_mul_of_nonneg_left ?_ ha0.le
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sin (ω * t)), Real.abs_sin_le_one (ω * t)]
    have i2 : ∫ t in (0 : ℝ)..1, |a * Real.sin (ω * t)| ≤
        (∫ t in (0 : ℝ)..1, |g t - 0|) + ∫ t in (0 : ℝ)..1, |g t - a * Real.sin (ω * t)| := by
      have g1 : IntervalIntegrable (fun t => |g t - 0|) volume 0 1 := by simpa using hg.abs
      have g2 := (hg.sub hi).abs
      rw [← intervalIntegral.integral_add g1 g2]
      refine intervalIntegral.integral_mono_on zero_le_one hi.abs (g1.add g2) fun t _ => ?_
      have := abs_sub (g t) (g t - a * Real.sin (ω * t))
      rw [sub_sub_cancel] at this
      simpa using this
    have i3 : rate β L γ / (16 * Real.pi) ≤ a / 4 := by
      rw [e1, ha, div_div, div_div]
      refine div_le_div_of_nonneg_left hL0.le (by positivity) ?_
      rw [hω]; nlinarith
    rcases le_total (∫ t in (0 : ℝ)..1, |g t - 0|) (∫ t in (0 : ℝ)..1, |g t - a * Real.sin (ω * t)|) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

end TVRate

open TVRate in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515_c2.main :=
  fun _ _ _ hβ hγ hL => ⟨fun J y f g hJ hf hy hg => upper hβ hγ hL J y f g hJ hf hy hg, lower hβ hγ hL⟩
