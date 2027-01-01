import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1_H1_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H1.R1.H1.R1.H1.R1
-- Credit: @vince-gonzalez

/-!
# Real-analytic correlations at large times have continuous continuations

1. `remez`: a polynomial that is small on most of a segment is small at its end, by Lagrange
   interpolation at Chebyshev nodes moved into the good set.
2. `rate`: so a sequence of bounded holomorphic functions with a geometric rate on most of a segment has
   almost the same rate at its end.
3. `good_line`: if a closed set fills most of a ball, every point of the half ball is the end of a
   segment that runs mostly in the set.
4. `hartogs`: a function that is holomorphic in a disc of radius more than one for each real parameter
   and analytic in all variables near the centre is continuous in the parameter at the point one.
5. `complexify`: a real-analytic function of coordinates extends to complex coordinates.
6. `disc_mem`: every point of the ordered tube lies in a disc around a Euclidean configuration with
   time gaps as large as needed, and `ident` identifies the continuation near its centre.
-/


section
open Polynomial Finset MeasureTheory Set
namespace OMA.YMAnalytic

/-- Ordered points of a closed set that are at least as far apart as given numbers. -/
lemma spread (E : Set ℝ) (hE : IsClosed E) (hs : E ⊆ Icc 0 1) (m : ℝ) (hm0 : 0 ≤ m)
    (hm : ENNReal.ofReal m < volume E) :
    ∃ q : ℝ → ℝ, ∀ t ∈ Icc 0 m, q t ∈ E ∧ t ≤ q t ∧ ∀ s ∈ Icc 0 t, t - s ≤ q t - q s := by
  have hfin : ∀ x : ℝ, volume (E ∩ Iic x) ≠ ⊤ := fun x =>
    ((measure_mono (inter_subset_left.trans hs)).trans_lt (by simp)).ne
  let φ : ℝ → ℝ := fun x => (volume (E ∩ Iic x)).toReal
  have hlip : ∀ x y, x ≤ y → φ y ≤ φ x + (y - x) := fun x y hxy => by
    have h1 : E ∩ Iic y ⊆ (E ∩ Iic x) ∪ Ioc x y := fun z hz => by
      rcases le_or_gt z x with h | h
      · exact Or.inl ⟨hz.1, h⟩
      · exact Or.inr ⟨h, hz.2⟩
    have h2 := (measure_mono h1).trans (measure_union_le (μ := volume) _ _)
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin x, by simp⟩) h2
    rw [ENNReal.toReal_add (hfin x) (by simp), Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at h3
    exact h3
  have hmono : Monotone φ := fun x y h =>
    ENNReal.toReal_mono (hfin y) (measure_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 h)))
  have hc : Continuous φ := by
    refine (LipschitzWith.of_le_add (f := φ) fun x y => ?_).continuous
    rcases le_total x y with h | h
    · exact (hmono h).trans (le_add_of_nonneg_right dist_nonneg)
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]; exact hlip y x h
  have h0 : φ 0 = 0 := by
    have : volume (E ∩ Iic 0) = 0 :=
      measure_mono_null (t := {0}) (fun z hz => le_antisymm hz.2 (hs hz.1).1) (by simp)
    simp [φ, this]
  have h1 : m < φ 1 := by
    have h : E ∩ Iic 1 = E := Set.inter_eq_left.2 fun z hz => (hs hz).2
    have h2 := hfin 1
    simp only [φ, h] at h2 ⊢
    exact (ENNReal.ofReal_lt_iff_lt_toReal hm0 h2).1 hm
  let A : ℝ → Set ℝ := fun t => Icc 0 1 ∩ {x | φ x ≤ t}
  have hA : ∀ t, IsCompact (A t) := fun t => isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have key : ∀ t ∈ Icc 0 m, sSup (A t) ∈ E ∧ φ (sSup (A t)) = t ∧ 0 ≤ sSup (A t) := by
    intro t ht
    have hne : (A t).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [h0] using ht.1⟩
    have hx := (hA t).sSup_mem hne
    set x := sSup (A t) with hxdef
    have hmax : ∀ y, y ∈ A t → y ≤ x := fun y hy => le_csSup (hA t).bddAbove hy
    have hx1 : x < 1 := lt_of_le_of_ne hx.1.2 fun h => by
      have := hx.2; rw [h] at this; exact absurd (lt_of_lt_of_le h1 this) (not_lt.2 ht.2)
    have hxt : φ x = t := by
      refine le_antisymm hx.2 (not_lt.1 fun hlt => ?_)
      have hpos : 0 < min (t - φ x) (1 - x) := lt_min (by linarith) (by linarith)
      have h2 := hmax (x + min (t - φ x) (1 - x)) ⟨⟨by linarith [hx.1.1], by linarith [min_le_right (t - φ x) (1 - x)]⟩, by
        have := hlip x (x + min (t - φ x) (1 - x)) (by linarith)
        have h3 := min_le_left (t - φ x) (1 - x)
        show φ _ ≤ t
        linarith⟩
      linarith
    refine ⟨by_contra fun hxE => ?_, hxt, hx.1.1⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hE.isOpen_compl x hxE
    have hpos : 0 < min (ε / 2) (1 - x) := lt_min (by linarith) (by linarith)
    have h2 := hmax (x + min (ε / 2) (1 - x)) ⟨⟨by linarith [hx.1.1], by linarith [min_le_right (ε / 2) (1 - x)]⟩, by
      have h3 : E ∩ Iic (x + min (ε / 2) (1 - x)) = E ∩ Iic x := by
        refine Subset.antisymm (fun z hz => ⟨hz.1, ?_⟩) (inter_subset_inter_right _ (Iic_subset_Iic.2 (by linarith)))
        by_contra hzx
        have hzx' : x < z := not_le.1 hzx
        have hz2 : z ≤ x + min (ε / 2) (1 - x) := hz.2
        refine hball (show z ∈ Metric.ball x ε from ?_) hz.1
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [min_le_left (ε / 2) (1 - x)]
      show φ _ ≤ t
      simp only [φ, h3]
      exact hxt.le⟩
    linarith
  refine ⟨fun t => sSup (A t), fun t ht => ⟨(key t ht).1, ?_, fun s hs' => ?_⟩⟩
  · have h2 := hlip 0 _ (key t ht).2.2
    rw [(key t ht).2.1, h0] at h2
    linarith
  · have hsm : s ∈ Icc 0 m := ⟨hs'.1, hs'.2.trans ht.2⟩
    have e1 := (key t ht).2.1
    have e2 := (key s hsm).2.1
    rcases le_total (sSup (A s)) (sSup (A t)) with h | h
    · have := hlip _ _ h
      linarith
    · have h3 := hmono h
      have h4 : t = s := le_antisymm (by linarith) hs'.2
      subst h4; simp

open Chebyshev in
/-- Remez' inequality at the endpoint. -/
lemma remez (E : Set ℝ) (hE : IsClosed E) (hs : E ⊆ Icc 0 1) (m : ℝ) (hm0 : 0 < m)
    (hm : ENNReal.ofReal m < volume E) (th : ℝ) (hth0 : 0 ≤ th) (hth : Real.cosh th = 2 / m - 1)
    (p : ℂ[X]) (d : ℕ) (hp : p.degree ≤ d) (b : ℝ) (hb : ∀ x ∈ E, ‖p.eval (x : ℂ)‖ ≤ b) :
    ‖p.eval 1‖ ≤ b * Real.exp (d * th) := by
  classical
  obtain ⟨q, hq⟩ := spread E hE hs m hm0.le hm
  set y := Real.cosh th with hy
  let t : ℕ → ℝ := fun j => m * (1 + node d j) / 2
  have hn : ∀ j, node d j ∈ Icc (-1 : ℝ) 1 := fun j => node_mem_Icc
  have ht : ∀ j, t j ∈ Icc 0 m := fun j => by
    have := hn j
    constructor <;> simp only [t] <;> nlinarith [this.1, this.2]
  let x : ℕ → ℝ := fun j => q (t j)
  have hgap : ∀ i j, |t i - t j| ≤ |x i - x j| := fun i j => by
    rcases le_total (t j) (t i) with h | h
    · rw [abs_of_nonneg (by linarith)]
      exact ((hq _ (ht i)).2.2 _ ⟨(ht j).1, h⟩).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_sub_comm (x i), abs_of_nonneg (by linarith)]
      exact ((hq _ (ht j)).2.2 _ ⟨(ht i).1, h⟩).trans (le_abs_self _)
  have hinj : InjOn (node d) (range (d + 1) : Finset ℕ) := (strictAntiOn_node d).injOn
  have hne : ∀ i ∈ range (d + 1), ∀ j ∈ (range (d + 1)).erase i, node d i - node d j ≠ 0 := fun i hi j hj h =>
    (Finset.mem_erase.1 hj).1 (hinj (Finset.mem_coe.2 (Finset.mem_erase.1 hj).2) (Finset.mem_coe.2 hi) (sub_eq_zero.1 h).symm)
  have htt : ∀ i j, t i - t j = m / 2 * (node d i - node d j) := fun i j => by simp only [t]; ring
  have hxne : ∀ i ∈ range (d + 1), ∀ j ∈ (range (d + 1)).erase i, 0 < |x i - x j| := fun i hi j hj =>
    lt_of_lt_of_le (abs_pos.2 (by rw [htt]; exact mul_ne_zero (by positivity) (hne i hi j hj))) (hgap i j)
  have hxinj : InjOn (fun j => (x j : ℂ)) (range (d + 1) : Finset ℕ) := fun i hi j hj h => by
    by_contra hij
    have := hxne i (Finset.mem_coe.1 hi) j (Finset.mem_erase.2 ⟨fun h => hij h.symm, Finset.mem_coe.1 hj⟩)
    rw [Complex.ofReal_injective h] at this
    simp at this
  have hcard : ((range (d + 1)).card : WithBot ℕ) = ((d + 1 : ℕ) : WithBot ℕ) := by rw [Finset.card_range]
  have hbd : ∀ (F : Type) [Field F] (v : ℕ → F) (z : F) (i : ℕ),
      (Lagrange.basis (range (d + 1)) v i).eval z = ∏ j ∈ (range (d + 1)).erase i, (v i - v j)⁻¹ * (z - v j) := by
    intro F _ v z i
    rw [Lagrange.basis, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [Lagrange.basisDivisor]
  have hT : (T ℝ d).eval y = ∑ i ∈ range (d + 1), ∏ j ∈ (range (d + 1)).erase i, (y - node d j) / |node d i - node d j| := by
    have h1 : (T ℝ d).degree < (range (d + 1)).card := by
      rw [hcard]
      exact lt_of_le_of_lt (by simp) (Nat.cast_lt.2 (Nat.lt_succ_self d))
    conv_lhs => rw [Lagrange.eq_interpolate hinj h1]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Polynomial.eval_mul, Polynomial.eval_C, hbd, eval_T_real_node (Finset.mem_Iic.2 hid), Finset.prod_mul_distrib,
      Finset.prod_div_distrib, ← Finset.abs_prod, Finset.prod_inv_distrib]
    have h2 := zero_lt_prod_node_sub_node hid
    have h3 : |∏ j ∈ (range (d + 1)).erase i, (node d i - node d j)| = (-1) ^ i * ∏ j ∈ (range (d + 1)).erase i, (node d i - node d j) := by
      rw [← abs_of_pos h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [h3, div_eq_mul_inv, mul_inv, ← inv_pow, inv_neg_one]
    ring
  have hp1 : p.degree < (range (d + 1)).card := by
    rw [hcard]; exact lt_of_le_of_lt hp (Nat.cast_lt.2 (Nat.lt_succ_self d))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb _ (hq _ (ht 0)).1)
  have hmain : ‖p.eval 1‖ ≤ b * (T ℝ d).eval y := by
    conv_lhs => rw [Lagrange.eq_interpolate hxinj hp1]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, hT, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hbd, norm_prod]
    refine mul_le_mul (hb _ (hq _ (ht i)).1) (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hb0
    have e1 : ‖((x i : ℂ) - (x j : ℂ))⁻¹ * (1 - (x j : ℂ))‖ = |x i - x j|⁻¹ * |1 - x j| := by
      rw [norm_mul, norm_inv]
      congr 1
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [e1]
    have hx1 : x j ≤ 1 := (hs (hq _ (ht j)).1).2
    have hxt : t j ≤ x j := (hq _ (ht j)).2.1
    have e2 : 1 - t j = m / 2 * (y - node d j) := by
      rw [hth]; simp only [t]; field_simp; ring
    have e3 : |t i - t j| = m / 2 * |node d i - node d j| := by
      rw [htt, abs_mul, abs_of_pos (by positivity)]
    have hpos : 0 < |node d i - node d j| := abs_pos.2 (hne i hi j hj)
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - x j), inv_mul_eq_div]
    calc (1 - x j) / |x i - x j| ≤ (1 - t j) / |t i - t j| := by
          have : 0 < |t i - t j| := by rw [e3]; positivity
          exact div_le_div₀ (by linarith) (by linarith) this (hgap i j)
      _ = (y - node d j) / |node d i - node d j| := by
          rw [e2, e3, mul_div_mul_left _ _ (by positivity)]
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hb0)
  rw [hy, T_real_cosh, Real.cosh_eq]
  push_cast
  have h1 : Real.exp (-((d : ℝ) * th)) ≤ Real.exp (d * th) := Real.exp_le_exp.2 (by
    have : 0 ≤ (d : ℝ) * th := by positivity
    linarith)
  linarith

end OMA.YMAnalytic
end

section
open Polynomial Finset MeasureTheory Set Metric
namespace OMA.YMAnalytic

/-- A bounded holomorphic function that is small on most of a segment is small at its end. -/
lemma line_bound (E : Set ℝ) (hE : IsClosed E) (hs : E ⊆ Icc 0 1) (m : ℝ) (hm0 : 0 < m)
    (hm : ENNReal.ofReal m < volume E) (th : ℝ) (hth0 : 0 ≤ th) (hth : Real.cosh th = 2 / m - 1)
    (g : ℂ → ℂ) (A b : ℝ) (hg : DifferentiableOn ℂ g (ball 0 4)) (hA : ∀ s ∈ ball (0 : ℂ) 4, ‖g s‖ ≤ A)
    (hb : ∀ x ∈ E, ‖g (x : ℂ)‖ ≤ b) (d : ℕ) :
    ‖g 1‖ ≤ (b + A * (1 / 2) ^ d) * Real.exp (d * th) + A * (1 / 2) ^ d := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  let c : ℕ → ℂ := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0
  have hc : ∀ k, ‖c k‖ ≤ A * (1 / 2) ^ k := fun k => by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 2) (C := A) (f := g) k (by norm_num)
      ((hg.mono (fun z hz => by
        rw [closure_ball _ (by norm_num)] at hz
        exact closedBall_subset_ball (by norm_num) hz)).diffContOnCl)
      (fun z hz => hA z (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)) hz))
    have hf : (0 : ℝ) < k.factorial := by positivity
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
    refine h1.trans (le_of_eq ?_)
    rw [one_div, inv_pow, div_eq_mul_inv, mul_assoc]
  have hser : ∀ z ∈ ball (0 : ℂ) 4, HasSum (fun k => c k * z ^ k) (g z) := fun z hz => by
    have h1 := Complex.hasSum_taylorSeries_on_ball hg hz
    have e : (fun k => c k * z ^ k) = fun k : ℕ => (k.factorial : ℂ)⁻¹ • (z - 0) ^ k • iteratedDeriv k g 0 := by
      funext k
      show (k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0 * z ^ k = _
      rw [sub_zero, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact h1
  let P : ℂ[X] := ∑ k ∈ range (d + 1), C (c k) * X ^ k
  have hP : P.degree ≤ d := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (degree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have herr : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g z - P.eval z‖ ≤ A * (1 / 2) ^ d := fun z hz => by
    have h1 := (hasSum_nat_add_iff' (d + 1)).2 (hser z (by rw [mem_ball_zero_iff]; linarith))
    have h2 : P.eval z = ∑ i ∈ range (d + 1), c i * z ^ i := by
      simp [P, Polynomial.eval_finsetSum]
    rw [h2, ← h1.tsum_eq]
    have h3 : HasSum (fun k : ℕ => A * (1 / 2) ^ (d + 1) * (1 / 2 : ℝ) ^ k) (A * (1 / 2) ^ (d + 1) * 2) :=
      hasSum_geometric_two.mul_left _
    refine (tsum_of_norm_bounded h3 fun k => ?_).trans (le_of_eq (by rw [pow_succ]; ring))
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans ((hc _).trans (le_of_eq ?_))
    rw [show k + (d + 1) = (d + 1) + k by ring, pow_add]; ring
  have h1 := remez E hE hs m hm0 hm th hth0 hth P d hP (b + A * (1 / 2) ^ d) fun x hx => by
    have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hs hx).1, (hs hx).2]
    have h2 := herr x hx1
    calc ‖P.eval (x : ℂ)‖ = ‖g x - (g x - P.eval (x : ℂ))‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hb x hx) h2)
  have h2 := herr 1 (by simp)
  calc ‖g 1‖ = ‖P.eval 1 + (g 1 - P.eval 1)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Geometric rates pass to the end of a segment with an arbitrarily small loss. -/
lemma rate (α β β' : ℝ) (hα : 0 < α) (hβ : 0 < β) (hββ : β < β') :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ ∀ E : Set ℝ, IsClosed E → E ⊆ Icc 0 1 → ENNReal.ofReal m < volume E →
      ∀ (k : ℕ) (g : ℂ → ℂ) (M N : ℝ), 0 ≤ M → 0 ≤ N → DifferentiableOn ℂ g (ball 0 4) →
        (∀ s ∈ ball (0 : ℂ) 4, ‖g s‖ ≤ M * α ^ k) → (∀ x ∈ E, ‖g (x : ℂ)‖ ≤ N * β ^ k) →
        ‖g 1‖ ≤ (N + 2 * M) * β' ^ k := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, α * (1 / 2) ^ L ≤ β := by
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show 0 < β / α by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨L, by rw [lt_div_iff₀ hα] at hL; linarith⟩
  have hlog : 0 < Real.log (β' / β) := Real.log_pos ((one_lt_div hβ).2 hββ)
  set th := Real.log (β' / β) / (L + 1)
  have hth : 0 < th := by positivity
  have hcosh : 1 < Real.cosh th := Real.one_lt_cosh.2 hth.ne'
  have hLth : Real.exp (L * th) ≤ β' / β := by
    rw [← Real.exp_log (show 0 < β' / β by exact div_pos (hβ.trans hββ) hβ)]
    refine Real.exp_le_exp.2 ?_
    simp only [th]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨2 / (1 + Real.cosh th), by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
  intro E hE hs hm k g M N hM hN hg hA hb
  have h1 := line_bound E hE hs _ (by positivity) hm th hth.le (by field_simp; ring) g _ _ hg hA hb (L * k)
  have h2 : M * α ^ k * (1 / 2) ^ (L * k) ≤ M * β ^ k := by
    rw [mul_assoc, pow_mul, ← mul_pow]
    gcongr
  have h3 : Real.exp (((L * k : ℕ) : ℝ) * th) * β ^ k ≤ β' ^ k := by
    have : Real.exp (((L * k : ℕ) : ℝ) * th) = Real.exp (L * th) ^ k := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc Real.exp (L * th) * β ≤ β' / β * β := by gcongr
      _ = β' := by field_simp
  have h4 : β ^ k ≤ β' ^ k := pow_le_pow_left₀ hβ.le hββ.le _
  calc ‖g 1‖ ≤ (N * β ^ k + M * β ^ k) * Real.exp (((L * k : ℕ) : ℝ) * th) + M * β ^ k := by
        refine h1.trans ?_
        gcongr
    _ = (N + M) * (Real.exp (((L * k : ℕ) : ℝ) * th) * β ^ k) + M * β ^ k := by ring
    _ ≤ (N + M) * β' ^ k + M * β' ^ k := by gcongr
    _ = _ := by ring

end OMA.YMAnalytic
end

section
open Set Metric MeasureTheory
namespace OMA.YMAnalytic

variable {ι : Type} [Fintype ι]

/-- If a closed set fills most of a ball, then every point of the smaller ball is the end of a
segment that runs mostly in the set. -/
lemma good_line (c : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ κ : ENNReal, 0 < κ ∧ ∀ E : Set (ι → ℝ), IsClosed E → volume (closedBall c δ \ E) ≤ κ →
      ∀ p ∈ closedBall c (δ / 2), ∃ v : ι → ℝ, ‖v‖ ≤ δ / 2 ∧
        volume (Icc (0 : ℝ) 1 ∩ {s | p - s • v ∉ E}) ≤ ENNReal.ofReal ε := by
  set m := Module.finrank ℝ (ι → ℝ)
  set B := closedBall (0 : ι → ℝ) (δ / 2)
  have hβ0 : volume B ≠ 0 := (measure_closedBall_pos _ _ (by positivity)).ne'
  have hβ : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  set κ : ENNReal := ENNReal.ofReal ((ε / 4) ^ m) * (ENNReal.ofReal (ε / 4) * volume B)
  refine ⟨κ, ?_, fun E hE hED p hp => ?_⟩
  · refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hβ0)
  by_contra hcon
  push Not at hcon
  let S : Set ((ι → ℝ) × ℝ) := {q | p - q.2 • q.1 ∉ E}
  have hS : MeasurableSet S := (hE.isOpen_compl.preimage (by fun_prop : Continuous fun q : (ι → ℝ) × ℝ => p - q.2 • q.1)).measurableSet
  have h1 := Measure.prod_apply (μ := volume.restrict B) (ν := volume.restrict (Icc (0 : ℝ) 1)) hS
  have h2 := Measure.prod_apply_symm (μ := volume.restrict B) (ν := volume.restrict (Icc (0 : ℝ) 1)) hS
  have hlow : ENNReal.ofReal ε * volume B ≤ ∫⁻ v, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk v ⁻¹' S) ∂(volume.restrict B) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' isClosed_closedBall.measurableSet fun v hv => ?_
    rw [Measure.restrict_apply (measurable_prodMk_left hS), inter_comm]
    exact (hcon v (by simpa [B] using hv)).le
  have hslice : ∀ s ∈ Icc (0 : ℝ) 1, ε / 4 ≤ s → volume ((fun v => (v, s)) ⁻¹' S ∩ B) ≤ ENNReal.ofReal (ε / 4) * volume B := by
    intro s hs hεs
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hεs
    have hsub : (fun v => (v, s)) ⁻¹' S ∩ B ⊆ (fun v : ι → ℝ => s • v) ⁻¹' ((fun w => p - w) ⁻¹' (closedBall c δ \ E)) := by
      intro v hv
      refine ⟨?_, hv.1⟩
      have hv2 : ‖v‖ ≤ δ / 2 := by simpa [B] using hv.2
      have hp2 : ‖p - c‖ ≤ δ / 2 := by simpa [dist_eq_norm] using hp
      rw [mem_closedBall, dist_eq_norm]
      calc ‖p - s • v - c‖ = ‖(p - c) - s • v‖ := by congr 1; abel
        _ ≤ ‖p - c‖ + ‖s • v‖ := norm_sub_le _ _
        _ ≤ δ / 2 + δ / 2 := by
          refine add_le_add hp2 ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
          nlinarith [norm_nonneg v, hs.2]
        _ = δ := by ring
    refine (measure_mono hsub).trans ?_
    rw [Measure.addHaar_preimage_smul _ hs0.ne', (Measure.measurePreserving_sub_left volume p).measure_preimage
      (isClosed_closedBall.measurableSet.diff hE.measurableSet).nullMeasurableSet]
    refine (mul_le_mul' le_rfl hED).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine (mul_le_mul' (ENNReal.ofReal_le_one.2 ?_) le_rfl).trans (one_mul _).le
    rw [abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_left₀ (by positivity) hεs _
  have hup : ∫⁻ s, (volume.restrict B) ((fun v => (v, s)) ⁻¹' S) ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal (ε / 4) * volume B + ENNReal.ofReal (ε / 4) * volume B := by
    calc ∫⁻ s, (volume.restrict B) ((fun v => (v, s)) ⁻¹' S) ∂(volume.restrict (Icc (0 : ℝ) 1))
        ≤ ∫⁻ s in Icc (0 : ℝ) 1, ((Icc 0 (ε / 4)).indicator (fun _ => volume B) s + ENNReal.ofReal (ε / 4) * volume B) := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          rw [Measure.restrict_apply (measurable_prodMk_right hS)]
          rcases le_total s (ε / 4) with h | h
          · rw [indicator_of_mem (show s ∈ Icc 0 (ε / 4) from ⟨hs.1, h⟩)]
            exact (measure_mono inter_subset_right).trans le_self_add
          · exact (hslice s hs h).trans le_add_self
      _ = (∫⁻ s in Icc (0 : ℝ) 1, (Icc 0 (ε / 4)).indicator (fun _ => volume B) s) + ENNReal.ofReal (ε / 4) * volume B := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ _ := by
          have h5 : ∫⁻ s in Icc (0 : ℝ) 1, (Icc 0 (ε / 4)).indicator (fun _ => volume B) s ≤ ENNReal.ofReal (ε / 4) * volume B := by
            refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
            rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
          exact add_le_add h5 (le_refl _)
  have h3 := hlow.trans ((h1.symm.trans h2).le.trans hup)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
  have h4 := (ENNReal.mul_le_mul_iff_left hβ0 hβ).1 h3
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  linarith

end OMA.YMAnalytic
end

section
open Set Metric
namespace OMA.YMAnalytic

variable {ι : Type} [Fintype ι]

/-- The complex form of a real multilinear map on coordinates. -/
noncomputable def cform (p : FormalMultilinearSeries ℝ (ι → ℝ) ℂ) : FormalMultilinearSeries ℂ (ι → ℂ) ℂ := by
  classical
  exact fun n => ∑ s : Fin n → ι, (p n fun k => Pi.single (s k) 1) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
      (fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) (s k))

lemma cform_real (p : FormalMultilinearSeries ℝ (ι → ℝ) ℂ) (n : ℕ) (y : ι → ℝ) :
    cform p n (fun _ i => (y i : ℂ)) = p n fun _ => y := by
  classical
  have hy : (fun _ : Fin n => y) = fun _ : Fin n => ∑ i, y i • (Pi.single i 1 : ι → ℝ) := by
    funext k j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hy, ContinuousMultilinearMap.map_sum]
  simp only [cform, _root_.sum_apply, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
    ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ (p n) (fun k => y (s k)) fun k => (Pi.single (s k) 1 : ι → ℝ)]
  rw [smul_eq_mul, mul_comm, ← Complex.ofReal_prod, Complex.real_smul]

lemma cform_norm (p : FormalMultilinearSeries ℝ (ι → ℝ) ℂ) (n : ℕ) :
    ‖cform p n‖ ≤ (Fintype.card ι : ℝ) ^ n * ‖p n‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  simp only [cform, _root_.sum_apply, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
    ContinuousLinearMap.proj_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖p n‖ * ∏ i, ‖v i‖) fun s _ => ?_).trans ?_)
  · rw [norm_smul, norm_prod]
    refine mul_le_mul ?_ (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm _ _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    refine ((p n).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_))
    rw [Pi.norm_single]; simp
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_assoc]

/-- A real-analytic function of real coordinates extends to complex coordinates. -/
lemma complexify (f : (ι → ℝ) → ℂ) (x₀ : ι → ℝ) (hf : AnalyticAt ℝ f x₀) :
    ∃ (G : (ι → ℂ) → ℂ) (r : ℝ), 0 < r ∧ AnalyticOnNhd ℂ G (ball (fun i => (x₀ i : ℂ)) r) ∧
      ∀ x ∈ ball x₀ r, G (fun i => (x i : ℂ)) = f x := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hs0' : 0 < s := ENNReal.coe_pos.1 hs0
  obtain ⟨C, hC, hpC⟩ := p.norm_mul_pow_le_of_lt_radius (hsr.trans_le hp.r_le)
  let ρ : NNReal := s / (Fintype.card ι + 1)
  have hρ : 0 < ρ := by positivity
  have hle : (ρ : ENNReal) ≤ (cform p).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    calc ‖cform p n‖ * (ρ : ℝ) ^ n ≤ ((Fintype.card ι : ℝ) ^ n * ‖p n‖) * (ρ : ℝ) ^ n := by
          gcongr; exact cform_norm p n
      _ = ‖p n‖ * ((Fintype.card ι : ℝ) * ρ) ^ n := by rw [mul_pow]; ring
      _ ≤ ‖p n‖ * (s : ℝ) ^ n := by
          gcongr
          simp only [ρ, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [s.2]
      _ ≤ C := hpC n
  have hrad : 0 < (cform p).radius := lt_of_lt_of_le (ENNReal.coe_pos.2 hρ) hle
  have hG := ((cform p).hasFPowerSeriesOnBall hrad)
  let c : ι → ℂ := fun i => (x₀ i : ℂ)
  refine ⟨fun P => (cform p).sum (P - c), min ρ s, lt_min hρ hs0', fun P hP => ?_, fun x hx => ?_⟩
  · have h1 : AnalyticAt ℂ (cform p).sum (P - c) := hG.analyticAt_of_mem (by
      refine mem_eball.2 (lt_of_lt_of_le ?_ hle)
      rw [edist_zero_right, ← ofReal_norm, ← dist_eq_norm]
      refine (ENNReal.ofReal_lt_coe_iff dist_nonneg).2 ?_
      exact lt_of_lt_of_le (mem_ball.1 hP) (min_le_left _ _))
    exact h1.comp (f := fun P => P - c) (analyticAt_id.sub analyticAt_const)
  · have h2 : (x - x₀) ∈ eball (0 : ι → ℝ) r := by
      refine mem_eball.2 (lt_trans ?_ hsr)
      rw [edist_zero_right, ← ofReal_norm, ← dist_eq_norm]
      refine (ENNReal.ofReal_lt_coe_iff dist_nonneg).2 ?_
      exact lt_of_lt_of_le (mem_ball.1 hx) (min_le_right _ _)
    have h3 := (hp.hasSum h2).tsum_eq
    rw [add_sub_cancel] at h3
    rw [← h3]
    refine tsum_congr fun n => ?_
    rw [← cform_real]
    congr 1
    funext k i
    simp [c]

end OMA.YMAnalytic
end

section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace OMA.YMAnalytic

variable {ι : Type} [Fintype ι]

/-- Real coordinates inside complex ones. -/
def up (p : ι → ℝ) : ι → ℂ := fun i => (p i : ℂ)

lemma up_continuous : Continuous (up : (ι → ℝ) → ι → ℂ) := by unfold up; fun_prop

lemma up_sub (p q : ι → ℝ) : ‖up p - up q‖ = ‖p - q‖ := by
  have h : ∀ i, ‖(up p - up q) i‖ = ‖(p - q) i‖ := fun i => by
    simp only [up, Pi.sub_apply]
    rw [← Complex.ofReal_sub, Complex.norm_real]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (h i).le.trans (norm_le_pi_norm (p - q) i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (h i).ge.trans (norm_le_pi_norm (up p - up q) i))

lemma up_norm (p : ι → ℝ) : ‖up p‖ = ‖p‖ := by
  have h0 : up (0 : ι → ℝ) = 0 := by funext i; simp [up]
  have := up_sub p 0
  rwa [h0, sub_zero, sub_zero] at this

/-- Derivative in the first variable. -/
noncomputable def dz (H : ℂ × (ι → ℂ) → ℂ) : ℂ × (ι → ℂ) → ℂ := fun q => fderiv ℂ H q (1, 0)

lemma dz_analytic {H : ℂ × (ι → ℂ) → ℂ} {s : Set (ℂ × (ι → ℂ))} (h : AnalyticOnNhd ℂ H s) :
    AnalyticOnNhd ℂ (dz H) s := fun q hq =>
  ((ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × (ι → ℂ))).analyticAt _).comp (h.fderiv q hq)

lemma dz_iter_analytic {H : ℂ × (ι → ℂ) → ℂ} {s : Set (ℂ × (ι → ℂ))} (h : AnalyticOnNhd ℂ H s) (k : ℕ) :
    AnalyticOnNhd ℂ (dz^[k] H) s := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact dz_analytic ih

lemma dz_iter_eq {H : ℂ × (ι → ℂ) → ℂ} {s : Set (ℂ × (ι → ℂ))} (hs : IsOpen s) (h : AnalyticOnNhd ℂ H s) (k : ℕ) :
    ∀ z P, (z, P) ∈ s → iteratedDeriv k (fun w => H (w, P)) z = (dz^[k] H) (z, P) := by
  induction k with
  | zero => intro z P _; simp
  | succ k ih =>
    intro z P hz
    have hev : iteratedDeriv k (fun w => H (w, P)) =ᶠ[𝓝 z] fun w => (dz^[k] H) (w, P) := by
      have : ∀ᶠ w in 𝓝 z, (w, P) ∈ s :=
        (by fun_prop : Continuous fun w : ℂ => (w, P)).continuousAt.eventually (hs.mem_nhds hz)
      exact this.mono fun w hw => ih w P hw
    rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply']
    have h1 := ((dz_iter_analytic h k) _ hz).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (w, P)) ((1 : ℂ), (0 : ι → ℂ)) z := (hasDerivAt_id z).prodMk (hasDerivAt_const z P)
    exact (h1.comp_hasDerivAt z h2).deriv

lemma cauchy_coeff (g : ℂ → ℂ) (R r : ℝ) (hr : 0 < r) (hrR : r < R) (hg : DifferentiableOn ℂ g (ball 0 R)) (M : ℝ)
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ M) (k : ℕ) :
    ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0‖ ≤ M * (r⁻¹) ^ k := by
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r) (C := M) (f := g) k hr
    ((hg.mono (fun z hz => by
      rw [closure_ball _ hr.ne'] at hz
      exact closedBall_subset_ball hrR hz)).diffContOnCl) hM
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
  refine h1.trans (le_of_eq ?_)
  rw [inv_pow, div_eq_mul_inv, mul_assoc]

/-- Hartogs' lemma with real parameters. A function that is holomorphic in a disc of radius more than one
for each real parameter, and jointly analytic near the centre of the disc, is continuous in the
parameter at the point one. -/
theorem hartogs (p₀ : ι → ℝ) (f : ℂ → (ι → ℝ) → ℂ) (R : ℝ) (hR : 1 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hf : ∀ p ∈ ball p₀ δ₀, DifferentiableOn ℂ (fun z => f z p) (ball 0 R))
    (G : ℂ × (ι → ℂ) → ℂ) (hG : AnalyticAt ℂ G (0, up p₀))
    (hfG : ∀ p ∈ ball p₀ δ₀, ∀ᶠ z in 𝓝 0, f z p = G (z, up p)) :
    ∃ δ : ℝ, 0 < δ ∧ ContinuousOn (f 1) (closedBall p₀ δ) := by
  obtain ⟨r, hr, hGr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ ball ((0 : ℂ), up p₀) r, AnalyticAt ℂ G q ∧ ‖G q‖ ≤ ‖G (0, up p₀)‖ + 1 := by
    have h1 := hG.eventually_analyticAt
    have h2 : ∀ᶠ q in 𝓝 ((0 : ℂ), up p₀), ‖G q‖ < ‖G (0, up p₀)‖ + 1 :=
      hG.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
    exact ⟨r, hr, fun q hq => ⟨(h q hq).1, (h q hq).2.le⟩⟩
  set M := ‖G (0, up p₀)‖ + 1
  have hM : 0 ≤ M := by positivity
  have hmem : ∀ z P, ‖z‖ < r → ‖P - up p₀‖ < r → ((z, P) : ℂ × (ι → ℂ)) ∈ ball ((0 : ℂ), up p₀) r := fun z P h1 h2 => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
    exact ⟨h1, h2⟩
  have hGan : AnalyticOnNhd ℂ G (ball ((0 : ℂ), up p₀) r) := fun q hq => (hGr q hq).1
  let A : ℕ → (ι → ℂ) → ℂ := fun k P => (k.factorial : ℂ)⁻¹ * (dz^[k] G) (0, P)
  have hAan : ∀ k P, ‖P - up p₀‖ < r → AnalyticAt ℂ (A k) P := fun k P hP => by
    have h1 := dz_iter_analytic hGan k (0, P) (hmem 0 P (by simpa using hr) hP)
    exact analyticAt_const.mul (h1.comp (f := fun P => ((0 : ℂ), P)) (analyticAt_const.prod analyticAt_id))
  have hAbd : ∀ k P, ‖P - up p₀‖ < r → ‖A k P‖ ≤ M * ((r / 2)⁻¹) ^ k := fun k P hP => by
    have h1 := cauchy_coeff (fun w => G (w, P)) r (r / 2) (by positivity) (by linarith)
      (fun z hz => ((hGan _ (hmem z P (by simpa using hz) hP)).comp (f := fun w : ℂ => (w, P))
        (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt) M
      (fun z hz => (hGr _ (hmem z P (by rw [mem_sphere_zero_iff_norm.1 hz]; linarith) hP)).2) k
    rwa [dz_iter_eq isOpen_ball hGan k 0 P (hmem 0 P (by simpa using hr) hP)] at h1
  have hAf : ∀ k p, p ∈ ball p₀ δ₀ → ‖p - p₀‖ < r → (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun z => f z p) 0 = A k (up p) :=
    fun k p hp hpr => by
      have h1 : (fun z => f z p) =ᶠ[𝓝 0] fun z => G (z, up p) := hfG p hp
      rw [h1.iteratedDeriv_eq k, dz_iter_eq isOpen_ball hGan k 0 _ (hmem 0 _ (by simpa using hr) (by rwa [up_sub]))]
  set δ := min δ₀ r / 10
  have hmin : 0 < min δ₀ r := lt_min hδ₀ hr
  have hδ : 0 < δ := by positivity
  have hδ1 : 10 * δ ≤ δ₀ := by simp only [δ]; linarith [min_le_left δ₀ r]
  have hδ2 : 10 * δ ≤ r := by simp only [δ]; linarith [min_le_right δ₀ r]
  set R₁ := (1 + R) / 2
  have hR1 : 1 < R₁ := by simp only [R₁]; linarith
  have hR2 : R₁ < R := by simp only [R₁]; linarith
  set β := R₁⁻¹
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ hR1
  obtain ⟨m, hm0, hm1, hrate⟩ := rate ((r / 2)⁻¹) β ((1 + β) / 2) (by positivity) hβ0 (by linarith)
  obtain ⟨κ, hκ, hline⟩ := good_line p₀ δ hδ ((1 - m) / 2) (by linarith) (by linarith)
  let E : ℕ → Set (ι → ℝ) := fun N => ⋂ k : ℕ, closedBall p₀ δ ∩ (fun p => ‖A k (up p)‖) ⁻¹' Iic (N * β ^ k)
  have hcont : ∀ k, ContinuousOn (fun p => A k (up p)) (closedBall p₀ δ) := fun k p hp =>
    ((hAan k (up p) (by rw [up_sub]; rw [mem_closedBall, dist_eq_norm] at hp; linarith)).continuousAt.comp
      up_continuous.continuousAt).continuousWithinAt
  have hEc : ∀ N, IsClosed (E N) := fun N => isClosed_iInter fun k =>
    (hcont k).norm.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hEmem : ∀ N p, p ∈ E N → ∀ k, ‖A k (up p)‖ ≤ N * β ^ k := fun N p hp k => (mem_iInter.1 hp k).2
  have hEmono : Antitone fun N => closedBall p₀ δ \ E N := fun N N' h p hp => ⟨hp.1, fun hE => hp.2 (mem_iInter.2 fun k =>
    ⟨hp.1, (hEmem N p hE k).trans (by gcongr)⟩)⟩
  have hEinter : ⋂ N, closedBall p₀ δ \ E N = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have hpB : p ∈ closedBall p₀ δ := (mem_iInter.1 hp 0).1
    have hp1 : ‖p - p₀‖ ≤ δ := by simpa [dist_eq_norm] using hpB
    have hp2 : p ∈ ball p₀ δ₀ := by rw [mem_ball, dist_eq_norm]; linarith
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R₁).exists_bound_of_continuousOn
      ((hf p hp2).continuousOn.mono fun z hz => by
        rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz]; exact hR2)
    obtain ⟨N, hN⟩ := exists_nat_ge C
    refine (mem_iInter.1 hp N).2 (mem_iInter.2 fun k => ⟨hpB, ?_⟩)
    have h1 := cauchy_coeff _ R R₁ (by linarith) hR2 (hf p hp2) C hC k
    rw [hAf k p hp2 (by linarith)] at h1
    exact h1.trans (by gcongr)
  obtain ⟨N, hN⟩ : ∃ N, volume (closedBall p₀ δ \ E N) ≤ κ := by
    have h1 := tendsto_measure_iInter_atTop (μ := volume) (s := fun N => closedBall p₀ δ \ E N)
      (fun N => (isClosed_closedBall.measurableSet.diff (hEc N).measurableSet).nullMeasurableSet) hEmono
      ⟨0, ((measure_mono diff_subset).trans_lt measure_closedBall_lt_top).ne⟩
    rw [hEinter, measure_empty] at h1
    exact ((h1.eventually (gt_mem_nhds hκ)).exists).imp fun N h => h.le
  have hbound : ∀ p ∈ closedBall p₀ (δ / 2), ∀ k, ‖A k (up p)‖ ≤ (N + 2 * M) * ((1 + β) / 2) ^ k := by
    intro p hp k
    obtain ⟨v, hv, hvE⟩ := hline (E N) (hEc N) hN p hp
    let T : Set ℝ := Icc 0 1 ∩ {t | p - (1 - t) • v ∈ E N}
    have hTc : IsClosed T := isClosed_Icc.inter ((hEc N).preimage (by fun_prop : Continuous fun t : ℝ => p - (1 - t) • v))
    have hTm : ENNReal.ofReal m < volume T := by
      by_contra hcon
      push Not at hcon
      have h1 : Icc (0 : ℝ) 1 ⊆ T ∪ (fun t => 1 - t) ⁻¹' (Icc (0 : ℝ) 1 ∩ {s | p - s • v ∉ E N}) := fun t ht => by
        by_cases h : p - (1 - t) • v ∈ E N
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, h⟩
      have h2 := (measure_mono h1).trans (measure_union_le (μ := volume) _ _)
      have hms : MeasurableSet (Icc (0 : ℝ) 1 ∩ {s | p - s • v ∉ E N}) := measurableSet_Icc.inter
        ((hEc N).isOpen_compl.preimage (by fun_prop : Continuous fun s : ℝ => p - s • v)).measurableSet
      rw [(Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage hms.nullMeasurableSet, Real.volume_Icc] at h2
      have h3 := h2.trans (add_le_add hcon hvE)
      rw [← ENNReal.ofReal_add hm0.le (by linarith), ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
      linarith
    have hpn : ‖p - p₀‖ ≤ δ / 2 := by simpa [dist_eq_norm] using hp
    have hin : ∀ t ∈ ball (0 : ℂ) 4, ‖(up p - (1 - t) • up v) - up p₀‖ < r := fun t ht => by
      have h1 : ‖t‖ < 4 := by simpa using ht
      have h2 : ‖1 - t‖ ≤ 5 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      calc ‖(up p - (1 - t) • up v) - up p₀‖ = ‖(up p - up p₀) - (1 - t) • up v‖ := by congr 1; abel
        _ ≤ ‖up p - up p₀‖ + ‖(1 - t) • up v‖ := norm_sub_le _ _
        _ ≤ δ / 2 + 5 * (δ / 2) := by
          rw [up_sub, norm_smul, up_norm]
          exact add_le_add hpn (mul_le_mul h2 hv (norm_nonneg _) (by norm_num))
        _ < r := by linarith
    have h1 := hrate T hTc inter_subset_left hTm k (fun t => A k (up p - (1 - t) • up v)) M N hM (Nat.cast_nonneg _)
      (fun t ht => by
        have h2 : DifferentiableAt ℂ (fun t : ℂ => up p - (1 - t) • up v) t := by fun_prop
        exact ((hAan k _ (hin t ht)).differentiableAt.comp t h2).differentiableWithinAt)
      (fun t ht => hAbd k _ (hin t ht))
      (fun t ht => by
        have h2 : up p - (1 - (t : ℂ)) • up v = up (p - (1 - t) • v) := by
          funext i; simp [up]
        show ‖A k (up p - (1 - (t : ℂ)) • up v)‖ ≤ _
        rw [h2]
        exact hEmem N _ ht.2 k)
    simpa using h1
  refine ⟨δ / 2, by positivity, ?_⟩
  have hsum : ContinuousOn (fun p => ∑' k, A k (up p)) (closedBall p₀ (δ / 2)) :=
    continuousOn_tsum (fun k => (hcont k).mono (closedBall_subset_closedBall (by linarith)))
      ((summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _) fun k p hp => hbound p hp k
  refine hsum.congr fun p hp => ?_
  have hpn : ‖p - p₀‖ ≤ δ / 2 := by simpa [dist_eq_norm] using hp
  have hp2 : p ∈ ball p₀ δ₀ := by rw [mem_ball, dist_eq_norm]; linarith
  have h1 := Complex.taylorSeries_eq_on_ball (hf p hp2) (z := 1) (by simpa using hR)
  rw [← h1]
  refine tsum_congr fun k => ?_
  rw [← hAf k p hp2 (by linarith)]
  simp

end OMA.YMAnalytic
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open Set Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OMA.YMAnalytic

lemma tube_open (n : ℕ) : IsOpen (Hierarchy.orderedTube n) := by
  have : Hierarchy.orderedTube n = ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {z : Fin n → ℂ | (z i).im < (z j).im} := by
    ext z
    simp only [Hierarchy.orderedTube, mem_setOf_eq, mem_iInter]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (by fun_prop) (by fun_prop)

/-- Coordinates from times and positions. -/
def jc {K : Type} {n : ℕ} (t : Fin n → K) (Y : Fin n → Fin 3 → K) : Fin n × Fin 4 → K :=
  fun j => Fin.lastCases (motive := fun _ => K) (t j.1) (fun a => Y j.1 a) j.2

@[simp] lemma jc_last {K : Type} {n : ℕ} (t : Fin n → K) (Y : Fin n → Fin 3 → K) (i : Fin n) :
    jc t Y (i, Fin.last 3) = t i := by simp only [jc, Fin.lastCases_last]
@[simp] lemma jc_three {K : Type} {n : ℕ} (t : Fin n → K) (Y : Fin n → Fin 3 → K) (i : Fin n) :
    jc t Y (i, 3) = t i := jc_last t Y i
@[simp] lemma jc_cast {K : Type} {n : ℕ} (t : Fin n → K) (Y : Fin n → Fin 3 → K) (i : Fin n) (a : Fin 3) :
    jc t Y (i, a.castSucc) = Y i a := by simp only [jc, Fin.lastCases_castSucc]

/-- The configuration with given coordinates. -/
def ptL (n : ℕ) : (Fin n × Fin 4 → ℝ) →ₗ[ℝ] Points n where
  toFun x := WithLp.toLp 2 fun i => WithLp.toLp 2 fun a => x (i, a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ptL_imag {n : ℕ} (t : Fin n → ℝ) (Y : Fin n → Fin 3 → ℝ) :
    Hierarchy.imaginaryTimes (ptL n (jc t Y)) = fun i => (t i : ℂ) * Complex.I := by
  funext i
  show ((jc t Y (i, Fin.last 3) : ℝ) : ℂ) * Complex.I = _
  rw [jc_last]

lemma ptL_space {n : ℕ} (t : Fin n → ℝ) (X : Fin n → Space) :
    Hierarchy.spatialPoints (ptL n (jc t fun i a => X i a)) = X := by
  funext i
  ext a
  show jc t (fun i a => X i a) (i, a.castSucc) = _
  rw [jc_cast]

lemma up_jc {n : ℕ} (t : Fin n → ℝ) (Y : Fin n → Fin 3 → ℝ) :
    up (jc t Y) = jc (fun i => (t i : ℂ)) fun i a => (Y i a : ℂ) := by
  funext ⟨i, a⟩
  refine Fin.lastCases ?_ (fun a => ?_) a <;> simp [up]

lemma jc_near {n : ℕ} (t : Fin n → ℂ) (Y : Fin n → Fin 3 → ℂ) (x₀ : Fin n × Fin 4 → ℂ) (r : ℝ) (hr : 0 < r) :
    ‖jc t Y - x₀‖ < r ↔ (∀ i, ‖t i - x₀ (i, Fin.last 3)‖ < r) ∧ ∀ i a, ‖Y i a - x₀ (i, a.castSucc)‖ < r := by
  rw [pi_norm_lt_iff hr]
  refine ⟨fun h => ⟨fun i => by simpa using h (i, Fin.last 3), fun i a => by simpa using h (i, a.castSucc)⟩, fun h => ?_⟩
  rintro ⟨i, a⟩
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simpa using h.1 i
  · simpa using h.2 i a

/-- Near a Euclidean configuration the continuation is the complex extension of the correlation. -/
lemma ident {n : ℕ} (F : (Fin n → ℂ) → (Fin n → Space) → ℂ) (S : Points n → ℂ)
    (hF : ∀ X, DifferentiableOn ℂ (fun z => F z X) (Hierarchy.orderedTube n))
    (hroot : ∀ x : Points n, StrictMono (fun i => time (x i)) → F (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) = S x)
    (x₀ : Fin n × Fin 4 → ℝ) (r : ℝ) (hr : 0 < r) (Gs : (Fin n × Fin 4 → ℂ) → ℂ)
    (hGs : AnalyticOnNhd ℂ Gs (ball (up x₀) r)) (hGS : ∀ x ∈ ball x₀ r, Gs (up x) = S (ptL n x))
    (hord : ∀ x ∈ ball x₀ r, StrictMono fun i => x (i, Fin.last 3))
    (t : Fin n → ℂ) (X : Fin n → Space) (ht : ‖jc t (fun i a => (X i a : ℂ)) - up x₀‖ < r / 3) :
    F (fun i => t i * Complex.I) X = Gs (jc t fun i a => (X i a : ℂ)) := by
  obtain ⟨h1, h2⟩ := (jc_near _ _ _ _ (by positivity)).1 ht
  let c : ℂ → Fin n → ℂ := fun s i => ((t i).re : ℂ) + s * ((t i).im : ℂ)
  have hre : ∀ i, |(t i).re - x₀ (i, Fin.last 3)| < r / 3 := fun i => by
    have := (Complex.abs_re_le_norm (t i - up x₀ (i, Fin.last 3))).trans_lt (h1 i)
    simpa [up] using this
  have him : ∀ i, |(t i).im| < r / 3 := fun i => by
    have := (Complex.abs_im_le_norm (t i - up x₀ (i, Fin.last 3))).trans_lt (h1 i)
    simpa [up] using this
  have hc : ∀ s ∈ ball (0 : ℂ) 2, jc (c s) (fun i a => (X i a : ℂ)) ∈ ball (up x₀) r := fun s hs => by
    have hs2 : ‖s‖ < 2 := by simpa using hs
    rw [mem_ball, dist_eq_norm]
    refine (jc_near _ _ _ _ hr).2 ⟨fun i => ?_, fun i a => (h2 i a).trans (by linarith)⟩
    calc ‖c s i - up x₀ (i, Fin.last 3)‖ = ‖(((t i).re - x₀ (i, Fin.last 3) : ℝ) : ℂ) + s * ((t i).im : ℂ)‖ := by
          congr 1; simp only [c, up]; push_cast; ring
      _ ≤ |(t i).re - x₀ (i, Fin.last 3)| + ‖s‖ * |(t i).im| := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ < r := by nlinarith [hre i, him i, abs_nonneg (t i).im, norm_nonneg s]
  have hreal : ∀ s ∈ ball (0 : ℂ) 2, jc (fun i => (t i).re + s.re * (t i).im) (fun i a => X i a) ∈ ball x₀ r := fun s hs => by
    have h3 : ((s.re : ℝ) : ℂ) ∈ ball (0 : ℂ) 2 := by
      have : ‖s‖ < 2 := by simpa using hs
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm s).trans_lt this
    have h4 := hc _ h3
    rw [mem_ball, dist_eq_norm] at h4 ⊢
    rw [← up_sub, up_jc]
    have e : c ((s.re : ℝ) : ℂ) = fun i => (((t i).re + s.re * (t i).im : ℝ) : ℂ) := by funext i; simp [c]
    rw [e] at h4
    exact h4
  have hmem : ∀ s ∈ ball (0 : ℂ) 2, (fun i => c s i * Complex.I) ∈ Hierarchy.orderedTube n := fun s hs => by
    have h3 := hord _ (hreal s hs)
    have : (fun i => (c s i * Complex.I).im) = fun i => jc (fun i => (t i).re + s.re * (t i).im) (fun i a => X i a) (i, Fin.last 3) := by
      funext i; simp [c]
    show StrictMono fun i => (c s i * Complex.I).im
    rw [this]; exact h3
  have hA1 : AnalyticOnNhd ℂ (fun s => F (fun i => c s i * Complex.I) X) (ball 0 2) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_ball
    have h3 := (hF X).differentiableAt ((tube_open n).mem_nhds (hmem s hs))
    have h4 : DifferentiableAt ℂ (fun s : ℂ => fun i => c s i * Complex.I) s := by simp only [c]; fun_prop
    exact (h3.comp s h4).differentiableWithinAt
  have hA2 : AnalyticOnNhd ℂ (fun s => Gs (jc (c s) fun i a => (X i a : ℂ))) (ball 0 2) := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) isOpen_ball
    have h3 := (hGs _ (hc s hs)).differentiableAt
    have h4 : DifferentiableAt ℂ (fun s : ℂ => jc (c s) fun i a => (X i a : ℂ)) s := by
      refine differentiableAt_pi.2 ?_
      rintro ⟨i, a⟩
      refine Fin.lastCases ?_ (fun a => ?_) a
      · simp only [jc_last, c]; fun_prop
      · simp only [jc_cast]; fun_prop
    exact (h3.comp s h4).differentiableWithinAt
  have hfreq : ∃ᶠ s in 𝓝[≠] (0 : ℂ), F (fun i => c s i * Complex.I) X = Gs (jc (c s) fun i a => (X i a : ℂ)) := by
    have ht0 : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Complex.continuous_ofReal.tendsto 0
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        simpa using hu
    refine ht0.frequently (Eventually.frequently ?_)
    have h3 : ∀ᶠ u : ℝ in 𝓝[≠] 0, (u : ℂ) ∈ ball (0 : ℂ) 2 :=
      (ht0.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds (by simp))
    filter_upwards [h3] with u hu
    have h4 := hreal _ hu
    rw [Complex.ofReal_re] at h4
    have h5 := hroot (ptL n (jc (fun i => (t i).re + u * (t i).im) fun i a => X i a)) (hord _ h4)
    rw [← hGS _ h4, up_jc, ptL_imag, ptL_space] at h5
    have e : c (u : ℂ) = fun i => (((t i).re + u * (t i).im : ℝ) : ℂ) := by funext i; simp [c]
    rw [e]; exact h5
  have h3 := hA1.eqOn_of_preconnected_of_frequently_eq hA2 (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) hfreq
    (show Complex.I ∈ ball (0 : ℂ) 2 by simp)
  have h4 : c Complex.I = t := by
    funext i; simp only [c]; rw [mul_comm]; exact Complex.re_add_im (t i)
  simpa only [h4] using h3

/-- The disc around a Euclidean configuration which reaches a given point of the tube. -/
def disc {n : ℕ} (L : ℝ) (z : ℂ) (a t : Fin n → ℂ) : Fin n → ℂ := fun i => (L * t i + z * ((1 - L) * t i - Complex.I * a i)) * Complex.I

lemma disc_mem {n : ℕ} (a t : Fin n → ℝ) (ht : StrictMono t) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ z : ℂ, ‖z‖ ≤ 1 → disc L z (fun i => (a i : ℂ)) (fun i => (t i : ℂ)) ∈ Hierarchy.orderedTube n := by
  let K₀ : ℝ := ∑ i, ∑ j, ((a j - a i) / (t j - t i)) ^ 2
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨1 + K₀, by linarith, fun L hLK z hz i j hij => ?_⟩
  obtain ⟨K, rfl⟩ : ∃ K, L = 1 + K := ⟨L - 1, by ring⟩
  have hKK : K₀ ≤ K := by linarith
  have hK : 0 ≤ K := hK₀.trans hKK
  have hg : 0 < t j - t i := sub_pos.2 (ht hij)
  have h1 : (a j - a i) ^ 2 ≤ K * (t j - t i) ^ 2 := by
    have h2 : ((a j - a i) / (t j - t i)) ^ 2 ≤ K₀ :=
      (Finset.single_le_sum (f := fun j => ((a j - a i) / (t j - t i)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ((a j - a i) / (t j - t i)) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have h2' := h2.trans hKK
    rwa [div_pow, div_le_iff₀ (by positivity)] at h2'
  have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have hx : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have him : ∀ i, (disc (1 + K) z (fun i => (a i : ℂ)) (fun i => (t i : ℂ)) i).im = (1 + K) * t i - z.re * (K * t i) + z.im * a i := fun i => by
    simp [disc]; ring
  show (disc _ z _ _ i).im < (disc _ z _ _ j).im
  rw [him, him]
  have h3 : |z.im * (a j - a i)| < (t j - t i) * (1 + K * (1 - z.re)) := by
    have hpos : 0 ≤ K * (1 - z.re) := mul_nonneg hK (by linarith)
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    have h4 : z.im ^ 2 ≤ 2 * (1 - z.re) := by nlinarith [sq_nonneg (1 - z.re)]
    calc (z.im * (a j - a i)) ^ 2 = z.im ^ 2 * (a j - a i) ^ 2 := by ring
      _ ≤ (2 * (1 - z.re)) * (K * (t j - t i) ^ 2) := by gcongr
      _ < ((t j - t i) * (1 + K * (1 - z.re))) ^ 2 := by
        have h5 : 0 < (t j - t i) ^ 2 := by positivity
        nlinarith [mul_nonneg h5.le (sq_nonneg (K * (1 - z.re)))]
  have := (abs_lt.1 h3).1
  nlinarith

abbrev Idx (n : ℕ) := Fin n × (Fin 2 ⊕ Fin 3)

lemma disc_cont {n : ℕ} (L : ℝ) : Continuous fun q : ℂ × (Idx n → ℂ) =>
    disc L q.1 (fun i => q.2 (i, Sum.inl 0)) (fun i => q.2 (i, Sum.inl 1)) := by
  refine continuous_pi fun i => ?_
  simp only [disc]; fun_prop

lemma disc_diff {n : ℕ} (L : ℝ) (a t : Fin n → ℂ) (z : ℂ) : DifferentiableAt ℂ (fun z => disc L z a t) z := by
  refine differentiableAt_pi.2 fun i => ?_
  simp only [disc]; fun_prop

lemma ptL_analytic (n : ℕ) (x : Fin n × Fin 4 → ℝ) : AnalyticAt ℝ (fun x => ptL n x) x := by
  let g : (Fin n × Fin 4 → ℝ) →L[ℝ] (Fin n → Spacetime) := ContinuousLinearMap.pi fun i =>
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm : (Fin 4 → ℝ) →L[ℝ] Spacetime).comp
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin 4 => ℝ) (i, a))
  exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => Spacetime)).symm : (Fin n → Spacetime) →L[ℝ] Points n).comp g).analyticAt x

/-- Real coordinates of a point of the tube. -/
def crd {n : ℕ} (q : (Fin n → ℂ) × (Fin n → Space)) : Idx n → ℝ := fun k =>
  Sum.elim (fun b : Fin 2 => if b = 0 then (q.1 k.1).re else (q.1 k.1).im) (fun a => q.2 k.1 a) k.2

@[simp] lemma crd_re {n : ℕ} (q : (Fin n → ℂ) × (Fin n → Space)) (i : Fin n) : crd q (i, Sum.inl 0) = (q.1 i).re := by simp [crd]
@[simp] lemma crd_im {n : ℕ} (q : (Fin n → ℂ) × (Fin n → Space)) (i : Fin n) : crd q (i, Sum.inl 1) = (q.1 i).im := by simp [crd]
@[simp] lemma crd_sp {n : ℕ} (q : (Fin n → ℂ) × (Fin n → Space)) (i : Fin n) (a : Fin 3) : crd q (i, Sum.inr a) = q.2 i a := by simp [crd]

lemma crd_cont {n : ℕ} : Continuous (crd (n := n)) := by
  refine continuous_pi ?_
  rintro ⟨i, b | a⟩
  · by_cases hb : b = 0
    · simp only [crd, Sum.elim_inl, hb, if_true]; fun_prop
    · simp only [crd, Sum.elim_inl, hb, if_false]; fun_prop
  · simp only [crd, Sum.elim_inr]; fun_prop

/-- Euclidean correlations that are real-analytic when the time gaps are large have continuous
analytic continuations in the whole ordered tube. -/
theorem continuation_continuous {n : ℕ} (F : (Fin n → ℂ) → (Fin n → Space) → ℂ) (S : Points n → ℂ)
    (hF : ∀ X, DifferentiableOn ℂ (fun z => F z X) (Hierarchy.orderedTube n))
    (hroot : ∀ x : Points n, StrictMono (fun i => time (x i)) → F (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) = S x)
    (R : ℝ) (hS : ∀ x : Points n, StrictMono (fun i => time (x i)) →
      (∀ i j, i < j → R ≤ time (x j) - time (x i)) → AnalyticAt ℝ S x) :
    ContinuousOn (fun p : (Fin n → ℂ) × (Fin n → Space) => F p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) := by
  rintro ⟨z₀, X₀⟩ ⟨hz₀, -⟩
  obtain ⟨L₀, hL₀, hLL⟩ := disc_mem (fun i => (z₀ i).re) (fun i => (z₀ i).im) hz₀
  let L : ℝ := L₀ + ∑ i, ∑ j, |R / ((z₀ j).im - (z₀ i).im)|
  have hsum0 : 0 ≤ ∑ i, ∑ j, |R / ((z₀ j).im - (z₀ i).im)| := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hL1 : 1 ≤ L := by simp only [L]; linarith
  have hL := hLL L (by simp only [L]; linarith)
  have hgap : ∀ i j, i < j → R ≤ L * (z₀ j).im - L * (z₀ i).im := fun i j hij => by
    have hg : 0 < (z₀ j).im - (z₀ i).im := sub_pos.2 (hz₀ hij)
    have h2 : R / ((z₀ j).im - (z₀ i).im) ≤ L := by
      refine (le_abs_self _).trans (((Finset.single_le_sum (f := fun j => |R / ((z₀ j).im - (z₀ i).im)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |R / ((z₀ j).im - (z₀ i).im)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans ?_)
      simp only [L]; linarith
    rw [div_le_iff₀ hg] at h2
    linarith
  clear_value L
  let p₀ := crd (z₀, X₀)
  let D : ℂ × (Idx n → ℂ) → Fin n → ℂ := fun q => disc L q.1 (fun i => q.2 (i, Sum.inl 0)) (fun i => q.2 (i, Sum.inl 1))
  have hDc : Continuous D := disc_cont L
  let Xp : (Idx n → ℝ) → Fin n → Space := fun p i => WithLp.toLp 2 fun a => p (i, Sum.inr a)
  let f : ℂ → (Idx n → ℝ) → ℂ := fun z p => F (D (z, up p)) (Xp p)
  -- the disc of radius more than one
  have hDup : Continuous fun q : ℂ × (Idx n → ℝ) => D (q.1, up q.2) := hDc.comp (continuous_fst.prodMk (up_continuous.comp continuous_snd))
  obtain ⟨u, v, hu, hv, hsu, hpv, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1) (isCompact_singleton (x := p₀))
    ((tube_open n).preimage hDup) (by
      rintro ⟨z, p⟩ ⟨hz, hp⟩
      show D (z, up p) ∈ Hierarchy.orderedTube n
      rw [show p = p₀ from hp]
      have := hL z (by simpa using hz)
      simpa [D, up, p₀] using this)
  obtain ⟨ε, hε, hεu⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hu hsu
  rw [thickening_closedBall hε zero_le_one] at hεu
  obtain ⟨δ₁, hδ₁, hδv⟩ := Metric.isOpen_iff.1 hv p₀ (hpv rfl)
  -- the extension of the correlation
  let x₀ : Fin n × Fin 4 → ℝ := jc (fun i => L * (z₀ i).im) fun i a => X₀ i a
  have hx₀ : StrictMono fun i => time (ptL n x₀ i) := fun i j hij => by
    have : (z₀ i).im < (z₀ j).im := hz₀ hij
    change x₀ (i, Fin.last 3) < x₀ (j, Fin.last 3)
    simp only [x₀, jc_last]
    nlinarith
  have hSan : AnalyticAt ℝ (fun x => S (ptL n x)) x₀ :=
    (hS _ hx₀ fun i j hij => by
      change R ≤ x₀ (j, Fin.last 3) - x₀ (i, Fin.last 3)
      simp only [x₀, jc_last]
      exact hgap i j hij).comp (f := fun x => ptL n x) (ptL_analytic n x₀)
  obtain ⟨Gs, r₁, hr₁, hGs, hGS⟩ := complexify _ x₀ hSan
  obtain ⟨r₂, hr₂, hord⟩ : ∃ r₂ > 0, ∀ x ∈ ball x₀ r₂, StrictMono fun i => x (i, Fin.last 3) := by
    have ho : IsOpen {x : Fin n × Fin 4 → ℝ | (fun i => (x (i, Fin.last 3) : ℂ) * Complex.I) ∈ Hierarchy.orderedTube n} :=
      (tube_open n).preimage (by fun_prop)
    have hiff : ∀ x : Fin n × Fin 4 → ℝ, ((fun i => (x (i, Fin.last 3) : ℂ) * Complex.I) ∈ Hierarchy.orderedTube n) ↔ StrictMono fun i => x (i, Fin.last 3) := fun x => by
      simp [Hierarchy.orderedTube]
    obtain ⟨r₂, hr₂, h⟩ := Metric.isOpen_iff.1 ho x₀ ((hiff _).2 hx₀)
    exact ⟨r₂, hr₂, fun x hx => (hiff x).1 (h hx)⟩
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let J : ℂ × (Idx n → ℂ) → Fin n × Fin 4 → ℂ := fun q =>
    jc (fun i => L * q.2 (i, Sum.inl 1) + q.1 * ((1 - L) * q.2 (i, Sum.inl 1) - Complex.I * q.2 (i, Sum.inl 0))) fun i a => q.2 (i, Sum.inr a)
  have hJan : ∀ q, AnalyticAt ℂ J q := fun q => by
    refine AnalyticAt.pi ?_
    rintro ⟨i, a⟩
    have hpr : ∀ k : Idx n, AnalyticAt ℂ (fun q : ℂ × (Idx n → ℂ) => q.2 k) q := fun k =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx n => ℂ) k).comp (ContinuousLinearMap.snd ℂ ℂ (Idx n → ℂ))).analyticAt q
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simp only [J, jc_last]
      exact (analyticAt_const.mul (hpr _)).add (analyticAt_fst.mul ((analyticAt_const.mul (hpr _)).sub (analyticAt_const.mul (hpr _))))
    · simp only [J, jc_cast]; exact hpr _
  have hJ0 : J (0, up p₀) = up x₀ := by
    simp only [J, x₀, up_jc]
    congr 1
    · funext i; simp [up, p₀]
  have hGan : AnalyticAt ℂ (fun q => Gs (J q)) (0, up p₀) := by
    have h1 : AnalyticAt ℂ Gs (J (0, up p₀)) := by rw [hJ0]; exact hGs _ (mem_ball_self hr₁)
    exact h1.comp (hJan _)
  obtain ⟨δ₂, hδ₂, hnear⟩ : ∃ δ₂ > 0, ∀ q ∈ ball ((0 : ℂ), p₀) δ₂, ‖J (q.1, up q.2) - up x₀‖ < r / 3 := by
    have hJc : Continuous fun q : ℂ × (Idx n → ℝ) => J (q.1, up q.2) :=
      (continuous_iff_continuousAt.2 fun q => (hJan q).continuousAt).comp (continuous_fst.prodMk (up_continuous.comp continuous_snd))
    have h1 : ContinuousAt (fun q : ℂ × (Idx n → ℝ) => ‖J (q.1, up q.2) - up x₀‖) (0, p₀) := (hJc.sub continuous_const).norm.continuousAt
    have h2 : ‖J (0, up p₀) - up x₀‖ < r / 3 := by rw [hJ0, sub_self, norm_zero]; positivity
    exact Metric.eventually_nhds_iff_ball.1 (h1.eventually (gt_mem_nhds h2))
  obtain ⟨δ, hδ, hcont⟩ := hartogs p₀ f (ε + 1) (by linarith) (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    (fun p hp z hz => by
      have h1 : D (z, up p) ∈ Hierarchy.orderedTube n := huv (show ((z, p) : ℂ × (Idx n → ℝ)) ∈ u ×ˢ v from ⟨hεu hz, hδv (ball_subset_ball (min_le_left _ _) hp)⟩)
      have h2 := (hF (Xp p)).differentiableAt ((tube_open n).mem_nhds h1)
      have h3 : DifferentiableAt ℂ (fun z => D (z, up p)) z := disc_diff L _ _ z
      exact (h2.comp z h3).differentiableWithinAt)
    (fun q => Gs (J q)) hGan
    (fun p hp => by
      filter_upwards [ball_mem_nhds (0 : ℂ) hδ₂] with z hz
      have h1 := hnear (z, p) (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt hz ((mem_ball.1 hp).trans_le (min_le_right _ _)))
      exact ident F S hF hroot x₀ r hr Gs (hGs.mono (ball_subset_ball (min_le_left _ _)))
        (fun x hx => hGS x (ball_subset_ball (min_le_left _ _) hx)) (fun x hx => hord x (ball_subset_ball (min_le_right _ _) hx))
        _ (Xp p) h1)
  have h1 : ContinuousAt (fun q => f 1 (crd q)) (z₀, X₀) :=
    ContinuousAt.comp (g := f 1) (hcont.continuousAt (closedBall_mem_nhds p₀ hδ)) crd_cont.continuousAt
  have h2 : (fun q => f 1 (crd q)) = fun q : (Fin n → ℂ) × (Fin n → Space) => F q.1 q.2 := by
    funext q
    simp only [f]
    congr 1
    funext i
    simp only [D, disc, up, crd_re, crd_im]
    conv_rhs => rw [← Complex.re_add_im (q.1 i)]
    linear_combination (-(((q.1 i).re : ℝ) : ℂ)) * Complex.I_mul_I
  rw [h2] at h1
  exact h1.continuousWithinAt

/-- The same with local integrability. -/
theorem continuation_integrable {n : ℕ} (F : (Fin n → ℂ) → (Fin n → Space) → ℂ) (S : Points n → ℂ)
    (hF : ∀ X, DifferentiableOn ℂ (fun z => F z X) (Hierarchy.orderedTube n))
    (hroot : ∀ x : Points n, StrictMono (fun i => time (x i)) → F (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) = S x)
    (R : ℝ) (hS : ∀ x : Points n, StrictMono (fun i => time (x i)) →
      (∀ i j, i < j → R ≤ time (x j) - time (x i)) → AnalyticAt ℝ S x) :
    LocallyIntegrableOn (fun p : (Fin n → ℂ) × (Fin n → Space) => F p.1 p.2) (Hierarchy.orderedTube n ×ˢ univ) :=
  (continuation_continuous F S hF hroot R hS).locallyIntegrableOn ((tube_open n).measurableSet.prod MeasurableSet.univ)

end OMA.YMAnalytic
end
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro g C order T hp hS n v
  obtain ⟨R, hR⟩ := hS n v
  exact OMA.YMAnalytic.continuation_integrable (T.continuation v) (T.correlation (some T.selected) v)
    (hp.reconstruction.analytic v) (hp.reconstruction.root v) R hR
