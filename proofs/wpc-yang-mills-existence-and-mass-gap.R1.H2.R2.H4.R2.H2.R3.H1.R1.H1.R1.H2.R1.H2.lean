import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1_H2_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R2.H2.R3.H1.R1.H1.R1.H2.R1
-- Credit: @vince-gonzalez

/-!
# Steps at single lattice sites give steps of smeared means

One unit of time is a whole number of sites, so moving a test by it is a change of variables in the lattice sum
(`place_add`, `smear_step`), when the box is long enough that nothing wraps around. The number of pairs of sites in
a ball (`count`) times the height of a normed bump (`tests`) is bounded by one constant, and half of the rate
absorbs it (`means_of_sites`).
-/


section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace OMA.YMGap.Lattice


section Test
variable {n : ℕ}

lemma test_cont (t : WilsonFamily.SeparatedTest n) {f : Points n → ℂ} (hf : ContinuousOn f (WilsonFamily.separated n)) :
    Continuous fun x => t x * f x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport t
  · exact t.contDiff.continuous.continuousAt.mul (hf.continuousAt ((WilsonFamily.separated n).isOpen.mem_nhds (t.tsupport_subset hx)))
  · have h1 : (fun x => t x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport t).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    exact continuousAt_const.congr h1.symm

/-- A mean of a function over a small ball is near its value at the centre. -/
lemma mean_near (t : WilsonFamily.SeparatedTest n) {f : Points n → ℂ} (hf : ContinuousOn f (WilsonFamily.separated n))
    (ht : ∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) (h1 : ∫ x, t x = 1) {x0 : Points n} {δ ε : ℝ} (hs : tsupport t ⊆ Metric.ball x0 δ)
    (hε : ∀ x ∈ Metric.ball x0 δ, ‖f x - f x0‖ ≤ ε) : ‖(∫ x, t x * f x) - f x0‖ ≤ ε := by
  have hc := t.hasCompactSupport
  have i0 : Integrable (t : Points n → ℂ) := t.contDiff.continuous.integrable_of_hasCompactSupport hc
  have i1 : Integrable fun x => t x * f x := (test_cont t hf).integrable_of_hasCompactSupport hc.mul_right
  have e1 : (∫ x, t x * f x) - f x0 = ∫ x, t x * (f x - f x0) := by
    simp_rw [mul_sub]
    rw [integral_sub i1 (i0.mul_const _), integral_mul_const, h1, one_mul]
  have e2 : ∫ x, ‖t x‖ = 1 := by
    choose s s0 st using ht
    have h2 : ∀ x, ‖t x‖ = s x := fun x => by rw [st, Complex.norm_real, Real.norm_of_nonneg (s0 x)]
    simp_rw [h2]
    simp_rw [st] at h1
    rw [integral_complex_ofReal] at h1
    exact_mod_cast h1
  rw [e1]
  refine (norm_integral_le_of_norm_le (i0.norm.mul_const ε) (Eventually.of_forall fun x => ?_)).trans_eq (by rw [integral_mul_const, e2, one_mul])
  rw [norm_mul]
  by_cases hx : x ∈ tsupport t
  · exact mul_le_mul_of_nonneg_left (hε x (hs hx)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx]; simp

end Test

/-- A bound at infinitely many meshes in infinitely many boxes passes to the limit. -/
lemma limit_le {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ} {W : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ}
    (hC : C.Converges order W) {n : ℕ} (v : Fin n → C.Token) (t t' : WilsonFamily.SeparatedTest n) {B : ℝ}
    (h : ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ‖C.smear N (order k) v t - C.smear N (order k) v t'‖ ≤ B) :
    ‖(∫ x, t x * W v x) - ∫ x, t' x * W v x‖ ≤ B := by
  obtain ⟨a1, r1, b1, c1⟩ := hC n v t
  obtain ⟨a2, r2, b2, c2⟩ := hC n v t'
  refine le_of_tendsto_of_frequently (c1.sub c2).norm ((h.and_eventually (a1.and a2)).mono fun k ⟨hk, s1, s2⟩ => ?_)
  exact le_of_tendsto_of_frequently ((b1 _ s1).sub (b2 _ s2)).norm hk

lemma sep_line {n : ℕ} (hn : 1 ≤ n) : (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)] : Points 2) ∈ WilsonFamily.separated 2 := by
  have h : (EuclideanSpace.single timeAxis (n : ℝ) : Spacetime) ≠ 0 := fun h => by
    have := congrArg norm h
    rw [EuclideanSpace.norm_single, norm_zero, norm_eq_zero] at this
    exact (by omega : n ≠ 0) (by exact_mod_cast this)
  change Function.Injective ![(0 : Spacetime), EuclideanSpace.single timeAxis (n : ℝ)]
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij.symm h
  · exact absurd hij h
  · rfl

/-- **Small steps of lattice means give small steps in the selected vacuum**, if the other vacua do not cancel it. -/
theorem steps_of_lattice {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) {order : ℕ → ℕ} (hp : T.Properties order) (c S : T.Tag)
    (hA : ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤
      A * ‖T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖)
    (hL : ∃ v : Fin 2 → C.Token, T.project ∘ v = ![c, S] ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ t t' : WilsonFamily.SeparatedTest 2,
        (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t' x = s) ∧ ∫ x, t x = 1 ∧ ∫ x, t' x = 1 ∧
        tsupport t ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) δ ∧
        tsupport t' ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) δ ∧
        ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ‖C.smear N (order k) v t - C.smear N (order k) v t'‖ ≤ Real.exp (-(κ * n))) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop,
      ‖T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
        T.correlation (some T.selected) ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤ Real.exp (-(κ * n)) := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨v, hv, κ, hκ, hL⟩ := hL
  have hf : ContinuousOn (T.correlation none ![c, S]) (WilsonFamily.separated 2) := (hp.reconstruction.smooth none ![c, S]).continuousOn
  have near : ∀ x0 ∈ WilsonFamily.separated 2, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.ball x0 δ, ‖T.correlation none ![c, S] x - T.correlation none ![c, S] x0‖ ≤ ε := fun x0 h0 ε hε => by
    have h1 := hf.continuousAt ((WilsonFamily.separated 2).isOpen.mem_nhds h0)
    obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
    exact ⟨δ, hδ, fun x hx => by have := (h2 hx).le; rwa [dist_eq_norm] at this⟩
  have key : ∃ᶠ n : ℕ in atTop, ‖T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) -
      T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])‖ ≤ Real.exp (-(κ * n)) := by
    refine (hL.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨h, hn⟩ => le_of_forall_pos_le_add fun ε hε => ?_
    have s1 := sep_line hn
    have s2 := sep_line (show 1 ≤ n + 1 by omega)
    rw [Nat.cast_succ] at s2
    obtain ⟨d1, p1, q1⟩ := near _ s1 (ε / 2) (half_pos hε)
    obtain ⟨d2, p2, q2⟩ := near _ s2 (ε / 2) (half_pos hε)
    obtain ⟨t, t', a, a', b, b', u, u', hfr⟩ := h (min d1 d2) (lt_min p1 p2)
    have h1 := limit_le hp.wilson v t t' hfr
    rw [hv] at h1
    have h2 := mean_near t hf a b (u.trans (Metric.ball_subset_ball (min_le_left _ _))) q1
    have h3 := mean_near t' hf a' b' (u'.trans (Metric.ball_subset_ball (min_le_right _ _))) q2
    set X := ∫ x, t x * T.correlation none ![c, S] x
    set Y := ∫ x, t' x * T.correlation none ![c, S] x
    set a0 := T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)])
    set b0 := T.correlation none ![c, S] (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)])
    have e : a0 - b0 = (X - Y) - (X - a0) + (Y - b0) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (X - Y) (X - a0)
    linarith
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  have hlim : Tendsto (fun n : ℕ => |A| * Real.exp (-(κ / 2 * n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => κ / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul |A|
    simpa [Function.comp_def] using this
  refine (key.and_eventually ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds one_pos)))).mono fun n ⟨h, hn, hs⟩ => ?_
  refine (hA n hn).trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left h (abs_nonneg A)).trans ?_))
  have e : |A| * Real.exp (-(κ * n)) = (|A| * Real.exp (-(κ / 2 * n))) * Real.exp (-(κ / 2 * n)) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right hs.le (Real.exp_pos (-(κ / 2 * n))).le
  linarith

end OMA.YMGap.Lattice
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function
open scoped Topology ContDiff InnerProductSpace
noncomputable section

namespace OMA.YMGap.LatticePoint

lemma abs_add {l : ℕ} [NeZero l] (z : ZMod l) (D : ℤ) (h1 : -(l : ℤ) < (z.valMinAbs + D) * 2) (h2 : (z.valMinAbs + D) * 2 ≤ l) :
    (z + (D : ZMod l)).valMinAbs = z.valMinAbs + D := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨by simp, h1, h2⟩

lemma abs_sub {l : ℕ} [NeZero l] (z : ZMod l) (D : ℤ) (h1 : -(l : ℤ) < ((z + (D : ZMod l)).valMinAbs - D) * 2)
    (h2 : ((z + (D : ZMod l)).valMinAbs - D) * 2 ≤ l) :
    (z + (D : ZMod l)).valMinAbs = z.valMinAbs + D := by
  have : z.valMinAbs = (z + (D : ZMod l)).valMinAbs - D := by
    rw [ZMod.valMinAbs_spec]
    exact ⟨by simp, h1, h2⟩
  omega

section Shift
variable {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)

/-- The step of one unit of time on the lattice. -/
def unit : Site (C.period p * C.denominator N) :=
  Pi.single timeAxis (((C.denominator N).val : ℕ) : ZMod (C.period p * C.denominator N).val)

lemma unit_time (y : Site (C.period p * C.denominator N)) :
    (y + unit C N p) timeAxis = y timeAxis + (((C.denominator N).val : ℤ) : ZMod (C.period p * C.denominator N).val) := by
  change y timeAxis + (Pi.single timeAxis _ : Site (C.period p * C.denominator N)) timeAxis = _
  rw [Pi.single_eq_same, Int.cast_natCast]

lemma unit_ne (y : Site (C.period p * C.denominator N)) {i : Axis} (hi : i ≠ timeAxis) : (y + unit C N p) i = y i := by
  change y i + (Pi.single timeAxis _ : Site (C.period p * C.denominator N)) i = _
  rw [Pi.single_eq_of_ne hi, add_zero]

lemma place_add (y : Site (C.period p * C.denominator N))
    (h : |C.place N p y timeAxis| + 1 < (C.period p).val / 2 ∨ |C.place N p (y + unit C N p) timeAxis| + 1 < (C.period p).val / 2) :
    C.place N p (y + unit C N p) = C.place N p y + EuclideanSpace.single timeAxis 1 := by
  haveI : NeZero (C.period p * C.denominator N).val := ⟨(C.period p * C.denominator N).pos.ne'⟩
  have hD : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  have hl : (((C.period p * C.denominator N).val : ℤ) : ℝ) = (C.period p).val * (C.denominator N).val := by
    push_cast [PNat.mul_coe]; rfl
  have key : ∀ a : ℤ, |C.mesh N * (a : ℝ)| + 1 < (C.period p).val / 2 →
      |(a : ℝ)| * 2 + 2 * (C.denominator N).val < (C.period p).val * (C.denominator N).val := fun a ha => by
    have e : |C.mesh N * (a : ℝ)| = |(a : ℝ)| / (C.denominator N).val := by
      rw [abs_mul, WilsonFamily.mesh, abs_of_pos (inv_pos.2 hD)]; field_simp
    rw [e, div_add_one hD.ne', div_lt_iff₀ hD] at ha
    nlinarith
  have main : (y timeAxis + (((C.denominator N).val : ℤ) : ZMod (C.period p * C.denominator N).val)).valMinAbs =
      (y timeAxis).valMinAbs + ((C.denominator N).val : ℤ) := by
    rcases h with h | h
    · have h := key _ h
      have b := abs_le.1 (le_refl |((y timeAxis).valMinAbs : ℝ)|)
      refine abs_add _ _ ?_ ?_
      · have : -(((C.period p * C.denominator N).val : ℤ) : ℝ) < ((y timeAxis).valMinAbs + (C.denominator N).val) * 2 := by rw [hl]; nlinarith [b.1]
        exact_mod_cast this
      · have : ((y timeAxis).valMinAbs + (C.denominator N).val : ℝ) * 2 ≤ (((C.period p * C.denominator N).val : ℤ) : ℝ) := by rw [hl]; nlinarith [b.2]
        exact_mod_cast this
    · have e := unit_time C N p y
      have h := key ((y + unit C N p) timeAxis).valMinAbs h
      rw [e] at h
      set w := (y timeAxis + (((C.denominator N).val : ℤ) : ZMod (C.period p * C.denominator N).val)).valMinAbs with hw
      have b := abs_le.1 (le_refl |(w : ℝ)|)
      refine abs_sub _ _ ?_ ?_
      · rw [← hw]
        have : -(((C.period p * C.denominator N).val : ℤ) : ℝ) < ((w : ℝ) - (C.denominator N).val) * 2 := by rw [hl]; nlinarith [b.1]
        exact_mod_cast this
      · rw [← hw]
        have : ((w : ℝ) - (C.denominator N).val) * 2 ≤ (((C.period p * C.denominator N).val : ℤ) : ℝ) := by rw [hl]; nlinarith [b.2]
        exact_mod_cast this
  ext i
  by_cases hi : i = timeAxis
  · subst hi
    have e := unit_time C N p y
    change C.mesh N * (((y + unit C N p) timeAxis).valMinAbs : ℝ) = C.mesh N * ((y timeAxis).valMinAbs : ℝ) + (EuclideanSpace.single timeAxis (1 : ℝ) : Spacetime) timeAxis
    rw [e, main, show (EuclideanSpace.single timeAxis (1 : ℝ) : Spacetime) timeAxis = 1 by simp, WilsonFamily.mesh]
    push_cast
    rw [mul_add, inv_mul_cancel₀ hD.ne']
  · have e := unit_ne C N p y hi
    change C.mesh N * (((y + unit C N p) i).valMinAbs : ℝ) = C.mesh N * ((y i).valMinAbs : ℝ) + _
    rw [e]
    simp [PiLp.single_apply, hi]

/-- The places of two sites. -/
def two (x : Fin 2 → Site (C.period p * C.denominator N)) : Points 2 := WithLp.toLp 2 fun i => C.place N p (x i)

lemma coord_le (z w : Points 2) (i : Fin 2) (a : Axis) : |z i a - w i a| ≤ dist z w := by
  have h1 : ‖(z - w) i a‖ ≤ ‖(z - w) i‖ := PiLp.norm_apply_le _ a
  have h2 : ‖(z - w) i‖ ≤ ‖z - w‖ := PiLp.norm_apply_le _ i
  rw [dist_eq_norm]
  exact h1.trans h2

open Classical in
/-- The number of pairs of sites in a ball. -/
lemma count (x0 : Points 2) {ρ : ℝ} (h1 : 1 ≤ ρ * (C.denominator N).val) :
    ((Finset.univ.filter fun x => two C N p x ∈ Metric.ball x0 ρ).card : ℝ) ≤ (3 * (ρ * (C.denominator N).val)) ^ 8 := by
  have hD : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  set D : ℝ := ((C.denominator N).val : ℝ)
  let I : Fin 2 × Axis → Finset ℤ := fun q => Finset.Icc ⌈(x0 q.1 q.2 - ρ) * D⌉ ⌊(x0 q.1 q.2 + ρ) * D⌋
  have hc : ∀ q, ((I q).card : ℝ) ≤ 3 * (ρ * D) := fun q => by
    simp only [I, Int.card_Icc]
    have a := Int.le_ceil ((x0 q.1 q.2 - ρ) * D)
    have b := Int.floor_le ((x0 q.1 q.2 + ρ) * D)
    have : ((⌊(x0 q.1 q.2 + ρ) * D⌋ + 1 - ⌈(x0 q.1 q.2 - ρ) * D⌉).toNat : ℝ) = ((max (⌊(x0 q.1 q.2 + ρ) * D⌋ + 1 - ⌈(x0 q.1 q.2 - ρ) * D⌉) 0 : ℤ) : ℝ) := by
      rw [← Int.toNat_eq_max]; rfl
    rw [this, Int.cast_max]
    refine max_le ?_ (by push_cast; linarith)
    push_cast
    nlinarith
  have hle : (Finset.univ.filter fun x => two C N p x ∈ Metric.ball x0 ρ).card ≤ (Fintype.piFinset I).card := by
    refine Finset.card_le_card_of_injOn (fun x q => (x q.1 q.2).valMinAbs) ?_ ?_
    · intro x hx
      have hx := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun q => ?_)
      have h2 := (coord_le (two C N p x) x0 q.1 q.2).trans_lt (Metric.mem_ball.1 hx)
      have e : two C N p x q.1 q.2 = D⁻¹ * ((x q.1 q.2).valMinAbs : ℝ) := rfl
      rw [e, abs_lt] at h2
      have e2 : ((x q.1 q.2).valMinAbs : ℝ) = D⁻¹ * ((x q.1 q.2).valMinAbs : ℝ) * D := by field_simp
      refine Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
      · rw [e2]; exact mul_le_mul_of_nonneg_right (by linarith [h2.1]) hD.le
      · rw [e2]; exact mul_le_mul_of_nonneg_right (by linarith [h2.2]) hD.le
    · intro x _ y _ h
      funext i a
      exact ZMod.injective_valMinAbs (congrFun h (i, a))
  have h8 : ((Fintype.piFinset I).card : ℝ) ≤ (3 * (ρ * D)) ^ 8 := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (Finset.prod_le_prod (fun q _ => Nat.cast_nonneg _) fun q _ => hc q).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (Nat.cast_le.2 hle).trans h8

/-- **A test moved by one unit of time**: the difference of the two means is a mean of steps of the lattice moments. -/
lemma smear_step (v : Fin 2 → C.Token) (t t' : WilsonFamily.SeparatedTest 2) {n : ℕ} {ρ B ε : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hs : ∀ z, t z ≠ 0 → z ∈ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) ρ)
    (hb : ∀ z, ‖t z‖ ≤ B) (ht : ∀ z, t' z = t (z - WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis 1]))
    (hP : (n : ℝ) + ρ + 2 < (C.period p).val / 2) (hD : 1 ≤ ρ * (C.denominator N).val)
    (h : ∀ x y : Site (C.period p * C.denominator N), ‖C.place N p x‖ < ρ → ‖C.place N p y - EuclideanSpace.single timeAxis (n : ℝ)‖ < ρ →
      ‖C.finiteMoment N p v ![x, y] - C.finiteMoment N p v ![x, y + unit C N p]‖ ≤ ε) :
    ‖C.smear N p v t - C.smear N p v t'‖ ≤ (3 * ρ) ^ 8 * B * ε := by
  classical
  have hD0 : (0 : ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
  set x0 : Points 2 := WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)] with hx0
  set a : Points 2 := WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis 1] with ha
  let s : Fin 2 → Site (C.period p * C.denominator N) := ![0, unit C N p]
  have x0t : x0 1 timeAxis = n := by simp [hx0]
  have a_t : a 1 timeAxis = 1 := by simp [ha]
  have move : ∀ x : Fin 2 → Site (C.period p * C.denominator N),
      (|C.place N p (x 1) timeAxis| + 1 < (C.period p).val / 2 ∨ |C.place N p (x 1 + unit C N p) timeAxis| + 1 < (C.period p).val / 2) →
      two C N p (x + s) = two C N p x + a := fun x hx => by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change C.place N p (x 0 + 0) = C.place N p (x 0) + 0
      rw [add_zero, add_zero]
    · exact place_add C N p (x 1) hx
  have same : ∀ x, t' (two C N p (x + s)) = t (two C N p x) := fun x => by
    rw [ht]
    by_cases h1 : t (two C N p x) = 0
    · rw [h1]
      by_contra h2
      have h3 := (coord_le _ x0 1 timeAxis).trans_lt (Metric.mem_ball.1 (hs _ h2))
      rw [x0t] at h3
      have e : (two C N p (x + s) - a) 1 timeAxis = C.place N p (x 1 + unit C N p) timeAxis - 1 := by
        rw [← a_t]; rfl
      rw [e, abs_lt] at h3
      have h4 := move x (Or.inr (by
        have : |C.place N p (x 1 + unit C N p) timeAxis| ≤ n + 1 + ρ := abs_le.2 ⟨by linarith [h3.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith [h3.2]⟩
        linarith))
      rw [h4, add_sub_cancel_right] at h2
      exact h2 h1
    · have h3 := (coord_le _ x0 1 timeAxis).trans_lt (Metric.mem_ball.1 (hs _ h1))
      rw [x0t] at h3
      change |C.place N p (x 1) timeAxis - n| < ρ at h3
      rw [abs_lt] at h3
      rw [move x (Or.inl (by
        have : |C.place N p (x 1) timeAxis| ≤ n + ρ := abs_le.2 ⟨by linarith [h3.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)], by linarith [h3.2]⟩
        linarith)), add_sub_cancel_right]
  have e1 : C.smear N p v t - C.smear N p v t' = (C.mesh N : ℂ) ^ (4 * 2) *
      ∑ x, t (two C N p x) * (C.finiteMoment N p v x - C.finiteMoment N p v (x + s)) := by
    unfold WilsonFamily.smear
    rw [← mul_sub]
    congr 1
    rw [← Equiv.sum_comp (Equiv.addRight s) (fun x => t' (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p v x), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := same x
    change t (two C N p x) * _ - t' (two C N p (x + s)) * C.finiteMoment N p v (x + s) = _
    rw [this, mul_sub]
  have e2 : ‖∑ x, t (two C N p x) * (C.finiteMoment N p v x - C.finiteMoment N p v (x + s))‖ ≤
      (3 * (ρ * (C.denominator N).val)) ^ 8 * (B * ε) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => two C N p x ∈ Metric.ball x0 ρ)]
    have z : ∑ x ∈ Finset.univ.filter (fun x => ¬ two C N p x ∈ Metric.ball x0 ρ),
        ‖t (two C N p x) * (C.finiteMoment N p v x - C.finiteMoment N p v (x + s))‖ = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have : t (two C N p x) = 0 := by
          by_contra h0
          exact (Finset.mem_filter.1 hx).2 (hs _ h0)
        rw [this, zero_mul, norm_zero]
    rw [z, add_zero]
    refine (Finset.sum_le_card_nsmul _ _ (B * ε) fun x hx => ?_).trans ?_
    · have hx := Metric.mem_ball.1 (Finset.mem_filter.1 hx).2
      rw [norm_mul]
      refine mul_le_mul (hb _) ?_ (norm_nonneg _) hB
      have q : ∀ i, ‖(two C N p x - x0) i‖ < ρ := fun i => (PiLp.norm_apply_le _ i).trans_lt (by rwa [← dist_eq_norm])
      have q0 : ‖C.place N p (x 0)‖ < ρ := by
        have := q 0
        change ‖C.place N p (x 0) - 0‖ < ρ at this
        rwa [sub_zero] at this
      have r1 : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
      have r2 : ![x 0, x 1 + unit C N p] = x + s := by
        funext i; fin_cases i
        · change x 0 = x 0 + 0; rw [add_zero]
        · rfl
      have := h (x 0) (x 1) q0 (q 1)
      rwa [r1, r2] at this
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (count C N p x0 hD) (mul_nonneg hB hε)
  rw [e1, norm_mul]
  have e3 : ‖(C.mesh N : ℂ) ^ (4 * 2)‖ = ((C.denominator N).val : ℝ)⁻¹ ^ 8 := by
    rw [norm_pow, Complex.norm_real, WilsonFamily.mesh, Real.norm_of_nonneg (inv_pos.2 hD0).le]
  rw [e3]
  refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq ?_
  field_simp

end Shift

lemma rank : Module.finrank ℝ (Points 2) = 8 := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin 2 → Spacetime)).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Two tests, one the other moved by one unit of time, with a height that only depends on the radius. -/
lemma tests : ∃ V : ℝ, 0 < V ∧ ∀ (x0 a : Points 2) (ρ : ℝ), 0 < ρ → Metric.ball x0 ρ ⊆ WilsonFamily.separated 2 →
    Metric.ball (x0 + a) ρ ⊆ WilsonFamily.separated 2 → ∃ t t' : WilsonFamily.SeparatedTest 2,
      (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t' x = s) ∧ ∫ x, t x = 1 ∧ ∫ x, t' x = 1 ∧
      tsupport t ⊆ Metric.ball x0 ρ ∧ tsupport t' ⊆ Metric.ball (x0 + a) ρ ∧ (∀ z, t' z = t (z - a)) ∧
      ∀ z, ‖t z‖ ≤ 1 / ((ρ / 4) ^ 8 * V) := by
  refine ⟨volume.real (Metric.ball (0 : Points 2) 1), ?_, fun x0 a ρ hρ h1 h2 => ?_⟩
  · exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let b : ContDiffBump x0 := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let f : Points 2 → ℂ := fun z => ((b.normed volume z : ℝ) : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have s0 : ∀ z, f z ≠ 0 → z ∈ Metric.closedBall x0 (ρ / 2) := fun z hz => by
    have : b.normed volume z ≠ 0 := fun h => hz (by simp only [f, h, Complex.ofReal_zero])
    have h3 : z ∈ support (b.normed volume) := this
    rw [b.support_normed_eq] at h3
    exact Metric.ball_subset_closedBall h3
  have s1 : tsupport f ⊆ Metric.closedBall x0 (ρ / 2) := closure_minimal (fun z hz => s0 z hz) Metric.isClosed_closedBall
  have s2 : tsupport (fun z => f (z - a)) ⊆ Metric.closedBall (x0 + a) (ρ / 2) :=
    closure_minimal (fun z hz => by
      have := Metric.mem_closedBall.1 (s0 _ hz)
      rw [Metric.mem_closedBall, dist_eq_norm]
      rw [dist_eq_norm] at this
      rwa [show z - (x0 + a) = z - a - x0 by abel]) Metric.isClosed_closedBall
  have c1 : Metric.closedBall x0 (ρ / 2) ⊆ Metric.ball x0 ρ := Metric.closedBall_subset_ball (by linarith)
  have c2 : Metric.closedBall (x0 + a) (ρ / 2) ⊆ Metric.ball (x0 + a) ρ := Metric.closedBall_subset_ball (by linarith)
  have i1 : ∫ z, f z = 1 := by
    simp only [f]
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  refine ⟨⟨f, hf, (isCompact_closedBall x0 (ρ / 2)).of_isClosed_subset (isClosed_tsupport _) s1, s1.trans (c1.trans h1)⟩,
    ⟨fun z => f (z - a), hf.comp (contDiff_id.sub contDiff_const),
      (isCompact_closedBall (x0 + a) (ρ / 2)).of_isClosed_subset (isClosed_tsupport _) s2, s2.trans (c2.trans h2)⟩,
    fun x => ⟨_, b.nonneg_normed x, rfl⟩, fun x => ⟨_, b.nonneg_normed (x - a), rfl⟩, i1, ?_, s1.trans c1, s2.trans c2, fun z => rfl, fun z => ?_⟩
  · exact (integral_sub_right_eq_self f a).trans i1
  · change ‖((b.normed volume z : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed z)]
    refine (b.normed_le_div_measure_closedBall_rIn volume z).trans_eq ?_
    rw [Measure.addHaar_real_closedBall volume x0 (by positivity : (0 : ℝ) ≤ ρ / 4), rank]

/-- **Steps at single sites give steps of means.** -/
theorem means_of_sites {g : GaugeGroup} (C : WilsonFamily g) {order : ℕ → ℕ} (ho : StrictMono order) (v : Fin 2 → C.Token)
    (h : ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∃ r : ℝ, 0 < r ∧ ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∀ x y : Site (C.period (order k) * C.denominator N), ‖C.place N (order k) x‖ < r →
        ‖C.place N (order k) y - EuclideanSpace.single timeAxis (n : ℝ)‖ < r →
        ‖C.finiteMoment N (order k) v ![x, y] - C.finiteMoment N (order k) v ![x, y + unit C N (order k)]‖ ≤ Real.exp (-(κ * n))) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ →
      ∃ t t' : WilsonFamily.SeparatedTest 2,
        (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t x = s) ∧ (∀ x, ∃ s : ℝ, 0 ≤ s ∧ t' x = s) ∧ ∫ x, t x = 1 ∧ ∫ x, t' x = 1 ∧
        tsupport t ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)]) δ ∧
        tsupport t' ⊆ Metric.ball (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)]) δ ∧
        ∃ᶠ k : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ‖C.smear N (order k) v t - C.smear N (order k) v t'‖ ≤ Real.exp (-(κ * n)) := by
  obtain ⟨κ, hκ, h⟩ := h
  obtain ⟨V, hV, mk⟩ := tests
  let K : ℝ := 12 ^ 8 / V
  have hK : 0 < K := by positivity
  have hlim : Tendsto (fun n : ℕ => K * Real.exp (-(κ / 2 * n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => κ / 2 * (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul K
    simpa [Function.comp_def] using this
  refine ⟨κ / 2, half_pos hκ, (h.and_eventually ((eventually_ge_atTop 1).and (hlim.eventually (gt_mem_nhds one_pos)))).mono
    fun n ⟨⟨r, hr, h⟩, hn, hs⟩ δ hδ => ?_⟩
  have s1 := OMA.YMGap.Lattice.sep_line hn
  have s2 := OMA.YMGap.Lattice.sep_line (show 1 ≤ n + 1 by omega)
  rw [Nat.cast_succ] at s2
  have ea : (WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis ((n : ℝ) + 1)] : Points 2) =
      WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis (n : ℝ)] + WithLp.toLp 2 ![0, EuclideanSpace.single timeAxis 1] := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact (add_zero (0 : Spacetime)).symm
    · change (EuclideanSpace.single timeAxis ((n : ℝ) + 1) : Spacetime) = EuclideanSpace.single timeAxis (n : ℝ) + EuclideanSpace.single timeAxis 1
      ext i
      by_cases hi : i = timeAxis <;> simp [PiLp.single_apply, hi]
  obtain ⟨d1, p1, q1⟩ := Metric.isOpen_iff.1 (WilsonFamily.separated 2).isOpen _ s1
  obtain ⟨d2, p2, q2⟩ := Metric.isOpen_iff.1 (WilsonFamily.separated 2).isOpen _ s2
  let ρ := min (min d1 d2) (min r δ)
  have hρ : 0 < ρ := lt_min (lt_min p1 p2) (lt_min hr hδ)
  have l1 : ρ ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ρ ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : ρ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  rw [ea] at q2 ⊢
  obtain ⟨t, t', a1, a2, b1, b2, u1, u2, ht, hb⟩ := mk _ _ ρ hρ ((Metric.ball_subset_ball l1).trans q1) ((Metric.ball_subset_ball l2).trans q2)
  refine ⟨t, t', a1, a2, b1, b2, u1.trans (Metric.ball_subset_ball l4), u2.trans (Metric.ball_subset_ball l4), ?_⟩
  have hP : ∀ᶠ k : ℕ in atTop, (n : ℝ) + ρ + 2 < (C.period (order k)).val / 2 := by
    have h1 : Tendsto (fun k => ((C.period (order k)).val : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (C.periodStrict.tendsto_atTop.comp ho.tendsto_atTop)
    filter_upwards [h1.eventually_gt_atTop (2 * ((n : ℝ) + ρ + 2))] with k hk
    linarith
  have hD : ∀ᶠ N : ℕ in atTop, 1 ≤ ρ * (C.denominator N).val := by
    have h1 : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
    exact (h1.const_mul_atTop hρ).eventually_ge_atTop 1
  refine (h.and_eventually hP).mono fun k ⟨hk, hPk⟩ => (hk.and_eventually hD).mono fun N ⟨hN, hDN⟩ => ?_
  refine (smear_step C N (order k) v t t' hρ (by positivity) (Real.exp_pos _).le (fun z hz => u1 (subset_tsupport _ hz)) hb ht hPk hDN
    fun x y hx hy => hN x y (hx.trans_le l3) (hy.trans_le l3)).trans ?_
  have e1 : (3 * ρ) ^ 8 * (1 / ((ρ / 4) ^ 8 * V)) = K := by
    simp only [K]; field_simp; norm_num
  have e2 : Real.exp (-(κ * n)) = Real.exp (-(κ / 2 * n)) * Real.exp (-(κ / 2 * n)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, ← mul_assoc]
  have := mul_le_mul_of_nonneg_right hs.le (Real.exp_pos (-(κ / 2 * n))).le
  linarith

end OMA.YMGap.LatticePoint
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R2_H2_R3_H1_R1_H1_R1_H2_R1.H2 :=
  fun _ C _ ho v h => OMA.YMGap.LatticePoint.means_of_sites C ho v h
