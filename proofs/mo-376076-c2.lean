import OMAStatements.S_mo_376076_c2
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A simple negative periodic eigenvalue and a sharp weighted test

Source: https://mathoverflow.net/questions/376076

We construct a positive eigenfunction from two scalar first-order
solvers, a contracted resolvent equation, and a direct estimate on
relative spreads of normalized iterates of a positive operator.
The logarithmic derivative gives the ground-state transform and
simplicity. A second square completion proves the weighted test,
including the equality case. The sharp examples have a polynomial
positive ground state with eigenvalue zero.
-/

open Filter Topology Set OMA.S_mo_376076_c2

namespace OMA.P_mo_376076_c2

/-! ## Positive operators and a resolvent -/

/-- A bound on the relative spread up to an arbitrary positive scaling. -/
def Spread {X : Type} [TopologicalSpace X] (ε : ℝ) (u v : C(X, ℝ)) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b - a ≤ ε * a ∧ a • u ≤ v ∧ v ≤ b • u

section

variable {X : Type} [TopologicalSpace X]

theorem spread_step (T : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) {δ ε : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    (ht : ∀ f, 0 ≤ f → ∀ x y, δ * T f x ≤ T f y)
    {u v : C(X, ℝ)} (hu : 0 ≤ u) (o : X) (ho : 0 < T u o) (hs : Spread ε u v) :
    Spread ((1 - δ ^ 2) * ε) (T u) (T v) := by
  obtain ⟨a, b, ha, hab, he, hL, hR⟩ := hs
  have hl (x : X) : δ * (T v o - a * T u o) ≤ T v x - a * T u x := by
    simpa using ht (v - a • u) (fun t => sub_nonneg.mpr (hL t)) o x
  have hr (x : X) : δ * (b * T u o - T v o) ≤ b * T u x - T v x := by
    simpa using ht (b • u - v) (fun t => sub_nonneg.mpr (hR t)) o x
  let t := T v o / T u o
  have et : t * T u o = T v o := div_mul_cancel₀ _ ho.ne'
  have l : a ≤ t := (le_div_iff₀ ho).mpr (sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (by linarith only [hl o] : 0 ≤ (1 - δ) * (T v o - a * T u o))
      (sub_pos.mpr h1)))
  have r : t ≤ b := (div_le_iff₀ ho).mpr (sub_nonneg.mp
    (nonneg_of_mul_nonneg_right (by linarith only [hr o] : 0 ≤ (1 - δ) * (b * T u o - T v o))
      (sub_pos.mpr h1)))
  have hq : 0 ≤ 1 - δ ^ 2 := by nlinarith
  have la : a ≤ a + δ ^ 2 * (t - a) := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr l))
  have hp := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hab).trans he) ha
  refine ⟨_, b - δ ^ 2 * (b - t), ha.trans_le la, ?_, ?_, fun x => ?_, fun x => ?_⟩
  · linarith only [mul_nonneg hq (sub_nonneg.mpr hab)]
  · linarith only [mul_le_mul_of_nonneg_left he hq, mul_le_mul_of_nonneg_left la (mul_nonneg hq hp)]
  · change (a + δ ^ 2 * (t - a)) * T u x ≤ T v x
    linarith only [hl x, congrArg (δ * ·) et,
      mul_le_mul_of_nonneg_left (ht u hu x o) (mul_nonneg hδ.le (sub_nonneg.mpr l))]
  · change T v x ≤ (b - δ ^ 2 * (b - t)) * T u x
    linarith only [hr x, congrArg (δ * ·) et,
      mul_le_mul_of_nonneg_left (ht u hu x o) (mul_nonneg hδ.le (sub_nonneg.mpr r))]

theorem Spread.scale {ε s t : ℝ} {u v : C(X, ℝ)} (h : Spread ε u v)
    (hs : 0 < s) (ht : 0 < t) : Spread ε (s • u) (t • v) := by
  obtain ⟨a, b, ha, hab, he, hl, hr⟩ := h
  refine ⟨t * a / s, t * b / s, by positivity,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab ht.le) hs.le, ?_, ?_, ?_⟩
  · rw [← sub_div, ← mul_sub, ← mul_div_assoc, mul_left_comm ε]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he ht.le) hs.le
  · simpa only [smul_smul, div_mul_cancel₀ _ hs.ne'] using
      (show t • a • u ≤ t • v from fun x => mul_le_mul_of_nonneg_left (hl x) ht.le)
  · simpa only [smul_smul, div_mul_cancel₀ _ hs.ne'] using
      (show t • v ≤ t • b • u from fun x => mul_le_mul_of_nonneg_left (hr x) ht.le)

theorem lower (G : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) {c : ℝ}
    (hg : ∀ f, 0 ≤ f → 0 ≤ G f) (hone : ∀ x, G 1 x = c)
    {f : C(X, ℝ)} {b : ℝ} (hb : ∀ x, b ≤ f x) (x : X) : b * c ≤ G f x := by
  have h : 0 ≤ f - b • (1 : C(X, ℝ)) := fun t => sub_nonneg.mpr (by simpa using hb t)
  simpa [hone, sub_nonneg] using hg _ h x

end

section

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem Spread.bound {ε B : ℝ} {u v : C(X, ℝ)}
    (h : Spread ε u v) (o : X) (ho : u o = 1) (hv : v o = 1)
    (hu : 0 ≤ u) (hb : ∀ x, u x ≤ B) : dist u v ≤ ε * B := by
  obtain ⟨a, b, ha, hab, he, hl, hr⟩ := h
  have h1 : a ≤ 1 ∧ 1 ≤ b := by simpa [ho, hv] using And.intro (hl o) (hr o)
  have hp := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hab).trans he) ha
  rw [dist_eq_norm, ContinuousMap.norm_le _ (mul_nonneg hp ((hu o).trans (hb o)))]
  intro x
  refine le_trans ?_ (mul_le_mul (he.trans (mul_le_of_le_one_right hp h1.1)) (hb x) (hu x) hp)
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_le]
  constructor
  all_goals linarith only [show a * u x ≤ v x from hl x, show v x ≤ b * u x from hr x,
    mul_le_of_le_one_left (show 0 ≤ u x from hu x) h1.1,
    le_mul_of_one_le_left (show 0 ≤ u x from hu x) h1.2]

theorem positive_eigen (T : C(X, ℝ) →L[ℝ] C(X, ℝ)) {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1)
    (ht : ∀ f, 0 ≤ f → ∀ x y, δ * T f x ≤ T f y)
    (o : X) (hT : 0 < T 1 o) :
    ∃ (u : C(X, ℝ)) (r : ℝ), (∀ x, 0 < u x) ∧ 0 < r ∧ T u = r • u := by
  let F (u : C(X, ℝ)) := (T u o)⁻¹ • T u
  let u (n : ℕ) := F^[n] (1 : C(X, ℝ))
  have nextu (n) : u (n + 1) = F (u n) := Function.iterate_succ_apply' F n _
  have pos (v : C(X, ℝ)) (hv : ∀ x, δ ≤ v x) : 0 < T v o := by
    have h : 0 ≤ v - δ • (1 : C(X, ℝ)) := fun x => sub_nonneg.mpr (by simpa using hv x)
    have hd : δ * (T v o - δ * T 1 o) ≤ T v o - δ * T 1 o := by simpa using ht _ h o o
    exact lt_of_not_ge fun hz => by
      linarith only [hd, mul_pos (sub_pos.mpr h1) (sub_pos.mpr (hz.trans_lt (mul_pos hδ hT)))]
  have bounds (n : ℕ) : u n o = 1 ∧ (∀ x, δ ≤ u n x) ∧ ∀ x, u n x ≤ δ⁻¹ := by
    induction n
    case zero => exact ⟨rfl, fun _ => h1.le, fun _ => (one_le_inv₀ hδ).mpr h1.le⟩
    case succ n ih =>
      have hp := pos _ ih.2.1
      have hn : 0 ≤ u n := fun x => hδ.le.trans (ih.2.1 x)
      simp only [nextu, F, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.ne',
        true_and, le_inv_mul_iff₀ hp, inv_mul_le_iff₀ hp, ← div_eq_mul_inv, le_div_iff₀ hδ]
      exact ⟨fun x => (mul_comm _ δ).le.trans (ht _ hn o x),
        fun x => (mul_comm _ δ).le.trans (ht _ hn x o)⟩
  have hp (n : ℕ) := pos (u n) (bounds n).2.1
  have hn (n : ℕ) : 0 ≤ u n := fun x => hδ.le.trans ((bounds n).2.1 x)
  have decay (n m : ℕ) :
      Spread ((1 - δ ^ 2) ^ n * ((δ⁻¹ - δ) / δ)) (u n) (u (m + n)) := by
    induction n
    case zero =>
      refine ⟨δ, δ⁻¹, hδ, h1.le.trans ((one_le_inv₀ hδ).mpr h1.le), ?_, ?_, ?_⟩
      all_goals simp [div_mul_cancel₀ _ hδ.ne', ContinuousMap.le_def, show u 0 = 1 from rfl,
        (bounds m).2.1, (bounds m).2.2]
    case succ n ih =>
      rw [pow_succ', mul_assoc, ← Nat.add_assoc, nextu, nextu (m + n)]
      exact (spread_step T.toLinearMap hδ h1 ht (hn n) o (hp n) ih).scale
        (inv_pos.mpr (hp n)) (inv_pos.mpr (hp (m + n)))
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    have h0 : 1 - δ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨by nlinarith, sub_lt_self _ (by positivity)⟩
    have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.1 h0.2).mul_const
      ((δ⁻¹ - δ) / δ)).mul_const δ⁻¹
    obtain ⟨n, hen⟩ := (hlim.eventually (gt_mem_nhds (by simpa using hε :
      0 * ((δ⁻¹ - δ) / δ) * δ⁻¹ < ε))).exists
    refine ⟨n, fun m hm => ?_⟩
    simpa only [Nat.sub_add_cancel hm, dist_comm] using
      ((decay n (m - n)).bound o (bounds n).1 (bounds _).1 (hn n) (bounds n).2.2).trans_lt hen
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  have hlow (x : X) : δ ≤ v x := ge_of_tendsto'
    (((continuous_eval_const (F := C(X, ℝ)) x).tendsto v).comp hv) (fun n => (bounds n).2.1 x)
  have htend := (T.continuous.tendsto v).comp hv
  have eq (n) : T (u n) = T (u n) o • u (n + 1) := by
    simp [nextu, F, smul_smul, (hp n).ne']
  exact ⟨v, T v o, fun x => hδ.trans_le (hlow x), pos v hlow,
    tendsto_nhds_unique (htend.congr' (Eventually.of_forall eq))
      ((((continuous_eval_const (F := C(X, ℝ)) o).tendsto (T v)).comp htend).smul
        ((tendsto_add_atTop_iff_nat 1).mpr hv))⟩

theorem inverse_shift (G : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) (V : C(X, ℝ))
    {c : ℝ} (hc : 0 < c) (hsmall : c * ‖V‖ < 1)
    (hg : ∀ f, ‖G f‖ ≤ c * ‖f‖) :
    ∃ T : C(X, ℝ) →L[ℝ] C(X, ℝ), ∀ f, T f = G (f + V * T f) := by
  let A := G.mkContinuous c hg
  let P := (LinearMap.mul ℝ C(X, ℝ) V).mkContinuous ‖V‖ (norm_mul_le V)
  let F (T : C(X, ℝ) →L[ℝ] C(X, ℝ)) := A + (A.comp P).comp T
  have hB : ‖A.comp P‖ ≤ c * ‖V‖ := (A.opNorm_comp_le P).trans
    (mul_le_mul (A.opNorm_le_bound hc.le hg) (P.opNorm_le_bound (norm_nonneg V)
      (norm_mul_le V)) (norm_nonneg P) hc.le)
  have hF : ContractingWith ⟨c * ‖V‖, by positivity⟩ F := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun S T => ?_⟩
    simp only [dist_eq_norm, F, add_sub_add_left_eq_sub, ← ContinuousLinearMap.comp_sub]
    exact ((A.comp P).opNorm_comp_le (S - T)).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  exact ⟨ContractingWith.fixedPoint F hF, fun f =>
    (congrArg (fun T : C(X, ℝ) →L[ℝ] C(X, ℝ) => T f) hF.fixedPoint_isFixedPt).symm.trans
      (G.map_add f _).symm⟩

theorem pos_bound (G : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) {c : ℝ} (hc : 0 < c)
    (hg : ∀ f, 0 ≤ f → 0 ≤ G f) (hone : ∀ x, G 1 x = c)
    (f : C(X, ℝ)) : ‖G f‖ ≤ c * ‖f‖ := by
  have h (t : X) : -‖f‖ ≤ f t ∧ f t ≤ ‖f‖ := abs_le.mp (f.norm_coe_le_norm t)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => abs_le.mpr ⟨?_, ?_⟩
  · simpa [mul_comm] using lower G hg hone (fun t => (h t).1) x
  · simpa [mul_comm] using lower G hg hone (f := -f) (b := -‖f‖)
      (fun t => neg_le_neg (h t).2) x

theorem shifted_eigen (G : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)) {c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (h1 : δ < 1)
    (hg : ∀ f, 0 ≤ f → 0 ≤ G f) (hone : ∀ x, G 1 x = c)
    (hd : ∀ f, 0 ≤ f → ∀ x y, δ * G f x ≤ G f y)
    (V : C(X, ℝ)) (hV : 0 ≤ V) (hsmall : c * ‖V‖ < 1) (o : X) :
    ∃ (u : C(X, ℝ)) (r : ℝ), (∀ x, 0 < u x) ∧ 0 < r ∧ G (u + V * (r • u)) = r • u := by
  obtain ⟨T, ht⟩ := inverse_shift G V hc hsmall (pos_bound G hc hg hone)
  have pos (f) (hf : 0 ≤ f) : 0 ≤ T f := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn ⟨o, mem_univ o⟩ (T f).continuous.continuousOn
    refine fun y => le_trans (b := T f x) (le_of_not_gt fun hn => ?_) (hx (mem_univ y))
    have hlow (t) : ‖V‖ * T f x ≤ (f + V * T f) t :=
      (mul_le_mul_of_nonpos_right (le_trans (le_abs_self _) (V.norm_coe_le_norm t)) hn.le).trans
        ((mul_le_mul_of_nonneg_left (hx (mem_univ t)) (hV t)).trans (le_add_of_nonneg_left (hf t)))
    have hm := lower G hg hone hlow x
    rw [← ht f] at hm
    linarith only [hm, mul_lt_mul_of_neg_right hsmall (show T f x < 0 from hn)]
  have spread (f) (hf : 0 ≤ f) (x y) : δ * T f x ≤ T f y := by
    rw [ht f]
    exact hd (f + V * T f) (fun t => add_nonneg (hf t) (mul_nonneg (hV t) (pos f hf t))) x y
  have hT : 0 < T 1 o := by
    rw [ht, map_add, ContinuousMap.add_apply, hone]
    exact add_pos_of_pos_of_nonneg hc (hg (V * T 1)
      (fun t => mul_nonneg (hV t) (pos 1 (fun _ => zero_le_one) t)) o)
  obtain ⟨u, r, hu, hr, eq⟩ := positive_eigen T hδ h1 spread o hT
  exact ⟨u, r, hu, hr, by rw [← eq, ← ht]⟩

end

/-! ## First-order periodic equations and the Green operator -/

/-- A periodic solution of the scalar first-order resolvent on a closed interval. -/
def First {L : ℝ} (a : ℝ) (f : C(Icc 0 L, ℝ)) (u : ℝ → ℝ) : Prop :=
  u 0 = u L ∧ ∀ x : Icc 0 L, HasDerivAt u (a * (f x - u x)) x

section

variable {L a : ℝ}

theorem first_exists (hL : 0 < L) (ha : a ≠ 0) (f : C(Icc 0 L, ℝ)) :
    ∃ u, First a f u := by
  let g (x : ℝ) := Real.exp (a * x) * (a * f (projIcc 0 L hL.le x))
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_const.mul (f.continuous.comp continuous_projIcc))
  let P (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  let c := P L / (Real.exp (a * L) - 1)
  refine ⟨fun x => (P x + c) / Real.exp (a * x), ?_, fun x => ?_⟩
  · have eq : c * (Real.exp (a * L) - 1) = P L :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr fun h => mul_ne_zero ha hL.ne'
        (Real.exp_injective (h.trans Real.exp_zero.symm)))
    simp [show P 0 = 0 by simp [P], eq_div_iff (Real.exp_ne_zero _)]
    linarith only [eq]
  · have hp : HasDerivAt P (g x) (x : ℝ) := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    refine ((hp.add_const c).div ((hasDerivAt_id' (x : ℝ)).const_mul a).exp
      (Real.exp_ne_zero _)).congr_deriv ?_
    simp only [g, projIcc_of_mem hL.le x.2]
    field_simp

theorem first_pos (hL : 0 < L) (ha : 0 < a)
    {f : C(Icc 0 L, ℝ)} (hf : 0 ≤ f) {u : ℝ → ℝ} (hu : First a f u) :
    (∀ x : Icc 0 L, 0 ≤ u x) ∧
      ∀ x y : Icc 0 L, u x ≤ Real.exp (a * L) ^ 2 * u y := by
  let p (x : ℝ) := Real.exp (a * x) * u x
  have hp (x : ℝ) (hx : x ∈ Icc 0 L) :
      HasDerivAt p (Real.exp (a * x) * (a * f ⟨x, hx⟩)) x :=
    (((hasDerivAt_id' x).const_mul a).exp.fun_mul (hu.2 ⟨x, hx⟩)).congr_deriv (by ring)
  have hm : MonotoneOn p (Icc 0 L) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hp x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hp x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hp x (interior_subset hx)).deriv.symm ▸
        mul_nonneg (Real.exp_pos _).le (mul_nonneg ha.le (hf ⟨x, interior_subset hx⟩)))
  have h0 : u 0 ≤ Real.exp (a * L) * u 0 := by
    simpa [p, ← hu.1] using hm (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.le
  have hu0 : 0 ≤ u 0 := le_of_not_gt fun hn => h0.not_gt
    (mul_lt_of_one_lt_left hn (Real.one_lt_exp_iff.mpr (mul_pos ha hL)))
  have lo (x : Icc 0 L) : u 0 ≤ p x := by
    simpa [p] using hm (left_mem_Icc.mpr hL.le) x.2 x.2.1
  have pos (x : Icc 0 L) : 0 ≤ u x :=
    nonneg_of_mul_nonneg_right (hu0.trans (lo x)) (Real.exp_pos (a * (x : ℝ)))
  refine ⟨pos, fun x y => ?_⟩
  calc
    u x ≤ p x := le_mul_of_one_le_left (pos x)
      (Real.one_le_exp_iff.mpr (mul_nonneg ha.le x.2.1))
    _ ≤ p L := hm x.2 (right_mem_Icc.mpr hL.le) x.2.2
    _ = Real.exp (a * L) * u 0 := congrArg (Real.exp (a * L) * ·) hu.1.symm
    _ ≤ Real.exp (a * L) * (Real.exp (a * L) * u y) :=
      mul_le_mul_of_nonneg_left ((lo y).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left y.2.2 ha.le)) (pos y))) (Real.exp_pos _).le
    _ = _ := by rw [sq, mul_assoc]

theorem First.only (hL : 0 < L) (ha : 0 < a)
    {f : C(Icc 0 L, ℝ)} {u v : ℝ → ℝ} (hu : First a f u) (hv : First a f v) :
    ∀ x : Icc 0 L, u x = v x := by
  have le {p q : ℝ → ℝ} (hp : First a f p) (hq : First a f q) (x : Icc 0 L) :
      p x ≤ q x := by
    refine sub_nonneg.mp ((first_pos hL ha (le_refl (0 : C(Icc 0 L, ℝ))) (u := q - p) ?_).1 x)
    exact ⟨congrArg₂ (· - ·) hq.1 hp.1, fun t =>
      ((hq.2 t).sub (hp.2 t)).congr_deriv (by simp [mul_sub])⟩
  exact fun x => (le hu hv x).antisymm (le hv hu x)

theorem first_map (hL : 0 < L) (ha : 0 < a) :
    ∃ P : C(Icc 0 L, ℝ) →ₗ[ℝ] C(Icc 0 L, ℝ), ∀ f, ∃ u, First a f u ∧
      ∀ x : Icc 0 L, P f x = u x := by
  choose u hu using first_exists hL ha.ne'
  let P (f : C(Icc 0 L, ℝ)) : C(Icc 0 L, ℝ) :=
    ⟨fun x => u f x, continuous_iff_continuousAt.mpr fun x =>
      ((hu f).2 x).continuousAt.comp continuous_subtype_val.continuousAt⟩
  refine ⟨{ toFun := P
            map_add' := fun f g => ContinuousMap.ext ?_
            map_smul' := fun c f => ContinuousMap.ext ?_ },
    fun f => ⟨u f, hu f, fun _ => rfl⟩⟩
  · refine (hu (f + g)).only hL ha (v := u f + u g) ⟨congrArg₂ (· + ·) (hu f).1 (hu g).1,
      fun t => (((hu f).2 t).add ((hu g).2 t)).congr_deriv ?_⟩
    simp [add_sub_add_comm, mul_add]
  · refine (hu (c • f)).only hL ha (v := fun x => c * u f x)
      ⟨congrArg (c * ·) (hu f).1, fun t => (((hu f).2 t).const_mul c).congr_deriv ?_⟩
    simp [← mul_sub, mul_left_comm]

end

/-- Reflection preserves the interval, including its two endpoints. -/
def mirror {L : ℝ} : C(Icc 0 L, Icc 0 L) :=
  ⟨fun x => ⟨L - x, sub_nonneg.mpr x.2.2, sub_le_self _ x.2.1⟩,
    (continuous_const.sub continuous_subtype_val).subtype_mk _⟩

noncomputable def turn {L : ℝ} : C(Icc 0 L, ℝ) →ₗ[ℝ] C(Icc 0 L, ℝ) where
  toFun f := f.comp mirror
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Green operator for -d²/dx² + a² with periodic boundary conditions. -/
def Green {L : ℝ} (a : ℝ) (G : C(Icc 0 L, ℝ) →ₗ[ℝ] C(Icc 0 L, ℝ)) : Prop :=
  ∀ f, ∃ u v : ℝ → ℝ, u 0 = u L ∧ v 0 = v L ∧
    ∀ x : Icc 0 L, G f x = u x ∧ HasDerivAt u (v x) x ∧
      HasDerivAt v (a ^ 2 * u x - f x) x

section

variable {L a : ℝ}

theorem green_first (ha : 0 < a)
    (P : C(Icc 0 L, ℝ) →ₗ[ℝ] C(Icc 0 L, ℝ))
    (hp : ∀ f, ∃ u, First a f u ∧ ∀ x : Icc 0 L, P f x = u x) :
    Green a ((a ^ 2)⁻¹ • (turn.comp P).comp (turn.comp P)) := by
  intro f
  obtain ⟨p, ⟨bp, dp⟩, ep⟩ := hp f
  obtain ⟨q, ⟨bq, dq⟩, eq⟩ := hp (turn (P f))
  let w (x : ℝ) := q (L - x)
  have dw (x : Icc 0 L) : HasDerivAt w (a * (w x - p x)) (x : ℝ) := by
    have h : mirror (mirror x) = x := Subtype.ext (sub_sub_cancel L (x : ℝ))
    refine ((dq (mirror x)).comp (x : ℝ) ((hasDerivAt_id' (x : ℝ)).const_sub L)).congr_deriv ?_
    simp [turn, h, ep]
    rw [← mul_neg, neg_sub]
    rfl
  refine ⟨fun t => (a ^ 2)⁻¹ * w t, fun t => (a ^ 2)⁻¹ * (a * (w t - p t)), ?_, ?_,
    fun x => ⟨congrArg ((a ^ 2)⁻¹ * ·) (eq (mirror x)), (dw x).const_mul _,
      ((((dw x).sub (dp x)).const_mul a).const_mul _).congr_deriv ?_⟩⟩
  · simp [w, bq]
  · simp [w, bq, bp]
  · field_simp
    ring

theorem green_exists (hL : 0 < L) (ha : 0 < a) :
    ∃ (G : C(Icc 0 L, ℝ) →ₗ[ℝ] C(Icc 0 L, ℝ)) (δ : ℝ), Green a G ∧ 0 < δ ∧ δ < 1 ∧
      (∀ f, 0 ≤ f → 0 ≤ G f) ∧ (∀ x, G 1 x = (a ^ 2)⁻¹) ∧
      ∀ f, 0 ≤ f → ∀ x y, δ * G f x ≤ G f y := by
  obtain ⟨P, hp⟩ := first_map hL ha
  have cmp (f) (hf : 0 ≤ f) : 0 ≤ P f ∧
      ∀ x y, P f x ≤ Real.exp (a * L) ^ 2 * P f y := by
    obtain ⟨u, hu, eq⟩ := hp f
    simpa only [ContinuousMap.le_def, ContinuousMap.zero_apply, eq] using first_pos hL ha hf hu
  have p1 : P 1 = 1 := by
    obtain ⟨u, hu, eq⟩ := hp 1
    exact ContinuousMap.ext fun x => (eq x).trans (hu.only hL ha (v := fun _ => 1)
      ⟨rfl, fun t => by simpa using hasDerivAt_const (t : ℝ) (1 : ℝ)⟩ x)
  refine ⟨_, (Real.exp (a * L) ^ 2)⁻¹, green_first ha P hp, by positivity,
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Real.one_lt_exp_iff.mpr (mul_pos ha hL)) (by decide)),
    fun f hf x => ?_, fun x => ?_, fun f hf x y => ?_⟩
  · exact mul_nonneg (show 0 ≤ (a ^ 2)⁻¹ by positivity)
      ((cmp (turn (P f)) (fun t => (cmp f hf).1 (mirror t))).1 (mirror x))
  · simp [p1, show turn (1 : C(Icc 0 L, ℝ)) = 1 from rfl]
  · rw [inv_mul_le_iff₀ (by positivity : 0 < Real.exp (a * L) ^ 2)]
    exact (mul_le_mul_of_nonneg_left
      ((cmp (turn (P f)) (fun t => (cmp f hf).1 (mirror t))).2 (mirror x) (mirror y))
      (show 0 ≤ (a ^ 2)⁻¹ by positivity)).trans (mul_left_comm _ _ _).le

end

/-! ## Ground state, simplicity and variational criterion -/

section

variable {L μ : ℝ} {f u v w z : ℝ → ℝ}

theorem ground (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L)) :
    ∃ μ u v, Mode L f μ u v ∧ ∀ x ∈ Icc 0 L, 0 < u x := by
  let F : C(Icc 0 L, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let V := F + ‖F‖ • (1 : C(Icc 0 L, ℝ))
  have hV : 0 ≤ V := fun x => show 0 ≤ F x + ‖F‖ * 1 from
    by simpa using neg_le_iff_add_nonneg.mp (abs_le.mp (F.norm_coe_le_norm x)).1
  let a := ‖V‖ + 1
  have ha : 0 < a := add_pos_of_nonneg_of_pos (norm_nonneg V) one_pos
  have hsmall : (a ^ 2)⁻¹ * ‖V‖ < 1 :=
    (inv_mul_lt_iff₀ (by positivity : 0 < a ^ 2)).mpr
      (show ‖V‖ < (‖V‖ + 1) ^ 2 * 1 by nlinarith [norm_nonneg V])
  obtain ⟨G, δ, hG, hδ, h1, hg, hone, hd⟩ := green_exists hL ha
  obtain ⟨u, r, hu, hr, he⟩ := shifted_eigen G (c := (a ^ 2)⁻¹) (by positivity) hδ h1
    hg hone hd V hV hsmall ⟨0, left_mem_Icc.mpr hL.le⟩
  obtain ⟨w, z, hw, hz, h⟩ := hG (u + V * (r • u))
  have ew (x : Icc 0 L) : w x = r * u x :=
    (h x).1.symm.trans (congrArg (fun P : C(Icc 0 L, ℝ) => P x) he)
  refine ⟨1 / r + ‖F‖ - a ^ 2, w, z, ⟨⟨hw,
    fun x hx => (h ⟨x, hx⟩).2.1.continuousAt.continuousWithinAt,
    fun x hx => (h ⟨x, hx⟩).2.2.continuousAt.continuousWithinAt,
    fun x hx => (h ⟨x, Ioo_subset_Icc_self hx⟩).2.1⟩, hz,
    fun x hx => (h ⟨x, Ioo_subset_Icc_self hx⟩).2.2.congr_deriv ?_⟩,
    fun x hx => (ew ⟨x, hx⟩).symm ▸ mul_pos hr (hu ⟨x, hx⟩)⟩
  let y : Icc 0 L := ⟨x, Ioo_subset_Icc_self hx⟩
  change a ^ 2 * w x - (u y + (f x + ‖F‖ * 1) * (r * u y)) = _
  rw [show w x = r * u y from ew y]
  field_simp
  ring

theorem compare (hL : 0 < L) {H K p : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 L))
    (hK : ContinuousOn K (Icc 0 L)) (hp : ContinuousOn p (Icc 0 L)) (he : p 0 = p L)
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt p (H x - K x) x) :
    (∫ x in (0 : ℝ)..L, H x) = ∫ x in (0 : ℝ)..L, K x := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun x => H x - K x)
    hL.le hp hd ((hH.sub hK).intervalIntegrable_of_Icc hL.le)
  rw [intervalIntegral.integral_sub (hH.intervalIntegrable_of_Icc hL.le)
    (hK.intervalIntegrable_of_Icc hL.le), he, sub_self, sub_eq_zero] at eq
  exact eq

theorem sq_pos (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (hn : ∃ x ∈ Icc 0 L, u x ≠ 0) : 0 < ∫ x in (0 : ℝ)..L, u x ^ 2 := by
  obtain ⟨x, hx, hne⟩ := hn
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) hL continuousOn_const (hu.pow 2) (fun t _ => sq_nonneg (u t))
    ⟨x, hx, sq_pos_of_ne_zero hne⟩

theorem by_mode (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L)) (h : Mode L f μ u v) :
    energy L f u v = -μ * ∫ x in (0 : ℝ)..L, u x ^ 2 := by
  obtain ⟨⟨he, hu, hv, du⟩, he', dv⟩ := h
  rw [← intervalIntegral.integral_const_mul]
  refine (compare hL (continuousOn_const.mul (hu.pow 2))
    ((hf.mul (hu.pow 2)).sub (hv.pow 2)) (hu.mul hv) (congrArg₂ (· * ·) he he')
    (fun x hx => ((du x hx).fun_mul (dv x hx)).congr_deriv ?_)).symm
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

theorem riccati (hf : ContinuousOn f (Icc 0 L)) (h : Mode L f μ u v)
    (hp : ∀ x ∈ Icc 0 L, 0 < u x) :
    Trial L (v / u) (fun x => -(μ + f x) - (v x / u x) ^ 2) := by
  obtain ⟨⟨he, hu, hv, du⟩, he', dv⟩ := h
  have hq := hv.div hu (fun x hx => (hp x hx).ne')
  refine ⟨congrArg₂ (· / ·) he' he, hq, (continuousOn_const.add hf).neg.sub (hq.pow 2),
    fun x hx => ((dv x hx).div (du x hx) (hp x (Ioo_subset_Icc_self hx)).ne').congr_deriv ?_⟩
  field_simp [(hp x (Ioo_subset_Icc_self hx)).ne']

theorem square_identity (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L)) {q : ℝ → ℝ}
    (hq : Trial L q (fun x => -(μ + f x) - q x ^ 2)) (ht : Trial L w z) :
    energy L f w z = -μ * (∫ x in (0 : ℝ)..L, w x ^ 2) -
      ∫ x in (0 : ℝ)..L, (z x - q x * w x) ^ 2 := by
  obtain ⟨he, hw, hz, dw⟩ := ht
  obtain ⟨eq, cq, _, dq⟩ := hq
  have c₁ := (continuousOn_const (c := -μ)).fun_mul (hw.pow 2)
  have c₂ := (hz.fun_sub (cq.fun_mul hw)).pow 2
  refine (compare hL (c₁.sub c₂) ((hf.mul (hw.pow 2)).sub (hz.pow 2))
    ((cq.mul hw).mul hw) (congrArg₂ (· * ·) (congrArg₂ (· * ·) eq he) he)
    (fun x hx => (((dq x hx).mul (dw x hx)).mul (dw x hx)).congr_deriv ?_)).symm.trans ?_
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · exact (intervalIntegral.integral_sub (c₁.intervalIntegrable_of_Icc hL.le)
      (c₂.intervalIntegrable_of_Icc hL.le)).trans
      (congrArg (· - _) (intervalIntegral.integral_const_mul (-μ) (fun x => w x ^ 2)))

theorem flat (hu : ContinuousOn u (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt u 0 x) (x : ℝ) (hx : x ∈ Icc 0 L) : u x = u 0 := by
  simpa [sub_eq_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0 : ℝ)) hx.1
    (hu.mono (Icc_subset_Icc_right hx.2))
    (fun y hy => hd y (Ioo_subset_Ioo_right hx.2 hy)) intervalIntegrable_const).symm

theorem simple (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L))
    (h : Mode L f μ u v) (hp : ∀ x ∈ Icc 0 L, 0 < u x) : Simple L f μ := by
  refine ⟨u, v, h, ⟨0, left_mem_Icc.mpr hL.le, (hp 0 (left_mem_Icc.mpr hL.le)).ne'⟩,
    fun w z hw => ⟨w 0 / u 0, ?_⟩⟩
  have hq := riccati hf h hp
  have ez (x : ℝ) (hx : x ∈ Icc 0 L) : z x = v x / u x * w x := by
    by_contra hne
    have ht := sq_pos hL (hw.1.2.2.1.fun_sub (hq.2.1.fun_mul hw.1.2.1))
      ⟨x, hx, sub_ne_zero.mpr hne⟩
    exact (sub_lt_self _ ht).ne ((square_identity hL hf hq hw.1).symm.trans (by_mode hL hf hw))
  have ratio := flat (hw.1.2.1.div h.1.2.1 (fun x hx => (hp x hx).ne'))
  have rat (x : ℝ) (hx : x ∈ Icc 0 L) : w x / u x = w 0 / u 0 := by
    refine ratio (fun y hy => ((hw.1.2.2.2 y hy).div (h.1.2.2.2 y hy)
      (hp y (Ioo_subset_Icc_self hy)).ne').congr_deriv ?_) x hx
    rw [ez y (Ioo_subset_Icc_self hy), mul_right_comm, div_mul_cancel₀ _
      (hp y (Ioo_subset_Icc_self hy)).ne', mul_comm, sub_self, zero_div]
  intro x hx
  exact ⟨(div_eq_iff (hp x hx).ne').mp (rat x hx),
    (ez x hx).trans (by rw [← rat x hx, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm])⟩

theorem criterion (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L)) :
    (∃ μ : ℝ, μ < 0 ∧ Simple L f μ) ↔ ∃ w z, Trial L w z ∧ 0 < energy L f w z := by
  constructor
  · rintro ⟨μ, hm, u, v, h, hn, _⟩
    exact ⟨u, v, h.1, (by_mode hL hf h).symm ▸
      mul_pos (neg_pos.mpr hm) (sq_pos hL h.1.2.1 hn)⟩
  · rintro ⟨w, z, ht, he⟩
    obtain ⟨μ, u, v, h, hp⟩ := ground hL hf
    rw [square_identity hL hf (riccati hf h hp) ht] at he
    refine ⟨μ, lt_of_not_ge (fun hμ => he.not_ge ?_), simple hL hf h hp⟩
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ)
      (intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _))).trans
      (intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _)))

end

/-! ## A sharp sufficient condition -/

section

variable {L μ : ℝ} {f u v w z : ℝ → ℝ}

theorem point_bound {t p z q : ℝ} (ht : 0 < t) (hm : 0 ≤ μ) (hp : t ≤ p) :
    4 * t * (q * z - (μ + q ^ 2) * p) ≤ z ^ 2 ∧
    (z ^ 2 ≤ 4 * t * (q * z - (μ + q ^ 2) * p) →
      (p = t → z = 0) → μ = 0 ∧ q = 0) := by
  have hs := sq_nonneg (z - 2 * t * q)
  have h₁ := mul_nonneg (mul_nonneg ht.le hm) (ht.le.trans hp)
  have h₂ := mul_nonneg (mul_nonneg ht.le (sq_nonneg q)) (sub_nonneg.mpr hp)
  refine ⟨by linarith, fun he hd => ⟨hm.eq_or_lt.resolve_right (fun h =>
    by linarith [mul_pos (mul_pos ht h) (ht.trans_le hp)]) |>.symm, ?_⟩⟩
  by_contra hn
  rcases hp.eq_or_lt with e | h
  · rw [hd e.symm] at he
    linarith [mul_pos (mul_pos ht (sq_pos_of_ne_zero hn)) (ht.trans_le hp)]
  · linarith [mul_pos (mul_pos ht (sq_pos_of_ne_zero hn)) (sub_pos.mpr h)]

theorem weighted {p z : ℝ → ℝ} {t : ℝ} (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L))
    (hn : ∃ x ∈ Icc 0 L, f x ≠ 0) (hp : Trial L p z) (ht : 0 < t)
    (hp₀ : ∀ x ∈ Icc 0 L, t ≤ p x)
    (he : (∫ x in (0 : ℝ)..L, z x ^ 2) ≤ 4 * t * ∫ x in (0 : ℝ)..L, f x * p x) :
    ∃ μ : ℝ, μ < 0 ∧ Simple L f μ := by
  obtain ⟨μ, u, v, h, hu⟩ := ground hL hf
  refine ⟨μ, lt_of_not_ge (fun hm => ?_), simple hL hf h hu⟩
  let q := v / u
  have hq : Trial L q (fun x => -(μ + f x) - q x ^ 2) := riccati hf h hu
  let K (x : ℝ) := q x * z x - (μ + q x ^ 2) * p x
  have ck : ContinuousOn K (Icc 0 L) := (hq.2.1.mul hp.2.2.1).sub
    ((continuousOn_const.add (hq.2.1.pow 2)).mul hp.2.1)
  have eq := compare hL ck (hf.fun_mul hp.2.1) (hq.2.1.fun_mul hp.2.1)
    (congrArg₂ (· * ·) hq.1 hp.1)
    (fun x hx => ((hq.2.2.2 x hx).fun_mul (hp.2.2.2 x hx)).congr_deriv (by ring))
  rw [← eq, ← intervalIntegral.integral_const_mul] at he
  have both (x : ℝ) (hx : x ∈ Ioo 0 L) : μ = 0 ∧ q x = 0 := by
    refine (point_bound (z := z x) ht hm (hp₀ x (Ioo_subset_Icc_self hx))).2 ?_ ?_
    · exact le_of_not_gt fun hlt => he.not_gt
        (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
          (continuousOn_const.fun_mul ck) (hp.2.2.1.pow 2)
          (fun y hy => (point_bound ht hm (hp₀ y (Ioc_subset_Icc_self hy))).1)
          ⟨x, Ioo_subset_Icc_self hx, hlt⟩)
    · exact fun heq => IsLocalMin.hasDerivAt_eq_zero
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx)
          (fun y hy => heq.le.trans (hp₀ y (Ioo_subset_Icc_self hy)))) (hp.2.2.2 x hx)
  have fi : EqOn f (fun _ => 0) (Ioo 0 L) := by
    intro x hx
    have hz : HasDerivAt q 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) (fun y hy => (both y hy).2))
    simpa [(both x hx).1, (both x hx).2] using (hq.2.2.2 x hx).unique hz
  obtain ⟨x, hx, hne⟩ := hn
  exact hne (fi.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo hL.ne).symm.subset hx)

theorem test_failure {B : ℝ} (hL : 0 < L) (hf : ContinuousOn f (Icc 0 L))
    (hn : f 0 ≠ 0) (h : Mode L f 0 u v) (hb : ∀ x ∈ Icc 0 L, 1 ≤ u x ∧ 4 * u x ^ 2 ≤ B) :
    ¬ WeightedTest L B := by
  let z (x : ℝ) := v x * u x + u x * v x
  have ht : Trial L (fun x => u x * u x) z :=
    ⟨congrArg₂ (· * ·) h.1.1 h.1.1, h.1.2.1.mul h.1.2.1,
      (h.1.2.2.1.mul h.1.2.1).add (h.1.2.1.mul h.1.2.2.1),
      fun x hx => (h.1.2.2.2 x hx).fun_mul (h.1.2.2.2 x hx)⟩
  have eq : (∫ x in (0 : ℝ)..L, f x * (u x * u x)) = ∫ x in (0 : ℝ)..L, v x ^ 2 := by
    have e := by_mode hL hf h
    rw [energy, neg_zero, zero_mul, intervalIntegral.integral_sub
      (f := fun x => f x * u x ^ 2) (g := fun x => v x ^ 2)
      ((hf.mul (h.1.2.1.pow 2)).intervalIntegrable_of_Icc hL.le)
      ((h.1.2.2.1.pow 2).intervalIntegrable_of_Icc hL.le), sub_eq_zero] at e
    simpa only [← sq] using e
  have hi : (∫ x in (0 : ℝ)..L, z x ^ 2) ≤ B * 1 *
      (∫ x in (0 : ℝ)..L, f x * (u x * u x)) := by
    rw [eq, mul_one, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL.le
      ((ht.2.2.1.pow 2).intervalIntegrable_of_Icc hL.le)
      ((continuousOn_const.mul (h.1.2.2.1.pow 2)).intervalIntegrable_of_Icc hL.le)
      (fun x hx => ?_)
    exact le_trans (le_of_eq (show z x ^ 2 = 4 * u x ^ 2 * v x ^ 2 by ring))
      (mul_le_mul_of_nonneg_right (hb x hx).2 (sq_nonneg _))
  intro htst
  obtain ⟨w, y, hw, he⟩ := (criterion hL hf).mp
    (htst f hf ⟨0, left_mem_Icc.mpr hL.le, hn⟩ _ z 1 ht one_pos
      (fun x hx => one_le_mul_of_one_le_of_one_le (hb x hx).1 (hb x hx).1) hi)
  rw [square_identity hL hf (riccati hf h (fun x hx => one_pos.trans_le (hb x hx).1)) hw,
    neg_zero, zero_mul, sub_pos] at he
  exact he.not_ge (intervalIntegral.integral_nonneg hL.le (fun x _ => sq_nonneg _))

theorem small_bump {B : ℝ} (hL : 0 < L) (hB : 4 < B) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Icc 0 L, 4 * (1 + a * ((x * (L - x)) * (x * (L - x)))) ^ 2 ≤ B := by
  let d := min 1 ((B - 4) / 12)
  have hd : 0 < d := lt_min one_pos (div_pos (sub_pos.mpr hB) (by norm_num))
  let A := (L * L) * (L * L)
  have hA : 0 < A := by positivity
  have hD : 4 * (1 + d) ^ 2 ≤ B := by
    nlinarith [show d ≤ (B - 4) / 12 from min_le_right _ _,
      mul_le_mul_of_nonneg_right (show d ≤ 1 from min_le_left _ _) hd.le]
  refine ⟨d / A, div_pos hd hA, fun x hx => le_trans ?_ hD⟩
  have h₀ := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h₁ := mul_le_mul hx.2 (sub_le_self L hx.1) (sub_nonneg.mpr hx.2) hL.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_one (mul_nonneg (div_pos hd hA).le (mul_nonneg h₀ h₀)))
    (add_le_add_right ((mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₁ h₀ (h₀.trans h₁))
      (div_pos hd hA).le).trans_eq (div_mul_cancel₀ d hA.ne')) _) _) (by norm_num)

theorem sharp (hL : 0 < L) (B : ℝ) (hB : 4 < B) : ¬ WeightedTest L B := by
  obtain ⟨a, ha, hb⟩ := small_bump hL hB
  let r (x : ℝ) := x * (L - x)
  let s (x : ℝ) := L - 2 * x
  let u (x : ℝ) := 1 + a * (r x * r x)
  let v (x : ℝ) := 2 * a * (r x * s x)
  let w (x : ℝ) := 2 * a * (s x * s x + r x * (-2))
  have dr (x : ℝ) : HasDerivAt r (s x) x :=
    ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub L)).congr_deriv (by ring)
  have ds (x : ℝ) : HasDerivAt s (-2) x :=
    (((hasDerivAt_id' x).const_mul 2).const_sub L).congr_deriv (by ring)
  have du (x : ℝ) : HasDerivAt u (v x) x :=
    ((((dr x).fun_mul (dr x)).const_mul a).const_add 1).congr_deriv (by ring)
  have dv (x : ℝ) : HasDerivAt v (w x) x := ((dr x).fun_mul (ds x)).const_mul (2 * a)
  have hu (x : ℝ) : 1 ≤ u x :=
    le_add_of_nonneg_right (mul_nonneg ha.le (mul_self_nonneg _))
  have cw : Continuous w := by
    unfold w r s
    fun_prop
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  refine test_failure (f := fun x => -w x / u x) (u := u) (v := v) hL
    (cw.neg.div cu (fun x => (one_pos.trans_le (hu x)).ne')).continuousOn ?_
    ⟨⟨?_, cu.continuousOn, fun x _ => (dv x).continuousAt.continuousWithinAt,
      fun x _ => du x⟩, ?_, fun x _ => (dv x).congr_deriv ?_⟩ (fun x hx => ⟨hu x, hb x hx⟩)
  · simp [w, s, u, r, ha.ne', hL.ne']
  · simp [u, r]
  · simp [v, r]
  · field_simp [(one_pos.trans_le (hu x)).ne']
    simp

end

theorem full :
    ∀ L : ℝ, 0 < L →
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 L) →
      ((∃ μ : ℝ, μ < 0 ∧ Simple L f μ) ↔ ∃ w z, Trial L w z ∧ 0 < energy L f w z)) ∧
    WeightedTest L 4 ∧ ∀ B : ℝ, 4 < B → ¬ WeightedTest L B :=
  fun _ hL => ⟨fun _ hf => criterion hL hf,
    fun _ hf hn _ _ _ hp ht hb he => weighted hL hf hn hp ht hb he, sharp hL⟩

end OMA.P_mo_376076_c2

theorem OMA.solution : type_of% @OMA.S_mo_376076_c2.main :=
  OMA.P_mo_376076_c2.full
