import OMAStatements.S_mo_221562_c2

/-!
先移植 Gurvits 的 permanent 下界，再分别计数覆盖分划和边着色。
证明后半部分给出转置图上的分划如何诱导单射，以及二正则情形下的逆映射。
-/

section GurvitsProof
open OMA.S_mo_221562_c2 (gurvitsFactor)
/- Adapted from
https://github.com/cslib-community/cslib-frontier/tree/57deffba5aa1438aa6968467c097315681bf5033/CslibFrontier/Foundations
RealStable.lean, VanDerWaerden.lean and VanDerWaerdenSchrijver.lean, excerpts modified for Lean 4.33.1. -/
/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

namespace Cslib.ForMathlib.MvPolynomial

/-- A real multivariate polynomial `p` is *real-stable* if either `p = 0` or `p` has no zeros with
all coordinates in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
def IsRealStable {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  p = 0 ∨ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z p ≠ 0

end Cslib.ForMathlib.MvPolynomial

namespace Cslib.RealStable

open Finset Filter Metric Topology Polynomial MvPolynomial Complex
open Cslib.ForMathlib.MvPolynomial (IsRealStable)
open scoped BigOperators

section HurwitzAndRealRooted

private theorem uniform_poly_tendsto {α : Type*} {l : Filter α}
    {P : α → Polynomial ℂ} {P₀ : Polynomial ℂ} {D : ℕ}
    (hdeg : ∀ᶠ a in l, (P a).natDegree ≤ D) (hP₀deg : P₀.natDegree ≤ D)
    (hcoeff : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (P₀.coeff i)))
    (w₀ : ℂ) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∀ᶠ a in l, ∀ z ∈ closedBall w₀ r, ‖(P a).eval z - P₀.eval z‖ < δ := by
  set R : ℝ := ‖w₀‖ + r + 1
  have hR1 : 1 ≤ R := by linarith [norm_nonneg w₀]
  have hB : 0 < ((D + 1 : ℕ) : ℝ) * R ^ D := by positivity
  filter_upwards [hdeg, (Filter.eventually_all_finset (range (D + 1))).mpr fun i _ =>
      (tendsto_iff_norm_sub_tendsto_zero.mp (hcoeff i)).eventually (gt_mem_nhds (div_pos hδ hB))]
    with a ha_deg ha_coeff z hz
  have hzR : ‖z‖ ≤ R := (norm_le_norm_add_norm_sub' z w₀).trans <| by
    linarith [mem_closedBall_iff_norm.mp hz]
  rw [← Polynomial.eval_sub, eval_eq_sum_range' (Nat.lt_succ_of_le
    ((natDegree_sub_le _ _).trans (max_le ha_deg hP₀deg)))]
  refine (norm_sum_le _ _).trans_lt <| (Finset.sum_lt_sum_of_nonempty
      (g := fun _ => δ / (((D + 1 : ℕ) : ℝ) * R ^ D) * R ^ D)
      ⟨0, mem_range.mpr (Nat.succ_pos D)⟩ fun i hi => ?_).trans_le ?_
  · rw [Polynomial.coeff_sub, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hzR i).trans
      (pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp (mem_range.mp hi)))) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (ha_coeff i hi) (by positivity))
  · rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_comm (δ / _), ← mul_assoc,
      mul_div_cancel₀ _ hB.ne']

/-- **Polynomial Hurwitz's theorem** on the open upper half-plane `{z : ℂ | 0 < z.im}`: if a
family `P` of complex polynomials of eventually bounded degree has no zeros in the open upper
half-plane and converges coefficientwise along a nontrivial filter `l` to a nonzero polynomial
`P₀`, then `P₀` has no zeros in the open upper half-plane. -/
theorem polynomial_hurwitz_upperHalf {α : Type*} {l : Filter α} [l.NeBot]
    {P : α → Polynomial ℂ} {P₀ : Polynomial ℂ} {D : ℕ}
    (hP₀ : P₀ ≠ 0) (hdeg : ∀ᶠ a in l, (P a).natDegree ≤ D)
    (hcoeff : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (P₀.coeff i)))
    (hzero : ∀ᶠ a in l, ∀ z : ℂ, 0 < z.im → (P a).eval z ≠ 0) :
    ∀ z : ℂ, 0 < z.im → P₀.eval z ≠ 0 := by
  intro w₀ hw₀im hPw₀
  obtain ⟨r, ⟨hr, hrim⟩, hnb⟩ := ((Set.Ioo_infinite hw₀im).sdiff
    (P₀.roots.toFinset.finite_toSet.image (dist · w₀))).nonempty
  obtain ⟨z_min, hz_min_sp, hz_min⟩ := (isCompact_sphere w₀ r).exists_isMinOn
    ⟨w₀ + (r : ℂ), by simp [mem_sphere_iff_norm, abs_of_pos hr]⟩ P₀.continuous.norm.continuousOn
  have hδ : 0 < ‖P₀.eval z_min‖ := norm_pos_iff.mpr fun h0 =>
    hnb ⟨z_min, Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₀).mpr h0)),
      mem_sphere.mp hz_min_sp⟩
  obtain ⟨a, ha, ha_zero⟩ := ((uniform_poly_tendsto (D := max D P₀.natDegree)
    (hdeg.mono fun _ h => h.trans (le_max_left _ _)) (le_max_right _ _)
    hcoeff w₀ hr.le (half_pos hδ)).and hzero).exists
  have hPa_ne : ∀ z ∈ closedBall w₀ r, (P a).eval z ≠ 0 := fun z hz => ha_zero z <| by
    have hdz : |w₀.im - z.im| ≤ dist w₀ z :=
      (Complex.abs_im_le_norm (w₀ - z)).trans_eq (dist_eq_norm _ _).symm
    linarith [(abs_le.mp (hdz.trans (dist_comm z w₀ ▸ mem_closedBall.mp hz))).2]
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => ((P a).eval z)⁻¹)
    isBounded_ball
    ⟨fun z hz => ((P a).differentiableAt.inv
        (hPa_ne z (ball_subset_closedBall hz))).differentiableWithinAt,
      closure_ball w₀ hr.ne' ▸ (P a).continuous.continuousOn.inv₀ hPa_ne⟩
    (fun z hz => by
      have hzs := frontier_ball_subset_sphere hz
      have hm : ‖P₀.eval z_min‖ ≤ ‖P₀.eval z‖ := hz_min hzs
      rw [norm_inv]
      exact inv_anti₀ (half_pos hδ) <| by
        linarith [norm_sub_norm_le (P₀.eval z) ((P a).eval z),
          (norm_sub_rev (P₀.eval z) ((P a).eval z)).trans_lt (ha z (sphere_subset_closedBall hzs))])
    (subset_closure (mem_ball_self hr))
  have hw0_lt : ‖(P a).eval w₀‖ < ‖P₀.eval z_min‖ / 2 := by
    simpa only [hPw₀, sub_zero] using ha w₀ (mem_closedBall_self hr.le)
  linarith [(inv_le_inv₀ (norm_pos_iff.mpr (hPa_ne w₀ (mem_closedBall_self hr.le)))
    (half_pos hδ)).mp (norm_inv ((P a).eval w₀) ▸ hmax)]

/-- Any real polynomial with no complex roots in the open upper half-plane splits over `ℝ`. -/
theorem splits_of_upperHalf_ne_zero {q : Polynomial ℝ}
    (hzero : ∀ z : ℂ, 0 < z.im → (q.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    q.Splits := by
  have hqC : q.map (algebraMap ℝ ℂ) ≠ 0 := fun h => hzero Complex.I (by simp) (by simp [h])
  refine Polynomial.Splits.of_splits_map_of_injective Complex.ofReal_injective
    (IsAlgClosed.splits (q.map (algebraMap ℝ ℂ))) fun r hr => ?_
  have hr0 : (q.map (algebraMap ℝ ℂ)).eval r = 0 := (Polynomial.mem_roots hqC).mp hr
  have hle : r.im ≤ 0 := not_lt.mp fun h => hzero r h hr0
  have hge : 0 ≤ r.im := not_lt.mp fun h => hzero (starRingEnd ℂ r) (by simpa using h) <| by
    simpa [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_conj] using
      congrArg (starRingEnd ℂ) hr0
  exact ⟨r.re, Complex.ext rfl (by simp [le_antisymm hle hge])⟩

private theorem eval_logDeriv_im {f : Polynomial ℂ} {z : ℂ} (hz : f.eval z ≠ 0) :
    (f.derivative.eval z / f.eval z).im =
      (f.roots.map fun r => (r.im - z.im) / Complex.normSq (z - r)).sum := by
  rw [(IsAlgClosed.splits f).eval_derivative_div_eval_of_ne_zero hz, ← Complex.coe_imAddGroupHom,
    map_multiset_sum Complex.imAddGroupHom, Complex.coe_imAddGroupHom, Multiset.map_map]
  exact congrArg Multiset.sum <| Multiset.map_congr rfl fun r _ => by
    simp only [Function.comp_apply, one_div, Complex.inv_im, Complex.sub_im, neg_sub]

private theorem logDeriv_im_neg_of_upperHalf_ne_zero {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f.eval z ≠ 0) (hd : f.derivative ≠ 0)
    {z : ℂ} (hz : 0 < z.im) :
    (f.derivative.eval z / f.eval z).im < 0 := by
  have hf0 : f ≠ 0 := fun h => hd (by rw [h, Polynomial.derivative_zero])
  have hroots_ne : f.roots ≠ 0 := fun h0 => hd <| by
    have heq := (IsAlgClosed.splits f).eq_prod_roots
    simp only [h0, Multiset.map_zero, Multiset.prod_zero, mul_one] at heq
    rw [heq, Polynomial.derivative_C]
  rw [eval_logDeriv_im (hf z hz)]
  have hterm : ∀ r ∈ f.roots, (r.im - z.im) / Complex.normSq (z - r) < 0 := fun r hr => by
    have hrim : r.im ≤ 0 := not_lt.mp fun h => hf r h ((Polynomial.mem_roots hf0).mp hr)
    exact div_neg_of_neg_of_pos (by linarith) <|
      Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h => by linarith [congrArg Complex.im h])
  obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hr₀
  rw [hm, Multiset.map_cons, Multiset.sum_cons]
  exact add_neg_of_neg_of_nonpos (hterm r₀ hr₀) <|
    Multiset.sum_nonneg (α := ℝᵒᵈ) fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      exact (hterm r (hm ▸ Multiset.mem_cons_of_mem hr)).le

/-- Univariate Gauss–Lucas lemma on the open upper half-plane: if `f : Polynomial ℂ` has no zeros
with strictly positive imaginary part and `f.derivative ≠ 0`, then `f.derivative` also has no zeros
with strictly positive imaginary part. -/
theorem gaussLucas_upperHalf {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f.eval z ≠ 0) (hd : f.derivative ≠ 0)
    {z : ℂ} (hz : 0 < z.im) : f.derivative.eval z ≠ 0 :=
  fun hdz => (logDeriv_im_neg_of_upperHalf_ne_zero hf hd hz).ne (by simp [hdz])

end HurwitzAndRealRooted

section LineAndDerivative

/-- Univariate specialization of `p : MvPolynomial σ R` along coordinate `k` at `u`. -/
noncomputable def mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) : Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = k then Polynomial.X else Polynomial.C (u j)) p

/-- Evaluating `mvLine p k u` at `t` evaluates `p` at `Function.update u k t`. -/
theorem eval_mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) (t : R) :
    (mvLine p k u).eval t = MvPolynomial.eval (Function.update u k t) p :=
  RingHom.congr_fun (f := (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C
    (fun j => if j = k then Polynomial.X else Polynomial.C (u j))))
    (MvPolynomial.ringHom_ext (fun _ => by simp) fun j => by by_cases h : j = k <;> simp [h]) p

/-- The univariate derivative of `mvLine p k u` is the coordinate slice of `pderiv k p`. -/
theorem derivative_mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).derivative = mvLine (MvPolynomial.pderiv k p) k u := by
  dsimp only [mvLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j h =>
    simp only [MvPolynomial.coe_eval₂Hom] at h
    rcases eq_or_ne j k with rfl | hjk
    · simp [derivative_mul, h, mul_comm]
    · simp [hjk, derivative_mul, MvPolynomial.pderiv_X_of_ne hjk, h, mul_comm]

private theorem map_mvLine {R S σ : Type*} [CommRing R] [CommRing S] [DecidableEq σ] (φ : R →+* S)
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).map φ = mvLine (MvPolynomial.map φ p) k (fun j => φ (u j)) :=
  RingHom.congr_fun (f := (Polynomial.mapRingHom φ).comp (MvPolynomial.eval₂Hom Polynomial.C
    (fun j => if j = k then Polynomial.X else Polynomial.C (u j))))
    (g := (MvPolynomial.eval₂Hom Polynomial.C
      (fun j => if j = k then Polynomial.X else Polynomial.C (φ (u j)))).comp (MvPolynomial.map φ))
    (by ext j <;> simp [apply_ite]) p

private theorem mvLine_eq_sum_monomial {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    mvLine p k u = ∑ m ∈ p.support,
      Polynomial.C (p.coeff m * ∏ j ∈ m.support.erase k, u j ^ m j) * Polynomial.X ^ m k := by
  conv_lhs => rw [mvLine, p.as_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod, map_mul,
    mul_assoc]
  congr 1
  have herase : ∏ x ∈ m.support.erase k,
      (if x = k then Polynomial.X else Polynomial.C (u x)) ^ m x =
      Polynomial.C (∏ j ∈ m.support.erase k, u j ^ m j) := by
    rw [map_prod]
    exact prod_congr rfl fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx), map_pow]
  simp only [map_pow, MvPolynomial.eval₂Hom_X']
  by_cases hmk : k ∈ m.support
  · rw [← Finset.mul_prod_erase m.support _ hmk, if_pos rfl, herase, mul_comm]
  · rw [← herase, Finset.erase_eq_of_notMem hmk,
      Finsupp.notMem_support_iff.mp hmk, pow_zero, mul_one]

private theorem natDegree_mvLine_le {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).natDegree ≤ p.support.sup fun m => m k := by
  rw [mvLine_eq_sum_monomial]
  exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
      (Finset.le_sup (f := fun m => m k) hm)))

private theorem tendsto_coeff_mvLine {α σ : Type*} [DecidableEq σ] {l : Filter α}
    (p : MvPolynomial σ ℂ) (k : σ) (u_a : α → σ → ℂ) (u : σ → ℂ)
    (hu : ∀ j, Tendsto (fun a => u_a a j) l (𝓝 (u j))) (i : ℕ) :
    Tendsto (fun a => (mvLine p k (u_a a)).coeff i) l (𝓝 ((mvLine p k u).coeff i)) := by
  have heq (v : σ → ℂ) : (mvLine p k v).coeff i =
      ∑ m ∈ p.support,
        if i = m k then p.coeff m * ∏ j ∈ m.support.erase k, v j ^ m j else 0 := by
    rw [mvLine_eq_sum_monomial, ← Polynomial.lcoeff_apply, map_sum]
    exact sum_congr rfl fun m _ => by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  simp_rw [heq]
  refine tendsto_finsetSum _ fun m _ => ?_
  split_ifs
  · exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => (hu j).pow _)
  · exact tendsto_const_nhds

private theorem mvLineC_upperHalf_ne_zero {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : IsRealStable p) (k : σ) (u : σ → ℂ) (hu : ∀ i, 0 ≤ (u i).im)
    (hpu : mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k u ≠ 0) :
    ∀ w : ℂ, 0 < w.im → (mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k u).eval w ≠ 0 := by
  rcases hp with rfl | hp_uh
  · exact absurd (by simp [mvLine]) hpu
  let pC := MvPolynomial.map (algebraMap ℝ ℂ) p
  let uε : ℝ → σ → ℂ := fun ε j => u j + (ε : ℂ) * Complex.I
  refine polynomial_hurwitz_upperHalf (l := 𝓝[>] (0 : ℝ)) (P := fun ε => mvLine pC k (uε ε)) hpu
    (Filter.Eventually.of_forall fun ε => natDegree_mvLine_le pC k (uε ε))
    (fun i => tendsto_coeff_mvLine pC k uε u (fun j => by
      simpa only [uε, Complex.ofReal_zero, zero_mul, add_zero] using
        (tendsto_const_nhds (x := u j)).add
          (((Complex.continuous_ofReal.tendsto 0).mono_left
            nhdsWithin_le_nhds).mul_const Complex.I))
      i)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) w hw => by
      rw [eval_mvLine, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hp_uh _ fun j => by
        rcases eq_or_ne j k with rfl | hjk
        · simpa only [Function.update_self] using hw
        · simp only [Function.update_of_ne hjk, uε, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
            mul_zero, add_zero]; linarith [hu j])

/-- Univariate specialization along `k` of a real-stable polynomial is nonzero on `ℋ`
whenever it is not identically zero. -/
theorem mvLine_upperHalf_ne_zero {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : IsRealStable p) (k : σ) (u : σ → ℝ) (hpu : mvLine p k u ≠ 0) :
    ∀ z : ℂ, 0 < z.im → ((mvLine p k u).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  have hPne : (mvLine p k u).map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hpu
  rw [map_mvLine] at hPne ⊢
  exact mvLineC_upperHalf_ne_zero hp k _ (fun _ => by simp) hPne

/-- The differential operator `1 + c ∂_k` preserves `Cslib.ForMathlib.MvPolynomial.IsRealStable`
for all `c : ℝ`. -/
theorem isRealStable_add_mul_pderiv {σ : Type*} {p : MvPolynomial σ ℝ} (hp : IsRealStable p)
    (k : σ) (c : ℝ) : IsRealStable (p + MvPolynomial.C c * MvPolynomial.pderiv k p) := by
  classical
  rcases hp with rfl | hp_uh
  · exact Or.inl (by simp)
  by_cases hc : c = 0
  · exact Or.inr (by simpa [hc] using hp_uh)
  refine Or.inr fun z hz hzero => ?_
  let P := mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k z
  have hP_uh : ∀ w : ℂ, 0 < w.im → P.eval w ≠ 0 := fun w hw => by
    rw [eval_mvLine, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact hp_uh _ fun i => by by_cases hik : i = k <;> simp [hik, hw, hz i]
  have hsum : P.eval (z k) + (c : ℂ) * P.derivative.eval (z k) = 0 := by
    simpa only [P, derivative_mvLine, eval_mvLine, Function.update_eq_self, MvPolynomial.pderiv_map,
      MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_add, map_mul, MvPolynomial.aeval_C,
      Complex.coe_algebraMap] using hzero
  by_cases hd : P.derivative = 0
  · exact hP_uh (z k) (hz k)
      (by simpa only [hd, Polynomial.eval_zero, mul_zero, add_zero] using hsum)
  · have hdiv : (1 : ℂ) + (c : ℂ) * (P.derivative.eval (z k) / P.eval (z k)) = 0 := by
      rw [← div_self (hP_uh (z k) (hz k)), ← mul_div_assoc, ← add_div, hsum, zero_div]
    exact mul_ne_zero hc (logDeriv_im_neg_of_upperHalf_ne_zero hP_uh hd (hz k)).ne
      (by simpa using congrArg Complex.im hdiv)

end LineAndDerivative

end Cslib.RealStable
/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

open Finset Filter Topology
open Cslib.ForMathlib.MvPolynomial (IsRealStable)

namespace MvPolynomial

/-- The *capacity* of a real multivariate polynomial `p`:
`inf { p(x) / ∏ i, x i | ∀ i, 0 < x i }`. -/
noncomputable def capacity {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : σ → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i}

private theorem eval_nonneg_of_coeff_nonneg {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ MvPolynomial.eval x p := by
  rw [eval_eq]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (hp m) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

private theorem eval_pos_of_coeff_nonneg {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hp0 : p ≠ 0) {x : σ → ℝ} (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval x p := by
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.2 (show p.support ≠ ∅ by simp [hp0])
  rw [eval_eq]
  exact Finset.sum_pos' (fun m _ => mul_nonneg (hp m)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hx i).le _))
    ⟨m₀, hm₀, mul_pos (lt_of_le_of_ne (hp m₀) (Ne.symm (MvPolynomial.mem_support_iff.1 hm₀)))
      (Finset.prod_pos fun i _ => pow_pos (hx i) _)⟩

private theorem capacity_set_nonempty {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    {y : ℝ | ∃ x : σ → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i}.Nonempty :=
  ⟨MvPolynomial.eval (fun _ => 1) p / ∏ _ : σ, (1 : ℝ), fun _ => 1, fun _ => one_pos, rfl⟩

private theorem capacity_set_bddBelow {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) :
    BddBelow {y : ℝ | ∃ x : σ → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i} :=
  ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (eval_nonneg_of_coeff_nonneg hp fun i => (hx i).le)
      (Finset.prod_nonneg fun i _ => (hx i).le)⟩

/-- For a polynomial with nonnegative coefficients, its capacity is at most `p(x) / ∏ i, x i` for
every strictly positive point `x`. -/
theorem capacity_le_div_prod {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) {x : σ → ℝ} (hx : ∀ i, 0 < x i) :
    p.capacity ≤ MvPolynomial.eval x p / ∏ i, x i :=
  csInf_le (capacity_set_bddBelow hp) ⟨x, hx, rfl⟩

/-- Lower bound on `p.capacity`: if `c * ∏ i, x i ≤ p(x)` for every strictly positive point `x`,
then `c ≤ p.capacity`. -/
theorem le_capacity_of_forall {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ} {c : ℝ}
    (h : ∀ x : σ → ℝ, (∀ i, 0 < x i) → c * ∏ i, x i ≤ MvPolynomial.eval x p) :
    c ≤ p.capacity :=
  le_csInf (capacity_set_nonempty p) <| by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ (Finset.prod_pos fun i _ => hx i)).2 (h x hx)

/-- Capacity of a polynomial with nonnegative coefficients is nonnegative. -/
theorem capacity_nonneg {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) : 0 ≤ p.capacity :=
  le_capacity_of_forall fun x hx => by
    rw [zero_mul]
    exact eval_nonneg_of_coeff_nonneg hp fun i => (hx i).le

private theorem capacity_zero {σ : Type*} [Fintype σ] : (0 : MvPolynomial σ ℝ).capacity = 0 :=
  le_antisymm
    (by
      simpa using capacity_le_div_prod (p := (0 : MvPolynomial σ ℝ)) (fun _ => le_rfl)
        (x := fun _ => 1) fun _ => one_pos)
    (capacity_nonneg fun _ => le_rfl)

/-! ### Preservation of real stability under `p ↦ (finSuccEquiv ℝ n p).coeff 1` -/

/-- Auxiliary polynomial `s ↦ aeval (fun j => (w j).re + s * (w j).im) q` along the ray through
`w : Fin n → ℂ`. -/
private noncomputable def rayPoly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.aeval
    (fun j => Polynomial.C ((w j).re : ℂ) + Polynomial.C ((w j).im : ℂ) * Polynomial.X) q

private theorem eval_rayPoly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) (s : ℂ) :
    (rayPoly q w).eval s =
      MvPolynomial.aeval (fun j => ((w j).re : ℂ) + ((w j).im : ℂ) * s) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [rayPoly]
  | add p q hp hq =>
    simp only [rayPoly, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [rayPoly, map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X] at hp ⊢
    rw [hp]

private theorem rayPoly_natDegree_le {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) :
    (rayPoly q w).natDegree ≤ q.totalDegree := by
  conv_lhs => rw [q.as_sum, rayPoly, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le q.totalDegree).2
    ⟨Nat.zero_le _, fun m hm => ?_⟩)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  exact (Finset.sum_le_sum fun j _ => by compute_degree!).trans
    (Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum fun _ e => e) hm)

private theorem rayPoly_ne_zero {n : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : ∀ m, 0 ≤ q.coeff m) (hq0 : q ≠ 0) {w : Fin n → ℂ} (hw : ∀ j, 0 < (w j).im) :
    rayPoly q w ≠ 0 := by
  let s : ℝ := (∑ j : Fin n, |(w j).re| / (w j).im) + 1
  have hx : ∀ j : Fin n, 0 < (w j).re + (w j).im * s := fun j => by
    have hdiv : |(w j).re| / (w j).im < s := lt_add_of_le_of_pos
      (Finset.single_le_sum (f := fun i : Fin n => |(w i).re| / (w i).im)
        (fun i _ => div_nonneg (abs_nonneg _) (hw i).le) (Finset.mem_univ j))
      one_pos
    linarith [(div_lt_iff₀ (hw j)).1 hdiv, neg_abs_le (w j).re]
  intro hzero
  have hev := eval_rayPoly q w (s : ℂ)
  rw [hzero, Polynomial.eval_zero, MvPolynomial.aeval_def,
    show (fun j : Fin n => ((w j).re : ℂ) + ((w j).im : ℂ) * (s : ℂ)) =
      algebraMap ℝ ℂ ∘ fun j => (w j).re + (w j).im * s from _root_.funext fun j => by
        simp only [Function.comp_apply, Complex.coe_algebraMap]
        norm_cast,
    ← MvPolynomial.eval₂_comp (algebraMap ℝ ℂ)] at hev
  exact (eval_pos_of_coeff_nonneg hq hq0 hx).ne' (Complex.ofReal_eq_zero.1 hev.symm)

private theorem eval_rayPoly_I {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) :
    (rayPoly q w).eval Complex.I = MvPolynomial.aeval w q := by
  rw [eval_rayPoly, show (fun j : Fin n => ((w j).re : ℂ) + ((w j).im : ℂ) * Complex.I) = w from
    _root_.funext fun j => Complex.re_add_im (w j)]

private theorem continuous_coeff_rayPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ∀ m : ℕ, Continuous (fun u : Fin n → ℂ => (rayPoly p u).coeff m) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact fun _ => by simp [rayPoly, continuous_const]
  | add _ _ hp hq =>
    intro m
    simpa only [rayPoly, map_add, Polynomial.coeff_add] using (hp m).fun_add (hq m)
  | mul_X _ j hp =>
    rintro (_ | m)
    · simpa only [rayPoly, map_mul, aeval_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        ← mul_assoc, Polynomial.coeff_mul_X_zero, add_zero] using (hp 0).fun_mul (by fun_prop)
    · simpa only [rayPoly, map_mul, aeval_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        ← mul_assoc, Polynomial.coeff_mul_X] using
        ((hp (m + 1)).fun_mul (by fun_prop)).fun_add ((hp m).fun_mul (by fun_prop))

/-- Setting `X 0 = 0` preserves real stability for polynomials with nonnegative coefficients. -/
private theorem isRealStable_coeff_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) :
    IsRealStable ((finSuccEquiv ℝ n p).coeff 0) := by
  set q := (finSuccEquiv ℝ n p).coeff 0
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  rcases hs with rfl | hs
  · simp [q] at hq0
  refine Or.inr fun w hw => ?_
  let u : ℝ → Fin (n + 1) → ℂ := fun ε => Fin.cons ((ε : ℂ) * Complex.I) w
  have hu0 : ∀ r : MvPolynomial (Fin (n + 1)) ℝ,
      rayPoly r (u 0) = rayPoly ((finSuccEquiv ℝ n r).coeff 0) w := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => simp [rayPoly, finSuccEquiv_apply]
    | add r₁ r₂ h₁ h₂ =>
      simp only [rayPoly, map_add, Polynomial.coeff_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | mul_X r₁ i h₁ =>
      cases i using Fin.cases with
      | zero => simp [rayPoly, u, finSuccEquiv_X_zero]
      | succ j =>
        simp only [rayPoly, map_mul, aeval_X, finSuccEquiv_X_succ, Polynomial.coeff_mul_C] at h₁ ⊢
        rw [h₁]
        simp [u]
  have hu_cont : Continuous u := continuous_pi <| Fin.cases (by fun_prop) fun _ => continuous_const
  have hne := Cslib.RealStable.polynomial_hurwitz_upperHalf
    (rayPoly_ne_zero (fun m => (finSuccEquiv_coeff_coeff m p 0).symm ▸ hnn _) hq0 hw)
    (Filter.Eventually.of_forall fun ε => rayPoly_natDegree_le p (u ε))
    (fun m => by
      simpa only [Function.comp_def, hu0 p] using
        (((continuous_coeff_rayPoly p m).comp hu_cont).tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε (hε : 0 < ε) s hs_im => by
      rw [eval_rayPoly]
      refine hs _ (Fin.forall_iff_succ.2 ⟨by simp [u, hε, hs_im], fun j => ?_⟩)
      simpa [u] using mul_pos (hw j) hs_im)
    Complex.I (by simp)
  rwa [eval_rayPoly_I] at hne

/-- The partial derivative `pderiv 0 p` preserves real stability for polynomials with nonnegative
coefficients. -/
private theorem isRealStable_pderiv_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) :
    IsRealStable (pderiv 0 p) := by
  set q := pderiv 0 p
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  have hq_nn : ∀ m, 0 ≤ q.coeff m := fun m => by
    rw [coeff_pderiv]
    exact mul_nonneg (hnn _) (by positivity)
  refine Or.inr fun w hw => ?_
  let P : ℝ → Polynomial ℂ := fun ε => Polynomial.C (ε : ℂ) * rayPoly p w + rayPoly q w
  have hP_no : ∀ ε > 0, ∀ s : ℂ, 0 < s.im → (P ε).eval s ≠ 0 := by
    intro ε hε s hs_im
    have hst := Cslib.RealStable.isRealStable_add_mul_pderiv hs 0 ε⁻¹
    have hne0 : p + C ε⁻¹ * q ≠ 0 := fun h0 => by
      have hev := congrArg (MvPolynomial.eval (fun _ => (1 : ℝ))) h0
      simp only [map_add, map_mul, eval_C, map_zero] at hev
      have hp_nn := eval_nonneg_of_coeff_nonneg hnn (fun _ => zero_le_one)
      have hq_pos := eval_pos_of_coeff_nonneg hq_nn hq0 (fun _ => one_pos)
      nlinarith [inv_pos.2 hε]
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    have hev : (P ε).eval s = (ε : ℂ) *
        MvPolynomial.aeval (fun j => ((w j).re : ℂ) + ((w j).im : ℂ) * s) (p + C ε⁻¹ * q) := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_rayPoly,
        map_add, map_mul, aeval_C, Complex.coe_algebraMap, Complex.ofReal_inv, mul_add]
      rw [← mul_assoc, mul_inv_cancel₀ hεc, one_mul]
    rw [hev]
    refine mul_ne_zero hεc ((hst.resolve_left hne0) _ fun j => ?_)
    simpa using mul_pos (hw j) hs_im
  have hP_lim (m : ℕ) :
      Tendsto (fun ε => (P ε).coeff m) (𝓝[>] 0) (𝓝 ((rayPoly q w).coeff m)) := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hof : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (hof.mul_const _).add tendsto_const_nhds
  have hne := Cslib.RealStable.polynomial_hurwitz_upperHalf
    (rayPoly_ne_zero hq_nn hq0 hw)
    (Filter.Eventually.of_forall fun _ => (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (le_max_left _ _)) (le_max_right _ _)))
    hP_lim (eventually_nhdsWithin_of_forall hP_no) Complex.I (by simp)
  rwa [eval_rayPoly_I] at hne

/-- The operator `p ↦ (finSuccEquiv ℝ n p).coeff 1` (i.e. `(∂p / ∂X_0)|_{X_0 = 0}`) preserves real
stability for polynomials with nonnegative coefficients. -/
theorem isRealStable_coeff_one_finSuccEquiv {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) :
    IsRealStable ((finSuccEquiv ℝ n p).coeff 1) := by
  have heq : (finSuccEquiv ℝ n p).coeff 1 = (finSuccEquiv ℝ n (pderiv 0 p)).coeff 0 := by
    ext m
    rw [finSuccEquiv_coeff_coeff, finSuccEquiv_coeff_coeff, coeff_pderiv,
      show m.cons 1 = m.cons 0 + Finsupp.single 0 1 from Finsupp.ext <|
        Fin.cases (by simp) fun j => by simp]
    simp
  rw [heq]
  exact isRealStable_coeff_zero (isRealStable_pderiv_zero hs hnn) fun m => by
    rw [coeff_pderiv]
    exact mul_nonneg (hnn _) (by positivity)

/-! ### Real-rootedness of univariate slices and univariate Gurvits inequality -/

/-- For a nonzero real-stable polynomial `p` with nonnegative coefficients and strictly positive
`x : Fin n → ℝ`, the univariate slice `t ↦ p(t, x)` splits over `ℝ` with all roots nonpositive. -/
private theorem slice_splits_nonpos_roots {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) (hp0 : p ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    let g := Polynomial.map (MvPolynomial.eval x) (finSuccEquiv ℝ n p)
    g ≠ 0 ∧ g.Splits ∧ ∀ r ∈ g.roots, r ≤ 0 := by
  intro g
  have hg_nn (k : ℕ) : 0 ≤ g.coeff k := by
    rw [Polynomial.coeff_map]
    exact eval_nonneg_of_coeff_nonneg (fun m => (finSuccEquiv_coeff_coeff m p k).symm ▸ hnn _)
      fun j => (hx j).le
  have hg_ne : g ≠ 0 := fun h0 => by
    have hpos := eval_pos_of_coeff_nonneg hnn hp0 (x := Fin.cons 1 x) (Fin.cases one_pos hx)
    rw [eval_eq_eval_mv_eval'] at hpos
    change 0 < g.eval 1 at hpos
    rw [h0, Polynomial.eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hg_eq : g = Cslib.RealStable.mvLine p 0 (Fin.cons 0 x) :=
    Polynomial.funext fun t => by
      rw [← eval_eq_eval_mv_eval' x t p, Cslib.RealStable.eval_mvLine]
      exact congrArg (MvPolynomial.eval · p) (_root_.funext fun i => by cases i using Fin.cases <;> simp)
  refine ⟨hg_ne, hg_eq ▸ Cslib.RealStable.splits_of_upperHalf_ne_zero
    (Cslib.RealStable.mvLine_upperHalf_ne_zero hs 0 (Fin.cons 0 x) (hg_eq ▸ hg_ne)), fun r hr => ?_⟩
  by_contra! hpos
  obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.2 (show g.support ≠ ∅ by simp [hg_ne])
  have hev_pos : 0 < g.eval r := by
    rw [Polynomial.eval_eq_sum]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hg_nn k) (pow_nonneg hpos.le k))
      ⟨k₀, hk₀, mul_pos (lt_of_le_of_ne (hg_nn k₀) (Ne.symm (Polynomial.mem_support_iff.1 hk₀)))
        (pow_pos hpos k₀)⟩
  linarith [Polynomial.IsRoot.eq_zero ((Polynomial.mem_roots hg_ne).1 hr)]

/-- **AM-GM**, padded to `m` factors: for a multiset `s` of at most `m` nonnegative reals and
`t ≥ 0`, `∏ x ∈ s, (1 + x * t) ≤ (1 + (∑ x ∈ s, x) * t / m) ^ m`. -/
private theorem prod_one_add_mul_le_pow {s : Multiset ℝ} {m : ℕ} {t : ℝ} (hs : ∀ x ∈ s, 0 ≤ x)
    (ht : 0 ≤ t) (hm : 0 < m) (hcard : Multiset.card s ≤ m) :
    (s.map fun x => 1 + x * t).prod ≤ (1 + s.sum * t / m) ^ m := by
  set z := (s + Multiset.replicate (m - Multiset.card s) 0).map fun x => 1 + x * t
  have hz : ∀ x ∈ z, 0 ≤ x := by
    simp only [z, Multiset.mem_map, Multiset.mem_add, Multiset.mem_replicate]
    rintro _ ⟨x, hx | ⟨-, rfl⟩, rfl⟩
    · have := hs x hx
      positivity
    · norm_num
  have hcardz : Multiset.card z = m := by simp [z, hcard]
  have h := Real.geom_mean_le_arith_mean z.toEnumFinset (fun _ => 1) Prod.fst
    (fun _ _ => zero_le_one) (by simp [hcardz, hm]) fun x hx =>
      hz _ (Multiset.mem_of_mem_toEnumFinset hx)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Multiset.card_toEnumFinset, hcardz,
    nsmul_one, ← Multiset.prod_eq_prod_toEnumFinset, ← Multiset.sum_eq_sum_toEnumFinset] at h
  have hprod : z.prod = (s.map fun x => 1 + x * t).prod := by simp [z]
  have hsum : z.sum / m = 1 + s.sum * t / m := by
    simp only [z, Multiset.map_add, Multiset.map_replicate, zero_mul, add_zero, Multiset.sum_add,
      Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one,
      Multiset.sum_map_mul_right, Multiset.map_id']
    field_simp
    rw [Nat.cast_sub hcard]
    ring
  rw [hprod, hsum] at h
  have hP : 0 ≤ (s.map fun x => 1 + x * t).prod := hprod ▸ Multiset.prod_nonneg hz
  exact (Real.rpow_inv_natCast_pow hP hm.ne').symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg hP _) h m)

/-- The choice of `t` in the univariate Gurvits inequality: if `c * t ≤ a * (1 + b * t / m) ^ m`
for all `t > 0`, then `((m - 1) / m) ^ (m - 1) * c ≤ a * b`. For `m = 1`, `t = a / ε` for all
`ε > 0` gives `c ≤ a * b + ε`. For `m ≥ 2` and `c > 0`, setting
`c' = ((m - 1) / m) ^ (m - 1) * c` and evaluating at `t = m * a / ((m - 1) * c')` gives
`c * t = a * (m / (m - 1)) ^ m`, and taking `m`-th roots yields `c' ≤ a * b` without `0 < b`. -/
private theorem pow_mul_le_of_forall_mul_le {a b c : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 < t → c * t ≤ a * (1 + b * t / m) ^ m) :
    (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * c ≤ a * b := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  push_cast at h ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [CharP.cast_eq_zero, zero_div, pow_zero, one_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := h (a / ε) (by positivity)
    simp only [CharP.cast_eq_zero, zero_add, div_one, pow_one] at this
    field_simp at this
    nlinarith
  rcases hc.eq_or_lt with rfl | hc
  · simp only [mul_zero]
    positivity
  set c' := ((k : ℝ) / (k + 1)) ^ k * c
  have hc' : 0 < c' := by positivity
  have h1 := h ((k + 1) * a / (k * c')) (by positivity)
  have hlhs : c * ((k + 1) * a / (k * c')) = a * ((k + 1) / k) ^ (k + 1) := by
    simp only [c', div_pow]
    field_simp
    ring
  have h2 : ((k : ℝ) + 1) / k ≤ 1 + b * ((k + 1) * a / (k * c')) / (k + 1) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1
      (le_of_mul_le_mul_left (hlhs ▸ h1) ha)
  field_simp at h2
  linarith

/-- Univariate Gurvits inequality: if `g : Polynomial ℝ` splits with all roots `≤ 0`, has
nonnegative coefficients, degree at most `m ≥ 1`, and satisfies `c * t ≤ g(t)` for all `t > 0`
(with `0 ≤ c`), then `((m - 1) / m) ^ (m - 1) * c ≤ g.coeff 1`. -/
private theorem univariate_gurvits {g : Polynomial ℝ} {m : ℕ} {c : ℝ}
    (hm : 1 ≤ m) (hg0 : g ≠ 0) (hgnn : ∀ k, 0 ≤ g.coeff k) (hdeg : g.natDegree ≤ m)
    (hsplits : g.Splits) (hroots : ∀ r ∈ g.roots, r ≤ 0)
    (hc0 : 0 ≤ c) (hbound : ∀ t : ℝ, 0 < t → c * t ≤ g.eval t) :
    (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * c ≤ g.coeff 1 := by
  by_cases ha0 : g.coeff 0 = 0
  · have hc_le : c ≤ g.coeff 1 := by
      rw [← Polynomial.coeff_divX, Polynomial.coeff_zero_eq_eval_zero]
      refine ge_of_tendsto (g.divX.continuous.continuousWithinAt (s := Set.Ioi 0)).tendsto
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
      have hb := hbound t ht
      rw [← Polynomial.X_mul_divX_add g, ha0, Polynomial.C_0, add_zero, Polynomial.eval_mul,
        Polynomial.eval_X, mul_comm c] at hb
      exact le_of_mul_le_mul_left hb ht
    exact (mul_le_of_le_one_left hc0 (pow_le_one₀ (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m 1) (by positivity)))).trans hc_le
  have heval0 : g.eval 0 ≠ 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
  set B := g.roots.map fun r => (-r)⁻¹ with hBdef
  have hB : ∀ x ∈ B, 0 ≤ x := by
    simp only [B, Multiset.mem_map]
    rintro _ ⟨r, hr, rfl⟩
    exact inv_nonneg.2 (neg_nonneg.2 (hroots r hr))
  have hfac (t : ℝ) : g.eval t = g.coeff 0 * (B.map fun x => 1 + x * t).prod := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hsplits.eval_eq_prod_roots,
      hsplits.eval_eq_prod_roots, mul_assoc, hBdef, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun r hr => ?_))
    have hr0 : r ≠ 0 := fun h0 => heval0 (by simpa [h0] using (Polynomial.mem_roots hg0).1 hr)
    simp only [Function.comp_apply]
    field_simp
    ring
  have hsum : g.coeff 1 = g.coeff 0 * B.sum := by
    have hder := hsplits.eval_derivative_div_eval_of_ne_zero heval0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hder
    simp only [zero_add, Nat.cast_zero, zero_sub, one_div] at hder
    rw [← hder, Polynomial.coeff_zero_eq_eval_zero]
    field_simp
  rw [hsum]
  refine pow_mul_le_of_forall_mul_le hm (lt_of_le_of_ne (hgnn 0) (Ne.symm ha0))
    (Multiset.sum_nonneg hB) hc0 fun t ht => (hbound t ht).trans ?_
  rw [hfac]
  exact mul_le_mul_of_nonneg_left (prod_one_add_mul_le_pow hB ht.le (by omega)
    ((Multiset.card_map _ _).trans_le ((Polynomial.card_roots' g).trans hdeg))) (hgnn 0)

/-! ### Gurvits's theorem for homogeneous real-stable polynomials -/

/-- One-step degree-refined capacity reduction [Gurvits2008]: for a real-stable polynomial `p` in
`n + 1` variables with nonnegative coefficients and `X 0`-degree at most `D ≥ 1`, differentiating in
`X 0` and setting `X 0 = 0` multiplies the capacity by at least `((D - 1) / D) ^ (D - 1)`. -/
theorem capacity_step_of_degree_le {n D : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) (hD1 : 1 ≤ D)
    (hD : ∀ d, p.coeff d ≠ 0 → d 0 ≤ D) :
    (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ^ (D - 1) * p.capacity ≤
      ((finSuccEquiv ℝ n p).coeff 1).capacity := by
  by_cases hp0 : p = 0
  · subst hp0
    simp [capacity_zero]
  refine le_capacity_of_forall fun x hx => ?_
  set g : Polynomial ℝ := Polynomial.map (MvPolynomial.eval x) (finSuccEquiv ℝ n p)
  obtain ⟨hg0, hsplits, hroots⟩ := slice_splits_nonpos_roots hs hnn hp0 hx
  have hgnn (k : ℕ) : 0 ≤ g.coeff k := by
    rw [Polynomial.coeff_map]
    exact eval_nonneg_of_coeff_nonneg (fun m => (finSuccEquiv_coeff_coeff m p k).symm ▸ hnn _)
      fun j => (hx j).le
  have hdeg : g.natDegree ≤ D := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [Polynomial.coeff_map, show (finSuccEquiv ℝ n p).coeff k = 0 from by
      ext m
      rw [MvPolynomial.coeff_zero, finSuccEquiv_coeff_coeff]
      by_contra hne
      have := hD (m.cons k) hne
      simp only [Finsupp.cons_zero] at this
      omega, map_zero]
  have hbound (t : ℝ) (ht : 0 < t) : (p.capacity * ∏ j, x j) * t ≤ g.eval t := by
    have hcap := capacity_le_div_prod hnn (x := Fin.cons t x) (Fin.cases ht hx)
    rw [eval_eq_eval_mv_eval', Fin.prod_univ_succ, Fin.cons_zero] at hcap
    simp only [Fin.cons_succ] at hcap
    linarith [(le_div_iff₀ (mul_pos ht (Finset.prod_pos fun j _ => hx j))).1 hcap]
  have hgurv := univariate_gurvits (m := D) (c := p.capacity * ∏ j, x j)
    hD1 hg0 hgnn hdeg hsplits hroots
    (mul_nonneg (capacity_nonneg hnn) (Finset.prod_nonneg fun j _ => (hx j).le)) hbound
  simpa only [g, Polynomial.coeff_map, mul_assoc] using hgurv
end MvPolynomial

namespace Matrix

/-- The product of linear forms associated with a square matrix `A : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def rowLinearProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j

/-- Every coefficient of `rowLinearProd A` is nonnegative when `A` is entrywise nonnegative. -/
theorem rowLinearProd_coeff_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ m, 0 ≤ (rowLinearProd A).coeff m :=
  Finset.prod_induction _ (fun p : MvPolynomial (Fin n) ℝ => ∀ m, 0 ≤ p.coeff m)
    (fun _ _ hp hq m => by
      rw [MvPolynomial.coeff_mul]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2))
    (fun m => by
      rw [MvPolynomial.coeff_one]
      split_ifs <;> norm_num)
    fun i _ m => by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs
      · exact mul_nonneg (hA i j) zero_le_one
      · rw [mul_zero]

/-- `rowLinearProd A` is homogeneous of degree `n`. -/
theorem rowLinearProd_isHomogeneous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (rowLinearProd A).IsHomogeneous n := by
  simpa [rowLinearProd] using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n => ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) (fun _ => 1)
    fun i _ => MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ (A i j)).mul (MvPolynomial.isHomogeneous_X ℝ j)

/-- The multilinear coefficient of `rowLinearProd A` equals `A.permanent`. -/
theorem rowLinearProd_coeff_ones {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (rowLinearProd A).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) = A.permanent := by
  classical
  have hexp : rowLinearProd A =
      ∑ f : Fin n → Fin n,
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (∏ i : Fin n, A i (f i)) := by
    rw [rowLinearProd, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod,
      show ∏ i : Fin n, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 from
        (MvPolynomial.monomial_sum_one Finset.univ fun i => Finsupp.single (f i) 1).symm,
      MvPolynomial.C_mul_monomial, mul_one]
  have hbij_iff (f : Fin n → Fin n) :
      (∑ i : Fin n, Finsupp.single (f i) 1) = (Finsupp.equivFunOnFinite.symm fun _ => 1) ↔
        Function.Bijective f := by
    constructor
    · intro h
      refine (Fintype.bijective_iff_surjective_and_card f).2 ⟨fun j => ?_, rfl⟩
      have hcard : (Finset.univ.filter fun i : Fin n => f i = j).card = 1 := by
        rw [Finset.card_filter]
        simpa only [Finsupp.finsetSum_apply, Finsupp.coe_equivFunOnFinite_symm, Finsupp.single_apply,
          eq_comm (a := j)] using congrArg (fun g : Fin n →₀ ℕ => g j) h
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (hcard.symm ▸ Nat.zero_lt_one)
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    · intro h
      ext j
      obtain ⟨i₀, hi₀⟩ := h.2 j
      rw [Finsupp.finsetSum_apply, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_eq_single i₀]
      · simp [hi₀]
      · exact fun i _ hne => by
          simp [show j ≠ f i from fun hfi => hne (h.1 (hfi.symm.trans hi₀.symm))]
      · exact fun hnot => absurd (Finset.mem_univ i₀) hnot
  rw [hexp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, fun f => hbij_iff f]
  rw [← Finset.sum_filter, ← permanent_transpose, permanent]
  refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.1 hf).2)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => funext fun i => congrArg (fun σ : Equiv.Perm (Fin n) => σ i) heq)
    (fun σ _ => ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩, by ext i; rfl⟩)
    fun _ _ => rfl

/-- Weighted AM-GM lower bound: `1 ≤ (rowLinearProd A).capacity` for doubly stochastic `A`. -/
theorem one_le_capacity_rowLinearProd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) : 1 ≤ (rowLinearProd A).capacity := by
  refine MvPolynomial.le_capacity_of_forall fun x hx => ?_
  rw [one_mul, rowLinearProd, map_prod]
  calc ∏ j : Fin n, x j
      = ∏ j : Fin n, ∏ i : Fin n, (x j) ^ (A i j) := Finset.prod_congr rfl fun j _ => by
        rw [← Real.rpow_sum_of_pos (hx j), sum_col_of_mem_doublyStochastic hA j, Real.rpow_one]
    _ = ∏ i : Fin n, ∏ j : Fin n, (x j) ^ (A i j) := Finset.prod_comm
    _ ≤ ∏ i : Fin n, MvPolynomial.eval x
          (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) :=
        Finset.prod_le_prod
          (fun i _ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hx j).le _) fun i _ => by
            simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
            exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun j => A i j) x
              (fun j _ => nonneg_of_mem_doublyStochastic hA)
              (sum_row_of_mem_doublyStochastic hA i) (fun j _ => (hx j).le)

end Matrix
/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

open Finset MvPolynomial
open scoped Polynomial

namespace Cslib.VanDerWaerden

/-! ### Core definitions: nonnegativity, H-stability, and Gurvits's factor -/

/-- A real multivariate polynomial has nonnegative coefficients. -/
def IsNonnegPoly {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ d : σ →₀ ℕ, 0 ≤ p.coeff d

/-- A real polynomial in `n` variables is *H-stable* (Hurwitz-stable) if it has no zero whose
complex coordinates all have strictly positive real part. -/
def IsHStable {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).re) → MvPolynomial.aeval z p ≠ 0

private theorem allOnes_cons (n : ℕ) :
    (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))).cons 1 =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin (n + 1) => (1 : ℕ)) :=
  Finsupp.ext (Fin.cases rfl fun _ => rfl)

private theorem weight_one_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    Finsupp.weight (1 : Fin n → ℕ) m = ∑ i : Fin n, m i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

/-! ### Elementary properties of `gurvitsFactor` -/

theorem gurvitsFactor_zero : gurvitsFactor 0 = 1 := by
  simp only [gurvitsFactor, Nat.zero_le, ↓reduceIte]

theorem gurvitsFactor_one : gurvitsFactor 1 = 1 := by
  simp only [gurvitsFactor, le_refl, ↓reduceIte]

theorem gurvitsFactor_succ (m : ℕ) :
    gurvitsFactor (m + 1) = ((m : ℝ) / (m + 1 : ℝ)) ^ m := by
  cases m with
  | zero => simp [gurvitsFactor]
  | succ m =>
    rw [gurvitsFactor, if_neg (by omega)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem gurvitsFactor_pos (d : ℕ) : 0 < gurvitsFactor d := by
  unfold gurvitsFactor
  split_ifs with h
  · positivity
  · have : (1 : ℝ) < d := Nat.one_lt_cast.2 (by omega)
    positivity

private theorem gurvitsFactor_succ_le : ∀ n : ℕ, gurvitsFactor (n + 1) ≤ gurvitsFactor n
  | 0 => by simp [gurvitsFactor]
  | 1 => by
    rw [gurvitsFactor_succ, gurvitsFactor_one]
    norm_num
  | m + 2 => by
    rw [gurvitsFactor_succ, gurvitsFactor_succ]
    set a : ℝ := m + 1
    set x : ℝ := a / (a + 1)
    set y : ℝ := (a + 1) / (a + 2)
    have ha : 0 < a := by positivity
    have hbern : x ≤ (x / y) ^ (m + 2) := by
      have h1 : 1 + ((m + 2 : ℕ) : ℝ) * (-1 / (a + 1) ^ 2) ≤ (1 + -1 / (a + 1) ^ 2) ^ (m + 2) :=
        one_add_mul_le_pow (by
          have : 1 / (a + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
          rw [neg_div]
          linarith) (m + 2)
      convert h1 using 1
      · simp only [x, a]
        push_cast
        field_simp
        ring
      · congr 1
        simp only [x, y]
        field_simp
        ring
    rw [div_pow, pow_succ', mul_div_assoc, le_mul_iff_one_le_right (by positivity),
      one_le_div (by positivity)] at hbern
    convert hbern using 2 <;> try rfl
    all_goals
      push_cast [x, y, a]
      first | rfl | ring

/-- `gurvitsFactor` is antitone on `ℕ`. -/
theorem gurvitsFactor_anti {a b : ℕ} (hab : a ≤ b) :
    gurvitsFactor b ≤ gurvitsFactor a :=
  antitone_nat_of_succ_le gurvitsFactor_succ_le hab

/-! ### Bridge between `IsHStable` and `Cslib.ForMathlib.MvPolynomial.IsRealStable` -/

private theorem isNonnegPoly_coeff_finSuccEquiv {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : IsNonnegPoly p) (k : ℕ) :
    IsNonnegPoly ((MvPolynomial.finSuccEquiv ℝ n p).coeff k) := fun d =>
  (MvPolynomial.finSuccEquiv_coeff_coeff d p k).symm ▸ hp (d.cons k)

private theorem isHomogeneous_coeff_finSuccEquiv {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff k).IsHomogeneous (d - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have hsum := hdeg hm
  simp only [weight_one_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ] at hsum ⊢
  omega

private theorem aeval_smul_of_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.IsHomogeneous d) (c : ℂ) (z : Fin n → ℂ) :
    MvPolynomial.aeval (fun i => c * z i) p = c ^ d * MvPolynomial.aeval z p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmdeg : ∑ i : Fin n, m i = d :=
    weight_one_eq_sum m ▸ hdeg (MvPolynomial.mem_support_iff.1 hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmdeg]
  ring

/-- For a homogeneous polynomial `p`, Hurwitz-stability on `{Re > 0}` is equivalent to being
nonzero and real-stable on `{Im > 0}` (via the `90°` rotation `z ↦ ±i z`). -/
theorem isHStable_iff_isRealStable_of_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.IsHomogeneous d) :
    IsHStable p ↔ p ≠ 0 ∧ Cslib.ForMathlib.MvPolynomial.IsRealStable p := by
  refine ⟨fun hp => ⟨fun h0 => hp (fun _ => 1) (fun _ => by simp) (by simp [h0]),
      Or.inr fun w hw => right_ne_zero_of_mul <| aeval_smul_of_isHomogeneous hdeg (-Complex.I) w ▸
        hp (fun i => -Complex.I * w i) fun i => by simp [hw i]⟩, ?_⟩
  rintro ⟨hp0, rfl | hrs⟩
  · exact absurd rfl hp0
  · exact fun z hz => right_ne_zero_of_mul <| aeval_smul_of_isHomogeneous hdeg Complex.I z ▸
      hrs (fun i => Complex.I * z i) fun i => by simp [hz i]

/-- **Stability preservation under `p ↦ (∂_{x₀} p)|_{x₀ = 0}`:**
If `p : MvPolynomial (Fin (n + 1)) ℝ` is homogeneous, H-stable, and has nonnegative coefficients,
and its `x₀¹`-slice `(finSuccEquiv ℝ n p).coeff 1` is nonzero, then that slice is H-stable. -/
theorem sliceDeriv_isHStable {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (hp_nn : IsNonnegPoly p) (hp : IsHStable p)
    (hq_ne : (MvPolynomial.finSuccEquiv ℝ n p).coeff 1 ≠ 0) :
    IsHStable ((MvPolynomial.finSuccEquiv ℝ n p).coeff 1) :=
  (isHStable_iff_isRealStable_of_isHomogeneous (isHomogeneous_coeff_finSuccEquiv hdeg 1)).2
    ⟨hq_ne, MvPolynomial.isRealStable_coeff_one_finSuccEquiv
      ((isHStable_iff_isRealStable_of_isHomogeneous hdeg).1 hp).2 hp_nn⟩

/-- **Gurvits's single-variable capacity drop inequality:**
For a homogeneous degree-`d` H-stable polynomial `p` with nonnegative coefficients and
`x₀`-degree at most `D`, differentiating in `x₀` and evaluating at `x₀ = 0` drops capacity by at
most the factor `gurvitsFactor D`. -/
theorem gurvits_step {n d D : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (hp_nn : IsNonnegPoly p) (hp : IsHStable p)
    (hD : ∀ m, p.coeff m ≠ 0 → m 0 ≤ D) :
    gurvitsFactor D * p.capacity ≤
      ((MvPolynomial.finSuccEquiv ℝ n p).coeff 1).capacity := by
  have hrs := ((isHStable_iff_isRealStable_of_isHomogeneous hdeg).1 hp).2
  cases D with
  | zero =>
    simpa only [gurvitsFactor_zero, Nat.sub_self, pow_zero] using
      MvPolynomial.capacity_step_of_degree_le hrs hp_nn (D := 1) le_rfl
        fun m hm => (hD m hm).trans (Nat.zero_le 1)
  | succ D =>
    simpa only [gurvitsFactor_succ, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one] using MvPolynomial.capacity_step_of_degree_le hrs hp_nn D.succ_pos hD

/-- **Gurvits's Master Theorem ("One Theorem for All") [Gurvits2008]:**
For every homogeneous degree-`n` H-stable polynomial `p : MvPolynomial (Fin n) ℝ` with nonnegative
coefficients and per-variable degree bounds `D : Fin n → ℕ`, the multilinear coefficient of
`x₀ ⋯ x_{n-1}` satisfies
`p.capacity * ∏ i, gurvitsFactor (min (D i) (n - i)) ≤ p.coeff (1, …, 1)`. -/
theorem gurvits_capacity_lower_bound :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (D : Fin n → ℕ),
      p.IsHomogeneous n → IsNonnegPoly p → IsHStable p →
      (∀ i d, p.coeff d ≠ 0 → d i ≤ D i) →
      p.capacity * ∏ i : Fin n, gurvitsFactor (min (D i) (n - i.val)) ≤
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1)
  | 0, p, _, _, hp_nn, _, _ => by
    rw [Subsingleton.elim (Finsupp.equivFunOnFinite.symm fun _ => 1) 0,
      ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, div_one] using
      MvPolynomial.capacity_le_div_prod hp_nn (x := 0) fun i => i.elim0
  | n + 1, p, D, hdeg, hp_nn, hp, hD => by
    rcases (MvPolynomial.capacity_nonneg hp_nn).eq_or_lt with hcap0 | hcap_pos
    · rw [← hcap0, zero_mul]
      exact hp_nn _
    let q : MvPolynomial (Fin n) ℝ := (MvPolynomial.finSuccEquiv ℝ n p).coeff 1
    have hD0 : ∀ d, p.coeff d ≠ 0 → d 0 ≤ min (D 0) (n + 1) := fun d hd =>
      le_min (hD 0 d hd) <|
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans_eq
          (weight_one_eq_sum d ▸ hdeg hd)
    have hstep : gurvitsFactor (min (D 0) (n + 1)) * p.capacity ≤ q.capacity :=
      gurvits_step hdeg hp_nn hp hD0
    have hq_nn : IsNonnegPoly q := isNonnegPoly_coeff_finSuccEquiv hp_nn 1
    have hq_ne : q ≠ 0 := fun hq0 => by
      have h := MvPolynomial.capacity_le_div_prod hq_nn (x := fun _ => 1) fun _ => one_pos
      have hpos := mul_pos (gurvitsFactor_pos (min (D 0) (n + 1))) hcap_pos
      simp only [hq0, map_zero, Finset.prod_const_one, zero_div] at h hstep
      linarith
    have hih := gurvits_capacity_lower_bound q (fun i => D i.succ)
      (isHomogeneous_coeff_finSuccEquiv hdeg 1) hq_nn (sliceDeriv_isHStable hdeg hp_nn hp hq_ne)
      fun i d hd => by
        rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hd
        simpa only [Finsupp.cons_succ] using hD i.succ (d.cons 1) hd
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, allOnes_cons] at hih
    simp only [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub]
    rw [← mul_assoc, mul_comm p.capacity]
    exact (mul_le_mul_of_nonneg_right hstep
      (Finset.prod_nonneg fun _ _ => (gurvitsFactor_pos _).le)).trans hih

/-! ### Additional properties of `Matrix.rowLinearProd` -/

private theorem rowLinearProd_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.rowLinearProd A =
      ∑ f : Fin n → Fin n,
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (∏ i : Fin n, A i (f i)) := by
  rw [Matrix.rowLinearProd, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  have hX : ∏ i : Fin n, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 :=
    (MvPolynomial.monomial_sum_one Finset.univ fun i => Finsupp.single (f i) 1).symm
  rw [hX, MvPolynomial.C_mul_monomial, mul_one]

/-- `Matrix.rowLinearProd A` is Hurwitz-stable when `A` is entrywise nonnegative with strictly
positive row sums. -/
theorem rowLinearProd_isHStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < ∑ j, A i j) :
    IsHStable (Matrix.rowLinearProd A) := by
  intro z hz
  rw [Matrix.rowLinearProd, map_prod]
  refine Finset.prod_ne_zero_iff.2 fun i _ hzero => ?_
  have hre0 : ∑ j : Fin n, A i j * (z j).re = 0 := by
    simpa only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Complex.coe_algebraMap, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] using congrArg Complex.re hzero
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hrow i).ne'
  have hpos : 0 < ∑ j : Fin n, A i j * (z j).re :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hA i j) (hz j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (lt_of_le_of_ne (hA i j₀) hj₀.symm) (hz j₀)⟩
  linarith

/-- Column-support degree bound for `Matrix.rowLinearProd A`. -/
theorem rowLinearProd_degree_le_card_col_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) {d : Fin n →₀ ℕ} (hd : (Matrix.rowLinearProd A).coeff d ≠ 0) :
    d j ≤ (Finset.univ.filter fun i : Fin n => A i j ≠ 0).card := by
  classical
  rw [rowLinearProd_expand, MvPolynomial.coeff_sum] at hd
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.coeff_monomial] at hf
  split_ifs at hf with hfd
  · rw [← hfd, Finsupp.finsetSum_apply, Finset.card_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    have hne : A i (f i) ≠ 0 := Finset.prod_ne_zero_iff.1 hf i (Finset.mem_univ i)
    rw [Finsupp.single_apply]
    split_ifs <;> grind
  · exact absurd rfl hf

end Cslib.VanDerWaerden

/-! ### Gurvits–Schrijver permanent lower bound -/

namespace Matrix

open Cslib.VanDerWaerden

/-- **Gurvits–Schrijver sharper lower bound** [Gurvits2008] for a nonnegative integer `n × n`
matrix with constant row and column sums `k ≥ 1`. -/
theorem gurvits_regular_permanent_lower_bound {n k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℕ} (hrow : ∀ i, ∑ j, A i j = k) (hcol : ∀ j, ∑ i, A i j = k) :
    (k : ℝ) ^ n * ∏ i : Fin n, gurvitsFactor (min k (n - i.val)) ≤ (A.permanent : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set B : Matrix (Fin n) (Fin n) ℝ := (1 / (k : ℝ)) • A.map (Nat.cast : ℕ → ℝ)
  have hB_ds : B ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ => mul_nonneg (by positivity) (Nat.cast_nonneg _), fun i => ?_, fun j => ?_⟩
    all_goals
      simp only [B, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum,
        ← Nat.cast_sum, hrow, hcol]
      field_simp
  have hB_deg : ∀ j d, (Matrix.rowLinearProd B).coeff d ≠ 0 → d j ≤ k := fun j d hd => by
    refine (rowLinearProd_degree_le_card_col_support B j hd).trans ?_
    rw [Finset.card_filter, ← hcol j]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact Nat.pos_of_ne_zero fun h0 => h (by simp [B, h0])
    · exact Nat.zero_le _
  have hmaster := gurvits_capacity_lower_bound (Matrix.rowLinearProd B) (fun _ => k)
    (Matrix.rowLinearProd_isHomogeneous B)
    (Matrix.rowLinearProd_coeff_nonneg fun _ _ => nonneg_of_mem_doublyStochastic hB_ds)
    (rowLinearProd_isHStable (fun _ _ => nonneg_of_mem_doublyStochastic hB_ds)
      fun i => (sum_row_of_mem_doublyStochastic hB_ds i).symm ▸ one_pos)
    hB_deg
  have hperm_B : B.permanent = (1 / (k : ℝ)) ^ n * (A.permanent : ℝ) := by
    rw [Matrix.permanent_smul, Fintype.card_fin]
    simp only [Matrix.permanent, Matrix.map_apply, Nat.cast_sum, Nat.cast_prod]
  rw [Matrix.rowLinearProd_coeff_ones, hperm_B] at hmaster
  have hle := (one_mul _).symm.trans_le <|
    (mul_le_mul_of_nonneg_right (Matrix.one_le_capacity_rowLinearProd hB_ds)
      (Finset.prod_nonneg fun _ _ => (gurvitsFactor_pos _).le)).trans hmaster
  rwa [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at hle


end Matrix
end GurvitsProof


open Finset
namespace OMA.S_mo_221562_c2

variable {n d : ℕ} {G : Graph n}

private theorem rainbow (reg : Regular G d) {c : Fin n → Fin d}
    (hc : ∀ x a, ∃ y ∈ G x, c y = a) (x : Fin n) :
    Function.Bijective (fun y : G x => c y) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun a => ?_, by simp [reg.1]⟩
  obtain ⟨y, hy, ha⟩ := hc x a
  exact ⟨⟨y, hy⟩, ha⟩

private theorem coverResolution (reg : Regular G d) (hd : 0 < d) :
    H G d = Nat.card (Resolution (fun x y => y ∈ G x) d) := by
  classical
  have h : ∀ c : Fin n → Fin d,
      ((∀ x a, ∃ y ∈ G x, c y = a) ∧
        (∀ a, (univ.filter fun y => c y = a).card = n / d)) ↔
      (∀ x a, ∃! y, y ∈ G x ∧ c y = a) := by
    intro c
    constructor
    · rintro ⟨hc, -⟩ x a
      obtain ⟨y, hy, ha⟩ := hc x a
      refine ⟨y, ⟨hy, ha⟩, ?_⟩
      rintro z ⟨hz, hza⟩
      exact congrArg Subtype.val ((rainbow reg hc x).1
        (a₁ := ⟨z, hz⟩) (a₂ := ⟨y, hy⟩) (hza.trans ha.symm))
    · intro hr
      refine ⟨fun x a => (hr x a).exists, fun a => Nat.eq_div_of_mul_eq_left hd.ne' ?_⟩
      calc
        _ = ∑ y : Fin n, ∑ x : Fin n, if y ∈ G x ∧ c y = a then 1 else 0 := by
          rw [card_filter, Finset.sum_mul]
          refine sum_congr rfl fun y _ => ?_
          by_cases hy : c y = a
          · simp [hy, reg.2]
          · simp [hy]
        _ = n := by
          rw [sum_comm]
          have h1 (x : Fin n) :
              (∑ y : Fin n, if y ∈ G x ∧ c y = a then 1 else 0) = 1 := by
            obtain ⟨y, hy, hu⟩ := hr x a
            rw [sum_eq_single y]
            · exact if_pos hy
            · exact fun z _ hz => if_neg fun h => hz (hu z h)
            · simp
          simp [h1]
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

private theorem colorResolution (reg : Regular G d) :
    F G d = Nat.card (Resolution (incident G) d) := by
  classical
  let R := Resolution (incident G) d
  have get (m : EdgeColoring G d) (e : Edge G) : ∃ i, m.val i e.val.1 = e.val.2 := by
    let x := e.val.1
    let f : Fin d → G x := fun i => ⟨m.val i x, m.property.1 i x⟩
    have hb : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2
        ⟨fun _ _ h => m.property.2 x (congrArg Subtype.val h), by simp [reg.1]⟩
    obtain ⟨i, hi⟩ := hb.2 ⟨e.val.2, e.property⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  choose col hcol using get
  have iffcol (m : EdgeColoring G d) (e : Edge G) (i : Fin d) :
      col m e = i ↔ m.val i e.val.1 = e.val.2 :=
    ⟨fun h => h ▸ hcol m e, fun h => m.property.2 _ ((hcol m e).trans h.symm)⟩
  have valid (m : EdgeColoring G d) : ∀ v i, ∃! e, incident G v e ∧ col m e = i := by
    rintro (x|y) i
    · refine ⟨⟨(x, m.val i x), m.property.1 _ _⟩, ⟨rfl, (iffcol _ _ _).2 rfl⟩, ?_⟩
      rintro ⟨⟨u,v⟩, h⟩ ⟨hu,hv⟩
      change u = x at hu
      subst u
      exact Subtype.ext (Prod.ext rfl ((iffcol _ _ _).1 hv).symm)
    · obtain ⟨x,hx⟩ := (m.val i).surjective y
      subst y
      refine ⟨⟨(x, m.val i x), m.property.1 _ _⟩, ⟨rfl, (iffcol _ _ _).2 rfl⟩, ?_⟩
      rintro e ⟨h, he⟩
      exact Subtype.ext (Prod.ext ((m.val i).injective (((iffcol _ _ _).1 he).trans h)) h)
  let f : EdgeColoring G d → R := fun m => ⟨col m, valid m⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro m m' h
    apply Subtype.ext
    funext i
    apply Equiv.ext
    intro x
    let e : Edge G := ⟨(x, m.val i x), m.property.1 _ _⟩
    have h' : col m e = col m' e := congrArg (fun z : R => z.val e) h
    exact ((iffcol m' e i).1 (h'.symm.trans ((iffcol m e i).2 rfl))).symm
  · intro c
    have hx (i : Fin d) (x : Fin n) : ∃ e : Edge G, e.val.1 = x ∧ c.val e = i :=
      (c.property (.inl x) i).exists
    choose e he using hx
    have bij (i : Fin d) : Function.Bijective (fun x => (e i x).val.2) := by
      apply (Fintype.bijective_iff_surjective_and_card _).2
      refine ⟨fun y => ?_, rfl⟩
      obtain ⟨a, hay, ha⟩ := (c.property (.inr y) i).exists
      have heq := (c.property (.inl a.val.1) i).unique (he i a.val.1) ⟨rfl, ha⟩
      exact ⟨a.val.1, (congrArg (fun b : Edge G => b.val.2) heq).trans hay⟩
    let p (i : Fin d) := Equiv.ofBijective _ (bij i)
    have hp (i : Fin d) (x : Fin n) : p i x ∈ G x := by
      change (e i x).val.2 ∈ G x
      have hh := (e i x).property
      rw [(he i x).1] at hh
      exact hh
    have hinj (x : Fin n) : Function.Injective (fun i => p i x) := by
      intro i j h
      have heq : e i x = e j x :=
        Subtype.ext (Prod.ext ((he i x).1.trans (he j x).1.symm) h)
      exact (he i x).2.symm.trans ((congrArg c.val heq).trans (he j x).2)
    let m : EdgeColoring G d := ⟨p, hp, hinj⟩
    refine ⟨m, Subtype.ext (funext fun a => (iffcol m a (c.val a)).2 ?_)⟩
    have heq := (c.property (.inl a.val.1) (c.val a)).unique (he _ a.val.1) ⟨rfl, rfl⟩
    exact congrArg (fun b : Edge G => b.val.2) heq

/- 在一个左邻域中，尚未指定的 r 个位置最多有 r! 种填法。
   每次只保留最大的一个纤维，记录可选数和剩余的自由位置。 -/
private def Family (G : Graph n) (s : Finset (Fin n)) (T : Finset (Fin n → Fin d)) :=
  (∀ c ∈ T, ∀ x a, ∃ y ∈ G x, c y = a) ∧
  (∀ c ∈ T, ∀ b ∈ T, ∀ y ∉ s, c y = b y)

private theorem splitRow (reg : Regular G d) {s : Finset (Fin n)}
    {T : Finset (Fin n → Fin d)} (ht : Family G s T) (x : Fin n) :
    ∃ U : Finset (Fin n → Fin d), Family G (s \ G x) U ∧
      T.card ≤ (s ∩ G x).card.factorial * U.card := by
  classical
  by_cases hT : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hT]
    exact ⟨∅, by simp [Family], by simp⟩
  obtain ⟨b, hb⟩ := hT
  let t := s ∩ G x
  let U (p : Equiv.Perm ↥t) := T.filter fun c => ∀ y : t, c y = b (p y)
  have sub : T ⊆ univ.biUnion U := by
    intro c hc
    have cb := rainbow reg (ht.1 c hc) x
    have bb := rainbow reg (ht.1 b hb) x
    have get (y : t) : ∃ z : t, c y = b z := by
      obtain ⟨z, hz⟩ := bb.2 (c y)
      have hy := (mem_inter.mp y.property).2
      have hzs : z.val ∈ s := by
        by_contra hn
        have eq : z = (⟨y.val, hy⟩ : G x) := cb.1 ((ht.2 c hc b hb z hn).trans hz)
        exact hn (by rw [eq]; exact (mem_inter.mp y.property).1)
      exact ⟨⟨z, mem_inter.mpr ⟨hzs, z.property⟩⟩, hz.symm⟩
    choose p hp using get
    have inj : Function.Injective p := by
      intro y z h
      have eq : c y = c z := by rw [hp, hp z, h]
      exact Subtype.ext (congrArg (fun w : G x => w.val) (cb.1
        (a₁ := ⟨y, (mem_inter.mp y.property).2⟩) (a₂ := ⟨z, (mem_inter.mp z.property).2⟩) eq))
    exact mem_biUnion.mpr ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),
      mem_univ _, mem_filter.mpr ⟨hc, hp⟩⟩
  obtain ⟨p, _, hmax⟩ := univ.exists_max_image (fun p => (U p).card) univ_nonempty
  refine ⟨U p, ⟨fun c hc => ht.1 c (mem_filter.mp hc).1, ?_⟩, ?_⟩
  · intro c hc a ha y hy
    obtain ⟨hc',hc''⟩ := mem_filter.mp hc
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    by_cases ys : y ∈ s
    · have yt : y ∈ t := mem_inter.mpr ⟨ys, by
        by_contra hn
        exact hy (mem_sdiff.mpr ⟨ys,hn⟩)⟩
      exact (hc'' ⟨y,yt⟩).trans (ha'' ⟨y,yt⟩).symm
    · exact ht.2 c hc' a ha' y ys
  · refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    simpa only [card_univ, Fintype.card_perm, Fintype.card_coe, smul_eq_mul, t] using
      sum_le_card_nsmul univ (fun q => (U q).card) _ hmax

private theorem factPower {r k : ℕ} (hr : 0 < r) (hk : r < k) :
    r.factorial ^ k < k.factorial ^ r := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hkr : r ≤ k := by omega
    have hk0 : 0 < k := by omega
    have h : r.factorial ^ k ≤ k.factorial ^ r := by
      rcases hkr.eq_or_lt with e|l
      · rw [e]
      · exact (ih l).le
    rw [pow_succ, Nat.factorial_succ, mul_comm (k+1), mul_pow]
    exact Nat.mul_lt_mul_of_le_of_lt h
      ((Nat.factorial_le_pow r).trans_lt (Nat.pow_lt_pow_left hk hr.ne')) (Nat.pow_pos (Nat.factorial_pos _))

private theorem stepBound {r k a b : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    (hab : a ≤ r.factorial * b) (hb : b ^ d ≤ d.factorial ^ k) :
    a ^ d ≤ d.factorial ^ (r + k) ∧
    (a ^ d = d.factorial ^ (r + k) → r = d) := by
  have h := Nat.pow_le_pow_left hab d
  rw [mul_pow] at h
  rw [pow_add]
  rcases hrd.eq_or_lt with he|hl
  · subst r
    exact ⟨h.trans (Nat.mul_le_mul_left _ hb), fun _ => rfl⟩
  · have hs : a ^ d < d.factorial ^ r * d.factorial ^ k :=
      h.trans_lt ((Nat.mul_le_mul_left _ hb).trans_lt
        (Nat.mul_lt_mul_of_pos_right (factPower hr hl) (Nat.pow_pos (Nat.factorial_pos _))))
    exact ⟨hs.le, fun e => (hs.ne e).elim⟩

private theorem familyBound (reg : Regular G d) (hd : 0 < d)
    (s : Finset (Fin n)) (T : Finset (Fin n → Fin d)) (ht : Family G s T) :
    T.card ^ d ≤ d.factorial ^ s.card := by
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨y,hy⟩
    · subst s
      have h1 : T.card ≤ 1 := card_le_one.mpr fun c hc b hb =>
        funext fun y => ht.2 c hc b hb y (notMem_empty _)
      simpa using Nat.pow_le_pow_left h1 d
    obtain ⟨x,hx⟩ := card_pos.mp ((reg.2 y).symm ▸ hd :
      0 < (univ.filter fun x => y ∈ G x).card)
    have hxy := (mem_filter.mp hx).2
    obtain ⟨U, hu, htu⟩ := splitRow reg ht x
    have hr : 0 < (s ∩ G x).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hxy⟩⟩
    have hrd : (s ∩ G x).card ≤ d := (card_le_card inter_subset_right).trans_eq (reg.1 x)
    have hsub : s \ G x ⊂ s :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hy)).2 hxy⟩
    exact (stepBound hr hrd htu (ih _ hsub U hu)).1.trans_eq
      (congrArg (d.factorial ^ ·) (card_inter_add_card_sdiff s (G x)))

private theorem partitionBound (reg : Regular G d) (hd : 0 < d) (hdiv : d ∣ n) :
    H G d ≤ d.factorial ^ (n / d) ∧
    (H G d = d.factorial ^ (n / d) → ∀ x z, G x = G z ∨ Disjoint (G x) (G z)) := by
  classical
  let T := univ.filter fun c : Fin n → Fin d =>
    (∀ x a, ∃ y ∈ G x, c y = a) ∧ (∀ a, (univ.filter fun y => c y = a).card = n / d)
  have hT : H G d = T.card := by
    unfold H CoverPartition
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have ht : Family G univ T :=
    ⟨fun c hc => (mem_filter.mp hc).2.1, fun _ _ _ _ y hy => (hy (mem_univ y)).elim⟩
  have eq : (d.factorial ^ (n / d)) ^ d = d.factorial ^ (univ : Finset (Fin n)).card := by
    rw [← pow_mul, Nat.div_mul_cancel hdiv, card_univ, Fintype.card_fin]
  rw [hT]
  refine ⟨(Nat.pow_le_pow_iff_left hd.ne').mp ((familyBound reg hd _ _ ht).trans_eq eq.symm), ?_⟩
  intro hmax x z
  obtain ⟨U,hu,hTU⟩ := splitRow reg ht x
  rw [univ_inter, reg.1] at hTU
  let s := (univ : Finset (Fin n)) \ G x
  have huEq : U.card ^ d = d.factorial ^ s.card := by
    refine le_antisymm (familyBound reg hd s U hu) ?_
    have hh := Nat.pow_le_pow_left hTU d
    rw [hmax, eq, mul_pow, ← card_inter_add_card_sdiff univ (G x), univ_inter,
      reg.1, pow_add] at hh
    exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (Nat.factorial_pos _))
  by_cases hn : (s ∩ G z).Nonempty
  · obtain ⟨W,hw,hUW⟩ := splitRow reg hu z
    have hr : (s ∩ G z).card ≤ d := (card_le_card inter_subset_right).trans_eq (reg.1 z)
    have he := (stepBound (card_pos.mpr hn) hr hUW (familyBound reg hd _ _ hw)).2
      (huEq.trans (congrArg (d.factorial ^ ·) (card_inter_add_card_sdiff s (G z)).symm))
    have hsub : s ∩ G z = G z := eq_of_subset_of_card_le inter_subset_right (by rw [he, reg.1])
    right
    exact disjoint_left.mpr fun y hy hz =>
      (mem_sdiff.mp (mem_inter.mp (show y ∈ s ∩ G z by rw [hsub]; exact hz)).1).2 hy
  · left
    symm
    apply eq_of_subset_of_card_le _ (by rw [reg.1, reg.1])
    intro y hy
    by_contra h
    exact hn ⟨y, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,hy⟩⟩

/- 把颜色 0 的完美匹配删去。每个剩余图都在两侧正则，且不同选择给出不同着色。 -/
private abbrev Matching (G : Graph n) := {p : Equiv.Perm (Fin n) // ∀ x, p x ∈ G x}

private def rest (G : Graph n) (p : Matching G) : Graph n :=
  fun x => (G x).erase (p.val x)

private theorem restReg (reg : Regular G (d + 1)) (p : Matching G) :
    Regular (rest G p) d := by
  constructor
  · intro x
    rw [rest, card_erase_of_mem (p.property x), reg.1, Nat.add_sub_cancel]
  · intro y
    obtain ⟨u, rfl⟩ := p.val.surjective y
    have h : (univ.filter fun x => p.val u ∈ rest G p x) =
        (univ.filter fun x => p.val u ∈ G x).erase u := by
      ext x
      simp [rest, p.val.injective.eq_iff, ne_comm]
    have hu : u ∈ univ.filter (fun x => p.val u ∈ G x) := mem_filter.mpr ⟨mem_univ _, p.property u⟩
    rw [h, card_erase_of_mem hu, reg.2,
      Nat.add_sub_cancel]

private theorem countStep (G : Graph n) (d : ℕ) :
    (∑ p : Matching G, F (rest G p) d) ≤ F G (d+1) := by
  classical
  let S := Σ p : Matching G, EdgeColoring (rest G p) d
  let f (s : S) : Fin (d+1) → Equiv.Perm (Fin n) := Fin.cons s.1.val s.2.val
  have zero (s : S) : f s 0 = s.1.val := Fin.cons_zero ..
  have succ (s : S) (i : Fin d) : f s i.succ = s.2.val i := Fin.cons_succ ..
  have valid (s : S) : (∀ i x, f s i x ∈ G x) ∧ (∀ x, Function.Injective fun i => f s i x) := by
    constructor
    · intro i x
      cases i using Fin.cases with
      | zero => rw [zero]; exact s.1.property _
      | succ i => rw [succ]; exact (mem_erase.mp (s.2.property.1 i x)).2
    · intro x i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [zero, succ] at hij
      · rfl
      · exact ((mem_erase.mp (s.2.property.1 _ x)).1 hij.symm).elim
      · exact ((mem_erase.mp (s.2.property.1 _ x)).1 hij).elim
      · exact congrArg Fin.succ (s.2.property.2 x hij)
  let g (s : S) : EdgeColoring G (d+1) := ⟨f s, valid s⟩
  have inj : Function.Injective g := by
    rintro ⟨p,m⟩ ⟨q,w⟩ h
    have he (i : Fin (d+1)) : f ⟨p,m⟩ i = f ⟨q,w⟩ i :=
      congrArg (fun e : EdgeColoring G (d+1) => e.val i) h
    have hp : p = q := Subtype.ext (by simpa only [zero] using he 0)
    subst q
    have hm : m = w := Subtype.ext (funext fun i => by simpa only [succ] using he i.succ)
    subst w
    rfl
  have h := Nat.card_le_card_of_injective g inj
  rw [show Nat.card S = ∑ p : Matching G, F (rest G p) d from Nat.card_sigma] at h
  exact h

private theorem permCount (G : Graph n) :
    (Matrix.of (fun x y => if y ∈ G x then 1 else 0) : Matrix (Fin n) (Fin n) ℕ).permanent =
      Nat.card (Matching G) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← Matrix.permanent_transpose,
    Matrix.permanent]
  refine sum_congr rfl fun p _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : ∀ x, p x ∈ G x
  · simp [h]
  · rw [if_neg h]
    push Not at h
    obtain ⟨x, hx⟩ := h
    exact prod_eq_zero (mem_univ x) (if_neg hx)

open Cslib.VanDerWaerden

private theorem matchingEstimate (reg : Regular G d) (hd : 0 < d) :
    matchingBound n d ≤ (Nat.card (Matching G) : ℝ) := by
  let A : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun x y => if y ∈ G x then 1 else 0
  have row (x : Fin n) : ∑ y, A x y = d := by
    simp [A, reg.1]
  have col (y : Fin n) : ∑ x, A x y = d := by
    simp [A, reg.2]
  rw [← permCount G]
  exact Matrix.gurvits_regular_permanent_lower_bound hd row col

private theorem matchingPos (n : ℕ) (hd : 0 < d) : 0 < matchingBound n d :=
  mul_pos (pow_pos (by exact_mod_cast hd) _) (prod_pos fun _ _ => gurvitsFactor_pos _)

private theorem Bpos (n d : ℕ) : 0 < B n d :=
  prod_pos fun _ _ => matchingPos n (Nat.succ_pos _)

private theorem edgeEstimate (reg : Regular G d) : B n d ≤ (F G d : ℝ) := by
  classical
  induction d generalizing G with
  | zero =>
    have : Nonempty (EdgeColoring G 0) :=
      ⟨⟨Fin.elim0, fun i => i.elim0, fun _ => fun i => i.elim0⟩⟩
    have h : 1 ≤ F G 0 := Nat.card_pos
    simpa [B] using (show (1 : ℝ) ≤ (F G 0 : ℝ) by exact_mod_cast h)
  | succ d ih =>
    rw [B, prod_range_succ]
    change B n d * matchingBound n (d+1) ≤ _
    calc
      _ ≤ B n d * Nat.card (Matching G) :=
        mul_le_mul_of_nonneg_left (matchingEstimate reg (Nat.succ_pos _)) (Bpos _ _).le
      _ = ∑ _p : Matching G, B n d := by
        rw [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
      _ ≤ ∑ p : Matching G, (F (rest G p) d : ℝ) :=
        sum_le_sum fun p _ => ih (restReg reg p)
      _ ≤ _ := by exact_mod_cast countStep G d

/- 最后一个因子是 g(1) = 1，前 n - 1 个均不小于 g(d)。 -/
private theorem lastFactor (n : ℕ) (hd : 0 < d) :
    (d : ℝ) * ((d : ℝ) * gurvitsFactor d) ^ n ≤ matchingBound (n+1) d := by
  rw [matchingBound, Fin.prod_univ_castSucc, Fin.val_last, show n + 1 - n = 1 by omega,
    min_eq_right hd, gurvitsFactor_one, mul_one, mul_pow, ← mul_assoc, ← pow_succ']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (prod_le_prod (s := (univ : Finset (Fin n))) (fun _ _ => (gurvitsFactor_pos d).le)
      fun i _ => gurvitsFactor_anti (min_le_left d (n + 1 - i.castSucc.val)))

private theorem Lpos (n d : ℕ) : 0 < L n d := by
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  cases d with
  | zero => simp [L]
  | succ d =>
    unfold L
    split_ifs <;> positivity

private theorem telescope (d : ℕ) :
    ((d+1 : ℕ) : ℝ) * gurvitsFactor (d+1) *
      ((d.factorial : ℝ) ^ 2 / (d : ℝ) ^ d) =
      ((d+1).factorial : ℝ) ^ 2 / ((d+1 : ℕ) : ℝ) ^ (d+1) := by
  cases d with
  | zero => norm_num [gurvitsFactor_one]
  | succ d =>
    rw [gurvitsFactor_succ, Nat.factorial_succ (d+1), Nat.cast_mul, div_pow,
      pow_succ ((d+1+1 : ℕ) : ℝ)]
    push_cast
    field_simp

private theorem simplifyEstimate (n d : ℕ) : L n d ≤ B n d := by
  cases n with
  | zero => simp [L, B, matchingBound]
  | succ n =>
    induction d with
    | zero => simp [L, B]
    | succ d ih =>
      rw [B, prod_range_succ, mul_comm]
      refine le_trans ?_ (mul_le_mul (lastFactor n (Nat.succ_pos d)) ih
        (Lpos _ _).le (matchingPos n.succ (Nat.succ_pos _)).le)
      simp only [L, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← telescope d, Nat.factorial_succ, Nat.cast_mul, mul_pow]
      exact le_of_eq (by ring)

private theorem improvement (hn : 0 < n) (hd : 2 ≤ d) :
    ((d.factorial : ℝ) ^ 2 / (d : ℝ) ^ d) ^ n < L n d := by
  have hnat : d.factorial < d ^ d := by
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_lt_mul_of_pos_left ((Nat.factorial_le_pow d).trans_lt
        (Nat.pow_lt_pow_left (Nat.lt_succ_self d) (by omega))) (Nat.succ_pos _)
  have hreal : (d.factorial : ℝ) < (d : ℝ) ^ d := by exact_mod_cast hnat
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
  have hpow := hf.trans hreal
  rw [L, if_neg hn.ne']
  conv_lhs =>
    arg 2
    rw [← Nat.sub_add_cancel hn]
  rw [pow_succ']
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hpow).2
    (by rw [sq]; exact mul_lt_mul_of_pos_left hreal hf)) (by positivity)

/- 转置图有覆盖分划时，将左右两侧的颜色在 Fin d 中相加，得到边着色。
   固定左侧分划后，此映射是单射。d = 2 时可以通过减法恢复任意边着色的原像。 -/
private abbrev LeftColors (G : Graph n) (d : ℕ) :=
  Resolution (fun y x => y ∈ G x) d

private abbrev RightColors (G : Graph n) (d : ℕ) :=
  Resolution (fun x y => y ∈ G x) d

private def addColors [NeZero d] (l : LeftColors G d) (r : RightColors G d) :
    Resolution (incident G) d := by
  refine ⟨fun e => l.val e.val.1 + r.val e.val.2, ?_⟩
  rintro (x|y) i
  · obtain ⟨y, ⟨hy, hr⟩, hu⟩ := r.property x (i - l.val x)
    refine ⟨⟨(x,y), hy⟩, ⟨rfl, ?_⟩, ?_⟩
    · change l.val x + r.val y = i
      rw [hr, add_sub_cancel]
    · rintro ⟨⟨u,v⟩, hv⟩ ⟨h, he⟩
      change u = x at h
      subst u
      exact Subtype.ext (Prod.ext rfl (hu v ⟨hv, eq_sub_iff_add_eq'.2 he⟩))
  · obtain ⟨x, ⟨hx, hl⟩, hu⟩ := l.property y (i - r.val y)
    refine ⟨⟨(x,y), hx⟩, ⟨rfl, ?_⟩, ?_⟩
    · change l.val x + r.val y = i
      rw [hl, sub_add_cancel]
    · rintro ⟨⟨u,v⟩, hu'⟩ ⟨h, he⟩
      change v = y at h
      subst v
      exact Subtype.ext (Prod.ext (hu u ⟨hu', eq_sub_iff_add_eq.2 he⟩) rfl)

private theorem addColorsInj [NeZero d] (l : LeftColors G d) :
    Function.Injective (addColors l) := by
  intro r r' h
  apply Subtype.ext
  funext y
  obtain ⟨x,hx,_⟩ := (l.property y 0).exists
  let e : Edge G := ⟨(x,y), hx⟩
  exact add_left_cancel (a := l.val x) (congrArg
    (fun c : Resolution (incident G) d => c.val e) h)

private theorem dualEstimate (reg : Regular G d) (hd : 0 < d) (hl : 0 < H (transpose G) d) :
    H G d ≤ F G d := by
  have : NeZero d := ⟨hd.ne'⟩
  have reg' : Regular (transpose G) d := by
    refine ⟨reg.2, fun x => ?_⟩
    simp [transpose, reg.1]
  rw [coverResolution reg' hd] at hl
  obtain ⟨c⟩ := (Nat.card_pos_iff.mp hl).1
  let l : LeftColors G d := ⟨c.val, by simpa [transpose] using c.property⟩
  rw [coverResolution reg hd, colorResolution reg]
  exact Nat.card_le_card_of_injective (addColors l) (addColorsInj l)

private theorem twoSurj (l : LeftColors G 2) : Function.Surjective (addColors l) := by
  intro c
  have ex (y : Fin n) : ∃ e : Edge G, e.val.2 = y ∧ c.val e = 0 :=
    (c.property (.inr y) 0).exists
  choose e he using ex
  let r (y : Fin n) := c.val (e y) - l.val (e y).val.1
  have same : ∀ a b u v : Fin 2, a ≠ b → u ≠ v → a - u = b - v := by decide
  have rep (a : Edge G) : l.val a.val.1 + r a.val.2 = c.val a := by
    have hh := (he a.val.2).1
    have hv : r a.val.2 = c.val a - l.val a.val.1 := by
      unfold r
      by_cases h : e a.val.2 = a
      · rw [h]
      apply same
      · intro eq
        exact h ((c.property (.inr a.val.2) (c.val a)).unique ⟨hh,eq⟩ ⟨rfl,rfl⟩)
      · intro eq
        have hm : a.val.2 ∈ G (e a.val.2).val.1 := by
          have hm := (e a.val.2).property
          rw [hh] at hm
          exact hm
        have hx := (l.property a.val.2 (l.val a.val.1)).unique ⟨hm,eq⟩ ⟨a.property,rfl⟩
        exact h (Subtype.ext (Prod.ext hx hh))
    rw [hv, add_sub_cancel]
  have hr : ∀ x i, ∃! y, y ∈ G x ∧ r y = i := by
    intro x i
    obtain ⟨⟨⟨u,y⟩,hy⟩, ⟨hu,hc⟩, huniq⟩ := c.property (.inl x) (l.val x + i)
    change u = x at hu
    subst u
    refine ⟨y, ⟨hy, add_left_cancel ((rep ⟨(x,y),hy⟩).trans hc)⟩, ?_⟩
    rintro z ⟨hz, hzi⟩
    exact congrArg (fun a : Edge G => a.val.2) (huniq ⟨(x,z),hz⟩
      ⟨rfl, (rep ⟨(x,z),hz⟩).symm.trans (congrArg (l.val x + ·) hzi)⟩)
  exact ⟨⟨r,hr⟩, Subtype.ext (funext rep)⟩

private theorem twoColors (reg : Regular G 2) : H G 2 = 0 ∨ H G 2 = F G 2 := by
  rcases (Nat.zero_le (H G 2)).eq_or_lt with h|h
  · exact Or.inl h.symm
  right
  rw [coverResolution reg (by decide)] at h ⊢
  obtain ⟨r⟩ := (Nat.card_pos_iff.mp h).1
  have hf : 0 < F G 2 := by
    exact_mod_cast (Bpos n 2).trans_le (edgeEstimate reg)
  obtain ⟨m⟩ := (Nat.card_pos_iff.mp hf).1
  let p (x : Fin n) := r.val (m.val 0 x)
  have hl (y : Fin n) (i : Fin 2) : ∃! x, y ∈ G x ∧ p x = i := by
    have surj : Function.Surjective
        (fun x : ↥(univ.filter fun x => y ∈ G x) => p x) := by
      intro j
      obtain ⟨x,hx⟩ := (m.val 0).surjective y
      obtain ⟨z,hz⟩ := (m.val 1).surjective y
      by_cases eq : r.val y = j
      · exact ⟨⟨x, mem_filter.mpr ⟨mem_univ _, hx ▸ m.property.1 0 x⟩⟩,
          (congrArg r.val hx).trans eq⟩
      have ne : p z ≠ r.val y := by
        intro he
        have hmem : y ∈ G z := hz ▸ m.property.1 1 z
        have heq := (r.property z (r.val y)).unique ⟨m.property.1 0 z,he⟩ ⟨hmem,rfl⟩
        exact (show (0 : Fin 2) ≠ 1 by decide) (m.property.2 z (heq.trans hz.symm))
      exact ⟨⟨z, mem_filter.mpr ⟨mem_univ _, hz ▸ m.property.1 1 z⟩⟩, show p z = j by omega⟩
    have bij := (Fintype.bijective_iff_surjective_and_card _).2
      ⟨surj, by rw [Fintype.card_coe, reg.2, Fintype.card_fin]⟩
    obtain ⟨x,hx⟩ := surj i
    refine ⟨x, ⟨(mem_filter.mp x.property).2,hx⟩, ?_⟩
    rintro z ⟨hz,hzi⟩
    exact congrArg Subtype.val (bij.1 (a₁ := ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩)
      (a₂ := x) (hzi.trans hx.symm))
  let l : LeftColors G 2 := ⟨p,hl⟩
  rw [colorResolution reg]
  exact Nat.card_congr (Equiv.ofBijective (addColors l) ⟨addColorsInj l,twoSurj l⟩)

end OMA.S_mo_221562_c2

open OMA.S_mo_221562_c2

theorem OMA.solution : type_of% @OMA.S_mo_221562_c2.main := by
  intro n d G hd hdiv reg
  obtain ⟨hc, hsharp⟩ := partitionBound reg hd hdiv
  have he := edgeEstimate reg
  refine ⟨?_, Lpos n d, simplifyEstimate n d, he, fun hn hd2 => improvement hn hd2,
    hc, hsharp, dualEstimate reg hd, (by intro e; subst d; exact twoColors reg),
    coverResolution reg hd, colorResolution reg⟩
  have hb := Bpos n d
  calc
    (H G d : ℝ) ≤ (d.factorial : ℝ) ^ (n / d) := by exact_mod_cast hc
    _ = (d.factorial : ℝ) ^ (n / d) / B n d * B n d := (div_mul_cancel₀ _ hb.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
