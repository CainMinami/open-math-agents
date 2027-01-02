import OMAStatements.S_arxiv_2611_05576_c2

open OMA.S_arxiv_2611_05576_c2
open Filter Topology

namespace OMA.P_arxiv_2611_05576_c2

/-! ### Part 0: Coefficients, endpoints, and parent statement -/

private lemma coeffA_pos {p : ℝ} (hp : 0 < p) : 0 < coeffA p := by
  unfold coeffA; positivity

private lemma disc_eq (p : ℝ) :
    coeffA p ^ 2 / 4 + coeffA p * p - coeffB p = p ^ 2 * (9 + 4 * p) := by
  unfold coeffA coeffB; ring

private lemma rMinus_eq {p : ℝ} (hp : 0 < p) :
    rMinus p = p * (3 + p - Real.sqrt (9 + 4 * p)) := by
  unfold rMinus
  rw [disc_eq, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
  unfold coeffA; ring

private lemma rPlus_eq {p : ℝ} (hp : 0 < p) :
    rPlus p = p * (3 + p + Real.sqrt (9 + 4 * p)) := by
  unfold rPlus
  rw [disc_eq, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]
  unfold coeffA; ring

private lemma rMinus_pos {p : ℝ} (hp : 0 < p) : 0 < rMinus p := by
  rw [rMinus_eq hp]
  apply mul_pos hp
  have h1 : Real.sqrt (9 + 4 * p) < 3 + p := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

private lemma rMinus_lt_sq {p : ℝ} (hp : 0 < p) : rMinus p < p ^ 2 := by
  rw [rMinus_eq hp]
  have h1 : (3 : ℝ) < Real.sqrt (9 + 4 * p) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  nlinarith

private lemma sq_lt_rPlus {p : ℝ} (hp : 0 < p) : p ^ 2 < rPlus p := by
  rw [rPlus_eq hp]
  have h1 : 0 ≤ Real.sqrt (9 + 4 * p) := Real.sqrt_nonneg _
  nlinarith

private lemma rMinus_lt_rPlus {p : ℝ} (hp : 0 < p) : rMinus p < rPlus p :=
  (rMinus_lt_sq hp).trans (sq_lt_rPlus hp)

private lemma p_lt_rPlus {p : ℝ} (hp : 0 < p) : p < rPlus p := by
  rw [rPlus_eq hp]
  have h1 : 0 ≤ Real.sqrt (9 + 4 * p) := Real.sqrt_nonneg _
  nlinarith

private lemma quad_ArB {p : ℝ} (hp : 0 < p) (r : ℝ) :
    coeffA p * r - coeffB p - (r - p) ^ 2 = (r - rMinus p) * (rPlus p - r) := by
  rw [rMinus_eq hp, rPlus_eq hp]
  have hsq : Real.sqrt (9 + 4 * p) ^ 2 = 9 + 4 * p := Real.sq_sqrt (by linarith)
  unfold coeffA coeffB
  linear_combination -(p ^ 2) * hsq

private lemma ArB_rMinus {p : ℝ} (hp : 0 < p) :
    coeffA p * rMinus p - coeffB p = (rMinus p - p) ^ 2 := by
  have h := quad_ArB hp (rMinus p)
  linarith

private lemma ArB_rPlus {p : ℝ} (hp : 0 < p) :
    coeffA p * rPlus p - coeffB p = (rPlus p - p) ^ 2 := by
  have h := quad_ArB hp (rPlus p)
  linarith

private lemma div_le_rMinus {p : ℝ} (hp : 0 < p) : coeffB p / coeffA p ≤ rMinus p := by
  have hA := coeffA_pos hp
  rw [div_le_iff₀ hA]
  have h := ArB_rMinus hp
  nlinarith [sq_nonneg (rMinus p - p)]

private lemma ArB_p_eq (p : ℝ) :
    coeffA p * p - coeffB p = p ^ 2 * (5 - p ^ 2) := by
  unfold coeffA coeffB; ring

private lemma div_lt_p_iff {p : ℝ} (hp : 0 < p) :
    coeffB p / coeffA p < p ↔ p < Real.sqrt 5 := by
  have hA := coeffA_pos hp
  rw [div_lt_iff₀ hA]
  have h := ArB_p_eq p
  constructor
  · intro hlt
    have hpos : 0 < 5 - p ^ 2 := by nlinarith
    exact (Real.lt_sqrt hp.le).mpr (by linarith)
  · intro hlt
    have hsq : p ^ 2 < 5 := (Real.lt_sqrt hp.le).mp hlt
    have hmul : coeffB p < coeffA p * p := by nlinarith [ArB_p_eq p, sq_pos_of_pos hp, hsq]
    linarith

private lemma rMinus_lt_p_iff {p : ℝ} (hp : 0 < p) :
    rMinus p < p ↔ p < Real.sqrt 5 := by
  rw [rMinus_eq hp]
  constructor
  · intro h
    have h1 : 2 + p < Real.sqrt (9 + 4 * p) := by nlinarith
    have h2 : (2 + p) ^ 2 < 9 + 4 * p := (Real.lt_sqrt (by linarith)).mp h1
    exact (Real.lt_sqrt hp.le).mpr (by linarith)
  · intro h
    have hsq : p ^ 2 < 5 := (Real.lt_sqrt hp.le).mp h
    have h1 : 2 + p < Real.sqrt (9 + 4 * p) := (Real.lt_sqrt (by linarith)).mpr (by nlinarith)
    nlinarith

private lemma rMinus_eq_p_iff {p : ℝ} (hp : 0 < p) :
    rMinus p = p ↔ p = Real.sqrt 5 := by
  rw [rMinus_eq hp]
  constructor
  · intro h
    have h1 : Real.sqrt (9 + 4 * p) = 2 + p := by nlinarith
    have h2 : (2 + p) ^ 2 = 9 + 4 * p := by
      have := Real.sq_sqrt (show 0 ≤ 9 + 4 * p by linarith)
      rw [h1] at this; exact this
    have hp2 : p ^ 2 = 5 := by linarith
    calc p = Real.sqrt (p ^ 2) := (Real.sqrt_sq hp.le).symm
      _ = Real.sqrt 5 := by rw [hp2]
  · intro h
    subst h
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h1 : Real.sqrt (9 + 4 * Real.sqrt 5) = 2 + Real.sqrt 5 := by
      rw [show 9 + 4 * Real.sqrt 5 = (2 + Real.sqrt 5) ^ 2 by nlinarith]
      exact Real.sqrt_sq (by positivity)
    rw [h1]; ring

private lemma p_le_rMinus_iff {p : ℝ} (hp : 0 < p) :
    p ≤ rMinus p ↔ Real.sqrt 5 ≤ p := by
  rw [← not_lt, rMinus_lt_p_iff hp, not_lt]

private lemma rMin_nonneg {p : ℝ} (hp : 0 < p) : 0 ≤ rMin p := by
  unfold rMin
  split_ifs
  · exact le_max_left _ _
  · exact (rMinus_pos hp).le

private lemma rMin_le_rMinus {p : ℝ} (hp : 0 < p) : rMin p ≤ rMinus p := by
  unfold rMin
  split_ifs
  · exact max_le (rMinus_pos hp).le (div_le_rMinus hp)
  · exact le_rfl

private lemma rMin_lt_sq {p : ℝ} (hp : 0 < p) : rMin p < p ^ 2 :=
  (rMin_le_rMinus hp).trans_lt (rMinus_lt_sq hp)

private lemma coeffB_le_coeffA_rMin {p : ℝ} (hp : 0 < p) :
    coeffB p ≤ coeffA p * rMin p := by
  have hA := coeffA_pos hp
  unfold rMin
  split_ifs
  · have h : coeffB p / coeffA p ≤ max 0 (coeffB p / coeffA p) := le_max_right _ _
    linarith [(div_le_iff₀ hA).mp h]
  · linarith [(div_le_iff₀ hA).mp (div_le_rMinus hp)]

private lemma parent_main :
    ∀ (p r : ℝ), 0 < p → 0 ≤ r →
      let A := 4 * p + 2 * p ^ 2
      let B := p ^ 4 + 2 * p ^ 3 - p ^ 2
      let Δ := A ^ 2 / 4 + A * p - B
      let lower := p + A / 2 - Real.sqrt Δ
      let upper := p + A / 2 + Real.sqrt Δ
      (0 ≤ A * r - B ∧ r - p ≤ Real.sqrt (A * r - B)) ↔
        if p < Real.sqrt 5 then B / A ≤ r ∧ r ≤ upper
        else lower ≤ r ∧ r ≤ upper := by
  intro p r hp _hr
  change (0 ≤ coeffA p * r - coeffB p ∧ r - p ≤ Real.sqrt (coeffA p * r - coeffB p)) ↔
    if p < Real.sqrt 5 then coeffB p / coeffA p ≤ r ∧ r ≤ rPlus p
    else rMinus p ≤ r ∧ r ≤ rPlus p
  have hA := coeffA_pos hp
  have hrm := rMinus_lt_rPlus hp
  split_ifs with hlt
  · constructor
    · rintro ⟨h0, hle⟩
      refine ⟨(div_le_iff₀ hA).mpr (by linarith), ?_⟩
      by_cases hrp : r ≤ p
      · exact hrp.trans (p_lt_rPlus hp).le
      · have hsq : (r - p) ^ 2 ≤ coeffA p * r - coeffB p := by
          have hms := mul_self_le_mul_self (by linarith : 0 ≤ r - p) hle
          rw [Real.mul_self_sqrt h0, ← sq] at hms; exact hms
        have hq : 0 ≤ (r - rMinus p) * (rPlus p - r) := by linarith [quad_ArB hp r]
        have hrrm : 0 < r - rMinus p := by linarith [(rMinus_lt_p_iff hp).mpr hlt]
        nlinarith
    · rintro ⟨hBA, hru⟩
      have h0 : 0 ≤ coeffA p * r - coeffB p := by linarith [(div_le_iff₀ hA).mp hBA]
      refine ⟨h0, ?_⟩
      by_cases hrp : r ≤ p
      · linarith [Real.sqrt_nonneg (coeffA p * r - coeffB p)]
      · rw [Real.le_sqrt (by linarith) h0]
        have hrm' : rMinus p ≤ r := by linarith [(rMinus_lt_p_iff hp).mpr hlt]
        have hq : 0 ≤ (r - rMinus p) * (rPlus p - r) := mul_nonneg (by linarith) (by linarith)
        linarith [quad_ArB hp r]
  · have hge : Real.sqrt 5 ≤ p := not_lt.mp hlt
    have hpr : p ≤ rMinus p := (p_le_rMinus_iff hp).mpr hge
    have hpBA : p ≤ coeffB p / coeffA p := by
      rw [← not_lt, div_lt_p_iff hp, not_lt]; exact hge
    constructor
    · rintro ⟨h0, hle⟩
      have hBA : coeffB p / coeffA p ≤ r := (div_le_iff₀ hA).mpr (by linarith)
      have hrp : 0 ≤ r - p := by linarith
      have hsq : (r - p) ^ 2 ≤ coeffA p * r - coeffB p := by
        have hms := mul_self_le_mul_self hrp hle
        rw [Real.mul_self_sqrt h0, ← sq] at hms; exact hms
      have hq : 0 ≤ (r - rMinus p) * (rPlus p - r) := by linarith [quad_ArB hp r]
      constructor <;> nlinarith
    · rintro ⟨hlo, hhi⟩
      have hq : 0 ≤ (r - rMinus p) * (rPlus p - r) := mul_nonneg (by linarith) (by linarith)
      have hsq : (r - p) ^ 2 ≤ coeffA p * r - coeffB p := by linarith [quad_ArB hp r]
      have h0 : 0 ≤ coeffA p * r - coeffB p := (sq_nonneg _).trans hsq
      exact ⟨h0, (Real.le_sqrt (by linarith) h0).mpr hsq⟩

/-! ### Part 1: Log inequality, `denG`, `xPlus`, and derivatives -/

private lemma log_ratio_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    2 * a ≤ -Real.log ((1 - a) / (1 + a)) ∧
    -Real.log ((1 - a) / (1 + a)) ≤ 2 * a / (1 - a ^ 2) := by
  have hlog_eq : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      -Real.log ((1 - t) / (1 + t)) = Real.log (1 + t) - Real.log (1 - t) := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 < 1 + t := by linarith [ht.1]
    rw [Real.log_div h1.ne' h2.ne']; ring
  have hderiv_L : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h2 : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
    have d1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1
    have d2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h2
    have hsub := d1.sub d2
    have heq : 1 / (1 + t) - (-1) / (1 - t) = 2 / (1 - t ^ 2) := by
      have h3 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp; ring
    rwa [heq] at hsub
  rw [hlog_eq a ⟨ha0, ha1⟩]
  constructor
  · have hmono : MonotoneOn (fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x)
        (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact fun t ht => (hderiv_L t ht |>.sub ((hasDerivAt_id t).const_mul 2)).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv_L t (interior_subset ht) |>.sub ((hasDerivAt_id t).const_mul 2)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
        have hd : HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x)
            (2 / (1 - t ^ 2) - 2 * 1) t := (hderiv_L t htm).sub ((hasDerivAt_id t).const_mul 2)
        rw [hd.deriv]
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [htm.1, htm.2]
        have heq : 2 / (1 - t ^ 2) - 2 * 1 = 2 * t ^ 2 / (1 - t ^ 2) := by field_simp; ring
        rw [heq]; positivity
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ha0, ha1⟩ ha0
    simp at h0; linarith
  · have hmono : MonotoneOn (fun x => 2 * x / (1 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x)))
        (Set.Ico 0 1) := by
      have hderiv_g : ∀ t ∈ Set.Ico (0 : ℝ) 1,
          HasDerivAt (fun x => 2 * x / (1 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x)))
            (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
        intro t ht
        have hpos : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1, ht.2]
        have dn : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        have dd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
          exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
        have dq := dn.div dd hpos
        have hsub := dq.sub (hderiv_L t ht)
        have heq : (2 * (1 - t ^ 2) - 2 * t * (-2 * t)) / (1 - t ^ 2) ^ 2 - 2 / (1 - t ^ 2) =
            4 * t ^ 2 / (1 - t ^ 2) ^ 2 := by
          field_simp; ring
        rwa [heq] at hsub
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact fun t ht => (hderiv_g t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv_g t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
        rw [(hderiv_g t htm).deriv]; positivity
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨ha0, ha1⟩ ha0
    simp at h0; linarith

private def denG (x r p : ℝ) : ℝ :=
  (p ^ 2 - r) ^ 2 + 4 * x ^ 2 * (x ^ 2 - r)

private lemma hNum_mul_hDen (x r p : ℝ) :
    ((p - x) ^ 2 + x ^ 2 - r) * ((p + x) ^ 2 + x ^ 2 - r) = denG x r p := by
  unfold denG; ring

private lemma hDen_pos {x r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hx : Real.sqrt r ≤ x) :
    0 < (p + x) ^ 2 + x ^ 2 - r := by
  have hx2 : r ≤ x ^ 2 := by
    have hms := mul_self_le_mul_self (Real.sqrt_nonneg r) hx
    rw [Real.mul_self_sqrt hr, ← sq] at hms; exact hms
  have hx0 : 0 ≤ x := (Real.sqrt_nonneg r).trans hx
  nlinarith

private lemma hNum_nonneg {x r p : ℝ} (hr : 0 ≤ r) (hx : Real.sqrt r ≤ x) :
    0 ≤ (p - x) ^ 2 + x ^ 2 - r := by
  have hx2 : r ≤ x ^ 2 := by
    have hms := mul_self_le_mul_self (Real.sqrt_nonneg r) hx
    rw [Real.mul_self_sqrt hr, ← sq] at hms; exact hms
  nlinarith [sq_nonneg (p - x)]

private lemma hNum_pos {x r p : ℝ} (hr : 0 ≤ r) (hx : Real.sqrt r ≤ x)
    (hne : Real.sqrt r < x ∨ r ≠ p ^ 2) :
    0 < (p - x) ^ 2 + x ^ 2 - r := by
  have hx2 : r ≤ x ^ 2 := by
    have hms := mul_self_le_mul_self (Real.sqrt_nonneg r) hx
    rw [Real.mul_self_sqrt hr, ← sq] at hms; exact hms
  rcases hne with hlt | hne
  · have hx2lt : r < x ^ 2 := by
      have hms := mul_self_lt_mul_self (Real.sqrt_nonneg r) hlt
      rw [Real.mul_self_sqrt hr, ← sq] at hms; exact hms
    nlinarith [sq_nonneg (p - x)]
  · by_cases hpx : p = x
    · subst hpx
      have : r < p ^ 2 := lt_of_le_of_ne hx2 hne
      linarith
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hpx)]

private lemma denG_pos {x r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hx : Real.sqrt r ≤ x)
    (hne : Real.sqrt r < x ∨ r ≠ p ^ 2) :
    0 < denG x r p := by
  rw [← hNum_mul_hDen]
  exact mul_pos (hNum_pos hr hx hne) (hDen_pos hp hr hx)

private lemma hNum_le_hDen {x r p : ℝ} (hp : 0 ≤ p) (_hr : 0 ≤ r) (hx : Real.sqrt r ≤ x) :
    (p - x) ^ 2 + x ^ 2 - r ≤ (p + x) ^ 2 + x ^ 2 - r := by
  have hx0 : 0 ≤ x := (Real.sqrt_nonneg r).trans hx
  nlinarith

private lemma hFun_log_nonpos {x r p ν : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hx : Real.sqrt r ≤ x) :
    ν * Real.log (((p - x) ^ 2 + x ^ 2 - r) / ((p + x) ^ 2 + x ^ 2 - r)) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos hν.le
  have hden := hDen_pos hp hr hx
  have hnum := hNum_nonneg (p := p) hr hx
  by_cases h0 : (p - x) ^ 2 + x ^ 2 - r = 0
  · simp [h0]
  · exact Real.log_nonpos (div_nonneg hnum hden.le)
      ((div_le_one hden).mpr (hNum_le_hDen hp.le hr hx))

private lemma hFun_log_neg {x r p ν : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hx : Real.sqrt r ≤ x) (hx0 : 0 < x) (hne : Real.sqrt r < x ∨ r ≠ p ^ 2) :
    ν * Real.log (((p - x) ^ 2 + x ^ 2 - r) / ((p + x) ^ 2 + x ^ 2 - r)) < 0 := by
  apply mul_neg_of_pos_of_neg hν
  have hden := hDen_pos hp hr hx
  have hnum := hNum_pos hr hx hne
  exact Real.log_neg (div_pos hnum hden) ((div_lt_one hden).mpr (by nlinarith))

private lemma hFun_zero_r (x p ν : ℝ) :
    hFun x 0 p ν = -2 * ν * x + ν * Real.log (((p - x) ^ 2 + x ^ 2) / ((p + x) ^ 2 + x ^ 2)) := by
  unfold hFun; ring_nf

private lemma H0_eq {r p ν : ℝ} (hr : 0 ≤ r) :
    H0 r p ν = r - 2 * ν * Real.sqrt r +
      ν * Real.log ((p - Real.sqrt r) ^ 2 / (p + Real.sqrt r) ^ 2) := by
  unfold H0 hFun
  simp [Real.sq_sqrt hr]

private lemma H0_zero_r (p ν : ℝ) (hp : 0 < p) : H0 0 p ν = 0 := by
  rw [H0_eq le_rfl]; simp [hp.ne']

private lemma hasDerivAt_hFun_x {x r p ν : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hx : Real.sqrt r ≤ x) (hne : Real.sqrt r < x ∨ r ≠ p ^ 2) :
    HasDerivAt (fun t => hFun t r p ν)
      (2 * ν * (coeffA p * r - coeffB p - (2 * x ^ 2 - r - p) ^ 2) / denG x r p) x := by
  unfold hFun
  have hN := hNum_pos hr hx hne
  have hD := hDen_pos hp hr hx
  have hG := denG_pos hp hr hx hne
  have dN : HasDerivAt (fun t : ℝ => (p - t) ^ 2 + t ^ 2 - r) (4 * x - 2 * p) x := by
    have d1 : HasDerivAt (fun t : ℝ => (p - t) ^ 2) (2 * (p - x) * (-1)) x :=
      (((hasDerivAt_id x).const_sub p).pow 2).congr_deriv (by dsimp; ring)
    exact ((d1.add (hasDerivAt_pow 2 x)).sub_const r).congr_deriv (by ring)
  have dD : HasDerivAt (fun t : ℝ => (p + t) ^ 2 + t ^ 2 - r) (4 * x + 2 * p) x := by
    have d1 : HasDerivAt (fun t : ℝ => (p + t) ^ 2) (2 * (p + x) * 1) x :=
      (((hasDerivAt_id x).const_add p).pow 2).congr_deriv (by dsimp; ring)
    exact ((d1.add (hasDerivAt_pow 2 x)).sub_const r).congr_deriv (by ring)
  have dlog : HasDerivAt (fun t : ℝ => Real.log (((p - t) ^ 2 + t ^ 2 - r) / ((p + t) ^ 2 + t ^ 2 - r)))
      ((4 * x - 2 * p) / ((p - x) ^ 2 + x ^ 2 - r) - (4 * x + 2 * p) / ((p + x) ^ 2 + x ^ 2 - r)) x := by
    have heq : (fun t : ℝ => Real.log (((p - t) ^ 2 + t ^ 2 - r) / ((p + t) ^ 2 + t ^ 2 - r))) =ᶠ[𝓝 x]
        (fun t => Real.log ((p - t) ^ 2 + t ^ 2 - r) - Real.log ((p + t) ^ 2 + t ^ 2 - r)) := by
      filter_upwards [dN.continuousAt.eventually (lt_mem_nhds hN),
                      dD.continuousAt.eventually (lt_mem_nhds hD)] with t htN htD
      exact Real.log_div htN.ne' htD.ne'
    exact ((dN.log hN.ne').sub (dD.log hD.ne')).congr_of_eventuallyEq heq
  have dlin : HasDerivAt (fun t : ℝ => r - 2 * ν * t) (-2 * ν) x := by
    exact (((hasDerivAt_id x).const_mul (2 * ν)).const_sub r).congr_deriv (by ring)
  have hcomb : HasDerivAt (fun t : ℝ => r - 2 * ν * t +
      ν * Real.log (((p - t) ^ 2 + t ^ 2 - r) / ((p + t) ^ 2 + t ^ 2 - r)))
      (-2 * ν + ν * ((4 * x - 2 * p) / ((p - x) ^ 2 + x ^ 2 - r) -
        (4 * x + 2 * p) / ((p + x) ^ 2 + x ^ 2 - r))) x := dlin.add (dlog.const_mul ν)
  have hval : 2 * ν * (coeffA p * r - coeffB p - (2 * x ^ 2 - r - p) ^ 2) / denG x r p =
      -2 * ν + ν * ((4 * x - 2 * p) / ((p - x) ^ 2 + x ^ 2 - r) -
        (4 * x + 2 * p) / ((p + x) ^ 2 + x ^ 2 - r)) := by
    have hNG : ((p - x) ^ 2 + x ^ 2 - r) * ((p + x) ^ 2 + x ^ 2 - r) = denG x r p := hNum_mul_hDen x r p
    have hN0 := hN.ne'; have hD0 := hD.ne'; have hG0 := hG.ne'
    field_simp [hN0, hD0, hG0]
    unfold coeffA coeffB
    rw [← hNG]; ring
  rw [hval]; exact hcomb

private lemma hasDerivAt_hFun_r {x r p ν : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hx : Real.sqrt r ≤ x) (hne : Real.sqrt r < x ∨ r ≠ p ^ 2) :
    HasDerivAt (fun s => hFun x s p ν)
      (1 - 4 * ν * p * x / denG x r p) r := by
  unfold hFun
  have hN := hNum_pos hr hx hne
  have hD := hDen_pos hp hr hx
  have hG := denG_pos hp hr hx hne
  have dN : HasDerivAt (fun s : ℝ => (p - x) ^ 2 + x ^ 2 - s) (-1) r :=
    ((hasDerivAt_id r).const_sub ((p - x) ^ 2 + x ^ 2)).congr_deriv (by ring)
  have dD : HasDerivAt (fun s : ℝ => (p + x) ^ 2 + x ^ 2 - s) (-1) r :=
    ((hasDerivAt_id r).const_sub ((p + x) ^ 2 + x ^ 2)).congr_deriv (by ring)
  have dlog : HasDerivAt (fun s : ℝ => Real.log (((p - x) ^ 2 + x ^ 2 - s) / ((p + x) ^ 2 + x ^ 2 - s)))
      ((-1) / ((p - x) ^ 2 + x ^ 2 - r) - (-1) / ((p + x) ^ 2 + x ^ 2 - r)) r := by
    have heq : (fun s : ℝ => Real.log (((p - x) ^ 2 + x ^ 2 - s) / ((p + x) ^ 2 + x ^ 2 - s))) =ᶠ[𝓝 r]
        (fun s => Real.log ((p - x) ^ 2 + x ^ 2 - s) - Real.log ((p + x) ^ 2 + x ^ 2 - s)) := by
      filter_upwards [dN.continuousAt.eventually (lt_mem_nhds hN),
                      dD.continuousAt.eventually (lt_mem_nhds hD)] with s hsN hsD
      exact Real.log_div hsN.ne' hsD.ne'
    exact ((dN.log hN.ne').sub (dD.log hD.ne')).congr_of_eventuallyEq heq
  have dlin : HasDerivAt (fun s : ℝ => s - 2 * ν * x) 1 r := (hasDerivAt_id r).sub_const (2 * ν * x)
  have hcomb := dlin.add (dlog.const_mul ν)
  have hval : 1 - 4 * ν * p * x / denG x r p =
      1 + ν * ((-1) / ((p - x) ^ 2 + x ^ 2 - r) - (-1) / ((p + x) ^ 2 + x ^ 2 - r)) := by
    have hNG : ((p - x) ^ 2 + x ^ 2 - r) * ((p + x) ^ 2 + x ^ 2 - r) = denG x r p := hNum_mul_hDen x r p
    have hN0 := hN.ne'; have hD0 := hD.ne'; have hG0 := hG.ne'
    field_simp [hN0, hD0, hG0]
    rw [← hNG]; ring
  rw [hval]; exact hcomb

private lemma hasDerivAt_hFun_p {x r p ν : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hx : Real.sqrt r ≤ x) (hne : Real.sqrt r < x ∨ r ≠ p ^ 2) :
    HasDerivAt (fun q => hFun x r q ν)
      (4 * ν * x * (p ^ 2 + r - 2 * x ^ 2) / denG x r p) p := by
  unfold hFun
  have hN := hNum_pos hr hx hne
  have hD := hDen_pos hp hr hx
  have hG := denG_pos hp hr hx hne
  have dN : HasDerivAt (fun q : ℝ => (q - x) ^ 2 + x ^ 2 - r) (2 * (p - x)) p := by
    have d1 : HasDerivAt (fun q : ℝ => (q - x) ^ 2) (2 * (p - x)) p :=
      (((hasDerivAt_id p).sub_const x).pow 2).congr_deriv (by dsimp; ring)
    exact (d1.add_const (x ^ 2)).sub_const r
  have dD : HasDerivAt (fun q : ℝ => (q + x) ^ 2 + x ^ 2 - r) (2 * (p + x)) p := by
    have d1 : HasDerivAt (fun q : ℝ => (q + x) ^ 2) (2 * (p + x)) p :=
      (((hasDerivAt_id p).add_const x).pow 2).congr_deriv (by dsimp; ring)
    exact (d1.add_const (x ^ 2)).sub_const r
  have dlog : HasDerivAt (fun q : ℝ => Real.log (((q - x) ^ 2 + x ^ 2 - r) / ((q + x) ^ 2 + x ^ 2 - r)))
      (2 * (p - x) / ((p - x) ^ 2 + x ^ 2 - r) - 2 * (p + x) / ((p + x) ^ 2 + x ^ 2 - r)) p := by
    have heq : (fun q : ℝ => Real.log (((q - x) ^ 2 + x ^ 2 - r) / ((q + x) ^ 2 + x ^ 2 - r))) =ᶠ[𝓝 p]
        (fun q => Real.log ((q - x) ^ 2 + x ^ 2 - r) - Real.log ((q + x) ^ 2 + x ^ 2 - r)) := by
      filter_upwards [dN.continuousAt.eventually (lt_mem_nhds hN),
                      dD.continuousAt.eventually (lt_mem_nhds hD)] with q hqN hqD
      exact Real.log_div hqN.ne' hqD.ne'
    exact ((dN.log hN.ne').sub (dD.log hD.ne')).congr_of_eventuallyEq heq
  have hcomb := (hasDerivAt_const p (r - 2 * ν * x)).add (dlog.const_mul ν)
  have hval : 4 * ν * x * (p ^ 2 + r - 2 * x ^ 2) / denG x r p =
      0 + ν * (2 * (p - x) / ((p - x) ^ 2 + x ^ 2 - r) - 2 * (p + x) / ((p + x) ^ 2 + x ^ 2 - r)) := by
    have hNG : ((p - x) ^ 2 + x ^ 2 - r) * ((p + x) ^ 2 + x ^ 2 - r) = denG x r p := hNum_mul_hDen x r p
    have hN0 := hN.ne'; have hD0 := hD.ne'; have hG0 := hG.ne'
    field_simp [hN0, hD0, hG0]
    rw [← hNG]; ring
  rw [hval]; exact hcomb

private lemma hasDerivAt_H0_r {r p ν : ℝ} (hp : 0 < p) (hr : 0 < r) (hne : r ≠ p ^ 2) :
    HasDerivAt (fun s => H0 s p ν)
      (1 - ν / Real.sqrt r + 2 * ν * p / (Real.sqrt r * (r - p ^ 2))) r := by
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hs_ne : Real.sqrt r ≠ 0 := hs_pos.ne'
  have hsub_ne : p - Real.sqrt r ≠ 0 := by
    intro h; apply hne
    have : Real.sqrt r = p := by linarith
    rw [← this, Real.sq_sqrt hr.le]
  have hadd_ne : p + Real.sqrt r ≠ 0 := by linarith
  have hrp_ne : r - p ^ 2 ≠ 0 := sub_ne_zero.mpr hne
  have heq : (fun s => H0 s p ν) =ᶠ[𝓝 r]
      (fun s => s - 2 * ν * Real.sqrt s + 2 * ν * (Real.log (|p - Real.sqrt s|) - Real.log (p + Real.sqrt s))) := by
    filter_upwards [lt_mem_nhds hr,
      (continuousAt_id.sqrt.const_sub p).eventually (isOpen_ne.mem_nhds hsub_ne),
      (continuousAt_id.sqrt.const_add p).eventually (lt_mem_nhds (show (0 : ℝ) < p + Real.sqrt r by linarith))] with s hs hsub hadd
    dsimp only [id_eq] at hsub hadd
    rw [H0_eq hs.le, Real.log_div (pow_ne_zero 2 hsub) (pow_ne_zero 2 (ne_of_gt hadd)),
        Real.log_pow, Real.log_pow]
    have h1 : Real.log (p - Real.sqrt s) = Real.log |p - Real.sqrt s| := (Real.log_abs _).symm
    push_cast; rw [h1]; ring
  have ds : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r := Real.hasDerivAt_sqrt hr.ne'
  have dlog1 : HasDerivAt (fun s => Real.log (p - Real.sqrt s))
      ((-(1 / (2 * Real.sqrt r))) / (p - Real.sqrt r)) r := by
    have := (ds.const_sub p).log hsub_ne
    simpa using this
  have dlog1' : HasDerivAt (fun s => Real.log |p - Real.sqrt s|)
      ((-(1 / (2 * Real.sqrt r))) / (p - Real.sqrt r)) r := by
    have : (fun s => Real.log |p - Real.sqrt s|) = (fun s => Real.log (p - Real.sqrt s)) := by
      ext s; exact Real.log_abs _
    rw [this]; exact dlog1
  have dlog2 : HasDerivAt (fun s => Real.log (p + Real.sqrt s))
      ((1 / (2 * Real.sqrt r)) / (p + Real.sqrt r)) r := by
    have := (ds.const_add p).log hadd_ne
    simpa using this
  have d1 : HasDerivAt (fun s => s - 2 * ν * Real.sqrt s) (1 - 2 * ν * (1 / (2 * Real.sqrt r))) r :=
    (hasDerivAt_id r).sub (ds.const_mul (2 * ν))
  have hd := (d1.add ((dlog1'.sub dlog2).const_mul (2 * ν))).congr_of_eventuallyEq heq
  have hval : 1 - ν / Real.sqrt r + 2 * ν * p / (Real.sqrt r * (r - p ^ 2)) =
      (1 - 2 * ν * (1 / (2 * Real.sqrt r))) + 2 * ν *
        ((-(1 / (2 * Real.sqrt r))) / (p - Real.sqrt r) - (1 / (2 * Real.sqrt r)) / (p + Real.sqrt r)) := by
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    field_simp [hs_ne, hsub_ne, hadd_ne, hrp_ne]
    generalize hsr : Real.sqrt r = s at hsq ⊢
    rw [← hsq]; ring
  rw [hval]; exact hd

private lemma xPlus_inner_pos {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    0 < (r + p + Real.sqrt (coeffA p * r - coeffB p)) / 2 := by
  have := Real.sqrt_nonneg (coeffA p * r - coeffB p)
  linarith

private lemma xPlus_pos {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r) : 0 < xPlus r p :=
  Real.sqrt_pos.mpr (xPlus_inner_pos hp hr)

private lemma xPlus_sq {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    xPlus r p ^ 2 = (r + p + Real.sqrt (coeffA p * r - coeffB p)) / 2 :=
  Real.sq_sqrt (xPlus_inner_pos hp hr).le

private lemma two_xPlus_sq_sub {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    2 * xPlus r p ^ 2 - r - p = Real.sqrt (coeffA p * r - coeffB p) := by
  linarith [xPlus_sq hp hr]

private lemma sqrt_le_xPlus {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) :
    Real.sqrt r ≤ xPlus r p := by
  have h0 : 0 ≤ coeffA p * r - coeffB p := by nlinarith [coeffB_le_coeffA_rMin hp, hm.1, coeffA_pos hp]
  have hpar := parent_main p r hp hr
  have hineq : r - p ≤ Real.sqrt (coeffA p * r - coeffB p) := by
    have hiff : (0 ≤ coeffA p * r - coeffB p ∧ r - p ≤ Real.sqrt (coeffA p * r - coeffB p)) ↔
        if p < Real.sqrt 5 then coeffB p / coeffA p ≤ r ∧ r ≤ rPlus p
        else rMinus p ≤ r ∧ r ≤ rPlus p := hpar
    refine (hiff.mpr ?_).2
    split_ifs with hlt
    · have : coeffB p / coeffA p ≤ rMin p := by
        unfold rMin; simp [hlt]
      exact ⟨this.trans hm.1, hm.2⟩
    · have : rMin p = rMinus p := by unfold rMin; simp [hlt]
      exact ⟨this ▸ hm.1, hm.2⟩
  unfold xPlus
  exact Real.sqrt_le_sqrt (by linarith)

private lemma sqrt_lt_xPlus_of_mem_Ioo {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Ioo (rMinus p) (rPlus p)) :
    Real.sqrt r < xPlus r p := by
  have hq : 0 < coeffA p * r - coeffB p - (r - p) ^ 2 := by
    rw [quad_ArB hp r]; exact mul_pos (by linarith [hm.1]) (by linarith [hm.2])
  have h0 : 0 < coeffA p * r - coeffB p := by nlinarith [sq_nonneg (r - p)]
  have hlt : r - p < Real.sqrt (coeffA p * r - coeffB p) := by
    by_cases hrp : r ≤ p
    · linarith [Real.sqrt_pos.mpr h0]
    · exact (Real.lt_sqrt (by linarith)).mpr (by linarith)
  unfold xPlus
  exact Real.sqrt_lt_sqrt hr (by linarith)

private lemma xPlus_eq_sqrt_rPlus {p : ℝ} (hp : 0 < p) :
    xPlus (rPlus p) p = Real.sqrt (rPlus p) := by
  unfold xPlus
  rw [ArB_rPlus hp, Real.sqrt_sq (by linarith [p_lt_rPlus hp])]
  congr 1; ring

private lemma xPlus_eq_sqrt_rMinus_of_ge {p : ℝ} (hp : 0 < p) (hge : Real.sqrt 5 ≤ p) :
    xPlus (rMinus p) p = Real.sqrt (rMinus p) := by
  unfold xPlus
  rw [ArB_rMinus hp, Real.sqrt_sq (by linarith [(p_le_rMinus_iff hp).mpr hge])]
  congr 1; ring

private lemma denG_xPlus_eq {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (h0 : 0 ≤ coeffA p * r - coeffB p) :
    denG (xPlus r p) r p = 2 * p * (2 * xPlus r p ^ 2 + r - p ^ 2) := by
  have h1 : (2 * xPlus r p ^ 2 - r - p) ^ 2 = coeffA p * r - coeffB p := by
    rw [two_xPlus_sq_sub hp hr, Real.sq_sqrt h0]
  unfold denG coeffA coeffB at *
  linear_combination h1

private lemma hasDerivAt_xPlus_r {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (h0 : 0 < coeffA p * r - coeffB p) :
    HasDerivAt (fun s => xPlus s p)
      ((1 + coeffA p / (2 * Real.sqrt (coeffA p * r - coeffB p))) / (4 * xPlus r p)) r := by
  have hd_lin : HasDerivAt (fun s : ℝ => coeffA p * s - coeffB p) (coeffA p) r :=
    (((hasDerivAt_id r).const_mul (coeffA p)).sub_const (coeffB p)).congr_deriv (by ring)
  have hd_s : HasDerivAt (fun s : ℝ => Real.sqrt (coeffA p * s - coeffB p))
      (coeffA p / (2 * Real.sqrt (coeffA p * r - coeffB p))) r :=
    ((Real.hasDerivAt_sqrt h0.ne').comp r hd_lin).congr_deriv (by field_simp)
  have hd_in : HasDerivAt (fun s : ℝ => (s + p + Real.sqrt (coeffA p * s - coeffB p)) / 2)
      ((1 + coeffA p / (2 * Real.sqrt (coeffA p * r - coeffB p))) / 2) r :=
    (((hasDerivAt_id r).add_const p).add hd_s).div_const 2
  have hin := xPlus_inner_pos hp hr
  have hd := (Real.hasDerivAt_sqrt hin.ne').comp r hd_in
  change HasDerivAt (fun s => xPlus s p) _ r at hd
  convert hd using 1
  unfold xPlus; ring

private lemma hasDerivAt_xPlus_p {r p : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (h0 : 0 < coeffA p * r - coeffB p) :
    ∃ dxp : ℝ, HasDerivAt (fun q => xPlus r q) dxp p := by
  have hdA : HasDerivAt coeffA (4 + 4 * p) p := by
    unfold coeffA
    exact (((hasDerivAt_id p).const_mul 4).add ((hasDerivAt_pow 2 p).const_mul 2)).congr_deriv (by ring)
  have hdB : HasDerivAt coeffB (4 * p ^ 3 + 6 * p ^ 2 - 2 * p) p := by
    unfold coeffB
    exact (((hasDerivAt_pow 4 p).add ((hasDerivAt_pow 3 p).const_mul 2)).sub (hasDerivAt_pow 2 p)).congr_deriv (by ring)
  have hd_in : HasDerivAt (fun q : ℝ => coeffA q * r - coeffB q)
      ((4 + 4 * p) * r - (4 * p ^ 3 + 6 * p ^ 2 - 2 * p)) p :=
    (hdA.mul_const r).sub hdB
  have hd_s := (Real.hasDerivAt_sqrt h0.ne').comp p hd_in
  have hd_arg := (((hasDerivAt_const p r).add (hasDerivAt_id p)).add hd_s).div_const 2
  exact ⟨_, (Real.hasDerivAt_sqrt (xPlus_inner_pos hp hr).ne').comp p hd_arg⟩

-- Direct chain rule for Hhat(r) = hFun (xPlus r p) r p ν!
private lemma hasDerivAt_Hhat_r {r p ν : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) (h0 : 0 < coeffA p * r - coeffB p) :
    HasDerivAt (fun s => Hhat s p ν)
      (1 - 4 * ν * p * xPlus r p / denG (xPlus r p) r p) r := by
  have hxge := sqrt_le_xPlus hp hr hm
  have hxpos := xPlus_pos hp hr
  have hne : Real.sqrt r < xPlus r p ∨ r ≠ p ^ 2 := by
    by_cases h : r = p ^ 2
    · left; subst h
      exact sqrt_lt_xPlus_of_mem_Ioo hp hr ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩
    · exact Or.inr h
  have hN := hNum_pos hr hxge hne
  have hD := hDen_pos hp hr hxge
  have hG := denG_pos hp hr hxge hne
  set dx : ℝ := (1 + coeffA p / (2 * Real.sqrt (coeffA p * r - coeffB p))) / (4 * xPlus r p)
  have hdx : HasDerivAt (fun s => xPlus s p) dx r := hasDerivAt_xPlus_r hp hr h0
  have dN : HasDerivAt (fun s => (p - xPlus s p) ^ 2 + xPlus s p ^ 2 - s)
      ((4 * xPlus r p - 2 * p) * dx - 1) r := by
    have d1 : HasDerivAt (fun s => (p - xPlus s p) ^ 2) (2 * (p - xPlus r p) * (-dx)) r :=
      ((hdx.const_sub p).pow 2).congr_deriv (by ring)
    have d2 : HasDerivAt (fun s => xPlus s p ^ 2) (2 * xPlus r p * dx) r :=
      (hdx.pow 2).congr_deriv (by ring)
    exact ((d1.add d2).sub (hasDerivAt_id r)).congr_deriv (by ring)
  have dD : HasDerivAt (fun s => (p + xPlus s p) ^ 2 + xPlus s p ^ 2 - s)
      ((4 * xPlus r p + 2 * p) * dx - 1) r := by
    have d1 : HasDerivAt (fun s => (p + xPlus s p) ^ 2) (2 * (p + xPlus r p) * dx) r :=
      ((hdx.const_add p).pow 2).congr_deriv (by ring)
    have d2 : HasDerivAt (fun s => xPlus s p ^ 2) (2 * xPlus r p * dx) r :=
      (hdx.pow 2).congr_deriv (by ring)
    exact ((d1.add d2).sub (hasDerivAt_id r)).congr_deriv (by ring)
  have dlog : HasDerivAt
      (fun s => Real.log (((p - xPlus s p) ^ 2 + xPlus s p ^ 2 - s) /
        ((p + xPlus s p) ^ 2 + xPlus s p ^ 2 - s)))
      (((4 * xPlus r p - 2 * p) * dx - 1) / ((p - xPlus r p) ^ 2 + xPlus r p ^ 2 - r) -
       ((4 * xPlus r p + 2 * p) * dx - 1) / ((p + xPlus r p) ^ 2 + xPlus r p ^ 2 - r)) r := by
    have heq : (fun s => Real.log (((p - xPlus s p) ^ 2 + xPlus s p ^ 2 - s) /
        ((p + xPlus s p) ^ 2 + xPlus s p ^ 2 - s))) =ᶠ[𝓝 r]
        (fun s => Real.log ((p - xPlus s p) ^ 2 + xPlus s p ^ 2 - s) -
          Real.log ((p + xPlus s p) ^ 2 + xPlus s p ^ 2 - s)) := by
      filter_upwards [dN.continuousAt.eventually (lt_mem_nhds hN),
                      dD.continuousAt.eventually (lt_mem_nhds hD)] with s hsN hsD
      exact Real.log_div hsN.ne' hsD.ne'
    exact ((dN.log hN.ne').sub (dD.log hD.ne')).congr_of_eventuallyEq heq
  have dlin : HasDerivAt (fun s => s - 2 * ν * xPlus s p) (1 - 2 * ν * dx) r :=
    (hasDerivAt_id r).sub (hdx.const_mul (2 * ν))
  have hd := dlin.add (dlog.const_mul ν)
  change HasDerivAt (fun s => Hhat s p ν) _ r at hd
  refine hd.congr_deriv ?_
  have hNG : ((p - xPlus r p) ^ 2 + xPlus r p ^ 2 - r) *
      ((p + xPlus r p) ^ 2 + xPlus r p ^ 2 - r) = denG (xPlus r p) r p := hNum_mul_hDen _ r p
  have hxp_eq : coeffA p * r - coeffB p - (2 * xPlus r p ^ 2 - r - p) ^ 2 = 0 := by
    rw [two_xPlus_sq_sub hp hr, Real.sq_sqrt h0.le, sub_self]
  have hN0 := hN.ne'; have hD0 := hD.ne'; have hG0 := hG.ne'
  rw [← hNG]
  field_simp [hN0, hD0]
  unfold coeffA coeffB at hxp_eq
  linear_combination 2 * ν * dx * hxp_eq

private lemma hasDerivAt_Hhat_p {r p ν : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) (h0 : 0 < coeffA p * r - coeffB p) :
    HasDerivAt (fun q => Hhat r q ν)
      (4 * ν * xPlus r p * (p ^ 2 + r - 2 * xPlus r p ^ 2) / denG (xPlus r p) r p) p := by
  have hxge := sqrt_le_xPlus hp hr hm
  have hne : Real.sqrt r < xPlus r p ∨ r ≠ p ^ 2 := by
    by_cases h : r = p ^ 2
    · left; subst h
      exact sqrt_lt_xPlus_of_mem_Ioo hp hr ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩
    · exact Or.inr h
  have hN := hNum_pos hr hxge hne
  have hD := hDen_pos hp hr hxge
  have hG := denG_pos hp hr hxge hne
  obtain ⟨dx, hdx⟩ := hasDerivAt_xPlus_p hp hr h0
  have dN : HasDerivAt (fun q => (q - xPlus r q) ^ 2 + xPlus r q ^ 2 - r)
      (2 * (p - xPlus r p) * (1 - dx) + 2 * xPlus r p * dx) p := by
    have d1 : HasDerivAt (fun q => (q - xPlus r q) ^ 2) (2 * (p - xPlus r p) * (1 - dx)) p :=
      (((hasDerivAt_id p).sub hdx).pow 2).congr_deriv (by dsimp; ring)
    have d2 : HasDerivAt (fun q => xPlus r q ^ 2) (2 * xPlus r p * dx) p :=
      (hdx.pow 2).congr_deriv (by ring)
    exact (d1.add d2).sub_const r
  have dD : HasDerivAt (fun q => (q + xPlus r q) ^ 2 + xPlus r q ^ 2 - r)
      (2 * (p + xPlus r p) * (1 + dx) + 2 * xPlus r p * dx) p := by
    have d1 : HasDerivAt (fun q => (q + xPlus r q) ^ 2) (2 * (p + xPlus r p) * (1 + dx)) p :=
      (((hasDerivAt_id p).add hdx).pow 2).congr_deriv (by dsimp; ring)
    have d2 : HasDerivAt (fun q => xPlus r q ^ 2) (2 * xPlus r p * dx) p :=
      (hdx.pow 2).congr_deriv (by ring)
    exact (d1.add d2).sub_const r
  have dlog : HasDerivAt
      (fun q => Real.log (((q - xPlus r q) ^ 2 + xPlus r q ^ 2 - r) /
        ((q + xPlus r q) ^ 2 + xPlus r q ^ 2 - r)))
      ((2 * (p - xPlus r p) * (1 - dx) + 2 * xPlus r p * dx) / ((p - xPlus r p) ^ 2 + xPlus r p ^ 2 - r) -
       (2 * (p + xPlus r p) * (1 + dx) + 2 * xPlus r p * dx) / ((p + xPlus r p) ^ 2 + xPlus r p ^ 2 - r)) p := by
    have heq : (fun q => Real.log (((q - xPlus r q) ^ 2 + xPlus r q ^ 2 - r) /
        ((q + xPlus r q) ^ 2 + xPlus r q ^ 2 - r))) =ᶠ[𝓝 p]
        (fun q => Real.log ((q - xPlus r q) ^ 2 + xPlus r q ^ 2 - r) -
          Real.log ((q + xPlus r q) ^ 2 + xPlus r q ^ 2 - r)) := by
      filter_upwards [dN.continuousAt.eventually (lt_mem_nhds hN),
                      dD.continuousAt.eventually (lt_mem_nhds hD)] with q hqN hqD
      exact Real.log_div hqN.ne' hqD.ne'
    exact ((dN.log hN.ne').sub (dD.log hD.ne')).congr_of_eventuallyEq heq
  have dlin : HasDerivAt (fun q => r - 2 * ν * xPlus r q) (-2 * ν * dx) p :=
    ((hdx.const_mul (2 * ν)).const_sub r).congr_deriv (by ring)
  have hd := dlin.add (dlog.const_mul ν)
  change HasDerivAt (fun q => Hhat r q ν) _ p at hd
  have hval : 4 * ν * xPlus r p * (p ^ 2 + r - 2 * xPlus r p ^ 2) / denG (xPlus r p) r p =
      -2 * ν * dx + ν *
        ((2 * (p - xPlus r p) * (1 - dx) + 2 * xPlus r p * dx) / ((p - xPlus r p) ^ 2 + xPlus r p ^ 2 - r) -
         (2 * (p + xPlus r p) * (1 + dx) + 2 * xPlus r p * dx) / ((p + xPlus r p) ^ 2 + xPlus r p ^ 2 - r)) := by
    have hNG : ((p - xPlus r p) ^ 2 + xPlus r p ^ 2 - r) *
        ((p + xPlus r p) ^ 2 + xPlus r p ^ 2 - r) = denG (xPlus r p) r p := hNum_mul_hDen _ r p
    have hxp_eq : coeffA p * r - coeffB p - (2 * xPlus r p ^ 2 - r - p) ^ 2 = 0 := by
      rw [two_xPlus_sq_sub hp hr, Real.sq_sqrt h0.le, sub_self]
    have hN0 := hN.ne'; have hD0 := hD.ne'
    rw [← hNG]
    field_simp [hN0, hD0]
    unfold coeffA coeffB at hxp_eq
    linear_combination -2 * ν * dx * hxp_eq
  rw [hval]; exact hd

private lemma hasDerivAt_Hhat_r_sqrt5_aux {ν p : ℝ} (hν : 0 < ν) (hp_eq : p = Real.sqrt 5) :
    HasDerivAt (fun r => Hhat r p ν) (deriv (fun r => H0 r p ν) p) p := by
  have hp : 0 < p := hp_eq ▸ Real.sqrt_pos.mpr (by norm_num)
  have hp2 : p ^ 2 = 5 := hp_eq ▸ Real.sq_sqrt (by norm_num)
  have hpne : p ≠ p ^ 2 := by
    intro h; have h1 : p * (p - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h1 with h0 | h1'
    · linarith only [hp, h0]
    · have : p = 1 := by linarith only [h1']
      rw [this] at hp2; norm_num at hp2
  have hA := coeffA_pos hp
  have hApB : coeffA p * p - coeffB p = 0 := by
    rw [ArB_p_eq, hp2]; ring
  have hArB : ∀ r : ℝ, coeffA p * r - coeffB p = coeffA p * (r - p) := fun r => by linarith
  have hArB_t : ∀ t : ℝ, coeffA p * (p + t) - coeffB p = coeffA p * t := fun t => by linarith
  have hH0_d : HasDerivAt (fun r => H0 r p ν) (deriv (fun r => H0 r p ν) p) p := by
    have := hasDerivAt_H0_r hp hp hpne (ν := ν)
    rwa [this.deriv]
  have hdiff_zero : Hhat p p ν = H0 p p ν := by
    have hrm : rMinus p = p := (rMinus_eq_p_iff hp).mpr hp_eq
    have hxp : xPlus p p = Real.sqrt p := by
      have := xPlus_eq_sqrt_rMinus_of_ge hp (hp_eq ▸ le_rfl)
      rwa [hrm] at this
    unfold Hhat H0; rw [hxp]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hH0_sl := (hasDerivAt_iff_tendsto_slope_zero.mp hH0_d)
  suffices hrem : Tendsto (fun t : ℝ => t⁻¹ • (Hhat (p + t) p ν - H0 (p + t) p ν)) (𝓝[≠] 0) (𝓝 0) by
    have hadd := hH0_sl.add hrem
    simp only [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards with t
    simp only [smul_eq_mul, hdiff_zero]; ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Bound G(x, r, p) >= (p^2 - r)^2 >= 1 for |r - p| <= 1, and p^2 - p = 5 - √5 > 2.
  have hgap : (2 : ℝ) < p ^ 2 - p := by
    have : p < 3 := hp_eq ▸ (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
  have hp_gt2 : (2 : ℝ) < p := hp_eq ▸ (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hA_gt1 : (1 : ℝ) < coeffA p := by unfold coeffA; linarith
  set C := 4 * ν * coeffA p * (1 + Real.sqrt (coeffA p))
  have hC : 0 < C := by positivity
  set δ := min (1 / 2 : ℝ) ((ε / (2 * C)) ^ 2)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  intro t ht_ne ht_lt
  rw [Real.dist_eq, sub_zero] at ht_lt ⊢
  set r := p + t
  have htabs1 : |t| < 1 / 2 := ht_lt.trans_le (min_le_left _ _)
  have htabs_e : |t| < (ε / (2 * C)) ^ 2 := ht_lt.trans_le (min_le_right _ _)
  have hr_gt1 : 1 < r := by linarith [(abs_lt.mp htabs1).1, hp_gt2]
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < p ^ 2 := by linarith [(abs_lt.mp htabs1).2, hgap]
  have hsr_gt1 : 1 < Real.sqrt r := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hsr_le : Real.sqrt r ≤ xPlus r p := by
    unfold xPlus
    apply Real.sqrt_le_sqrt
    by_cases htpos : 0 ≤ t
    · have hts : t ≤ Real.sqrt (coeffA p * t) := by
        rw [Real.le_sqrt htpos (mul_nonneg hA.le htpos)]
        have ht1 : t ≤ 1 := by linarith only [(abs_lt.mp htabs1).2]
        calc t ^ 2 = t * t := sq t
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right ht1 htpos
          _ ≤ coeffA p * t := mul_le_mul_of_nonneg_right hA_gt1.le htpos
      rw [hArB_t t]; linarith only [hts]
    · rw [hArB_t t, Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA.le (le_of_not_ge htpos))]
      linarith only [htpos]
  have hdx_bound : xPlus r p - Real.sqrt r ≤ Real.sqrt (coeffA p) * Real.sqrt |t| := by
    have hsum : (2 : ℝ) ≤ xPlus r p + Real.sqrt r := by linarith
    have hdiff_sq : xPlus r p ^ 2 - r = (p - r + Real.sqrt (coeffA p * t)) / 2 := by
      have := xPlus_sq hp hr_pos.le; rw [show coeffA p * r - coeffB p = coeffA p * t from hArB_t t] at this
      linarith
    have hnum_le : p - r + Real.sqrt (coeffA p * t) ≤ 2 * Real.sqrt (coeffA p) * Real.sqrt |t| := by
      by_cases htpos : 0 ≤ t
      · have h1 : p - r ≤ 0 := by linarith
        have h2 : Real.sqrt (coeffA p * t) = Real.sqrt (coeffA p) * Real.sqrt |t| := by
          rw [abs_of_nonneg htpos, Real.sqrt_mul hA.le]
        have h3 : 0 ≤ Real.sqrt (coeffA p) * Real.sqrt |t| := by positivity
        linarith
      · have htn : t ≤ 0 := le_of_not_ge htpos
        rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA.le htn), add_zero]
        have hpr : p - r = |t| := by rw [abs_of_nonpos htn]; ring
        have hsq : |t| ≤ Real.sqrt |t| := by
          rw [Real.le_sqrt (abs_nonneg t) (abs_nonneg t)]
          have h1 : |t| ≤ 1 := by linarith only [htabs1]
          calc |t| ^ 2 = |t| * |t| := sq |t|
            _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
            _ = |t| := one_mul |t|
        have hAsq : 1 ≤ Real.sqrt (coeffA p) := by
          rw [Real.le_sqrt (by norm_num) hA.le]; linarith only [hA_gt1]
        rw [hpr]
        calc |t| ≤ Real.sqrt |t| := hsq
          _ = 1 * Real.sqrt |t| := (one_mul _).symm
          _ ≤ Real.sqrt (coeffA p) * Real.sqrt |t| := mul_le_mul_of_nonneg_right hAsq (Real.sqrt_nonneg |t|)
          _ ≤ 2 * Real.sqrt (coeffA p) * Real.sqrt |t| := by linarith only [mul_nonneg (Real.sqrt_nonneg (coeffA p)) (Real.sqrt_nonneg |t|)]
    have hmul : (xPlus r p - Real.sqrt r) * (xPlus r p + Real.sqrt r) = xPlus r p ^ 2 - r := by
      have hsq := Real.sq_sqrt hr_pos.le
      calc (xPlus r p - Real.sqrt r) * (xPlus r p + Real.sqrt r)
          = xPlus r p ^ 2 - Real.sqrt r ^ 2 := by ring
        _ = xPlus r p ^ 2 - r := by rw [hsq]
    have hxsub_nn : 0 ≤ xPlus r p - Real.sqrt r := by linarith only [hsr_le]
    have h2prod : (xPlus r p - Real.sqrt r) * 2 ≤ (xPlus r p - Real.sqrt r) * (xPlus r p + Real.sqrt r) :=
      mul_le_mul_of_nonneg_left hsum hxsub_nn
    rw [hmul, hdiff_sq] at h2prod
    have hnum_half : (p - r + Real.sqrt (coeffA p * t)) / 2 ≤ Real.sqrt (coeffA p) * Real.sqrt |t| := by
      linarith only [hnum_le]
    have hle2 : (xPlus r p - Real.sqrt r) * 2 ≤ Real.sqrt (coeffA p) * Real.sqrt |t| :=
      h2prod.trans hnum_half
    linarith only [hle2, mul_nonneg (Real.sqrt_nonneg (coeffA p)) (Real.sqrt_nonneg |t|)]
  have hderiv_bd : ∀ u ∈ Set.Icc (Real.sqrt r) (xPlus r p),
      |2 * ν * (coeffA p * r - coeffB p - (2 * u ^ 2 - r - p) ^ 2) / denG u r p| ≤
        4 * ν * coeffA p * |t| := by
    intro u hu
    have hu_ge : Real.sqrt r ≤ u := hu.1
    have hu2_ge : r ≤ u ^ 2 := by
      have hms := mul_self_le_mul_self (Real.sqrt_nonneg r) hu_ge
      rw [Real.mul_self_sqrt hr_pos.le, ← sq] at hms; exact hms
    have hu2_le : u ^ 2 ≤ xPlus r p ^ 2 := by
      have := mul_self_le_mul_self ((Real.sqrt_nonneg r).trans hu_ge) hu.2
      simpa [sq] using this
    have hG_ge1 : 1 ≤ denG u r p := by
      unfold denG
      have h1 : 1 ≤ p ^ 2 - r := by linarith only [(abs_lt.mp htabs1).2, hgap]
      have h2 : 1 ≤ (p ^ 2 - r) ^ 2 := by
        have := mul_le_mul h1 h1 (by norm_num) (by linarith only [h1]); simpa [sq] using this
      have h3 : 0 ≤ 4 * u ^ 2 * (u ^ 2 - r) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) (by linarith only [hu2_ge])
      linarith only [h2, h3]
    have hnum_abs : |coeffA p * r - coeffB p - (2 * u ^ 2 - r - p) ^ 2| ≤ 2 * coeffA p * |t| := by
      have hrp_eq : r - p = t := by dsimp [r]; ring
      rw [show coeffA p * r - coeffB p = coeffA p * t from hArB_t t]
      have hlo_w : t ≤ 2 * u ^ 2 - r - p := by linarith only [hu2_ge, hrp_eq]
      have hhi_w : 2 * u ^ 2 - r - p ≤ Real.sqrt (coeffA p * t) := by
        have htx := two_xPlus_sq_sub hp hr_pos.le
        rw [show coeffA p * r - coeffB p = coeffA p * t from hArB_t t] at htx
        linarith only [hu2_le, htx]
      have hw2 : (2 * u ^ 2 - r - p) ^ 2 ≤ coeffA p * |t| := by
        by_cases htpos : 0 ≤ t
        · have hts : 0 ≤ 2 * u ^ 2 - r - p := by linarith only [htpos, hlo_w]
          have hms := mul_self_le_mul_self hts hhi_w
          have hsq1 : (2 * u ^ 2 - r - p) * (2 * u ^ 2 - r - p) = (2 * u ^ 2 - r - p) ^ 2 := (sq _).symm
          have hsq2 : Real.sqrt (coeffA p * t) * Real.sqrt (coeffA p * t) = coeffA p * t :=
            Real.mul_self_sqrt (mul_nonneg hA.le htpos)
          rw [abs_of_nonneg htpos]; linarith only [hms, hsq1, hsq2]
        · have htn : t ≤ 0 := le_of_not_ge htpos
          rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA.le htn)] at hhi_w
          have h1 : |2 * u ^ 2 - r - p| ≤ |t| := by
            rw [abs_le, abs_of_nonpos htn]; exact ⟨by linarith only [hlo_w], by linarith only [hhi_w, htn]⟩
          have h2 : (2 * u ^ 2 - r - p) ^ 2 ≤ t ^ 2 := by
            have hms := mul_self_le_mul_self (abs_nonneg _) h1
            rw [← sq, ← sq, sq_abs, sq_abs] at hms; exact hms
          have hta : 0 ≤ -t := by linarith only [htn]
          have htl1 : -t ≤ 1 := by linarith only [(abs_lt.mp htabs1).1]
          have ht2_le : t ^ 2 ≤ -t := by
            have := mul_le_mul_of_nonneg_left htl1 hta
            linarith only [this]
          have hmul : -t ≤ coeffA p * (-t) := by
            have := mul_le_mul_of_nonneg_right hA_gt1.le hta
            linarith only [this]
          rw [abs_of_nonpos htn]; linarith only [h2, ht2_le, hmul]
      have hAt_pos : 0 ≤ coeffA p * |t| := mul_nonneg hA.le (abs_nonneg t)
      have hAt_ge : -coeffA p * |t| ≤ coeffA p * t := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le t) hA.le
        linarith only [this]
      have hAt_le : coeffA p * t ≤ coeffA p * |t| :=
        mul_le_mul_of_nonneg_left (le_abs_self t) hA.le
      rw [abs_le]
      exact ⟨by linarith only [hAt_ge, hw2], by linarith only [hAt_le, sq_nonneg (2 * u ^ 2 - r - p), hAt_pos]⟩
    rw [abs_div, abs_of_pos (by linarith only [hG_ge1] : 0 < denG u r p)]
    calc |2 * ν * (coeffA p * r - coeffB p - (2 * u ^ 2 - r - p) ^ 2)| / denG u r p
        ≤ |2 * ν * (coeffA p * r - coeffB p - (2 * u ^ 2 - r - p) ^ 2)| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hG_ge1
      _ = 2 * ν * |coeffA p * r - coeffB p - (2 * u ^ 2 - r - p) ^ 2| := by
          rw [div_one, abs_mul, abs_of_pos (by positivity : 0 < 2 * ν)]
      _ ≤ 2 * ν * (2 * coeffA p * |t|) := mul_le_mul_of_nonneg_left hnum_abs (by positivity)
      _ = 4 * ν * coeffA p * |t| := by ring
  have hdiff_bd : |Hhat r p ν - H0 r p ν| ≤ C * |t| * Real.sqrt |t| := by
    by_cases hxeq : Real.sqrt r = xPlus r p
    · unfold Hhat H0; rw [hxeq, sub_self, abs_zero]; positivity
    · have hlt : Real.sqrt r < xPlus r p := lt_of_le_of_ne hsr_le hxeq
      have hd : ∀ u ∈ Set.Icc (Real.sqrt r) (xPlus r p),
          HasDerivAt (fun s => hFun s r p ν)
            (2 * ν * (coeffA p * r - coeffB p - (2 * u ^ 2 - r - p) ^ 2) / denG u r p) u :=
        fun u hu => hasDerivAt_hFun_x hp hr_pos.le hu.1 (Or.inr hr_lt.ne)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => hFun s r p ν)
        (fun u => 2 * ν * (coeffA p * r - coeffB p - (2 * u ^ 2 - r - p) ^ 2) / denG u r p) hlt
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
        (fun u hu => hd u (Set.Ioo_subset_Icc_self hu))
      have hc' : c ∈ Set.Icc (Real.sqrt r) (xPlus r p) := Set.Ioo_subset_Icc_self hc
      have heq_sub : Hhat r p ν - H0 r p ν =
          (2 * ν * (coeffA p * r - coeffB p - (2 * c ^ 2 - r - p) ^ 2) / denG c r p) *
            (xPlus r p - Real.sqrt r) := by
        unfold Hhat H0
        exact ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm
      rw [heq_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hsr_le)]
      calc |2 * ν * (coeffA p * r - coeffB p - (2 * c ^ 2 - r - p) ^ 2) / denG c r p| *
              (xPlus r p - Real.sqrt r)
          ≤ (4 * ν * coeffA p * |t|) * (Real.sqrt (coeffA p) * Real.sqrt |t|) :=
            mul_le_mul (hderiv_bd c hc') hdx_bound (sub_nonneg.mpr hsr_le) (by positivity)
        _ ≤ C * |t| * Real.sqrt |t| := by
            have h1 : (4 * ν * coeffA p * |t|) * (Real.sqrt (coeffA p) * Real.sqrt |t|) =
                (4 * ν * coeffA p * |t| * Real.sqrt |t|) * Real.sqrt (coeffA p) := by ring
            have h2 : 0 ≤ 4 * ν * coeffA p * |t| * Real.sqrt |t| := by positivity
            rw [h1]
            calc (4 * ν * coeffA p * |t| * Real.sqrt |t|) * Real.sqrt (coeffA p)
                ≤ (4 * ν * coeffA p * |t| * Real.sqrt |t|) * (1 + Real.sqrt (coeffA p)) :=
                  mul_le_mul_of_nonneg_left (by linarith only []) h2
              _ = C * |t| * Real.sqrt |t| := by dsimp only [C]; ring
  rw [smul_eq_mul, abs_mul, abs_inv]
  have hsq_lt : Real.sqrt |t| < ε / (2 * C) := by
    rw [Real.sqrt_lt' (by positivity)]; exact htabs_e
  have h1 : |t|⁻¹ * |Hhat r p ν - H0 r p ν| ≤ C * Real.sqrt |t| := by
    have htpos : 0 < |t| := abs_pos.mpr ht_ne
    calc |t|⁻¹ * |Hhat r p ν - H0 r p ν|
        ≤ |t|⁻¹ * (C * |t| * Real.sqrt |t|) := mul_le_mul_of_nonneg_left hdiff_bd (by positivity)
      _ = C * Real.sqrt |t| := by field_simp [htpos.ne']
  calc |t|⁻¹ * |Hhat r p ν - H0 r p ν|
      ≤ C * Real.sqrt |t| := h1
    _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hsq_lt hC
    _ = ε / 2 := by field_simp [hC.ne']
    _ < ε := by linarith

private lemma hasDerivAt_Hhat_r_sqrt5 {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (fun r => Hhat r (Real.sqrt 5) ν)
      (deriv (fun r => H0 r (Real.sqrt 5) ν) (Real.sqrt 5)) (Real.sqrt 5) :=
  hasDerivAt_Hhat_r_sqrt5_aux hν rfl

/-! ### Part 2: Lemma 3.1, Lemma 3.2, Theorem 3.3 -/

private lemma hFun_x_sign_outside {ν p r x : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hx : Real.sqrt r ≤ x) (hnot : r ∉ Set.Icc (rMin p) (rPlus p)) :
    2 * ν * (coeffA p * r - coeffB p - (2 * x ^ 2 - r - p) ^ 2) / denG x r p ≤ 0 := by
  have hx2 : r ≤ x ^ 2 := by
    have hms := mul_self_le_mul_self (Real.sqrt_nonneg r) hx
    rw [Real.mul_self_sqrt hr, ← sq] at hms; exact hms
  have hne : r ≠ p ^ 2 := by
    intro heq; apply hnot; subst heq
    exact ⟨(rMin_lt_sq hp).le, (sq_lt_rPlus hp).le⟩
  have hG := denG_pos hp hr hx (Or.inr hne)
  apply div_nonpos_of_nonpos_of_nonneg _ hG.le
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hfail : ¬ (0 ≤ coeffA p * r - coeffB p ∧ r - p ≤ Real.sqrt (coeffA p * r - coeffB p)) := by
    intro hok
    have hpar := (parent_main p r hp hr).mp hok
    apply hnot
    split_ifs at hpar with hlt
    · exact ⟨by unfold rMin; rw [if_pos hlt]; exact max_le hr hpar.1, hpar.2⟩
    · exact ⟨by unfold rMin; rw [if_neg hlt]; exact hpar.1, hpar.2⟩
  by_cases h0 : coeffA p * r - coeffB p < 0
  · nlinarith [sq_nonneg (2 * x ^ 2 - r - p)]
  · push_neg at h0
    have hgt : Real.sqrt (coeffA p * r - coeffB p) < r - p := by
      by_contra hle; exact hfail ⟨h0, not_lt.mp hle⟩
    have hsq : coeffA p * r - coeffB p < (r - p) ^ 2 := by
      have hms := mul_self_lt_mul_self (Real.sqrt_nonneg _) hgt
      rw [Real.mul_self_sqrt h0, ← sq] at hms; exact hms
    have hrp_nn : 0 ≤ r - p := (Real.sqrt_nonneg _).trans hgt.le
    have hw_ge : r - p ≤ 2 * x ^ 2 - r - p := by linarith
    have hw2 : (r - p) ^ 2 ≤ (2 * x ^ 2 - r - p) ^ 2 := by nlinarith
    linarith

private lemma hFun_x_sign_in_left {ν p r x : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) (hx : Real.sqrt r ≤ x) (hxle : x ≤ xPlus r p)
    (hne : Real.sqrt r < x ∨ r ≠ p ^ 2) :
    0 ≤ coeffA p * r - coeffB p - (2 * x ^ 2 - r - p) ^ 2 ∨
      (p - r > Real.sqrt (coeffA p * r - coeffB p)) := by
  have h0 : 0 ≤ coeffA p * r - coeffB p := by nlinarith [coeffB_le_coeffA_rMin hp, hm.1, coeffA_pos hp]
  have hx2_le : 2 * x ^ 2 - r - p ≤ Real.sqrt (coeffA p * r - coeffB p) := by
    have := mul_self_le_mul_self ((Real.sqrt_nonneg r).trans hx) hxle
    have hx2 : x ^ 2 ≤ xPlus r p ^ 2 := by simpa [sq] using this
    linarith [two_xPlus_sq_sub hp hr]
  have hx2_ge : r - p ≤ 2 * x ^ 2 - r - p := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg r) hx
    have hx2 : r ≤ x ^ 2 := by simpa [sq, Real.mul_self_sqrt hr] using this
    linarith
  by_cases hlow : -Real.sqrt (coeffA p * r - coeffB p) ≤ r - p
  · left
    have habs : |2 * x ^ 2 - r - p| ≤ Real.sqrt (coeffA p * r - coeffB p) :=
      abs_le.mpr ⟨by linarith, hx2_le⟩
    have hsq := mul_self_le_mul_self (abs_nonneg _) habs
    rw [← sq, sq_abs, Real.mul_self_sqrt h0] at hsq; linarith
  · right; linarith

private lemma hFun_x_sign_right {p r x : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) (hxge : xPlus r p ≤ x) :
    coeffA p * r - coeffB p - (2 * x ^ 2 - r - p) ^ 2 ≤ 0 := by
  have h0 : 0 ≤ coeffA p * r - coeffB p := by nlinarith [coeffB_le_coeffA_rMin hp, hm.1, coeffA_pos hp]
  have hx_nn : 0 ≤ xPlus r p := (xPlus_pos hp hr).le
  have hx2 : xPlus r p ^ 2 ≤ x ^ 2 := by
    have hms := mul_self_le_mul_self hx_nn hxge; rw [← sq, ← sq] at hms; exact hms
  have hw : Real.sqrt (coeffA p * r - coeffB p) ≤ 2 * x ^ 2 - r - p := by
    linarith [two_xPlus_sq_sub hp hr]
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hw
  have hsq' : coeffA p * r - coeffB p ≤ (2 * x ^ 2 - r - p) ^ 2 := by
    simpa [sq, Real.mul_self_sqrt h0] using hsq
  linarith

private lemma hFun_antitone_right {ν p r : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) :
    AntitoneOn (fun x => hFun x r p ν) (Set.Ici (xPlus r p)) := by
  have hne : ∀ x ∈ Set.Ici (xPlus r p), xPlus r p < x ∨ Real.sqrt r < x ∨ r ≠ p ^ 2 := by
    intro x hx
    by_cases h : x = xPlus r p
    · subst h; right
      by_cases hrp : r = p ^ 2
      · left; subst hrp
        exact sqrt_lt_xPlus_of_mem_Ioo hp hr ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩
      · exact Or.inr hrp
    · left; exact lt_of_le_of_ne hx (Ne.symm h)
  have hsr := sqrt_le_xPlus hp hr hm
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro x hx
    have hne' : Real.sqrt r < x ∨ r ≠ p ^ 2 := by
      rcases hne x hx with hlt | h
      · exact Or.inl (hsr.trans_lt hlt)
      · exact h
    exact (hasDerivAt_hFun_x hp hr (hsr.trans hx) hne').continuousAt.continuousWithinAt
  · intro x hx
    have hx' : xPlus r p < x := by simpa [interior_Ici] using hx
    exact (hasDerivAt_hFun_x hp hr (hsr.trans hx'.le) (Or.inl (hsr.trans_lt hx'))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : xPlus r p < x := by simpa [interior_Ici] using hx
    rw [(hasDerivAt_hFun_x hp hr (hsr.trans hx'.le) (Or.inl (hsr.trans_lt hx'))).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hFun_x_sign_right hp hr hm hx'.le))
      (denG_pos hp hr (hsr.trans hx'.le) (Or.inl (hsr.trans_lt hx'))).le

private lemma hFun_strictAnti_right {ν p r : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) :
    StrictAntiOn (fun x => hFun x r p ν) (Set.Ici (xPlus r p)) := by
  have h0 : 0 ≤ coeffA p * r - coeffB p := by nlinarith [coeffB_le_coeffA_rMin hp, hm.1, coeffA_pos hp]
  have hsr := sqrt_le_xPlus hp hr hm
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    have hne' : Real.sqrt r < x ∨ r ≠ p ^ 2 := by
      by_cases h : r = p ^ 2
      · left; subst h
        exact (sqrt_lt_xPlus_of_mem_Ioo hp hr ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩).trans_le hx
      · exact Or.inr h
    exact (hasDerivAt_hFun_x hp hr (hsr.trans hx) hne').continuousAt.continuousWithinAt
  · intro x hx
    have hx' : xPlus r p < x := by simpa [interior_Ici] using hx
    rw [(hasDerivAt_hFun_x hp hr (hsr.trans hx'.le) (Or.inl (hsr.trans_lt hx'))).deriv]
    apply div_neg_of_neg_of_pos _ (denG_pos hp hr (hsr.trans hx'.le) (Or.inl (hsr.trans_lt hx')))
    apply mul_neg_of_pos_of_neg (by positivity)
    have hx2 : xPlus r p ^ 2 < x ^ 2 := by
      have := mul_self_lt_mul_self (xPlus_pos hp hr).le hx'; simpa [sq] using this
    have hw : Real.sqrt (coeffA p * r - coeffB p) < 2 * x ^ 2 - r - p := by
      linarith [two_xPlus_sq_sub hp hr]
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hw
    have hsq' : coeffA p * r - coeffB p < (2 * x ^ 2 - r - p) ^ 2 := by
      simpa [sq, Real.mul_self_sqrt h0] using hsq
    linarith

private lemma hFun_strictAnti_outside {ν p r : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hnot : r ∉ Set.Icc (rMin p) (rPlus p)) :
    StrictAntiOn (fun x => hFun x r p ν) (Set.Ici (Real.sqrt r)) := by
  have hne : r ≠ p ^ 2 := by
    intro heq; apply hnot; subst heq
    exact ⟨(rMin_lt_sq hp).le, (sq_lt_rPlus hp).le⟩
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun x hx => (hasDerivAt_hFun_x hp hr hx (Or.inr hne)).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : Real.sqrt r < x := by simpa [interior_Ici] using hx
    rw [(hasDerivAt_hFun_x hp hr hx'.le (Or.inr hne)).deriv]
    have hG := denG_pos hp hr hx'.le (Or.inr hne)
    apply div_neg_of_neg_of_pos _ hG
    apply mul_neg_of_pos_of_neg (by positivity)
    have hx2 : r < x ^ 2 := by
      have hms := mul_self_lt_mul_self (Real.sqrt_nonneg r) hx'
      rw [Real.mul_self_sqrt hr, ← sq] at hms; exact hms
    have hfail : ¬ (0 ≤ coeffA p * r - coeffB p ∧ r - p ≤ Real.sqrt (coeffA p * r - coeffB p)) := by
      intro hok
      have hpar := (parent_main p r hp hr).mp hok
      apply hnot
      split_ifs at hpar with hlt
      · exact ⟨by unfold rMin; rw [if_pos hlt]; exact max_le hr hpar.1, hpar.2⟩
      · exact ⟨by unfold rMin; rw [if_neg hlt]; exact hpar.1, hpar.2⟩
    by_cases h0 : coeffA p * r - coeffB p < 0
    · nlinarith [sq_nonneg (2 * x ^ 2 - r - p)]
    · push_neg at h0
      have hgt : Real.sqrt (coeffA p * r - coeffB p) < r - p := by
        by_contra hle; exact hfail ⟨h0, not_lt.mp hle⟩
      have hsq : coeffA p * r - coeffB p < (r - p) ^ 2 := by
        have hms := mul_self_lt_mul_self (Real.sqrt_nonneg _) hgt
        rw [Real.mul_self_sqrt h0, ← sq] at hms; exact hms
      have hrp_nn : 0 ≤ r - p := (Real.sqrt_nonneg _).trans hgt.le
      nlinarith

-- For r in [rMin, rPlus], the max on (√r, ∞) is max(H0, Hhat) (or Hhat if r = p^2)!
private lemma hFun_le_max_in {ν p r x : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) (hx : Real.sqrt r < x) :
    hFun x r p ν ≤ if r = p ^ 2 then Hhat r p ν else max (H0 r p ν) (Hhat r p ν) := by
  have h0 : 0 ≤ coeffA p * r - coeffB p := by nlinarith [coeffB_le_coeffA_rMin hp, hm.1, coeffA_pos hp]
  have hsr := sqrt_le_xPlus hp hr hm
  by_cases hrx : xPlus r p ≤ x
  · have hle : hFun x r p ν ≤ Hhat r p ν := hFun_antitone_right hν hp hr hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hrx) hrx
    split_ifs
    · exact hle
    · exact hle.trans (le_max_right _ _)
  · push_neg at hrx
    -- Either xMinus ≤ √r (then hFun increasing on [√r, xPlus]), or √r < xMinus (then decreasing on [√r, xMinus] and increasing on [xMinus, xPlus]).
    set s := Real.sqrt (coeffA p * r - coeffB p)
    set xm_sq := (r + p - s) / 2
    by_cases hxm : xm_sq ≤ r
    · -- 2*t^2 - r - p ∈ [-s, s] for all t ∈ [x, xPlus]!
      have hmono : MonotoneOn (fun t => hFun t r p ν) (Set.Icc x (xPlus r p)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun t ht => (hasDerivAt_hFun_x hp hr (hx.le.trans ht.1) (Or.inl (hx.trans_le ht.1))).continuousAt.continuousWithinAt
        · exact fun t ht => (hasDerivAt_hFun_x hp hr (hx.le.trans (interior_subset ht).1) (Or.inl (hx.trans_le (interior_subset ht).1))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htm := interior_subset ht
          have ht_gt : Real.sqrt r < t := hx.trans_le htm.1
          rw [(hasDerivAt_hFun_x hp hr ht_gt.le (Or.inl ht_gt)).deriv]
          apply div_nonneg _ (denG_pos hp hr ht_gt.le (Or.inl ht_gt)).le
          apply mul_nonneg (by positivity)
          have ht2_ge : r ≤ t ^ 2 := by
            have hms := mul_self_le_mul_self (Real.sqrt_nonneg r) ht_gt.le
            rw [Real.mul_self_sqrt hr, ← sq] at hms; exact hms
          have ht2_le : t ^ 2 ≤ xPlus r p ^ 2 := by
            have := mul_self_le_mul_self ((Real.sqrt_nonneg r).trans ht_gt.le) htm.2
            simpa [sq] using this
          have habs : |2 * t ^ 2 - r - p| ≤ s := by
            rw [abs_le]; dsimp only [xm_sq] at hxm; constructor <;> linarith [two_xPlus_sq_sub hp hr]
          have hsq := mul_self_le_mul_self (abs_nonneg _) habs
          rw [← sq, sq_abs, Real.mul_self_sqrt h0] at hsq; linarith
      have hle : hFun x r p ν ≤ Hhat r p ν := hmono ⟨le_rfl, hrx.le⟩ ⟨hrx.le, le_rfl⟩ hrx.le
      split_ifs
      · exact hle
      · exact hle.trans (le_max_right _ _)
    · -- xm_sq > r, so r ≠ p^2 (since at r = p^2, s = p^2+p so xm_sq = 0 < p^2!).
      push_neg at hxm
      have hne : r ≠ p ^ 2 := by
        intro heq; subst heq
        have hs : s = p ^ 2 + p := by
          show Real.sqrt (coeffA p * p ^ 2 - coeffB p) = p ^ 2 + p
          rw [show coeffA p * p ^ 2 - coeffB p = (p ^ 2 + p) ^ 2 by unfold coeffA coeffB; ring]
          exact Real.sqrt_sq (by positivity)
        have : xm_sq = 0 := by show (p ^ 2 + p - s) / 2 = 0; linarith
        nlinarith
      rw [if_neg hne]
      set xm := Real.sqrt xm_sq
      have hsr_xm : Real.sqrt r < xm := Real.sqrt_lt_sqrt hr hxm
      have hxm_xp : xm ≤ xPlus r p := Real.sqrt_le_sqrt (by dsimp only [xm_sq, s]; linarith [Real.sqrt_nonneg (coeffA p * r - coeffB p)])
      by_cases hxxm : x ≤ xm
      · have hanti : AntitoneOn (fun t => hFun t r p ν) (Set.Icc (Real.sqrt r) xm) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          · exact fun t ht => (hasDerivAt_hFun_x hp hr ht.1 (Or.inr hne)).continuousAt.continuousWithinAt
          · exact fun t ht => (hasDerivAt_hFun_x hp hr (interior_subset ht).1 (Or.inr hne)).differentiableAt.differentiableWithinAt
          · intro t ht
            have htm := interior_subset ht
            rw [(hasDerivAt_hFun_x hp hr htm.1 (Or.inr hne)).deriv]
            apply div_nonpos_of_nonpos_of_nonneg _ (denG_pos hp hr htm.1 (Or.inr hne)).le
            apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
            have ht2_le : t ^ 2 ≤ xm_sq := by
              have hms := mul_self_le_mul_self ((Real.sqrt_nonneg r).trans htm.1) htm.2
              rw [Real.mul_self_sqrt (hr.trans hxm.le), ← sq] at hms; exact hms
            have hw : 2 * t ^ 2 - r - p ≤ -s := by dsimp only [xm_sq] at ht2_le; linarith
            have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) (by linarith : s ≤ -(2 * t ^ 2 - r - p))
            have hsq' : coeffA p * r - coeffB p ≤ (2 * t ^ 2 - r - p) ^ 2 := by
              have := Real.mul_self_sqrt h0
              nlinarith
            linarith
        exact (hanti ⟨le_rfl, hsr_xm.le⟩ ⟨hx.le, hxxm⟩ hx.le).trans (le_max_left _ _)
      · push_neg at hxxm
        have hmono : MonotoneOn (fun t => hFun t r p ν) (Set.Icc xm (xPlus r p)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          · exact fun t ht => (hasDerivAt_hFun_x hp hr (hsr_xm.le.trans ht.1) (Or.inr hne)).continuousAt.continuousWithinAt
          · exact fun t ht => (hasDerivAt_hFun_x hp hr (hsr_xm.le.trans (interior_subset ht).1) (Or.inr hne)).differentiableAt.differentiableWithinAt
          · intro t ht
            have htm := interior_subset ht
            rw [(hasDerivAt_hFun_x hp hr (hsr_xm.le.trans htm.1) (Or.inr hne)).deriv]
            apply div_nonneg _ (denG_pos hp hr (hsr_xm.le.trans htm.1) (Or.inr hne)).le
            apply mul_nonneg (by positivity)
            have ht2_ge : xm_sq ≤ t ^ 2 := by
              have hms := mul_self_le_mul_self (Real.sqrt_nonneg _) htm.1
              rw [Real.mul_self_sqrt (hr.trans hxm.le), ← sq] at hms; exact hms
            have ht2_le : t ^ 2 ≤ xPlus r p ^ 2 := by
              have := mul_self_le_mul_self ((Real.sqrt_nonneg _).trans htm.1) htm.2
              simpa [sq] using this
            have habs : |2 * t ^ 2 - r - p| ≤ s := by
              rw [abs_le]; dsimp only [xm_sq] at ht2_ge; constructor <;> linarith [two_xPlus_sq_sub hp hr]
            have hsq := mul_self_le_mul_self (abs_nonneg _) habs
            rw [← sq, sq_abs, Real.mul_self_sqrt h0] at hsq; linarith
        exact (hmono ⟨hxxm.le, hrx.le⟩ ⟨hxm_xp, le_rfl⟩ hrx.le).trans (le_max_right _ _)

private lemma MFun_eq_of_outside {ν p r : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hnot : r ∉ Set.Icc (rMin p) (rPlus p)) :
    MFun r p ν = H0 r p ν := by
  have hne : r ≠ p ^ 2 := fun h => hnot (h ▸ ⟨(rMin_lt_sq hp).le, (sq_lt_rPlus hp).le⟩)
  have hanti := hFun_strictAnti_outside hν hp hr hnot
  have hcont : ContinuousAt (fun x => hFun x r p ν) (Real.sqrt r) :=
    (hasDerivAt_hFun_x hp hr le_rfl (Or.inr hne)).continuousAt
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx).le
    · intro b hb
      have hlim : Tendsto (fun n : ℕ => hFun (Real.sqrt r + 1 / (n + 1 : ℝ)) r p ν) atTop (𝓝 (H0 r p ν)) := by
        refine hcont.tendsto.comp ?_
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h0.const_add (Real.sqrt r)
      refine le_of_tendsto hlim (Eventually.of_forall fun n => hb ?_)
      exact ⟨Real.sqrt r + 1 / (n + 1 : ℝ), by show Real.sqrt r < _; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity], rfl⟩
  · exact ⟨_, ⟨Real.sqrt r + 1, by show Real.sqrt r < _; linarith, rfl⟩⟩

private lemma MFun_eq_max_in {ν p r : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 ≤ r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) :
    MFun r p ν = if r = p ^ 2 then Hhat r p ν else max (H0 r p ν) (Hhat r p ν) := by
  have hsr := sqrt_le_xPlus hp hr hm
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact hFun_le_max_in hν hp hr hm hx
    · intro b hb
      by_cases hrp : r = p ^ 2
      · rw [if_pos hrp]
        have hlt : Real.sqrt r < xPlus r p :=
          sqrt_lt_xPlus_of_mem_Ioo hp hr (hrp ▸ ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩)
        exact hb ⟨xPlus r p, hlt, rfl⟩
      · rw [if_neg hrp]
        have hcont : ContinuousAt (fun x => hFun x r p ν) (Real.sqrt r) :=
          (hasDerivAt_hFun_x hp hr le_rfl (Or.inr hrp)).continuousAt
        have hH0_le : H0 r p ν ≤ b := by
          have hlim : Tendsto (fun n : ℕ => hFun (Real.sqrt r + 1 / (n + 1 : ℝ)) r p ν) atTop (𝓝 (H0 r p ν)) := by
            refine hcont.tendsto.comp ?_
            have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa using h0.const_add (Real.sqrt r)
          refine le_of_tendsto hlim (Eventually.of_forall fun n => hb ?_)
          exact ⟨Real.sqrt r + 1 / (n + 1 : ℝ), by show Real.sqrt r < _; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity], rfl⟩
        have hHh_le : Hhat r p ν ≤ b := by
          by_cases hlt : Real.sqrt r < xPlus r p
          · exact hb ⟨xPlus r p, hlt, rfl⟩
          · have heq : xPlus r p = Real.sqrt r := le_antisymm (not_lt.mp hlt) hsr
            unfold Hhat; rw [heq]; exact hH0_le
        exact max_le hH0_le hHh_le
  · exact ⟨_, ⟨Real.sqrt r + 1, by show Real.sqrt r < _; linarith, rfl⟩⟩

private lemma H0_lt_Hhat_of_mem_Ioo {ν p r : ℝ} (hν : 0 < ν) (hp : 0 < p)
    (hm : r ∈ Set.Ioo (rMinus p) (rPlus p)) (hne : r ≠ p ^ 2) :
    H0 r p ν < Hhat r p ν := by
  have hr : 0 ≤ r := ((rMinus_pos hp).trans hm.1).le
  have hlt_x : Real.sqrt r < xPlus r p := sqrt_lt_xPlus_of_mem_Ioo hp hr hm
  have hq : 0 < coeffA p * r - coeffB p - (r - p) ^ 2 := by
    rw [quad_ArB hp r]; exact mul_pos (by linarith [hm.1]) (by linarith [hm.2])
  have hd0 := hasDerivAt_hFun_x hp hr le_rfl (Or.inr hne) (ν := ν)
  have hpos_d : 0 < 2 * ν * (coeffA p * r - coeffB p - (2 * Real.sqrt r ^ 2 - r - p) ^ 2) /
      denG (Real.sqrt r) r p := by
    rw [Real.sq_sqrt hr, show 2 * r - r - p = r - p by ring]
    exact div_pos (mul_pos (by positivity) hq) (denG_pos hp hr le_rfl (Or.inr hne))
  have hcont : ContinuousAt (fun t => 2 * ν * (coeffA p * r - coeffB p - (2 * t ^ 2 - r - p) ^ 2) /
      denG t r p) (Real.sqrt r) := by
    refine ContinuousAt.div ?_ ?_ (denG_pos hp hr le_rfl (Or.inr hne)).ne'
    · fun_prop
    · unfold denG; fun_prop
  have hev := hcont.eventually (lt_mem_nhds hpos_d)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_pos⟩ := hev
  set x1 := min (xPlus r p) (Real.sqrt r + δ / 2)
  have hx1_gt : Real.sqrt r < x1 := lt_min hlt_x (by linarith)
  have hx1_le : x1 ≤ xPlus r p := min_le_left _ _
  have hmono : StrictMonoOn (fun t => hFun t r p ν) (Set.Icc (Real.sqrt r) x1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hasDerivAt_hFun_x hp hr ht.1 (Or.inr hne)).continuousAt.continuousWithinAt
    · intro t ht
      have htm := interior_subset ht
      rw [(hasDerivAt_hFun_x hp hr htm.1 (Or.inr hne)).deriv]
      apply hδ_pos
      rw [Real.dist_eq, abs_of_nonneg (by linarith [htm.1])]
      have : x1 ≤ Real.sqrt r + δ / 2 := min_le_right _ _
      linarith [htm.2]
  have h1 : H0 r p ν < hFun x1 r p ν := hmono ⟨le_rfl, hx1_gt.le⟩ ⟨hx1_gt.le, le_rfl⟩ hx1_gt
  have hm_cc : r ∈ Set.Icc (rMin p) (rPlus p) := ⟨(rMin_le_rMinus hp).trans hm.1.le, hm.2.le⟩
  have hle_max := hFun_le_max_in hν hp hr hm_cc hx1_gt
  rw [if_neg hne] at hle_max
  rcases le_max_iff.mp hle_max with h | h
  · exact absurd h (not_le_of_gt h1)
  · exact h1.trans_le h

private lemma Hhat_sub_H0_strictMonoOn {ν p : ℝ} (hν : 0 < ν) (hp : 0 < p) (hlt : p < Real.sqrt 5) :
    StrictMonoOn (fun r => Hhat r p ν - H0 r p ν) (Set.Icc (rMin p) (rMinus p)) := by
  have hrm_lt_sq : rMinus p < p ^ 2 := rMinus_lt_sq hp
  have hrm_lt_p : rMinus p < p := (rMinus_lt_p_iff hp).mpr hlt
  have hcont_Hh : ContinuousOn (fun r => Hhat r p ν) (Set.Icc (rMin p) (rMinus p)) := by
    intro r hr
    have hr0 := (rMin_nonneg hp).trans hr.1
    have hm : r ∈ Set.Icc (rMin p) (rPlus p) := ⟨hr.1, hr.2.trans (rMinus_lt_rPlus hp).le⟩
    have hxge := sqrt_le_xPlus hp hr0 hm
    have hne : r ≠ p ^ 2 := (hr.2.trans_lt hrm_lt_sq).ne
    have hN := hNum_pos hr0 hxge (Or.inr hne)
    have hD := hDen_pos hp hr0 hxge
    have hc_xp : ContinuousAt (fun s => xPlus s p) r := by
      unfold xPlus; fun_prop
    have hc_lin : ContinuousAt (fun s => s - 2 * ν * xPlus s p) r := by fun_prop
    have hc_N : ContinuousAt (fun s => (p - xPlus s p) ^ 2 + xPlus s p ^ 2 - s) r := by fun_prop
    have hc_D : ContinuousAt (fun s => (p + xPlus s p) ^ 2 + xPlus s p ^ 2 - s) r := by fun_prop
    have hc_log : ContinuousAt (fun s => Real.log (((p - xPlus s p) ^ 2 + xPlus s p ^ 2 - s) /
        ((p + xPlus s p) ^ 2 + xPlus s p ^ 2 - s))) r :=
      (hc_N.div hc_D hD.ne').log (div_pos hN hD).ne'
    exact (hc_lin.add (hc_log.const_mul ν)).continuousWithinAt
  have hcont_H0 : ContinuousOn (fun r => H0 r p ν) (Set.Icc (rMin p) (rMinus p)) := by
    intro r hr
    have hr0 := (rMin_nonneg hp).trans hr.1
    have hsr_lt : Real.sqrt r < p := by
      rw [Real.sqrt_lt' hp]; exact hr.2.trans_lt hrm_lt_sq
    have hsub_pos : 0 < p - Real.sqrt r := by linarith
    have hadd_pos : 0 < p + Real.sqrt r := by linarith [Real.sqrt_nonneg r]
    have hcont : ContinuousAt (fun s => s - 2 * ν * Real.sqrt s +
        ν * Real.log ((p - Real.sqrt s) ^ 2 / (p + Real.sqrt s) ^ 2)) r := by
      refine (by fun_prop : ContinuousAt (fun s => s - 2 * ν * Real.sqrt s) r).add ?_
      refine ContinuousAt.const_mul ?_ ν
      refine ContinuousAt.log ?_ (div_pos (sq_pos_of_pos hsub_pos) (sq_pos_of_pos hadd_pos)).ne'
      exact (by fun_prop : ContinuousAt (fun s => (p - Real.sqrt s) ^ 2) r).div
        (by fun_prop) (sq_pos_of_pos hadd_pos).ne'
    refine hcont.continuousWithinAt.congr (fun s hs => ?_) (H0_eq hr0)
    exact H0_eq ((rMin_nonneg hp).trans hs.1)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont_Hh.sub hcont_H0)
  intro r hr
  rw [interior_Icc] at hr
  have hr_pos : 0 < r := (rMin_nonneg hp).trans_lt hr.1
  have hr_lt_sq : r < p ^ 2 := hr.2.trans hrm_lt_sq
  have hm : r ∈ Set.Icc (rMin p) (rPlus p) := ⟨hr.1.le, hr.2.le.trans (rMinus_lt_rPlus hp).le⟩
  have hArB_pos : 0 < coeffA p * r - coeffB p := by
    have hA := coeffA_pos hp
    nlinarith [coeffB_le_coeffA_rMin hp, hr.1]
  have hd_Hh := hasDerivAt_Hhat_r hp hr_pos.le hm hArB_pos (ν := ν)
  have hd_H0 := hasDerivAt_H0_r hp hr_pos hr_lt_sq.ne (ν := ν)
  rw [(hd_Hh.sub hd_H0).deriv]
  set xp := xPlus r p
  set sr := Real.sqrt r
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hr_pos
  have hxp_ge : sr ≤ xp := sqrt_le_xPlus hp hr_pos.le hm
  have hxp_gt : sr < xp := by
    -- Since r < rMinus p < p, we have r - p < 0 < √(Ar - B), so 2 xp^2 = r + p + √(Ar-B) > 2r!
    have h1 : 0 < Real.sqrt (coeffA p * r - coeffB p) := Real.sqrt_pos.mpr hArB_pos
    have h2 : r - p < 0 := by linarith [hr.2, hrm_lt_p]
    unfold xPlus at *; show Real.sqrt r < Real.sqrt _; exact Real.sqrt_lt_sqrt hr_pos.le (by linarith)
  have hxp_pos : 0 < xp := hsr_pos.trans hxp_gt
  have hG_pos : 0 < denG xp r p := denG_pos hp hr_pos.le hxp_ge (Or.inr hr_lt_sq.ne)
  have hG_eq : denG xp r p = 2 * p * (2 * xp ^ 2 + r - p ^ 2) := denG_xPlus_eq hp hr_pos.le hArB_pos.le
  have hpr_pos : 0 < p ^ 2 - r := by linarith
  have hxp2_gt : r < xp ^ 2 := by
    have hms := mul_self_lt_mul_self hsr_pos.le hxp_gt
    rw [← sq, ← sq, Real.sq_sqrt hr_pos.le] at hms; exact hms
  have halg : (1 - 4 * ν * p * xp / denG xp r p) - (1 - ν / sr + 2 * ν * p / (sr * (r - p ^ 2))) =
      2 * ν * p * (4 * xp ^ 2 * (xp ^ 2 - r) + 2 * xp * (xp - sr) * (p ^ 2 - r)) /
        (denG xp r p * sr * (p ^ 2 - r)) := by
    have hG0 := hG_pos.ne'; have hsr0 := hsr_pos.ne'; have hpr0 := hpr_pos.ne'
    have hden_ne : denG xp r p * sr * (p ^ 2 - r) ≠ 0 := by positivity
    have hmul_lhs : ((1 - 4 * ν * p * xp / denG xp r p) - (1 - ν / sr + 2 * ν * p / (sr * (r - p ^ 2)))) *
        (denG xp r p * sr * (p ^ 2 - r)) =
        ν * denG xp r p * (p ^ 2 - r) + 2 * ν * p * denG xp r p - 4 * ν * p * xp * sr * (p ^ 2 - r) := by
      rw [show r - p ^ 2 = -(p ^ 2 - r) by ring]
      field_simp [hG0, hsr0, hpr0]; ring
    have hmul_rhs : (2 * ν * p * (4 * xp ^ 2 * (xp ^ 2 - r) + 2 * xp * (xp - sr) * (p ^ 2 - r)) /
        (denG xp r p * sr * (p ^ 2 - r))) * (denG xp r p * sr * (p ^ 2 - r)) =
        2 * ν * p * (4 * xp ^ 2 * (xp ^ 2 - r) + 2 * xp * (xp - sr) * (p ^ 2 - r)) :=
      div_mul_cancel₀ _ hden_ne
    have hGdef : denG xp r p = (p ^ 2 - r) ^ 2 + 4 * xp ^ 2 * (xp ^ 2 - r) := rfl
    have hnum : ν * denG xp r p * (p ^ 2 - r) + 2 * ν * p * denG xp r p - 4 * ν * p * xp * sr * (p ^ 2 - r) =
        2 * ν * p * (4 * xp ^ 2 * (xp ^ 2 - r) + 2 * xp * (xp - sr) * (p ^ 2 - r)) := by
      calc ν * denG xp r p * (p ^ 2 - r) + 2 * ν * p * denG xp r p - 4 * ν * p * xp * sr * (p ^ 2 - r)
          = ν * (2 * p * (2 * xp ^ 2 + r - p ^ 2)) * (p ^ 2 - r) +
              2 * ν * p * ((p ^ 2 - r) ^ 2 + 4 * xp ^ 2 * (xp ^ 2 - r)) -
              4 * ν * p * xp * sr * (p ^ 2 - r) := by
            nth_rw 1 [hG_eq]; rw [hGdef]
        _ = 2 * ν * p * (4 * xp ^ 2 * (xp ^ 2 - r) + 2 * xp * (xp - sr) * (p ^ 2 - r)) := by ring
    exact mul_right_cancel₀ hden_ne (hmul_lhs.trans (hnum.trans hmul_rhs.symm))
  rw [halg]
  positivity

private lemma Hhat_rMin_le_H0 {ν p : ℝ} (hν : 0 < ν) (hp : 0 < p) (hlt : p < Real.sqrt 5) :
    Hhat (rMin p) p ν ≤ H0 (rMin p) p ν := by
  have hr0 := rMin_nonneg hp
  have hrm_lt_sq := rMinus_lt_sq hp
  have hrm_le := rMin_le_rMinus hp
  have hne : rMin p ≠ p ^ 2 := (hrm_le.trans_lt hrm_lt_sq).ne
  have hm : rMin p ∈ Set.Icc (rMin p) (rPlus p) := ⟨le_rfl, hrm_le.trans (rMinus_lt_rPlus hp).le⟩
  by_cases hB : coeffB p ≤ 0
  · have hrmin0 : rMin p = 0 := by
      unfold rMin; rw [if_pos hlt]
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg hB (coeffA_pos hp).le)
    rw [hrmin0, H0_zero_r p ν hp]
    unfold Hhat
    have hxp0 := xPlus_pos hp le_rfl
    have hlog := hFun_log_nonpos hν hp le_rfl (by simpa using hxp0.le)
    change hFun (xPlus 0 p) 0 p ν ≤ 0
    unfold hFun; linarith [mul_nonneg (by positivity : 0 ≤ 2 * ν) hxp0.le]
  · push_neg at hB
    have hrmin_eq : rMin p = coeffB p / coeffA p := by
      unfold rMin; rw [if_pos hlt]
      exact max_eq_right (div_pos hB (coeffA_pos hp)).le
    have hArB0 : coeffA p * rMin p - coeffB p = 0 := by
      rw [hrmin_eq, mul_div_cancel₀ _ (coeffA_pos hp).ne', sub_self]
    have hanti : AntitoneOn (fun x => hFun x (rMin p) p ν) (Set.Ici (Real.sqrt (rMin p))) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun x hx => (hasDerivAt_hFun_x hp hr0 hx (Or.inr hne)).continuousAt.continuousWithinAt
      · exact fun x hx => (hasDerivAt_hFun_x hp hr0 (le_of_lt (by simpa [interior_Ici] using hx)) (Or.inr hne)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm : Real.sqrt (rMin p) < x := by simpa [interior_Ici] using hx
        rw [(hasDerivAt_hFun_x hp hr0 hxm.le (Or.inr hne)).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (denG_pos hp hr0 hxm.le (Or.inr hne)).le
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        rw [hArB0]; linarith [sq_nonneg (2 * x ^ 2 - rMin p - p)]
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (sqrt_le_xPlus hp hr0 hm)) (sqrt_le_xPlus hp hr0 hm)

-- Helper: continuity of H0 on [0, p^2) and (p^2, ∞), and Hhat on [rMin, rPlus].
private lemma continuousOn_H0_Ico {ν p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun r => H0 r p ν) (Set.Ico 0 (p ^ 2)) := by
  intro r hr
  have hsr_lt : Real.sqrt r < p := (Real.sqrt_lt' hp).mpr hr.2
  have hsub_pos : 0 < p - Real.sqrt r := by linarith
  have hadd_pos : 0 < p + Real.sqrt r := by linarith [Real.sqrt_nonneg r]
  have hcont : ContinuousAt (fun s => s - 2 * ν * Real.sqrt s +
      ν * Real.log ((p - Real.sqrt s) ^ 2 / (p + Real.sqrt s) ^ 2)) r := by
    refine (by fun_prop : ContinuousAt (fun s => s - 2 * ν * Real.sqrt s) r).add ?_
    refine ContinuousAt.const_mul ?_ ν
    exact ContinuousAt.log
      ((by fun_prop : ContinuousAt (fun s => (p - Real.sqrt s) ^ 2) r).div
        (by fun_prop) (sq_pos_of_pos hadd_pos).ne')
      (div_pos (sq_pos_of_pos hsub_pos) (sq_pos_of_pos hadd_pos)).ne'
  exact (hcont.continuousWithinAt).congr (fun s hs => H0_eq hs.1) (H0_eq hr.1)

private lemma continuousOn_H0_Ioi {ν p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun r => H0 r p ν) (Set.Ioi (p ^ 2)) := by
  intro r hr
  have hr_pos : 0 < r := (sq_pos_of_pos hp).trans hr
  exact (hasDerivAt_H0_r hp hr_pos hr.ne').continuousAt.continuousWithinAt

private lemma continuousOn_Hhat {ν p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun r => Hhat r p ν) (Set.Icc (rMin p) (rPlus p)) := by
  intro r hr
  have hr0 := (rMin_nonneg hp).trans hr.1
  have hxge := sqrt_le_xPlus hp hr0 hr
  have hne : Real.sqrt r < xPlus r p ∨ r ≠ p ^ 2 := by
    by_cases h : r = p ^ 2
    · left; subst h
      exact sqrt_lt_xPlus_of_mem_Ioo hp hr0 ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩
    · exact Or.inr h
  have hN := hNum_pos hr0 hxge hne
  have hD := hDen_pos hp hr0 hxge
  have hc_xp : ContinuousAt (fun s => xPlus s p) r := by unfold xPlus; fun_prop
  have hc_lin : ContinuousAt (fun s => s - 2 * ν * xPlus s p) r := by fun_prop
  have hc_N : ContinuousAt (fun s => (p - xPlus s p) ^ 2 + xPlus s p ^ 2 - s) r := by fun_prop
  have hc_D : ContinuousAt (fun s => (p + xPlus s p) ^ 2 + xPlus s p ^ 2 - s) r := by fun_prop
  exact (hc_lin.add ((hc_N.div hc_D hD.ne').log (div_pos hN hD).ne' |>.const_mul ν)).continuousWithinAt

private lemma continuousOn_Hhat_deriv {ν p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun r => 1 - 4 * ν * p * xPlus r p / denG (xPlus r p) r p)
      (Set.Icc (rMin p) (rPlus p)) := by
  intro r hr
  have hr0 := (rMin_nonneg hp).trans hr.1
  have hxge := sqrt_le_xPlus hp hr0 hr
  have hne : Real.sqrt r < xPlus r p ∨ r ≠ p ^ 2 := by
    by_cases h : r = p ^ 2
    · left; subst h
      exact sqrt_lt_xPlus_of_mem_Ioo hp hr0 ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩
    · exact Or.inr h
  have hG := denG_pos hp hr0 hxge hne
  have hc_xp : ContinuousAt (fun s => xPlus s p) r := by unfold xPlus; fun_prop
  have hc_G : ContinuousAt (fun s => denG (xPlus s p) s p) r := by unfold denG; fun_prop
  exact (continuousAt_const.sub ((by fun_prop : ContinuousAt (fun s => 4 * ν * p * xPlus s p) r).div hc_G hG.ne')).continuousWithinAt

private lemma deriv_Hhat_eq_H0_at_tangency {ν p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hne : r ≠ p ^ 2) (hArB : 0 ≤ coeffA p * r - coeffB p) (hxeq : xPlus r p = Real.sqrt r) :
    1 - 4 * ν * p * xPlus r p / denG (xPlus r p) r p =
      1 - ν / Real.sqrt r + 2 * ν * p / (Real.sqrt r * (r - p ^ 2)) := by
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hG : denG (Real.sqrt r) r p = (p ^ 2 - r) ^ 2 := by
    unfold denG; rw [hsr2, sub_self, mul_zero, add_zero]
  have hG_eq : (p ^ 2 - r) ^ 2 = 2 * p * (3 * r - p ^ 2) := by
    have h := denG_xPlus_eq hp hr.le hArB
    rw [hxeq, hG, hsr2] at h; linarith
  have h3r_ne : 3 * r - p ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hG_eq
    exact hne (by nlinarith [hG_eq])
  rw [hxeq, hG, hG_eq]
  have hrp : r - p ^ 2 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsr_pos.ne', hp.ne', h3r_ne, hrp]
  have hr_sub : (p ^ 2 - r) ^ 2 = 2 * p * (3 * r - p ^ 2) := hG_eq
  generalize Real.sqrt r = s at hsr2 ⊢
  rw [← hsr2] at hr_sub ⊢
  have h0 : (p ^ 2 - s ^ 2) ^ 2 - 2 * p * (3 * s ^ 2 - p ^ 2) = 0 := sub_eq_zero.mpr hr_sub
  calc s * (2 * (3 * s ^ 2 - p ^ 2) - 4 * ν * s) * (s ^ 2 - p ^ 2)
      = 2 * (3 * s ^ 2 - p ^ 2) * ((s - ν) * (s ^ 2 - p ^ 2) + ν * p * 2) +
          2 * ν * ((p ^ 2 - s ^ 2) ^ 2 - 2 * p * (3 * s ^ 2 - p ^ 2)) := by ring
    _ = 2 * (3 * s ^ 2 - p ^ 2) * ((s - ν) * (s ^ 2 - p ^ 2) + ν * p * 2) := by rw [h0, mul_zero, add_zero]

private lemma Hhat_eq_H0_at_rPlus {ν p : ℝ} (hp : 0 < p) :
    H0 (rPlus p) p ν = Hhat (rPlus p) p ν := by
  unfold H0 Hhat; rw [xPlus_eq_sqrt_rPlus hp]

private lemma Hhat_eq_H0_at_rMinus_of_ge {ν p : ℝ} (hp : 0 < p) (hge : Real.sqrt 5 ≤ p) :
    H0 (rMinus p) p ν = Hhat (rMinus p) p ν := by
  unfold H0 Hhat; rw [xPlus_eq_sqrt_rMinus_of_ge hp hge]

-- Helper: glue two HasDerivAt functions at a point where values and derivatives agree.
private lemma hasDerivAt_piecewise_eq {f g : ℝ → ℝ} {a d : ℝ}
    (hf : HasDerivAt f d a) (hg : HasDerivAt g d a) (heq : f a = g a)
    {h : ℝ → ℝ} (hleft : ∀ x ≤ a, h x = f x) (hright : ∀ x ≥ a, h x = g x) :
    HasDerivAt h d a := by
  have hL : HasDerivWithinAt h d (Set.Iic a) a :=
    hf.hasDerivWithinAt.congr (fun x hx => hleft x hx) (hleft a le_rfl)
  have hR : HasDerivWithinAt h d (Set.Ici a) a :=
    hg.hasDerivWithinAt.congr (fun x hx => hright x hx) (hright a le_rfl)
  have hu := hL.union hR
  rw [Set.Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

-- Helper: piecewise C^1 from HasDerivAt everywhere on an open set and continuous derivative!
private lemma contDiffOn_one_of_hasDerivAt {f df : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hd : ∀ x ∈ s, HasDerivAt f (df x) x) (hcont : ContinuousOn df s) :
    ContDiffOn ℝ 1 f s := by
  rw [contDiffOn_one_iff_derivWithin hs.uniqueDiffOn]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  refine hcont.congr fun x hx => ?_
  rw [(hd x hx).hasDerivWithinAt.derivWithin (hs.uniqueDiffWithinAt hx)]

private lemma clause1 (ν p : ℝ) (hν : 0 < ν) (hp : 0 < p) :
    0 < rMinus p ∧ rMinus p < p ^ 2 ∧ p ^ 2 < rPlus p ∧
    coeffB p / coeffA p ≤ rMinus p ∧
    H0 (rPlus p) p ν = Hhat (rPlus p) p ν ∧
    deriv (fun r => H0 r p ν) (rPlus p) = deriv (fun r => Hhat r p ν) (rPlus p) ∧
    (Real.sqrt 5 ≤ p →
      H0 (rMinus p) p ν = Hhat (rMinus p) p ν ∧
      deriv (fun r => H0 r p ν) (rMinus p) = deriv (fun r => Hhat r p ν) (rMinus p)) ∧
    (∀ r ∈ Set.Ioo (rMinus p) (rPlus p), r ≠ p ^ 2 → H0 r p ν < Hhat r p ν) ∧
    (∀ r : ℝ, 0 ≤ r →
      if r = p ^ 2 then
        xPlus r p ∈ Set.Ioi (Real.sqrt r) ∧
        IsGreatest ((fun t => hFun t r p ν) '' Set.Ioi (Real.sqrt r)) (Hhat r p ν)
      else
        ∃ x ∈ Set.Ici (Real.sqrt r),
          IsGreatest ((fun t => hFun t r p ν) '' Set.Ici (Real.sqrt r)) (hFun x r p ν) ∧
          hFun x r p ν = MFun r p ν) ∧
    (Real.sqrt 5 ≤ p →
      (∀ r : ℝ, 0 ≤ r →
        MFun r p ν = if r ∈ Set.Icc (rMinus p) (rPlus p) then Hhat r p ν else H0 r p ν) ∧
      ContinuousOn (fun r => MFun r p ν) (Set.Ici 0) ∧
      ContDiffOn ℝ 1 (fun r => MFun r p ν) (Set.Ioi 0)) ∧
    (p < Real.sqrt 5 →
      Hhat (rMin p) p ν ≤ H0 (rMin p) p ν ∧
      StrictMonoOn (fun r => Hhat r p ν - H0 r p ν) (Set.Icc (rMin p) (rMinus p)) ∧
      ∃! rX : ℝ, rX ∈ Set.Icc (rMin p) (rMinus p) ∧ H0 rX p ν = Hhat rX p ν ∧
        0 < rX ∧
        (∀ r : ℝ, 0 ≤ r →
          MFun r p ν = if r ∈ Set.Icc rX (rPlus p) then Hhat r p ν else H0 r p ν) ∧
        ContinuousOn (fun r => MFun r p ν) (Set.Ici 0) ∧
        ContDiffOn ℝ 1 (fun r => MFun r p ν) (Set.Ioi 0 \ {rX})) := by
  have hrm_pos := rMinus_pos hp
  have hrm_lt := rMinus_lt_sq hp
  have hsq_lt := sq_lt_rPlus hp
  have hrp_pos : 0 < rPlus p := (sq_pos_of_pos hp).trans hsq_lt
  have hArB_rp : 0 < coeffA p * rPlus p - coeffB p := by
    rw [ArB_rPlus hp]; exact sq_pos_of_pos (sub_pos.mpr (p_lt_rPlus hp))
  have hd_H0_rp := hasDerivAt_H0_r hp hrp_pos hsq_lt.ne' (ν := ν)
  have hd_Hh_rp := hasDerivAt_Hhat_r hp hrp_pos.le ⟨(rMin_le_rMinus hp).trans (rMinus_lt_rPlus hp).le, le_rfl⟩ hArB_rp (ν := ν)
  have hd_eq_rp : deriv (fun r => H0 r p ν) (rPlus p) = deriv (fun r => Hhat r p ν) (rPlus p) := by
    rw [hd_H0_rp.deriv, hd_Hh_rp.deriv]
    exact (deriv_Hhat_eq_H0_at_tangency hp hrp_pos hsq_lt.ne' hArB_rp.le (xPlus_eq_sqrt_rPlus hp)).symm
  have hd_eq_rm : ∀ hge : Real.sqrt 5 ≤ p,
      H0 (rMinus p) p ν = Hhat (rMinus p) p ν ∧
      deriv (fun r => H0 r p ν) (rMinus p) = deriv (fun r => Hhat r p ν) (rMinus p) := by
    intro hge
    refine ⟨Hhat_eq_H0_at_rMinus_of_ge hp hge, ?_⟩
    by_cases heq5 : p = Real.sqrt 5
    · subst heq5
      have hrm5 : rMinus (Real.sqrt 5) = Real.sqrt 5 :=
        (rMinus_eq_p_iff hp).mpr rfl
      rw [hrm5, (hasDerivAt_Hhat_r_sqrt5 hν).deriv]
    · have hgt5 : Real.sqrt 5 < p := lt_of_le_of_ne hge (Ne.symm heq5)
      have hpr : p < rMinus p := by
        have h1 := (p_le_rMinus_iff hp).mpr hge
        have h2 := mt (rMinus_eq_p_iff hp).mp heq5
        exact lt_of_le_of_ne h1 (Ne.symm h2)
      have hArB_rm : 0 < coeffA p * rMinus p - coeffB p := by
        rw [ArB_rMinus hp]; exact sq_pos_of_pos (sub_pos.mpr hpr)
      have hd_H0_rm := hasDerivAt_H0_r hp hrm_pos hrm_lt.ne (ν := ν)
      have hd_Hh_rm := hasDerivAt_Hhat_r hp hrm_pos.le ⟨rMin_le_rMinus hp, (rMinus_lt_rPlus hp).le⟩ hArB_rm (ν := ν)
      rw [hd_H0_rm.deriv, hd_Hh_rm.deriv]
      exact (deriv_Hhat_eq_H0_at_tangency hp hrm_pos hrm_lt.ne hArB_rm.le (xPlus_eq_sqrt_rMinus_of_ge hp hge)).symm
  -- Helper: MFun formula for p ≥ √5
  have hM_ge : ∀ hge : Real.sqrt 5 ≤ p,
      ∀ r : ℝ, 0 ≤ r → MFun r p ν = if r ∈ Set.Icc (rMinus p) (rPlus p) then Hhat r p ν else H0 r p ν := by
    intro hge r hr
    have hrmin_eq : rMin p = rMinus p := by unfold rMin; simp [not_lt.mpr hge]
    by_cases hm : r ∈ Set.Icc (rMinus p) (rPlus p)
    · rw [if_pos hm, MFun_eq_max_in hν hp hr (hrmin_eq ▸ hm)]
      split_ifs with hrp
      · rfl
      · by_cases hl : r = rMinus p
        · subst hl; rw [Hhat_eq_H0_at_rMinus_of_ge hp hge, max_self]
        · by_cases hu : r = rPlus p
          · subst hu; rw [Hhat_eq_H0_at_rPlus hp, max_self]
          · exact max_eq_right (H0_lt_Hhat_of_mem_Ioo hν hp
              ⟨lt_of_le_of_ne hm.1 (Ne.symm hl), lt_of_le_of_ne hm.2 hu⟩ hrp).le
    · rw [if_neg hm, MFun_eq_of_outside hν hp hr (hrmin_eq ▸ hm)]
  -- Helper: existence and uniqueness of rX for p < √5
  have hex_rX : ∀ hlt : p < Real.sqrt 5,
      ∃! rX : ℝ, rX ∈ Set.Icc (rMin p) (rMinus p) ∧ H0 rX p ν = Hhat rX p ν := by
    intro hlt
    have hmono := Hhat_sub_H0_strictMonoOn hν hp hlt
    have hle := Hhat_rMin_le_H0 hν hp hlt
    have hge_rm : 0 ≤ Hhat (rMinus p) p ν - H0 (rMinus p) p ν := by
      have hcont_Hh := continuousOn_Hhat hp (ν := ν)
      have hcont_H0 := continuousOn_H0_Ico hp (ν := ν)
      have hlim_Hh : Tendsto (fun r => Hhat r p ν) (𝓝[>] rMinus p) (𝓝 (Hhat (rMinus p) p ν)) := by
        have hc := hcont_Hh (rMinus p) ⟨rMin_le_rMinus hp, (rMinus_lt_rPlus hp).le⟩
        refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (rMinus_lt_rPlus hp))] with r hr1 hr2
        exact ⟨(rMin_le_rMinus hp).trans hr1.le, hr2.le⟩
      have hlim_H0 : Tendsto (fun r => H0 r p ν) (𝓝[>] rMinus p) (𝓝 (H0 (rMinus p) p ν)) := by
        have hc := hcont_H0 (rMinus p) ⟨hrm_pos.le, hrm_lt⟩
        refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hrm_lt)] with r hr1 hr2
        exact ⟨hrm_pos.le.trans hr1.le, hr2⟩
      have hev : ∀ᶠ r in 𝓝[>] rMinus p, H0 r p ν ≤ Hhat r p ν := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hrm_lt)] with r hr1 hr2
        exact (H0_lt_Hhat_of_mem_Ioo hν hp ⟨hr1, hr2.trans hsq_lt⟩ hr2.ne).le
      linarith [le_of_tendsto_of_tendsto hlim_H0 hlim_Hh hev]
    have hcont_diff : ContinuousOn (fun r => Hhat r p ν - H0 r p ν) (Set.Icc (rMin p) (rMinus p)) := by
      refine (continuousOn_Hhat hp (ν := ν) |>.mono ?_).sub (continuousOn_H0_Ico hp (ν := ν) |>.mono ?_)
      · exact fun r hr => ⟨hr.1, hr.2.trans (rMinus_lt_rPlus hp).le⟩
      · exact fun r hr => ⟨(rMin_nonneg hp).trans hr.1, hr.2.trans_lt hrm_lt⟩
    obtain ⟨rX, hrX, hzero⟩ := intermediate_value_Icc (rMin_le_rMinus hp) hcont_diff ⟨by linarith, hge_rm⟩
    refine ⟨rX, ⟨hrX, by linarith⟩, ?_⟩
    rintro r' ⟨hr', heq'⟩
    exact hmono.injOn hr' hrX (by linarith)
  refine ⟨hrm_pos, hrm_lt, hsq_lt, div_le_rMinus hp, Hhat_eq_H0_at_rPlus hp, hd_eq_rp, hd_eq_rm,
    fun r hr hne => H0_lt_Hhat_of_mem_Ioo hν hp hr hne, ?_, ?_, ?_⟩
  · -- IsGreatest clause
    intro r hr
    split_ifs with hrp
    · subst hrp
      have hlt_x : Real.sqrt (p ^ 2) < xPlus (p ^ 2) p :=
        sqrt_lt_xPlus_of_mem_Ioo hp hr ⟨hrm_lt, hsq_lt⟩
      refine ⟨hlt_x, ⟨xPlus (p ^ 2) p, hlt_x, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hm : p ^ 2 ∈ Set.Icc (rMin p) (rPlus p) := ⟨(rMin_lt_sq hp).le, hsq_lt.le⟩
      simpa using hFun_le_max_in hν hp hr hm hx
    · by_cases hm : r ∈ Set.Icc (rMin p) (rPlus p)
      · have hMeq := MFun_eq_max_in hν hp hr hm
        rw [if_neg hrp] at hMeq
        rcases le_total (H0 r p ν) (Hhat r p ν) with hle | hle
        · refine ⟨xPlus r p, sqrt_le_xPlus hp hr hm, ⟨⟨xPlus r p, sqrt_le_xPlus hp hr hm, rfl⟩, ?_⟩, ?_⟩
          · rintro _ ⟨x, hx, rfl⟩
            by_cases hxeq : x = Real.sqrt r
            · subst hxeq; exact hle
            · have := hFun_le_max_in hν hp hr hm (lt_of_le_of_ne hx (Ne.symm hxeq))
              rw [if_neg hrp, max_eq_right hle] at this; exact this
          · rw [hMeq, max_eq_right hle]; rfl
        · refine ⟨Real.sqrt r, Set.mem_Ici.mpr le_rfl, ⟨⟨Real.sqrt r, Set.mem_Ici.mpr le_rfl, rfl⟩, ?_⟩, ?_⟩
          · rintro _ ⟨x, hx, rfl⟩
            by_cases hxeq : x = Real.sqrt r
            · subst hxeq; exact le_rfl
            · have := hFun_le_max_in hν hp hr hm (lt_of_le_of_ne hx (Ne.symm hxeq))
              rw [if_neg hrp, max_eq_left hle] at this; exact this
          · rw [hMeq, max_eq_left hle]; rfl
      · have hMeq := MFun_eq_of_outside hν hp hr hm
        have hanti := hFun_strictAnti_outside hν hp hr hm
        refine ⟨Real.sqrt r, Set.mem_Ici.mpr le_rfl, ⟨⟨Real.sqrt r, Set.mem_Ici.mpr le_rfl, rfl⟩, ?_⟩, hMeq.symm⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (hanti.antitoneOn) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  · -- p ≥ √5
    intro hge
    have hM := hM_ge hge
    have hrmin_eq : rMin p = rMinus p := by unfold rMin; simp [not_lt.mpr hge]
    refine ⟨hM, ?_, ?_⟩
    · -- ContinuousOn (Ici 0)
      intro r hr
      by_cases h1 : r < rMinus p
      · have hc : ContinuousWithinAt (fun s => H0 s p ν) (Set.Ici 0) r :=
          ((continuousOn_H0_Ico hp (ν := ν)) r ⟨hr, h1.trans hrm_lt⟩).mono_of_mem_nhdsWithin (by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (h1.trans hrm_lt))] with s hs1 hs2
            exact ⟨hs1, hs2⟩)
        refine hc.congr_of_eventuallyEq ?_ (by rw [hM r hr, if_neg (by intro h; linarith [h.1])])
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h1)] with s hs1 hs2
        rw [hM s hs1, if_neg (by intro h; linarith [h.1])]
      · by_cases h2 : r = rMinus p
        · subst h2
          have hL : ContinuousWithinAt (fun s => MFun s p ν) (Set.Icc 0 (rMinus p)) (rMinus p) :=
            ((continuousOn_H0_Ico hp (ν := ν)).mono (fun s (hs : s ∈ Set.Icc 0 (rMinus p)) => ⟨hs.1, hs.2.trans_lt hrm_lt⟩)
              (rMinus p) ⟨hrm_pos.le, le_rfl⟩).congr
              (fun s hs => by
                rw [hM s hs.1]; split_ifs with hm
                · have : s = rMinus p := le_antisymm hs.2 hm.1
                  subst this; exact (Hhat_eq_H0_at_rMinus_of_ge hp hge).symm
                · rfl)
              (by rw [hM _ hrm_pos.le, if_pos ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩, Hhat_eq_H0_at_rMinus_of_ge hp hge])
          have hR : ContinuousWithinAt (fun s => MFun s p ν) (Set.Icc (rMinus p) (rPlus p)) (rMinus p) :=
            ((continuousOn_Hhat hp (ν := ν)).mono (show Set.Icc (rMinus p) (rPlus p) ⊆ Set.Icc (rMin p) (rPlus p) by rw [hrmin_eq])
              (rMinus p) ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩).congr
              (fun s hs => by rw [hM s (hrm_pos.le.trans hs.1), if_pos hs])
              (by rw [hM _ hrm_pos.le, if_pos ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩])
          have hu := hL.union hR
          have hsub : Set.Ici (0 : ℝ) ⊆ Set.Icc 0 (rMinus p) ∪ Set.Icc (rMinus p) (rPlus p) ∪ Set.Ioi (rPlus p) := by
            intro s hs
            by_cases ha : s ≤ rMinus p
            · exact Or.inl (Or.inl ⟨hs, ha⟩)
            · by_cases hb : s ≤ rPlus p
              · exact Or.inl (Or.inr ⟨le_of_not_ge ha, hb⟩)
              · exact Or.inr (lt_of_not_ge hb)
          have hev : ∀ᶠ s in 𝓝[Set.Ici 0] (rMinus p), s ∈ Set.Icc 0 (rMinus p) ∪ Set.Icc (rMinus p) (rPlus p) := by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (rMinus_lt_rPlus hp))] with s hs1 hs2
            by_cases ha : s ≤ rMinus p
            · exact Or.inl ⟨hs1, ha⟩
            · exact Or.inr ⟨le_of_not_ge ha, hs2.le⟩
          exact hu.mono_of_mem_nhdsWithin hev
        · by_cases h3 : r < rPlus p
          · have hgt : rMinus p < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
            have hc : ContinuousWithinAt (fun s => Hhat s p ν) (Set.Ici 0) r :=
              ((continuousOn_Hhat hp (ν := ν)) r ⟨hrmin_eq ▸ hgt.le, h3.le⟩).mono_of_mem_nhdsWithin (by
                filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt h3)] with s hs
                exact ⟨hrmin_eq ▸ hs.1.le, hs.2.le⟩)
            refine hc.congr_of_eventuallyEq ?_ (by rw [hM r hr, if_pos ⟨hgt.le, h3.le⟩])
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioo_mem_nhds hgt h3)] with s hs1 hs2
            rw [hM s hs1, if_pos ⟨hs2.1.le, hs2.2.le⟩]
          · by_cases h4 : r = rPlus p
            · subst h4
              have hL : ContinuousWithinAt (fun s => MFun s p ν) (Set.Icc (rMinus p) (rPlus p)) (rPlus p) :=
                ((continuousOn_Hhat hp (ν := ν)).mono (show Set.Icc (rMinus p) (rPlus p) ⊆ Set.Icc (rMin p) (rPlus p) by rw [hrmin_eq])
                  (rPlus p) ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩).congr
                  (fun s hs => by rw [hM s (hrm_pos.le.trans hs.1), if_pos hs])
                  (by rw [hM _ hrp_pos.le, if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩])
              have hR : ContinuousWithinAt (fun s => MFun s p ν) (Set.Ici (rPlus p)) (rPlus p) :=
                ((continuousOn_H0_Ioi hp (ν := ν)).mono (fun s (hs : s ∈ Set.Ici (rPlus p)) => hsq_lt.trans_le hs)
                  (rPlus p) (Set.mem_Ici.mpr le_rfl)).congr
                  (fun s hs => by
                    rw [hM s (hrp_pos.le.trans hs)]; split_ifs with hm
                    · have : s = rPlus p := le_antisymm hm.2 hs
                      subst this; exact (Hhat_eq_H0_at_rPlus hp).symm
                    · rfl)
                  (by rw [hM _ hrp_pos.le, if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩, (Hhat_eq_H0_at_rPlus hp).symm])
              have hu := hL.union hR
              have hev : ∀ᶠ s in 𝓝[Set.Ici 0] (rPlus p), s ∈ Set.Icc (rMinus p) (rPlus p) ∪ Set.Ici (rPlus p) := by
                filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (rMinus_lt_rPlus hp))] with s hs
                by_cases ha : s ≤ rPlus p
                · exact Or.inl ⟨hs.le, ha⟩
                · exact Or.inr (le_of_not_ge ha)
              exact hu.mono_of_mem_nhdsWithin hev
            · have hgt : rPlus p < r := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
              have hc : ContinuousWithinAt (fun s => H0 s p ν) (Set.Ici 0) r :=
                ((continuousOn_H0_Ioi hp (ν := ν)) r (hsq_lt.trans hgt)).mono_of_mem_nhdsWithin (by
                  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hgt)] with s hs
                  exact hsq_lt.trans hs)
              refine hc.congr_of_eventuallyEq ?_ (by rw [hM r hr, if_neg (by intro h; linarith [h.2])])
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hgt)] with s hs1 hs2
              rw [hM s hs1, if_neg (by intro h; linarith [h.2])]
    · -- ContDiffOn ℝ 1 (Ioi 0)
      let df : ℝ → ℝ := fun r =>
        if r ∈ Set.Icc (rMinus p) (rPlus p) then
          1 - 4 * ν * p * xPlus r p / denG (xPlus r p) r p
        else
          1 - ν / Real.sqrt r + 2 * ν * p / (Real.sqrt r * (r - p ^ 2))
      apply contDiffOn_one_of_hasDerivAt isOpen_Ioi (df := df)
      · intro r hr
        by_cases h1 : r < rMinus p
        · have heq : (fun s => MFun s p ν) =ᶠ[𝓝 r] (fun s => H0 s p ν) := by
            filter_upwards [Ioo_mem_nhds hr h1] with s hs
            rw [hM s hs.1.le, if_neg (by intro h; linarith [h.1, hs.2])]
          have hd := (hasDerivAt_H0_r hp hr (h1.trans hrm_lt).ne (ν := ν)).congr_of_eventuallyEq heq
          dsimp only [df]; rw [if_neg (show r ∉ Set.Icc (rMinus p) (rPlus p) by intro h; linarith [h.1])]
          exact hd
        · by_cases h2 : r = rMinus p
          · subst h2
            have heq_f : MFun (rMinus p) p ν = H0 (rMinus p) p ν := by
              rw [hM _ hrm_pos.le, if_pos ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩, (Hhat_eq_H0_at_rMinus_of_ge hp hge).symm]
            have hd_L : HasDerivWithinAt (fun s => MFun s p ν) (df (rMinus p)) (Set.Iic (rMinus p)) (rMinus p) := by
              have hH0d := hasDerivAt_H0_r hp hrm_pos hrm_lt.ne (ν := ν)
              have hdeq : df (rMinus p) = 1 - ν / Real.sqrt (rMinus p) + 2 * ν * p / (Real.sqrt (rMinus p) * (rMinus p - p ^ 2)) := by
                have := (hd_eq_rm hge).2
                rw [hH0d.deriv] at this
                dsimp [df]; rw [if_pos ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩]
                by_cases heq5 : p = Real.sqrt 5
                · subst heq5
                  have hrm5 : rMinus (Real.sqrt 5) = Real.sqrt 5 := (rMinus_eq_p_iff hp).mpr rfl
                  rw [hrm5]
                  have hxp5 : xPlus (Real.sqrt 5) (Real.sqrt 5) = Real.sqrt (Real.sqrt 5) := by
                    have := xPlus_eq_sqrt_rMinus_of_ge hp le_rfl
                    change xPlus (rMinus (Real.sqrt 5)) (Real.sqrt 5) = Real.sqrt (rMinus (Real.sqrt 5)) at this
                    rwa [hrm5] at this
                  have hne5 : Real.sqrt 5 ≠ Real.sqrt 5 ^ 2 := by
                    rw [Real.sq_sqrt (by norm_num)]
                    have : Real.sqrt 5 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
                    exact this.ne
                  have hArB5 : 0 ≤ coeffA (Real.sqrt 5) * Real.sqrt 5 - coeffB (Real.sqrt 5) := by
                    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
                    unfold coeffA coeffB; nlinarith
                  exact deriv_Hhat_eq_H0_at_tangency hp hp hne5 hArB5 hxp5
                · have hgt5 := lt_of_le_of_ne hge (Ne.symm heq5)
                  have hpr : p < rMinus p := lt_of_le_of_ne ((p_le_rMinus_iff hp).mpr hge) (Ne.symm (mt (rMinus_eq_p_iff hp).mp heq5))
                  have hArB : 0 < coeffA p * rMinus p - coeffB p := by rw [ArB_rMinus hp]; exact sq_pos_of_pos (sub_pos.mpr hpr)
                  rw [← (hasDerivAt_Hhat_r hp hrm_pos.le ⟨hrmin_eq.le, (rMinus_lt_rPlus hp).le⟩ hArB (ν := ν)).deriv, ← this]
              rw [hdeq]
              refine hH0d.hasDerivWithinAt.congr_of_eventuallyEq ?_ heq_f
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hrm_pos)] with s hs1 hs2
              rw [hM s hs2.le]; split_ifs with hm
              · have : s = rMinus p := le_antisymm hs1 hm.1
                subst this; exact (Hhat_eq_H0_at_rMinus_of_ge hp hge).symm
              · rfl
            have hd_R : HasDerivWithinAt (fun s => MFun s p ν) (df (rMinus p)) (Set.Ici (rMinus p)) (rMinus p) := by
              have hdeq : df (rMinus p) = deriv (fun s => Hhat s p ν) (rMinus p) := by
                dsimp [df]; rw [if_pos ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩]
                by_cases heq5 : p = Real.sqrt 5
                · subst heq5
                  have hrm5 : rMinus (Real.sqrt 5) = Real.sqrt 5 := (rMinus_eq_p_iff hp).mpr rfl
                  rw [hrm5, (hasDerivAt_Hhat_r_sqrt5 hν).deriv, (hasDerivAt_H0_r hp hp (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]) (ν := ν)).deriv]
                  have hxp5 : xPlus (Real.sqrt 5) (Real.sqrt 5) = Real.sqrt (Real.sqrt 5) := by
                    have := xPlus_eq_sqrt_rMinus_of_ge hp le_rfl
                    change xPlus (rMinus (Real.sqrt 5)) (Real.sqrt 5) = Real.sqrt (rMinus (Real.sqrt 5)) at this
                    rwa [hrm5] at this
                  have hArB5 : 0 ≤ coeffA (Real.sqrt 5) * Real.sqrt 5 - coeffB (Real.sqrt 5) := by
                    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
                    unfold coeffA coeffB; nlinarith
                  exact deriv_Hhat_eq_H0_at_tangency hp hp (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]) hArB5 hxp5
                · have hpr : p < rMinus p := lt_of_le_of_ne ((p_le_rMinus_iff hp).mpr hge) (Ne.symm (mt (rMinus_eq_p_iff hp).mp heq5))
                  have hArB : 0 < coeffA p * rMinus p - coeffB p := by rw [ArB_rMinus hp]; exact sq_pos_of_pos (sub_pos.mpr hpr)
                  exact (hasDerivAt_Hhat_r hp hrm_pos.le ⟨hrmin_eq.le, (rMinus_lt_rPlus hp).le⟩ hArB (ν := ν)).deriv.symm
              have hHhd : HasDerivAt (fun s => Hhat s p ν) (df (rMinus p)) (rMinus p) := by
                rw [hdeq]
                by_cases heq5 : p = Real.sqrt 5
                · subst heq5
                  have hrm5 : rMinus (Real.sqrt 5) = Real.sqrt 5 := (rMinus_eq_p_iff hp).mpr rfl
                  rw [hrm5, (hasDerivAt_Hhat_r_sqrt5 hν).deriv]
                  exact hasDerivAt_Hhat_r_sqrt5 hν
                · have hpr : p < rMinus p := lt_of_le_of_ne ((p_le_rMinus_iff hp).mpr hge) (Ne.symm (mt (rMinus_eq_p_iff hp).mp heq5))
                  have hArB : 0 < coeffA p * rMinus p - coeffB p := by rw [ArB_rMinus hp]; exact sq_pos_of_pos (sub_pos.mpr hpr)
                  have hd := hasDerivAt_Hhat_r hp hrm_pos.le ⟨hrmin_eq.le, (rMinus_lt_rPlus hp).le⟩ hArB (ν := ν)
                  rwa [hd.deriv]
              refine hHhd.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hM _ hrm_pos.le, if_pos ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩])
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (rMinus_lt_rPlus hp))] with s hs1 hs2
              rw [hM s (hrm_pos.le.trans hs1), if_pos ⟨hs1, hs2.le⟩]
            have hu := hd_L.union hd_R; rw [Set.Iic_union_Ici] at hu; exact hasDerivWithinAt_univ.mp hu
          · by_cases h3 : r < rPlus p
            · have hgt : rMinus p < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
              have hArB : 0 < coeffA p * r - coeffB p := by
                have hq : 0 < coeffA p * r - coeffB p - (r - p) ^ 2 := by
                  rw [quad_ArB hp r]; exact mul_pos (by linarith) (by linarith)
                nlinarith [sq_nonneg (r - p)]
              have heq : (fun s => MFun s p ν) =ᶠ[𝓝 r] (fun s => Hhat s p ν) := by
                filter_upwards [Ioo_mem_nhds hgt h3] with s hs
                rw [hM s (hrm_pos.le.trans hs.1.le), if_pos ⟨hs.1.le, hs.2.le⟩]
              have hd := (hasDerivAt_Hhat_r hp hr.le ⟨hrmin_eq ▸ hgt.le, h3.le⟩ hArB (ν := ν)).congr_of_eventuallyEq heq
              dsimp [df]; rw [if_pos ⟨hgt.le, h3.le⟩]; exact hd
            · by_cases h4 : r = rPlus p
              · subst h4
                have hdeq : df (rPlus p) = 1 - ν / Real.sqrt (rPlus p) + 2 * ν * p / (Real.sqrt (rPlus p) * (rPlus p - p ^ 2)) := by
                  dsimp [df]; rw [if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩]
                  exact deriv_Hhat_eq_H0_at_tangency hp hrp_pos hsq_lt.ne' hArB_rp.le (xPlus_eq_sqrt_rPlus hp)
                have hd_L : HasDerivWithinAt (fun s => MFun s p ν) (df (rPlus p)) (Set.Iic (rPlus p)) (rPlus p) := by
                  rw [show df (rPlus p) = 1 - 4 * ν * p * xPlus (rPlus p) p / denG (xPlus (rPlus p) p) (rPlus p) p by
                    dsimp [df]; rw [if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩]]
                  refine hd_Hh_rp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hM _ hrp_pos.le, if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩])
                  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (rMinus_lt_rPlus hp))] with s hs1 hs2
                  rw [hM s (hrm_pos.le.trans hs2.le), if_pos ⟨hs2.le, hs1⟩]
                have hd_R : HasDerivWithinAt (fun s => MFun s p ν) (df (rPlus p)) (Set.Ici (rPlus p)) (rPlus p) := by
                  rw [hdeq]
                  refine hd_H0_rp.hasDerivWithinAt.congr_of_eventuallyEq ?_
                    (by rw [hM _ hrp_pos.le, if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩, (Hhat_eq_H0_at_rPlus hp).symm])
                  filter_upwards [self_mem_nhdsWithin] with s hs
                  rw [hM s (hrp_pos.le.trans hs)]; split_ifs with hm
                  · have : s = rPlus p := le_antisymm hm.2 hs
                    subst this; exact (Hhat_eq_H0_at_rPlus hp).symm
                  · rfl
                have hu := hd_L.union hd_R; rw [Set.Iic_union_Ici] at hu; exact hasDerivWithinAt_univ.mp hu
              · have hgt : rPlus p < r := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
                have heq : (fun s => MFun s p ν) =ᶠ[𝓝 r] (fun s => H0 s p ν) := by
                  filter_upwards [lt_mem_nhds hgt] with s hs
                  rw [hM s (hrp_pos.le.trans hs.le), if_neg (by intro h; linarith [h.2])]
                have hd := (hasDerivAt_H0_r hp hr (hsq_lt.trans hgt).ne' (ν := ν)).congr_of_eventuallyEq heq
                dsimp only [df]; rw [if_neg (show r ∉ Set.Icc (rMinus p) (rPlus p) by intro h; linarith [h.2])]
                exact hd
      · -- ContinuousOn df (Ioi 0)
        intro r hr
        have hc_H0d : ∀ s ∈ Set.Ioi (0 : ℝ), s ≠ p ^ 2 →
            ContinuousAt (fun t => 1 - ν / Real.sqrt t + 2 * ν * p / (Real.sqrt t * (t - p ^ 2))) s := by
          intro s hs hne
          have hsr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
          have hsp : s - p ^ 2 ≠ 0 := sub_ne_zero.mpr hne
          have h1 : ContinuousAt (fun t => 1 - ν / Real.sqrt t) s :=
            continuousAt_const.sub (continuousAt_const.div (continuousAt_id.sqrt) hsr)
          have h2 : ContinuousAt (fun t => 2 * ν * p / (Real.sqrt t * (t - p ^ 2))) s :=
            continuousAt_const.div (continuousAt_id.sqrt.mul (continuousAt_id.sub continuousAt_const))
              (mul_ne_zero hsr hsp)
          exact h1.add h2
        by_cases h1 : r < rMinus p
        · refine (hc_H0d r hr (h1.trans hrm_lt).ne).continuousWithinAt.congr_of_eventuallyEq ?_
            (by dsimp [df]; rw [if_neg (by intro h; linarith [h.1])])
          filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h1)] with s hs
          dsimp [df]; rw [if_neg (by intro h; linarith [h.1])]
        · by_cases h2 : r = rMinus p
          · subst h2
            have hdeq : 1 - 4 * ν * p * xPlus (rMinus p) p / denG (xPlus (rMinus p) p) (rMinus p) p =
                1 - ν / Real.sqrt (rMinus p) + 2 * ν * p / (Real.sqrt (rMinus p) * (rMinus p - p ^ 2)) :=
              deriv_Hhat_eq_H0_at_tangency hp hrm_pos hrm_lt.ne (by rw [ArB_rMinus hp]; exact sq_nonneg _) (xPlus_eq_sqrt_rMinus_of_ge hp hge)
            have hL : ContinuousWithinAt df (Set.Iic (rMinus p)) (rMinus p) :=
              (hc_H0d _ hrm_pos hrm_lt.ne).continuousWithinAt.congr_of_eventuallyEq
                (by filter_upwards [self_mem_nhdsWithin] with s hs
                    dsimp [df]; split_ifs with hm
                    · have : s = rMinus p := le_antisymm hs hm.1
                      subst this; exact hdeq
                    · rfl)
                (by dsimp [df]; rw [if_pos ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩]; exact hdeq)
            have hR : ContinuousWithinAt df (Set.Icc (rMinus p) (rPlus p)) (rMinus p) :=
              ((continuousOn_Hhat_deriv hp (ν := ν)).mono (show Set.Icc (rMinus p) (rPlus p) ⊆ Set.Icc (rMin p) (rPlus p) by rw [hrmin_eq]) (rMinus p) ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩).congr
                (fun s hs => by dsimp [df]; rw [if_pos hs])
                (by dsimp [df]; rw [if_pos ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩])
            have hev : ∀ᶠ s in 𝓝[Set.Ioi 0] (rMinus p), s ∈ Set.Iic (rMinus p) ∪ Set.Icc (rMinus p) (rPlus p) := by
              filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (rMinus_lt_rPlus hp))] with s hs
              by_cases ha : s ≤ rMinus p
              · exact Or.inl ha
              · exact Or.inr ⟨le_of_not_ge ha, hs.le⟩
            exact (hL.union hR).mono_of_mem_nhdsWithin hev
          · by_cases h3 : r < rPlus p
            · have hgt := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
              have hc := (continuousOn_Hhat_deriv hp (ν := ν)).continuousWithinAt ⟨hrmin_eq ▸ hgt.le, h3.le⟩
              refine (continuousAt_iff_continuous_left_right.mpr ?_).continuousWithinAt
              constructor
              · refine (hc.mono_of_mem_nhdsWithin ?_) |>.congr_of_eventuallyEq ?_ (by dsimp [df]; rw [if_pos ⟨hgt.le, h3.le⟩])
                · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt h3)] with s hs
                  exact ⟨hrmin_eq ▸ hs.1.le, hs.2.le⟩
                · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt h3)] with s hs
                  dsimp [df]; rw [if_pos ⟨hs.1.le, hs.2.le⟩]
              · refine (hc.mono_of_mem_nhdsWithin ?_) |>.congr_of_eventuallyEq ?_ (by dsimp [df]; rw [if_pos ⟨hgt.le, h3.le⟩])
                · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt h3)] with s hs
                  exact ⟨hrmin_eq ▸ hs.1.le, hs.2.le⟩
                · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt h3)] with s hs
                  dsimp [df]; rw [if_pos ⟨hs.1.le, hs.2.le⟩]
            · by_cases h4 : r = rPlus p
              · subst h4
                have hdeq : 1 - 4 * ν * p * xPlus (rPlus p) p / denG (xPlus (rPlus p) p) (rPlus p) p =
                    1 - ν / Real.sqrt (rPlus p) + 2 * ν * p / (Real.sqrt (rPlus p) * (rPlus p - p ^ 2)) :=
                  deriv_Hhat_eq_H0_at_tangency hp hrp_pos hsq_lt.ne' hArB_rp.le (xPlus_eq_sqrt_rPlus hp)
                have hL : ContinuousWithinAt df (Set.Icc (rMinus p) (rPlus p)) (rPlus p) :=
                  ((continuousOn_Hhat_deriv hp (ν := ν)).mono (show Set.Icc (rMinus p) (rPlus p) ⊆ Set.Icc (rMin p) (rPlus p) by rw [hrmin_eq]) (rPlus p) ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩).congr
                    (fun s hs => by dsimp [df]; rw [if_pos hs])
                    (by dsimp [df]; rw [if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩])
                have hR : ContinuousWithinAt df (Set.Ici (rPlus p)) (rPlus p) :=
                  (hc_H0d _ hrp_pos hsq_lt.ne').continuousWithinAt.congr_of_eventuallyEq
                    (by filter_upwards [self_mem_nhdsWithin] with s hs
                        dsimp [df]; split_ifs with hm
                        · have : s = rPlus p := le_antisymm hm.2 hs
                          subst this; exact hdeq
                        · rfl)
                    (by dsimp [df]; rw [if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩]; exact hdeq)
                have hev : ∀ᶠ s in 𝓝[Set.Ioi 0] (rPlus p), s ∈ Set.Icc (rMinus p) (rPlus p) ∪ Set.Ici (rPlus p) := by
                  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (rMinus_lt_rPlus hp))] with s hs
                  by_cases ha : s ≤ rPlus p
                  · exact Or.inl ⟨hs.le, ha⟩
                  · exact Or.inr (le_of_not_ge ha)
                exact (hL.union hR).mono_of_mem_nhdsWithin hev
              · have hgt := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
                refine (hc_H0d r hr (hsq_lt.trans hgt).ne').continuousWithinAt.congr_of_eventuallyEq ?_
                  (by dsimp [df]; rw [if_neg (by intro h; linarith [h.2])])
                filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hgt)] with s hs
                dsimp [df]; rw [if_neg (by intro h; linarith [h.2])]
  · -- p < √5
    intro hlt
    have hle_min := Hhat_rMin_le_H0 hν hp hlt
    have hmono := Hhat_sub_H0_strictMonoOn hν hp hlt
    obtain ⟨rX, ⟨hrX_mem, hrX_eq⟩, hrX_uniq⟩ := hex_rX hlt
    have hrX_pos : 0 < rX := by
      refine lt_of_le_of_ne ((rMin_nonneg hp).trans hrX_mem.1) (Ne.symm ?_)
      intro h0; subst h0
      rw [H0_zero_r p ν hp] at hrX_eq
      have hxp0 := xPlus_pos hp le_rfl
      have hlog := hFun_log_neg hν hp le_rfl (by simpa using hxp0.le) hxp0 (Or.inr (by positivity))
      unfold Hhat hFun at hrX_eq
      have h2vx : 0 < 2 * ν * xPlus 0 p := by positivity
      linarith
    have hM_lt : ∀ r : ℝ, 0 ≤ r → MFun r p ν = if r ∈ Set.Icc rX (rPlus p) then Hhat r p ν else H0 r p ν := by
      intro r hr
      by_cases hm : r ∈ Set.Icc (rMin p) (rPlus p)
      · rw [MFun_eq_max_in hν hp hr hm]
        by_cases hrp : r = p ^ 2
        · rw [if_pos hrp, if_pos ⟨hrp ▸ hrX_mem.2.trans_lt hrm_lt |>.le, hrp ▸ hsq_lt.le⟩]
        · rw [if_neg hrp]
          by_cases h1 : r < rX
          · rw [if_neg (by intro h; linarith [h.1])]
            have hmem' : r ∈ Set.Icc (rMin p) (rMinus p) := ⟨hm.1, h1.le.trans hrX_mem.2⟩
            have hlt' := hmono hmem' hrX_mem h1
            exact max_eq_left (by linarith)
          · push_neg at h1
            rw [if_pos ⟨h1, hm.2⟩]
            by_cases h2 : r = rX
            · subst h2; rw [hrX_eq, max_self]
            · by_cases h3 : r ≤ rMinus p
              · have hgt' := hmono hrX_mem ⟨hrX_mem.1.trans h1, h3⟩ (lt_of_le_of_ne h1 (Ne.symm h2))
                exact max_eq_right (by linarith)
              · by_cases h4 : r = rPlus p
                · subst h4; rw [Hhat_eq_H0_at_rPlus hp, max_self]
                · exact max_eq_right (H0_lt_Hhat_of_mem_Ioo hν hp
                    ⟨lt_of_not_ge h3, lt_of_le_of_ne hm.2 h4⟩ hrp).le
      · rw [MFun_eq_of_outside hν hp hr hm, if_neg]
        intro h; exact hm ⟨hrX_mem.1.trans h.1, h.2⟩
    have hcont_lt : ContinuousOn (fun r => MFun r p ν) (Set.Ici 0) := by
      intro r hr
      by_cases h1 : r < rX
      · have hc : ContinuousWithinAt (fun s => H0 s p ν) (Set.Ici 0) r :=
          ((continuousOn_H0_Ico hp (ν := ν)) r ⟨hr, h1.trans (hrX_mem.2.trans_lt hrm_lt)⟩).mono_of_mem_nhdsWithin (by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (h1.trans (hrX_mem.2.trans_lt hrm_lt)))] with s hs1 hs2
            exact ⟨hs1, hs2⟩)
        refine hc.congr_of_eventuallyEq ?_ (by rw [hM_lt r hr, if_neg (by intro h; linarith [h.1])])
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h1)] with s hs1 hs2
        rw [hM_lt s hs1, if_neg (by intro h; linarith [h.1])]
      · by_cases h2 : r = rX
        · rw [h2]
          have hL : ContinuousWithinAt (fun s => MFun s p ν) (Set.Icc 0 rX) rX :=
            ((continuousOn_H0_Ico hp (ν := ν)).mono (fun s (hs : s ∈ Set.Icc 0 rX) => ⟨hs.1, hs.2.trans_lt (hrX_mem.2.trans_lt hrm_lt)⟩)
              rX ⟨hrX_pos.le, le_rfl⟩).congr
              (fun s hs => by
                rw [hM_lt s hs.1]; split_ifs with hm
                · have : s = rX := le_antisymm hs.2 hm.1
                  subst this; exact hrX_eq.symm
                · rfl)
              (by rw [hM_lt rX hrX_pos.le, if_pos ⟨le_rfl, hrX_mem.2.trans (rMinus_lt_rPlus hp).le⟩, hrX_eq])
          have hR : ContinuousWithinAt (fun s => MFun s p ν) (Set.Icc rX (rPlus p)) rX :=
            ((continuousOn_Hhat hp (ν := ν)).mono (fun s (hs : s ∈ Set.Icc rX (rPlus p)) => ⟨hrX_mem.1.trans hs.1, hs.2⟩)
              rX ⟨le_rfl, hrX_mem.2.trans (rMinus_lt_rPlus hp).le⟩).congr
              (fun s hs => by rw [hM_lt s (hrX_pos.le.trans hs.1), if_pos hs])
              (by rw [hM_lt rX hrX_pos.le, if_pos ⟨le_rfl, hrX_mem.2.trans (rMinus_lt_rPlus hp).le⟩])
          have hev : ∀ᶠ s in 𝓝[Set.Ici 0] rX, s ∈ Set.Icc 0 rX ∪ Set.Icc rX (rPlus p) := by
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (hrX_mem.2.trans_lt (rMinus_lt_rPlus hp)))] with s hs1 hs2
            by_cases ha : s ≤ rX
            · exact Or.inl ⟨hs1, ha⟩
            · exact Or.inr ⟨le_of_not_ge ha, hs2.le⟩
          exact (hL.union hR).mono_of_mem_nhdsWithin hev
        · by_cases h3 : r < rPlus p
          · have hgt : rX < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
            have hcont_at : ContinuousAt (fun s => Hhat s p ν) r := by
              have hc := (continuousOn_Hhat hp (ν := ν)).continuousWithinAt ⟨hrX_mem.1.trans hgt.le, h3.le⟩
              exact hc.continuousAt (Icc_mem_nhds (hrX_mem.1.trans_lt hgt) h3)
            refine hcont_at.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [hM_lt r hr, if_pos ⟨hgt.le, h3.le⟩])
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hgt h3)] with s hs1 hs2
            rw [hM_lt s hs1, if_pos ⟨hs2.1.le, hs2.2.le⟩]
          · by_cases h4 : r = rPlus p
            · subst h4
              have hL : ContinuousWithinAt (fun s => MFun s p ν) (Set.Icc rX (rPlus p)) (rPlus p) :=
                ((continuousOn_Hhat hp (ν := ν)).mono (fun s (hs : s ∈ Set.Icc rX (rPlus p)) => ⟨hrX_mem.1.trans hs.1, hs.2⟩)
                  (rPlus p) ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩).congr
                  (fun s hs => by rw [hM_lt s (hrX_pos.le.trans hs.1), if_pos hs])
                  (by rw [hM_lt _ hrp_pos.le, if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩])
              have hR : ContinuousWithinAt (fun s => MFun s p ν) (Set.Ici (rPlus p)) (rPlus p) :=
                ((continuousOn_H0_Ioi hp (ν := ν)).mono (fun s (hs : s ∈ Set.Ici (rPlus p)) => hsq_lt.trans_le hs)
                  (rPlus p) (Set.mem_Ici.mpr le_rfl)).congr
                  (fun s hs => by
                    rw [hM_lt s (hrp_pos.le.trans hs)]; split_ifs with hm
                    · have : s = rPlus p := le_antisymm hm.2 hs
                      subst this; exact (Hhat_eq_H0_at_rPlus hp).symm
                    · rfl)
                  (by rw [hM_lt _ hrp_pos.le, if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩, (Hhat_eq_H0_at_rPlus hp).symm])
              have hev : ∀ᶠ s in 𝓝[Set.Ici 0] (rPlus p), s ∈ Set.Icc rX (rPlus p) ∪ Set.Ici (rPlus p) := by
                filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (hrX_mem.2.trans_lt (rMinus_lt_rPlus hp)))] with s hs
                by_cases ha : s ≤ rPlus p
                · exact Or.inl ⟨hs.le, ha⟩
                · exact Or.inr (le_of_not_ge ha)
              exact (hL.union hR).mono_of_mem_nhdsWithin hev
            · have hgt : rPlus p < r := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
              have hc : ContinuousWithinAt (fun s => H0 s p ν) (Set.Ici 0) r :=
                ((continuousOn_H0_Ioi hp (ν := ν)) r (hsq_lt.trans hgt)).mono_of_mem_nhdsWithin (by
                  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hgt)] with s hs
                  exact hsq_lt.trans hs)
              refine hc.congr_of_eventuallyEq ?_ (by rw [hM_lt r hr, if_neg (by intro h; linarith [h.2])])
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hgt)] with s hs1 hs2
              rw [hM_lt s hs1, if_neg (by intro h; linarith [h.2])]
    have hc1_lt : ContDiffOn ℝ 1 (fun r => MFun r p ν) (Set.Ioi 0 \ {rX}) := by
      have hopen : IsOpen (Set.Ioi (0 : ℝ) \ {rX}) := isOpen_Ioi.sdiff isClosed_singleton
      let df : ℝ → ℝ := fun r =>
        if r ∈ Set.Icc rX (rPlus p) then
          1 - 4 * ν * p * xPlus r p / denG (xPlus r p) r p
        else
          1 - ν / Real.sqrt r + 2 * ν * p / (Real.sqrt r * (r - p ^ 2))
      apply contDiffOn_one_of_hasDerivAt hopen (df := df)
      · rintro r ⟨hr, hrneX⟩
        have hrneX' : r ≠ rX := hrneX
        by_cases h1 : r < rX
        · have heq : (fun s => MFun s p ν) =ᶠ[𝓝 r] (fun s => H0 s p ν) := by
            filter_upwards [Ioo_mem_nhds hr h1] with s hs
            rw [hM_lt s hs.1.le, if_neg (by intro h; linarith [h.1, hs.2])]
          have hd := (hasDerivAt_H0_r hp hr (h1.trans (hrX_mem.2.trans_lt hrm_lt)).ne (ν := ν)).congr_of_eventuallyEq heq
          dsimp only [df]; rw [if_neg (show r ∉ Set.Icc rX (rPlus p) by intro h; linarith [h.1])]
          exact hd
        · have hgt : rX < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hrneX')
          by_cases h3 : r < rPlus p
          · have hArB : 0 < coeffA p * r - coeffB p := by
              have hA := coeffA_pos hp
              nlinarith [coeffB_le_coeffA_rMin hp, hrX_mem.1.trans_lt hgt]
            have heq : (fun s => MFun s p ν) =ᶠ[𝓝 r] (fun s => Hhat s p ν) := by
              filter_upwards [Ioo_mem_nhds hgt h3] with s hs
              rw [hM_lt s (hrX_pos.le.trans hs.1.le), if_pos ⟨hs.1.le, hs.2.le⟩]
            have hd := (hasDerivAt_Hhat_r hp hr.le ⟨hrX_mem.1.trans hgt.le, h3.le⟩ hArB (ν := ν)).congr_of_eventuallyEq heq
            dsimp only [df]; rw [if_pos ⟨hgt.le, h3.le⟩]; exact hd
          · by_cases h4 : r = rPlus p
            · subst h4
              have hdeq : 1 - 4 * ν * p * xPlus (rPlus p) p / denG (xPlus (rPlus p) p) (rPlus p) p =
                  1 - ν / Real.sqrt (rPlus p) + 2 * ν * p / (Real.sqrt (rPlus p) * (rPlus p - p ^ 2)) :=
                deriv_Hhat_eq_H0_at_tangency hp hrp_pos hsq_lt.ne' hArB_rp.le (xPlus_eq_sqrt_rPlus hp)
              have hd_L : HasDerivWithinAt (fun s => MFun s p ν) (df (rPlus p)) (Set.Iic (rPlus p)) (rPlus p) := by
                rw [show df (rPlus p) = 1 - 4 * ν * p * xPlus (rPlus p) p / denG (xPlus (rPlus p) p) (rPlus p) p by
                  dsimp [df]; rw [if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩]]
                refine hd_Hh_rp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hM_lt _ hrp_pos.le, if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩])
                filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (hrX_mem.2.trans_lt (rMinus_lt_rPlus hp)))] with s hs1 hs2
                rw [hM_lt s (hrX_pos.le.trans hs2.le), if_pos ⟨hs2.le, hs1⟩]
              have hd_R : HasDerivWithinAt (fun s => MFun s p ν) (df (rPlus p)) (Set.Ici (rPlus p)) (rPlus p) := by
                rw [show df (rPlus p) = 1 - ν / Real.sqrt (rPlus p) + 2 * ν * p / (Real.sqrt (rPlus p) * (rPlus p - p ^ 2)) by
                  dsimp [df]; rw [if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩]; exact hdeq]
                refine hd_H0_rp.hasDerivWithinAt.congr_of_eventuallyEq ?_
                  (by rw [hM_lt _ hrp_pos.le, if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩, (Hhat_eq_H0_at_rPlus hp).symm])
                filter_upwards [self_mem_nhdsWithin] with s hs
                rw [hM_lt s (hrp_pos.le.trans hs)]; split_ifs with hm
                · have : s = rPlus p := le_antisymm hm.2 hs
                  subst this; exact (Hhat_eq_H0_at_rPlus hp).symm
                · rfl
              have hu := hd_L.union hd_R; rw [Set.Iic_union_Ici] at hu; exact hasDerivWithinAt_univ.mp hu
            · have hgt' : rPlus p < r := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
              have heq : (fun s => MFun s p ν) =ᶠ[𝓝 r] (fun s => H0 s p ν) := by
                filter_upwards [lt_mem_nhds hgt'] with s hs
                rw [hM_lt s (hrp_pos.le.trans hs.le), if_neg (by intro h; linarith [h.2])]
              have hd := (hasDerivAt_H0_r hp hr (hsq_lt.trans hgt').ne' (ν := ν)).congr_of_eventuallyEq heq
              dsimp only [df]; rw [if_neg (show r ∉ Set.Icc rX (rPlus p) by intro h; linarith [h.2])]; exact hd
      · rintro r ⟨hr, hrneX⟩
        have hrneX' : r ≠ rX := hrneX
        have hc_H0d : ∀ s ∈ Set.Ioi (0 : ℝ), s ≠ p ^ 2 →
            ContinuousAt (fun t => 1 - ν / Real.sqrt t + 2 * ν * p / (Real.sqrt t * (t - p ^ 2))) s := by
          intro s hs hne
          have hsr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
          have hsp : s - p ^ 2 ≠ 0 := sub_ne_zero.mpr hne
          exact (continuousAt_const.sub (continuousAt_const.div continuousAt_id.sqrt hsr)).add
            (continuousAt_const.div (continuousAt_id.sqrt.mul (continuousAt_id.sub continuousAt_const))
              (mul_ne_zero hsr hsp))
        by_cases h1 : r < rX
        · refine (hc_H0d r hr (h1.trans (hrX_mem.2.trans_lt hrm_lt)).ne).continuousWithinAt.congr_of_eventuallyEq ?_
            (by dsimp [df]; rw [if_neg (by intro h; linarith [h.1])])
          filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h1)] with s hs
          dsimp [df]; rw [if_neg (by intro h; linarith [h.1])]
        · have hgt : rX < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hrneX')
          by_cases h3 : r < rPlus p
          · have hc_at : ContinuousAt (fun s => 1 - 4 * ν * p * xPlus s p / denG (xPlus s p) s p) r :=
              ((continuousOn_Hhat_deriv hp (ν := ν)).continuousWithinAt ⟨hrX_mem.1.trans hgt.le, h3.le⟩).continuousAt
                (Icc_mem_nhds (hrX_mem.1.trans_lt hgt) h3)
            refine hc_at.continuousWithinAt.congr_of_eventuallyEq ?_
              (by dsimp [df]; rw [if_pos ⟨hgt.le, h3.le⟩])
            filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt h3)] with s hs
            dsimp [df]; rw [if_pos ⟨hs.1.le, hs.2.le⟩]
          · by_cases h4 : r = rPlus p
            · subst h4
              have hdeq : 1 - 4 * ν * p * xPlus (rPlus p) p / denG (xPlus (rPlus p) p) (rPlus p) p =
                  1 - ν / Real.sqrt (rPlus p) + 2 * ν * p / (Real.sqrt (rPlus p) * (rPlus p - p ^ 2)) :=
                deriv_Hhat_eq_H0_at_tangency hp hrp_pos hsq_lt.ne' hArB_rp.le (xPlus_eq_sqrt_rPlus hp)
              have hL : ContinuousWithinAt df (Set.Icc rX (rPlus p)) (rPlus p) :=
                ((continuousOn_Hhat_deriv hp (ν := ν)).mono (fun s (hs : s ∈ Set.Icc rX (rPlus p)) => ⟨hrX_mem.1.trans hs.1, hs.2⟩)
                  (rPlus p) ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩).congr
                  (fun s hs => by dsimp [df]; rw [if_pos hs])
                  (by dsimp [df]; rw [if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩])
              have hR : ContinuousWithinAt df (Set.Ici (rPlus p)) (rPlus p) :=
                (hc_H0d _ hrp_pos hsq_lt.ne').continuousWithinAt.congr_of_eventuallyEq
                  (by filter_upwards [self_mem_nhdsWithin] with s hs
                      dsimp [df]; split_ifs with hm
                      · have : s = rPlus p := le_antisymm hm.2 hs
                        subst this; exact hdeq
                      · rfl)
                  (by dsimp [df]; rw [if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩]; exact hdeq)
              have hev : ∀ᶠ s in 𝓝[Set.Ioi 0 \ {rX}] (rPlus p), s ∈ Set.Icc rX (rPlus p) ∪ Set.Ici (rPlus p) := by
                filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (hrX_mem.2.trans_lt (rMinus_lt_rPlus hp)))] with s hs
                by_cases ha : s ≤ rPlus p
                · exact Or.inl ⟨hs.le, ha⟩
                · exact Or.inr (le_of_not_ge ha)
              exact (hL.union hR).mono_of_mem_nhdsWithin hev
            · have hgt' : rPlus p < r := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
              refine (hc_H0d r hr (hsq_lt.trans hgt').ne').continuousWithinAt.congr_of_eventuallyEq ?_
                (by dsimp [df]; rw [if_neg (by intro h; linarith [h.2])])
              filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hgt')] with s hs
              dsimp [df]; rw [if_neg (by intro h; linarith [h.2])]
    refine ⟨hle_min, hmono, rX, ⟨hrX_mem, hrX_eq, hrX_pos, hM_lt, hcont_lt, hc1_lt⟩, ?_⟩
    rintro r' ⟨hr', heq', _⟩
    exact hrX_uniq r' ⟨hr', heq'⟩




/-! ### Part 3: Section 3.3 global min in `r`, Lemma 3.4, and Lemma 3.5 -/

namespace Part3

noncomputable def Gp (p z : ℝ) : ℝ := p / z + 2 * p ^ 2 / (z * (p ^ 2 - z ^ 2))

private lemma hasDerivAt_Gp {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (hne : z ^ 2 ≠ p ^ 2) :
    HasDerivAt (Gp p)
      (-p * (z ^ 2 - rMinus p) * (z ^ 2 - rPlus p) / (z ^ 2 * (p ^ 2 - z ^ 2) ^ 2)) z := by
  have hd1 : HasDerivAt (fun t : ℝ => p / t) (-p / z ^ 2) z := by
    have h := ((hasDerivAt_inv hz.ne').const_mul p).congr_deriv (by rw [mul_neg, ← div_eq_mul_inv, ← neg_div])
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => div_eq_mul_inv p t)
  have hd_den : HasDerivAt (fun t : ℝ => t * (p ^ 2 - t ^ 2)) (p ^ 2 - 3 * z ^ 2) z :=
    ((hasDerivAt_id z).mul ((hasDerivAt_const z (p ^ 2)).sub (hasDerivAt_pow 2 z))).congr_deriv (by dsimp; ring)
  have hden_ne : z * (p ^ 2 - z ^ 2) ≠ 0 := mul_ne_zero hz.ne' (sub_ne_zero.mpr hne.symm)
  have hd2 : HasDerivAt (fun t : ℝ => 2 * p ^ 2 / (t * (p ^ 2 - t ^ 2)))
      (-(2 * p ^ 2 * (p ^ 2 - 3 * z ^ 2)) / (z * (p ^ 2 - z ^ 2)) ^ 2) z :=
    ((hasDerivAt_const z (2 * p ^ 2)).div hd_den hden_ne).congr_deriv (by ring)
  refine (hd1.add hd2).congr_deriv ?_
  have hsum : rMinus p + rPlus p = 2 * (p ^ 2 + 3 * p) := by
    rw [rMinus_eq hp, rPlus_eq hp]; ring
  have hprod : rMinus p * rPlus p = p ^ 4 + 2 * p ^ 3 := by
    rw [rMinus_eq hp, rPlus_eq hp]
    have hsq : Real.sqrt (9 + 4 * p) ^ 2 = 9 + 4 * p := Real.sq_sqrt (by linarith)
    linear_combination -(p ^ 2) * hsq
  have hfac : (z ^ 2 - rMinus p) * (z ^ 2 - rPlus p) =
      z ^ 4 - 2 * z ^ 2 * (p ^ 2 + 3 * p) + (p ^ 4 + 2 * p ^ 3) := by
    linear_combination -z ^ 2 * hsum + hprod
  have hz0 := hz.ne'; have hpz0 : p ^ 2 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hz0, hpz0]
  have hfac' : -((z ^ 2 - rMinus p) * (z ^ 2 - rPlus p)) =
      -(p ^ 2 - z ^ 2) ^ 2 + -(p * 2 * (p ^ 2 - z ^ 2 * 3)) := by rw [hfac]; ring
  linarith only [hfac']

private lemma Gp_eq_FpDeriv_at_rMinus {p : ℝ} (hp : 0 < p) :
    Gp p (Real.sqrt (rMinus p)) = FpDeriv p (Real.sqrt (rMinus p)) := by
  unfold Gp FpDeriv
  set r := rMinus p
  have hr_pos : 0 < r := rMinus_pos hp
  have hz_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hz2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hpr : p ^ 2 - r ≠ 0 := sub_ne_zero.mpr (rMinus_lt_sq hp).ne'
  rw [hz2]
  field_simp [hz_pos.ne', hpr]
  have hq : coeffA p * r - coeffB p - (r - p) ^ 2 = 0 := by
    rw [quad_ArB hp r]; ring
  have hiden : p * (p ^ 2 - r) ^ 2 + 2 * p ^ 2 * (p ^ 2 - r) - 4 * p ^ 2 * r =
      -p * (coeffA p * r - coeffB p - (r - p) ^ 2) := by
    unfold coeffA coeffB; ring
  have hiden2 : p * (p ^ 2 - r) ^ 2 + 2 * p ^ 2 * (p ^ 2 - r) - 4 * p ^ 2 * r = 0 := by
    rw [hiden, hq, mul_zero]
  rw [hz2]
  have h0 : p * ((p ^ 2 - r) * (p ^ 2 - r + p * 2) - p * r * 4) = 0 := by
    calc p * ((p ^ 2 - r) * (p ^ 2 - r + p * 2) - p * r * 4)
        = p * (p ^ 2 - r) ^ 2 + 2 * p ^ 2 * (p ^ 2 - r) - 4 * p ^ 2 * r := by ring
      _ = 0 := hiden2
  have h1 : (p ^ 2 - r) * (p ^ 2 - r + p * 2) - p * r * 4 = 0 := (mul_eq_zero.mp h0).resolve_left hp.ne'
  linarith only [h1]

private lemma Gp_eq_FpDeriv_at_rPlus {p : ℝ} (hp : 0 < p) :
    Gp p (Real.sqrt (rPlus p)) = FpDeriv p (Real.sqrt (rPlus p)) := by
  unfold Gp FpDeriv
  set r := rPlus p
  have hr_pos : 0 < r := (sq_pos_of_pos hp).trans (sq_lt_rPlus hp)
  have hz_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hz2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hpr : p ^ 2 - r ≠ 0 := sub_ne_zero.mpr (sq_lt_rPlus hp).ne
  rw [hz2]
  field_simp [hz_pos.ne', hpr]
  have hq : coeffA p * r - coeffB p - (r - p) ^ 2 = 0 := by
    rw [quad_ArB hp r]; ring
  have hiden : p * (p ^ 2 - r) ^ 2 + 2 * p ^ 2 * (p ^ 2 - r) - 4 * p ^ 2 * r =
      -p * (coeffA p * r - coeffB p - (r - p) ^ 2) := by
    unfold coeffA coeffB; ring
  have hiden2 : p * (p ^ 2 - r) ^ 2 + 2 * p ^ 2 * (p ^ 2 - r) - 4 * p ^ 2 * r = 0 := by
    rw [hiden, hq, mul_zero]
  rw [hz2]
  have h0 : p * ((p ^ 2 - r) * (p ^ 2 - r + p * 2) - p * r * 4) = 0 := by
    calc p * ((p ^ 2 - r) * (p ^ 2 - r + p * 2) - p * r * 4)
        = p * (p ^ 2 - r) ^ 2 + 2 * p ^ 2 * (p ^ 2 - r) - 4 * p ^ 2 * r := by ring
      _ = 0 := hiden2
  have h1 : (p ^ 2 - r) * (p ^ 2 - r + p * 2) - p * r * 4 = 0 := (mul_eq_zero.mp h0).resolve_left hp.ne'
  linarith only [h1]

private lemma FpDeriv_rPlus_lt_one {p : ℝ} (hp : 0 < p) :
    FpDeriv p (Real.sqrt (rPlus p)) < 1 := by
  rw [← Gp_eq_FpDeriv_at_rPlus hp]; unfold Gp
  have hr_gt : p ^ 2 < rPlus p := sq_lt_rPlus hp
  have hr_pos : 0 < rPlus p := (sq_pos_of_pos hp).trans hr_gt
  have hz_pos : 0 < Real.sqrt (rPlus p) := Real.sqrt_pos.mpr hr_pos
  have hz_gt : p < Real.sqrt (rPlus p) := (Real.lt_sqrt hp.le).mpr hr_gt
  have hz2 : Real.sqrt (rPlus p) ^ 2 = rPlus p := Real.sq_sqrt hr_pos.le
  have hneg : 2 * p ^ 2 / (Real.sqrt (rPlus p) * (p ^ 2 - Real.sqrt (rPlus p) ^ 2)) < 0 :=
    div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hz_pos (by linarith))
  have hlt1 : p / Real.sqrt (rPlus p) < 1 := (div_lt_one hz_pos).mpr hz_gt
  linarith

private lemma one_lt_FpDeriv_rMinus {p : ℝ} (hp : 0 < p) :
    1 < FpDeriv p (Real.sqrt (rMinus p)) := by
  rw [← Gp_eq_FpDeriv_at_rMinus hp]; unfold Gp
  have hr_pos : 0 < rMinus p := rMinus_pos hp
  have hr_lt : rMinus p < p ^ 2 := rMinus_lt_sq hp
  have hz_pos : 0 < Real.sqrt (rMinus p) := Real.sqrt_pos.mpr hr_pos
  have hz_lt : Real.sqrt (rMinus p) < p := (Real.sqrt_lt' hp).mpr hr_lt
  have hz2 : Real.sqrt (rMinus p) ^ 2 = rMinus p := Real.sq_sqrt hr_pos.le
  have hpos : 0 < 2 * p ^ 2 / (Real.sqrt (rMinus p) * (p ^ 2 - Real.sqrt (rMinus p) ^ 2)) :=
    div_pos (by positivity) (mul_pos hz_pos (by linarith))
  have hgt1 : 1 < p / Real.sqrt (rMinus p) := (one_lt_div hz_pos).mpr hz_lt
  linarith

private lemma FpDeriv_pos {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (hne : r ≠ p ^ 2) :
    0 < FpDeriv p (Real.sqrt r) := by
  unfold FpDeriv
  rw [Real.sq_sqrt hr.le]
  exact div_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hr)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))

private lemma deriv_H0_eq_Gp {ν p r : ℝ} (hν : ν ≠ 0) (hp : 0 < p) (hr : 0 < r) (hne : r ≠ p ^ 2) :
    deriv (fun t => H0 t p ν) r = (ν / p) * (p / ν - Gp p (Real.sqrt r)) := by
  rw [(hasDerivAt_H0_r hp hr hne (ν := ν)).deriv]
  unfold Gp
  have hz_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hz2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  rw [hz2]
  have hpr : p ^ 2 - r ≠ 0 := sub_ne_zero.mpr hne.symm
  have hrp : r - p ^ 2 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hp.ne', hz_pos.ne', hpr, hrp, hν]; ring

private lemma Gp_strictAnti_left {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (Gp p) (Set.Ioc 0 (Real.sqrt (rMinus p))) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro z hz
    have hlt : z < p := hz.2.trans_lt ((Real.sqrt_lt' hp).mpr (rMinus_lt_sq hp))
    have hne : z ^ 2 ≠ p ^ 2 := by nlinarith [hz.1]
    exact (hasDerivAt_Gp hp hz.1 hne).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioc] at hz
    have hz_lt_rm : z ^ 2 < rMinus p := by
      have hms := mul_self_lt_mul_self hz.1.le hz.2
      rw [Real.mul_self_sqrt (rMinus_pos hp).le, ← sq] at hms; exact hms
    have hz_lt_p : z ^ 2 < p ^ 2 := hz_lt_rm.trans (rMinus_lt_sq hp)
    have hz_lt_rp : z ^ 2 < rPlus p := hz_lt_p.trans (sq_lt_rPlus hp)
    rw [(hasDerivAt_Gp hp hz.1 hz_lt_p.ne).deriv]
    apply div_neg_of_neg_of_pos _ (mul_pos (sq_pos_of_pos hz.1) (sq_pos_of_ne_zero (by linarith)))
    have h1 : 0 < -p * (z ^ 2 - rMinus p) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_neg_of_pos_of_neg h1 (by linarith)

private lemma Gp_strictMono_midL {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (Gp p) (Set.Ico (Real.sqrt (rMinus p)) p) := by
  have hzrm_pos : 0 < Real.sqrt (rMinus p) := Real.sqrt_pos.mpr (rMinus_pos hp)
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro z hz
    have hpos : 0 < z := hzrm_pos.trans_le hz.1
    have hne : z ^ 2 ≠ p ^ 2 := by nlinarith [hz.2]
    exact (hasDerivAt_Gp hp hpos hne).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ico] at hz
    have hpos : 0 < z := hzrm_pos.trans hz.1
    have hz_gt_rm : rMinus p < z ^ 2 := by
      have hms := mul_self_lt_mul_self hzrm_pos.le hz.1
      rw [Real.mul_self_sqrt (rMinus_pos hp).le, ← sq] at hms; exact hms
    have hz_lt_p : z ^ 2 < p ^ 2 := by nlinarith [hz.2]
    have hz_lt_rp : z ^ 2 < rPlus p := hz_lt_p.trans (sq_lt_rPlus hp)
    rw [(hasDerivAt_Gp hp hpos hz_lt_p.ne).deriv]
    apply div_pos _ (mul_pos (sq_pos_of_pos hpos) (sq_pos_of_ne_zero (by linarith)))
    have h1 : -p * (z ^ 2 - rMinus p) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg h1 (by linarith)

private lemma Gp_strictMono_midR {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (Gp p) (Set.Ioc p (Real.sqrt (rPlus p))) := by
  have hrp_pos : 0 < rPlus p := (sq_pos_of_pos hp).trans (sq_lt_rPlus hp)
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro z hz
    have hpos : 0 < z := hp.trans hz.1
    have hne : z ^ 2 ≠ p ^ 2 := by nlinarith [hz.1]
    exact (hasDerivAt_Gp hp hpos hne).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioc] at hz
    have hpos : 0 < z := hp.trans hz.1
    have hz_gt_p : p ^ 2 < z ^ 2 := by nlinarith [hz.1]
    have hz_gt_rm : rMinus p < z ^ 2 := (rMinus_lt_sq hp).trans hz_gt_p
    have hz_lt_rp : z ^ 2 < rPlus p := by
      have hms := mul_self_lt_mul_self hpos.le hz.2
      rw [Real.mul_self_sqrt hrp_pos.le, ← sq] at hms; exact hms
    rw [(hasDerivAt_Gp hp hpos hz_gt_p.ne').deriv]
    apply div_pos _ (mul_pos (sq_pos_of_pos hpos) (sq_pos_of_ne_zero (by linarith)))
    have h1 : -p * (z ^ 2 - rMinus p) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg h1 (by linarith)

private lemma Gp_strictAnti_right {p : ℝ} (hp : 0 < p) :
    StrictAntiOn (Gp p) (Set.Ici (Real.sqrt (rPlus p))) := by
  have hrp_pos : 0 < rPlus p := (sq_pos_of_pos hp).trans (sq_lt_rPlus hp)
  have hzrp_gt : p < Real.sqrt (rPlus p) := (Real.lt_sqrt hp.le).mpr (sq_lt_rPlus hp)
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro z hz
    have hpos : 0 < z := (hp.trans hzrp_gt).trans_le hz
    have hne : z ^ 2 ≠ p ^ 2 := by nlinarith [hzrp_gt.trans_le hz]
    exact (hasDerivAt_Gp hp hpos hne).continuousAt.continuousWithinAt
  · intro z hz
    have hz' : Real.sqrt (rPlus p) < z := by simpa [interior_Ici] using hz
    have hpos : 0 < z := (hp.trans hzrp_gt).trans hz'
    have hz_gt_rp : rPlus p < z ^ 2 := by
      have hms := mul_self_lt_mul_self (Real.sqrt_nonneg _) hz'
      rw [Real.mul_self_sqrt hrp_pos.le, ← sq] at hms; exact hms
    have hz_gt_p : p ^ 2 < z ^ 2 := (sq_lt_rPlus hp).trans hz_gt_rp
    have hz_gt_rm : rMinus p < z ^ 2 := (rMinus_lt_sq hp).trans hz_gt_p
    rw [(hasDerivAt_Gp hp hpos hz_gt_p.ne').deriv]
    apply div_neg_of_neg_of_pos _ (mul_pos (sq_pos_of_pos hpos) (sq_pos_of_ne_zero (by linarith)))
    have h1 : -p * (z ^ 2 - rMinus p) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    exact mul_neg_of_neg_of_pos h1 (by linarith)

private lemma Gp_lt_div {p z : ℝ} (hp : 0 < p) (hz : p < z) :
    Gp p z < p / z := by
  unfold Gp
  have hneg : 2 * p ^ 2 / (z * (p ^ 2 - z ^ 2)) < 0 :=
    div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (hp.trans hz) (by nlinarith))
  linarith

private lemma Gp_tendsto_zero_right {p : ℝ} (hp : 0 < p) :
    Tendsto (Gp p) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_inv_nhdsGT_zero.const_mul_atTop hp))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hp)] with z hz1 hz2
  unfold Gp
  have hpos : 0 ≤ 2 * p ^ 2 / (z * (p ^ 2 - z ^ 2)) :=
    div_nonneg (by positivity) (mul_nonneg hz1.le (sub_nonneg.mpr (by
      have h1 : 0 < z := hz1
      nlinarith only [h1, hz2])))
  show p * z⁻¹ ≤ _; rw [← div_eq_mul_inv]; linarith

private lemma Gp_tendsto_p_left {p : ℝ} (hp : 0 < p) :
    Tendsto (Gp p) (𝓝[<] p) atTop := by
  have hlim : Tendsto (fun z : ℝ => 2 * p ^ 2 / (z * (p ^ 2 - z ^ 2))) (𝓝[<] p) atTop := by
    have hden_pos : ∀ᶠ z in 𝓝[<] p, 0 < z * (p ^ 2 - z ^ 2) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hp)] with z hz1 hz2
      exact mul_pos hz2 (sub_pos.mpr (by
        have h1 : z < p := hz1
        exact (sq_lt_sq' (by linarith only [hz2, hp]) h1).le |> fun _ => by nlinarith only [h1, hz2]))
    have hden_lim : Tendsto (fun z : ℝ => z * (p ^ 2 - z ^ 2)) (𝓝[<] p) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ => z * (p ^ 2 - z ^ 2)) := by fun_prop
      simpa using (hc.tendsto p).mono_left nhdsWithin_le_nhds
    exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim hden_pos)).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hp)] with z hz1 hz2
  unfold Gp
  linarith [div_pos hp hz2]

private lemma Gp_tendsto_p_right {p : ℝ} (hp : 0 < p) :
    Tendsto (Gp p) (𝓝[>] p) atBot := by
  have hden_neg : ∀ᶠ z in 𝓝[>] p, 0 < z * (z ^ 2 - p ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_pos (hp.trans hz) (sub_pos.mpr (by
      have h1 : p < z := hz
      have hsub : 0 < z - p := sub_pos.mpr h1
      have hadd : 0 < z + p := by linarith only [hp, h1]
      calc p ^ 2 < p ^ 2 + (z - p) * (z + p) := by linarith only [mul_pos hsub hadd]
        _ = z ^ 2 := by ring))
  have hden_lim : Tendsto (fun z : ℝ => z * (z ^ 2 - p ^ 2)) (𝓝[>] p) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => z * (z ^ 2 - p ^ 2)) := by fun_prop
    simpa using (hc.tendsto p).mono_left nhdsWithin_le_nhds
  have hinv := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim hden_neg)).const_mul_atTop (by positivity : 0 < 2 * p ^ 2)
  have hneg := tendsto_neg_atTop_atBot.comp hinv
  have hlim : Tendsto (fun z : ℝ => 1 - 2 * p ^ 2 / (z * (z ^ 2 - p ^ 2))) (𝓝[>] p) atBot := by
    refine (tendsto_atBot_add_const_left _ (1 : ℝ) hneg).congr fun z => ?_
    dsimp [Function.comp]; rw [div_eq_mul_inv]; ring
  refine tendsto_atBot_mono' _ ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with z hz
  unfold Gp
  have h1 : p / z ≤ 1 := (div_le_one (hp.trans hz)).mpr hz.le
  have h2 : 2 * p ^ 2 / (z * (p ^ 2 - z ^ 2)) = -(2 * p ^ 2 / (z * (z ^ 2 - p ^ 2))) := by
    have : z * (p ^ 2 - z ^ 2) = -(z * (z ^ 2 - p ^ 2)) := by ring
    rw [this, div_neg]
  linarith

private lemma Gp_tendsto_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (Gp p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => p / z) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul p
  have h2 : Tendsto (fun z : ℝ => 2 * p ^ 2 / (z * (p ^ 2 - z ^ 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have hinv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using hinv.const_mul (2 * p ^ 2))
    filter_upwards [eventually_ge_atTop (max (p + 1) 2)] with z hz
    have hzp : p + 1 ≤ z := (le_max_left _ _).trans hz
    have hz2 : 2 ≤ z := (le_max_right _ _).trans hz
    have hden_ge : z ≤ |z * (p ^ 2 - z ^ 2)| := by
      have hzpos : 0 < z := by linarith
      rw [abs_mul, abs_of_pos hzpos]
      have hge1 : 1 ≤ |p ^ 2 - z ^ 2| := by
        rw [abs_of_neg (by nlinarith)]; nlinarith
      nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * p ^ 2)]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
  change Tendsto (fun z : ℝ => p / z + 2 * p ^ 2 / (z * (p ^ 2 - z ^ 2))) atTop (𝓝 0)
  simpa only [add_zero] using h1.add h2

private lemma H0_global_min {ν p : ℝ} (hν : 0 < ν) (hp : 0 < p) :
    ∃ rStar ∈ Set.Ioo 0 (max (ν ^ 2) (rPlus p)),
      IsMinOn (fun r => MFun r p ν) (Set.Ici 0) rStar := by
  have h1 := clause1 ν p hν hp
  obtain ⟨hrm_pos, hrm_lt, hsq_lt, _, _, hd_eq_rp, _, _, _, hge5, hlt5⟩ := h1
  set B := max (ν ^ 2) (rPlus p)
  have hrp_pos : 0 < rPlus p := (sq_pos_of_pos hp).trans hsq_lt
  have hB_pos : 0 < B := lt_of_lt_of_le hrp_pos (le_max_right _ _)
  have hcont : ContinuousOn (fun r => MFun r p ν) (Set.Ici 0) := by
    by_cases hge : Real.sqrt 5 ≤ p
    · exact (hge5 hge).2.1
    · obtain ⟨_, _, rX, ⟨_, _, _, _, hc, _⟩, _⟩ := hlt5 (not_le.mp hge)
      exact hc
  have hM_eq_H0_hi : ∀ r : ℝ, rPlus p ≤ r → MFun r p ν = H0 r p ν := by
    intro r hr
    by_cases hge : Real.sqrt 5 ≤ p
    · rw [(hge5 hge).1 r (hrp_pos.le.trans hr)]
      split_ifs with hm
      · have : r = rPlus p := le_antisymm hm.2 hr
        subst this; exact (Hhat_eq_H0_at_rPlus hp).symm
      · rfl
    · obtain ⟨_, _, rX, ⟨hrX_mem, _, hrX_pos, hMlt, _, _⟩, _⟩ := hlt5 (not_le.mp hge)
      rw [hMlt r (hrp_pos.le.trans hr)]
      split_ifs with hm
      · have : r = rPlus p := le_antisymm hm.2 hr
        subst this; exact (Hhat_eq_H0_at_rPlus hp).symm
      · rfl
  have hH0_mono_hi : StrictMonoOn (fun r => H0 r p ν) (Set.Ici B) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun r hr => (hasDerivAt_H0_r hp (hB_pos.trans_le hr) ((hsq_lt.trans_le (le_max_right _ _)).trans_le hr).ne').continuousAt.continuousWithinAt
    · intro r hr
      have hr' : B < r := by simpa [interior_Ici] using hr
      have hr_gt_rp : p ^ 2 < r := hsq_lt.trans ((le_max_right _ _).trans_lt hr')
      have hr_gt_nu : ν ^ 2 < r := (le_max_left _ _).trans_lt hr'
      rw [deriv_H0_eq_Gp hν.ne' hp (hB_pos.trans hr') hr_gt_rp.ne']
      apply mul_pos (div_pos hν hp)
      have hz_gt_p : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr hr_gt_rp
      have hz_gt_nu : ν < Real.sqrt r := (Real.lt_sqrt hν.le).mpr hr_gt_nu
      have hGp := Gp_lt_div hp hz_gt_p
      have hdiv : p / Real.sqrt r < p / ν := div_lt_div_of_pos_left hp hν hz_gt_nu
      linarith
  have hM_B_deriv_pos : 0 < deriv (fun r => MFun r p ν) B := by
    have hB_ge_rp : rPlus p ≤ B := le_max_right _ _
    have hB_gt_sq : p ^ 2 < B := hsq_lt.trans_le hB_ge_rp
    have hG_lt : Gp p (Real.sqrt B) < p / ν := by
      have hz_gt_p : p < Real.sqrt B := (Real.lt_sqrt hp.le).mpr hB_gt_sq
      have hz_ge_nu : ν ≤ Real.sqrt B := (Real.le_sqrt hν.le hB_pos.le).mpr (le_max_left _ _)
      exact (Gp_lt_div hp hz_gt_p).trans_le (div_le_div_of_nonneg_left hp.le hν hz_ge_nu)
    have hH0_dpos : 0 < deriv (fun r => H0 r p ν) B := by
      rw [deriv_H0_eq_Gp hν.ne' hp hB_pos hB_gt_sq.ne']
      exact mul_pos (div_pos hν hp) (sub_pos.mpr hG_lt)
    by_cases heq : B = rPlus p
    · rw [heq]
      have hdeq : HasDerivAt (fun r => MFun r p ν) (deriv (fun r => H0 r p ν) (rPlus p)) (rPlus p) := by
        have hArB_rp : 0 < coeffA p * rPlus p - coeffB p := by
          rw [ArB_rPlus hp]; exact sq_pos_of_pos (sub_pos.mpr (p_lt_rPlus hp))
        have hL : HasDerivWithinAt (fun r => MFun r p ν) (deriv (fun r => H0 r p ν) (rPlus p))
            (Set.Iic (rPlus p)) (rPlus p) := by
          rw [hd_eq_rp]
          have hd_Hh := hasDerivAt_Hhat_r hp hrp_pos.le ⟨(rMin_le_rMinus hp).trans (rMinus_lt_rPlus hp).le, le_rfl⟩ hArB_rp (ν := ν)
          rw [hd_Hh.deriv]
          by_cases hge : Real.sqrt 5 ≤ p
          · refine hd_Hh.hasDerivWithinAt.congr_of_eventuallyEq ?_
              (by rw [(hge5 hge).1 _ hrp_pos.le, if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩])
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (rMinus_lt_rPlus hp))] with s hs1 hs2
            rw [(hge5 hge).1 s (hrm_pos.le.trans hs2.le), if_pos ⟨hs2.le, hs1⟩]
          · obtain ⟨_, _, rX, ⟨hrX_mem, _, hrX_pos, hMlt, _, _⟩, _⟩ := hlt5 (not_le.mp hge)
            refine hd_Hh.hasDerivWithinAt.congr_of_eventuallyEq ?_
              (by rw [hMlt _ hrp_pos.le, if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩])
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (hrX_mem.2.trans_lt (rMinus_lt_rPlus hp)))] with s hs1 hs2
            rw [hMlt s (hrX_pos.le.trans hs2.le), if_pos ⟨hs2.le, hs1⟩]
        have hR : HasDerivWithinAt (fun r => MFun r p ν) (deriv (fun r => H0 r p ν) (rPlus p))
            (Set.Ici (rPlus p)) (rPlus p) := by
          have hd := hasDerivAt_H0_r hp hrp_pos hsq_lt.ne' (ν := ν)
          rw [hd.deriv]
          refine hd.hasDerivWithinAt.congr (fun s hs => hM_eq_H0_hi s hs) (hM_eq_H0_hi _ le_rfl)
        have hu := hL.union hR; rw [Set.Iic_union_Ici] at hu
        exact hasDerivWithinAt_univ.mp hu
      rw [hdeq.deriv]; rw [heq] at hH0_dpos; exact hH0_dpos
    · have hB_gt_rp : rPlus p < B := lt_of_le_of_ne hB_ge_rp (Ne.symm heq)
      have hheq : (fun r => MFun r p ν) =ᶠ[𝓝 B] (fun r => H0 r p ν) := by
        filter_upwards [lt_mem_nhds hB_gt_rp] with s hs
        exact hM_eq_H0_hi s hs.le
      rwa [hheq.deriv_eq]
  obtain ⟨rStar, hrStar_mem, hrStar_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hB_pos.le) (hcont.mono Set.Icc_subset_Ici_self)
  have hrStar_global : IsMinOn (fun r => MFun r p ν) (Set.Ici 0) rStar := by
    intro r hr
    by_cases hle : r ≤ B
    · exact hrStar_min ⟨hr, hle⟩
    · have h1 := hrStar_min ⟨hB_pos.le, le_rfl⟩
      have h2 : MFun B p ν ≤ MFun r p ν := by
        rw [hM_eq_H0_hi B (le_max_right _ _), hM_eq_H0_hi r ((le_max_right _ _).trans (le_of_not_ge hle))]
        exact (hH0_mono_hi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_not_ge hle)) (lt_of_not_ge hle)).le
      exact h1.trans h2
  have hM0 : MFun 0 p ν = 0 := by
    by_cases hge : Real.sqrt 5 ≤ p
    · rw [(hge5 hge).1 0 le_rfl, if_neg (by intro h; linarith [h.1]), H0_zero_r p ν hp]
    · obtain ⟨_, _, rX, ⟨_, _, hrX_pos, hMlt, _, _⟩, _⟩ := hlt5 (not_le.mp hge)
      rw [hMlt 0 le_rfl, if_neg (by intro h; linarith [h.1]), H0_zero_r p ν hp]
  have hrStar_ne0 : rStar ≠ 0 := by
    intro h0; subst h0
    set r1 := min (min (rMinus p / 2) (ν ^ 2 / 2)) (p ^ 2 / 2)
    have hr1_pos : 0 < r1 := by positivity
    have hr1_lt_rm : r1 < rMinus p := by
      have : r1 ≤ rMinus p / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have hr1_lt_nu : r1 < ν ^ 2 := by
      have : r1 ≤ ν ^ 2 / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hr1_lt_sq : r1 < p ^ 2 := (min_le_right _ _).trans_lt (by linarith [sq_pos_of_pos hp])
    -- Pick smaller r1 if p < √5 so r1 < rX too.
    have hr1_small : ∃ r' > 0, MFun r' p ν < 0 := by
      by_cases hge : Real.sqrt 5 ≤ p
      · refine ⟨r1, hr1_pos, ?_⟩
        rw [(hge5 hge).1 r1 hr1_pos.le, if_neg (by intro h; linarith [h.1])]
        have hsr : Real.sqrt r1 < ν := (Real.sqrt_lt' hν).mpr hr1_lt_nu
        have hlog := hFun_log_nonpos hν hp hr1_pos.le le_rfl
        have hH0_neg : H0 r1 p ν < 0 := by
          unfold H0 hFun
          have h1 : r1 - 2 * ν * Real.sqrt r1 < 0 := by
            have := Real.sq_sqrt hr1_pos.le; nlinarith [Real.sqrt_pos.mpr hr1_pos]
          linarith
        exact hH0_neg
      · obtain ⟨_, _, rX, ⟨_, _, hrX_pos, hMlt, _, _⟩, _⟩ := hlt5 (not_le.mp hge)
        set r2 := min r1 (rX / 2)
        have hr2_pos : 0 < r2 := by positivity
        refine ⟨r2, hr2_pos, ?_⟩
        rw [hMlt r2 hr2_pos.le, if_neg (by intro h; have : r2 ≤ rX / 2 := min_le_right _ _; linarith [h.1])]
        have hr2_nu : r2 < ν ^ 2 := (min_le_left _ _).trans_lt hr1_lt_nu
        have hsr : Real.sqrt r2 < ν := (Real.sqrt_lt' hν).mpr hr2_nu
        have hlog := hFun_log_nonpos hν hp hr2_pos.le le_rfl
        unfold H0 hFun
        have h1 : r2 - 2 * ν * Real.sqrt r2 < 0 := by
          have := Real.sq_sqrt hr2_pos.le; nlinarith [Real.sqrt_pos.mpr hr2_pos]
        linarith
    obtain ⟨r', hr'_pos, hr'_neg⟩ := hr1_small
    have hle : MFun 0 p ν ≤ MFun r' p ν := hrStar_global hr'_pos.le
    rw [hM0] at hle; linarith only [hle, hr'_neg]
  have hrStar_neB : rStar ≠ B := by
    intro hB; subst hB
    have hdiff := (hasDerivAt_iff_tendsto_slope.mp (by
      have hdiff_at : DifferentiableAt ℝ (fun r => MFun r p ν) B := by
        by_cases heq : B = rPlus p
        · rw [heq]
          have hArB_rp : 0 < coeffA p * rPlus p - coeffB p := by
            rw [ArB_rPlus hp]; exact sq_pos_of_pos (sub_pos.mpr (p_lt_rPlus hp))
          have hL : HasDerivWithinAt (fun r => MFun r p ν) (deriv (fun r => H0 r p ν) (rPlus p))
              (Set.Iic (rPlus p)) (rPlus p) := by
            rw [hd_eq_rp]
            have hd_Hh := hasDerivAt_Hhat_r hp hrp_pos.le ⟨(rMin_le_rMinus hp).trans (rMinus_lt_rPlus hp).le, le_rfl⟩ hArB_rp (ν := ν)
            rw [hd_Hh.deriv]
            by_cases hge : Real.sqrt 5 ≤ p
            · refine hd_Hh.hasDerivWithinAt.congr_of_eventuallyEq ?_
                (by rw [(hge5 hge).1 _ hrp_pos.le, if_pos ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩])
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (rMinus_lt_rPlus hp))] with s hs1 hs2
              rw [(hge5 hge).1 s (hrm_pos.le.trans hs2.le), if_pos ⟨hs2.le, hs1⟩]
            · obtain ⟨_, _, rX, ⟨hrX_mem, _, hrX_pos, hMlt, _, _⟩, _⟩ := hlt5 (not_le.mp hge)
              refine hd_Hh.hasDerivWithinAt.congr_of_eventuallyEq ?_
                (by rw [hMlt _ hrp_pos.le, if_pos ⟨hrX_mem.2.trans (rMinus_lt_rPlus hp).le, le_rfl⟩])
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (hrX_mem.2.trans_lt (rMinus_lt_rPlus hp)))] with s hs1 hs2
              rw [hMlt s (hrX_pos.le.trans hs2.le), if_pos ⟨hs2.le, hs1⟩]
          have hR : HasDerivWithinAt (fun r => MFun r p ν) (deriv (fun r => H0 r p ν) (rPlus p))
              (Set.Ici (rPlus p)) (rPlus p) := by
            have hd := hasDerivAt_H0_r hp hrp_pos hsq_lt.ne' (ν := ν)
            rw [hd.deriv]
            exact hd.hasDerivWithinAt.congr (fun s hs => hM_eq_H0_hi s hs) (hM_eq_H0_hi _ le_rfl)
          exact (hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := rPlus p)]; exact hL.union hR)).differentiableAt
        · have hB_gt_rp : rPlus p < B := lt_of_le_of_ne (le_max_right _ _) (Ne.symm heq)
          have hheq : (fun r => MFun r p ν) =ᶠ[𝓝 B] (fun r => H0 r p ν) := by
            filter_upwards [lt_mem_nhds hB_gt_rp] with s hs
            exact hM_eq_H0_hi s hs.le
          exact (hasDerivAt_H0_r hp hB_pos (hsq_lt.trans hB_gt_rp).ne' (ν := ν)).congr_of_eventuallyEq hheq |>.differentiableAt
      exact hdiff_at.hasDerivAt))
    have hlimL := hdiff.mono_left (nhdsWithin_mono B (fun x (hx : x ∈ Set.Iio B) => hx.ne))
    have hev_pos : ∀ᶠ x in 𝓝[<] B, 0 < slope (fun r => MFun r p ν) B x :=
      hlimL.eventually (lt_mem_nhds hM_B_deriv_pos)
    have hev_ge0 : ∀ᶠ x in 𝓝[<] B, 0 ≤ x :=
      nhdsWithin_le_nhds ((lt_mem_nhds hB_pos).mono fun _ hx => hx.le)
    obtain ⟨x, hx_lt, hx_sl, hx_nn⟩ := (Filter.Eventually.and (show ∀ᶠ x in 𝓝[<] B, x < B from self_mem_nhdsWithin) (Filter.Eventually.and hev_pos hev_ge0)).exists
    have hval : MFun B p ν ≤ MFun x p ν := hrStar_global hx_nn
    rw [slope_def_field] at hx_sl
    have hneg : MFun x p ν - MFun B p ν < 0 := by
      have hsub : x - B < 0 := sub_neg.mpr hx_lt
      have h := mul_neg_of_pos_of_neg hx_sl hsub
      rwa [div_mul_cancel₀ _ hsub.ne] at h
    linarith only [hval, hneg]
  exact ⟨rStar, ⟨lt_of_le_of_ne hrStar_mem.1 (Ne.symm hrStar_ne0), lt_of_le_of_ne hrStar_mem.2 hrStar_neB⟩, hrStar_global⟩

private lemma lemma3_4 (ν p : ℝ) (hν : 0 < ν) (hp : 0 < p) :
    let ν1 := p / FpDeriv p (Real.sqrt (rMinus p))
    let ν2 := p / FpDeriv p (Real.sqrt (rPlus p))
    ν1 < ν2 ∧
    (ν < ν1 →
      ∃ rLo rHi : ℝ,
        0 < rLo ∧ rLo < rMinus p ∧ rMinus p < rHi ∧ rHi < p ^ 2 ∧
        IsLocalMin (fun r => H0 r p ν) rLo ∧
        IsLocalMax (fun r => H0 r p ν) rHi ∧
        ∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
          (deriv (fun t => H0 t p ν) r = 0 ↔ r = rLo ∨ r = rHi)) ∧
    (ν = ν1 →
      (∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
        (deriv (fun t => H0 t p ν) r = 0 ↔ r = rMinus p)) ∧
      StrictAntiOn (fun r => H0 r p ν) (Set.Ioo 0 (p ^ 2))) ∧
    (ν1 < ν ∧ ν < ν2 →
      ∀ r : ℝ, 0 < r → r ≠ p ^ 2 → deriv (fun t => H0 t p ν) r ≠ 0) ∧
    (ν = ν2 →
      (∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
        (deriv (fun t => H0 t p ν) r = 0 ↔ r = rPlus p)) ∧
      StrictMonoOn (fun r => H0 r p ν) (Set.Ioi (p ^ 2))) ∧
    (ν2 < ν →
      ∃ rHi rLo : ℝ,
        p ^ 2 < rHi ∧ rHi < rPlus p ∧ rPlus p < rLo ∧
        IsLocalMax (fun r => H0 r p ν) rHi ∧
        IsLocalMin (fun r => H0 r p ν) rLo ∧
        ∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
          (deriv (fun t => H0 t p ν) r = 0 ↔ r = rHi ∨ r = rLo)) := by
  have hrm_pos := rMinus_pos hp
  have hrm_lt := rMinus_lt_sq hp
  have hsq_lt := sq_lt_rPlus hp
  have hrp_pos : 0 < rPlus p := (sq_pos_of_pos hp).trans hsq_lt
  set F1 := FpDeriv p (Real.sqrt (rMinus p))
  set F2 := FpDeriv p (Real.sqrt (rPlus p))
  have hF1_gt1 : 1 < F1 := one_lt_FpDeriv_rMinus hp
  have hF2_lt1 : F2 < 1 := FpDeriv_rPlus_lt_one hp
  have hF2_pos : 0 < F2 := FpDeriv_pos hp hrp_pos hsq_lt.ne'
  have hF1_pos : 0 < F1 := by linarith
  have hG1 : Gp p (Real.sqrt (rMinus p)) = F1 := Gp_eq_FpDeriv_at_rMinus hp
  have hG2 : Gp p (Real.sqrt (rPlus p)) = F2 := Gp_eq_FpDeriv_at_rPlus hp
  have hν_lt : p / F1 < p / F2 := div_lt_div_of_pos_left hp hF2_pos (by linarith)
  have hzero_iff : ∀ r : ℝ, 0 < r → r ≠ p ^ 2 →
      (deriv (fun t => H0 t p ν) r = 0 ↔ Gp p (Real.sqrt r) = p / ν) := by
    intro r hr hne
    rw [deriv_H0_eq_Gp hν.ne' hp hr hne, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h (div_pos hν hp).ne'
      · linarith
    · intro h; right; linarith
  have hGp_ge_F1 : ∀ z : ℝ, 0 < z → z < p → F1 ≤ Gp p z := by
    intro z hz1 hz2
    by_cases hle : z ≤ Real.sqrt (rMinus p)
    · rw [← hG1]; exact (Gp_strictAnti_left hp).antitoneOn ⟨hz1, hle⟩ ⟨Real.sqrt_pos.mpr hrm_pos, le_rfl⟩ hle
    · rw [← hG1]; exact (Gp_strictMono_midL hp).monotoneOn ⟨le_rfl, (Real.sqrt_lt' hp).mpr hrm_lt⟩ ⟨(not_le.mp hle).le, hz2⟩ (not_le.mp hle).le
  have hGp_gt_F1 : ∀ z : ℝ, 0 < z → z < p → z ≠ Real.sqrt (rMinus p) → F1 < Gp p z := by
    intro z hz1 hz2 hne
    by_cases hlt : z < Real.sqrt (rMinus p)
    · rw [← hG1]; exact Gp_strictAnti_left hp ⟨hz1, hlt.le⟩ ⟨Real.sqrt_pos.mpr hrm_pos, le_rfl⟩ hlt
    · rw [← hG1]; exact Gp_strictMono_midL hp ⟨le_rfl, (Real.sqrt_lt' hp).mpr hrm_lt⟩ ⟨(not_lt.mp hlt), hz2⟩ (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hGp_le_F2 : ∀ z : ℝ, p < z → Gp p z ≤ F2 := by
    intro z hz
    by_cases hle : z ≤ Real.sqrt (rPlus p)
    · rw [← hG2]; exact (Gp_strictMono_midR hp).monotoneOn ⟨hz, hle⟩ ⟨(Real.lt_sqrt hp.le).mpr hsq_lt, le_rfl⟩ hle
    · rw [← hG2]; exact (Gp_strictAnti_right hp).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (not_le.mp hle).le) (not_le.mp hle).le
  have hGp_lt_F2 : ∀ z : ℝ, p < z → z ≠ Real.sqrt (rPlus p) → Gp p z < F2 := by
    intro z hz hne
    by_cases hlt : z < Real.sqrt (rPlus p)
    · rw [← hG2]; exact Gp_strictMono_midR hp ⟨hz, hlt.le⟩ ⟨(Real.lt_sqrt hp.le).mpr hsq_lt, le_rfl⟩ hlt
    · rw [← hG2]; exact Gp_strictAnti_right hp (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (not_lt.mp hlt)) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  refine ⟨hν_lt, ?_, ?_, ?_, ?_, ?_⟩
  · -- ν < ν1 => p / ν > F1
    intro hlt
    have hK_gt : F1 < p / ν := by
      have := (lt_div_iff₀ hF1_pos).mp hlt
      exact (lt_div_iff₀ hν).mpr (by linarith)
    have hzrm_pos : 0 < Real.sqrt (rMinus p) := Real.sqrt_pos.mpr hrm_pos
    have hzrm_lt : Real.sqrt (rMinus p) < p := (Real.sqrt_lt' hp).mpr hrm_lt
    -- IVT on (0, √r_-)
    have hev_lo := (Gp_tendsto_zero_right hp).eventually (eventually_gt_atTop (p / ν))
    obtain ⟨a, ha_pos, ha_lt, ha_gt⟩ := (Filter.Eventually.and (show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from self_mem_nhdsWithin) (Filter.Eventually.and (nhdsWithin_le_nhds (gt_mem_nhds hzrm_pos)) hev_lo)).exists
    have hcont_L : ContinuousOn (Gp p) (Set.Icc a (Real.sqrt (rMinus p))) := by
      intro z hz
      have hpos := ha_pos.trans_le hz.1
      have hlt_p := hz.2.trans_lt hzrm_lt
      exact (hasDerivAt_Gp hp hpos (by nlinarith)).continuousAt.continuousWithinAt
    obtain ⟨zLo, hzLo_mem, hzLo_eq⟩ := intermediate_value_Icc' ha_lt.le hcont_L ⟨hG1 ▸ hK_gt.le, ha_gt.le⟩
    have hzLo_lt : zLo < Real.sqrt (rMinus p) := lt_of_le_of_ne hzLo_mem.2 (by rintro rfl; linarith [hG1])
    have hzLo_pos : 0 < zLo := ha_pos.trans_le hzLo_mem.1
    -- IVT on (√r_-, p)
    have hev_hi := (Gp_tendsto_p_left hp).eventually (eventually_gt_atTop (p / ν))
    obtain ⟨b, hb_lt, hb_gt, hb_val⟩ := (Filter.Eventually.and (show ∀ᶠ x in 𝓝[<] p, x < p from self_mem_nhdsWithin) (Filter.Eventually.and (nhdsWithin_le_nhds (lt_mem_nhds hzrm_lt)) hev_hi)).exists
    have hcont_R : ContinuousOn (Gp p) (Set.Icc (Real.sqrt (rMinus p)) b) := by
      intro z hz
      have hpos := hzrm_pos.trans_le hz.1
      have hlt_p := hz.2.trans_lt hb_lt
      exact (hasDerivAt_Gp hp hpos (by nlinarith)).continuousAt.continuousWithinAt
    obtain ⟨zHi, hzHi_mem, hzHi_eq⟩ := intermediate_value_Icc hb_gt.le hcont_R ⟨hG1 ▸ hK_gt.le, hb_val.le⟩
    have hzHi_gt : Real.sqrt (rMinus p) < zHi := lt_of_le_of_ne hzHi_mem.1 (by rintro rfl; linarith [hG1])
    have hzHi_lt : zHi < p := hzHi_mem.2.trans_lt hb_lt
    set rLo := zLo ^ 2; set rHi := zHi ^ 2
    have hrLo_pos : 0 < rLo := sq_pos_of_pos hzLo_pos
    have hrLo_lt : rLo < rMinus p := by
      have hms := mul_self_lt_mul_self hzLo_pos.le hzLo_lt
      rw [Real.mul_self_sqrt hrm_pos.le, ← sq] at hms; exact hms
    have hrHi_gt : rMinus p < rHi := by
      have hms := mul_self_lt_mul_self hzrm_pos.le hzHi_gt
      rw [Real.mul_self_sqrt hrm_pos.le, ← sq] at hms; exact hms
    have hrHi_lt : rHi < p ^ 2 := by nlinarith
    have hsrLo : Real.sqrt rLo = zLo := Real.sqrt_sq hzLo_pos.le
    have hsrHi : Real.sqrt rHi = zHi := Real.sqrt_sq (hzrm_pos.trans hzHi_gt).le
    have hmin : IsLocalMin (fun r => H0 r p ν) rLo := by
      have hanti : AntitoneOn (fun r => H0 r p ν) (Set.Ioo 0 rLo) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp hr.1 (hr.2.trans (hrLo_lt.trans hrm_lt)).ne).continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp (interior_subset hr).1 ((interior_subset hr).2.trans (hrLo_lt.trans hrm_lt)).ne).differentiableAt.differentiableWithinAt
        · intro r hr
          have hrm := interior_subset hr
          rw [deriv_H0_eq_Gp hν.ne' hp hrm.1 (hrm.2.trans (hrLo_lt.trans hrm_lt)).ne]
          have hs_lt : Real.sqrt r < zLo := by rw [← hsrLo]; exact Real.sqrt_lt_sqrt hrm.1.le hrm.2
          have hg_gt : p / ν < Gp p (Real.sqrt r) :=
            hzLo_eq ▸ Gp_strictAnti_left hp ⟨Real.sqrt_pos.mpr hrm.1, hs_lt.le.trans hzLo_lt.le⟩ ⟨hzLo_pos, hzLo_lt.le⟩ hs_lt
          exact mul_nonpos_of_nonneg_of_nonpos (div_pos hν hp).le (by linarith)
      have hmono : MonotoneOn (fun r => H0 r p ν) (Set.Ioo rLo rHi) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp (hrLo_pos.trans hr.1) (hr.2.trans hrHi_lt).ne).continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp (hrLo_pos.trans (interior_subset hr).1) ((interior_subset hr).2.trans hrHi_lt).ne).differentiableAt.differentiableWithinAt
        · intro r hr
          have hrm := interior_subset hr
          rw [deriv_H0_eq_Gp hν.ne' hp (hrLo_pos.trans hrm.1) (hrm.2.trans hrHi_lt).ne]
          have hs_gt : zLo < Real.sqrt r := by rw [← hsrLo]; exact Real.sqrt_lt_sqrt hrLo_pos.le hrm.1
          have hs_lt : Real.sqrt r < zHi := by rw [← hsrHi]; exact Real.sqrt_lt_sqrt (hrLo_pos.trans hrm.1).le hrm.2
          have hg_le : Gp p (Real.sqrt r) ≤ p / ν := by
            by_cases h : Real.sqrt r ≤ Real.sqrt (rMinus p)
            · exact (Gp_strictAnti_left hp ⟨hzLo_pos, hzLo_lt.le⟩ ⟨Real.sqrt_pos.mpr (hrLo_pos.trans hrm.1), h⟩ hs_gt).le.trans hzLo_eq.le
            · exact (Gp_strictMono_midL hp ⟨not_le.mp h |>.le, hs_lt.trans hzHi_lt⟩ ⟨hzHi_gt.le, hzHi_lt⟩ hs_lt).le.trans hzHi_eq.le
          exact mul_nonneg (div_pos hν hp).le (by linarith)
      have hanti_cc : AntitoneOn (fun r => H0 r p ν) (Set.Icc (rLo / 2) rLo) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp (by linarith [hr.1]) (hr.2.trans_lt (hrLo_lt.trans hrm_lt)).ne).continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp (by linarith [(interior_subset hr).1]) ((interior_subset hr).2.trans_lt (hrLo_lt.trans hrm_lt)).ne).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp (by linarith [hr.1]) (hr.2.trans (hrLo_lt.trans hrm_lt)).ne]
          have hs_lt : Real.sqrt r < zLo := by rw [← hsrLo]; exact Real.sqrt_lt_sqrt (by linarith [hr.1]) hr.2
          have hg_gt : p / ν < Gp p (Real.sqrt r) :=
            hzLo_eq ▸ Gp_strictAnti_left hp ⟨Real.sqrt_pos.mpr (by linarith [hr.1]), hs_lt.le.trans hzLo_lt.le⟩ ⟨hzLo_pos, hzLo_lt.le⟩ hs_lt
          exact mul_nonpos_of_nonneg_of_nonpos (div_pos hν hp).le (by linarith)
      filter_upwards [Ioo_mem_nhds (show rLo / 2 < rLo by linarith) (hrLo_lt.trans hrHi_gt)] with r hr
      by_cases hle : r ≤ rLo
      · exact hanti_cc ⟨hr.1.le, hle⟩ ⟨by linarith, le_rfl⟩ hle
      · have hmono_cc : MonotoneOn (fun r => H0 r p ν) (Set.Icc rLo (rMinus p)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          · exact fun r hr => (hasDerivAt_H0_r hp (hrLo_pos.trans_le hr.1) (hr.2.trans_lt hrm_lt).ne).continuousAt.continuousWithinAt
          · exact fun r hr => (hasDerivAt_H0_r hp (hrLo_pos.trans_le (interior_subset hr).1) ((interior_subset hr).2.trans_lt hrm_lt).ne).differentiableAt.differentiableWithinAt
          · intro r hr
            rw [interior_Icc] at hr
            rw [deriv_H0_eq_Gp hν.ne' hp (hrLo_pos.trans hr.1) (hr.2.trans hrm_lt).ne]
            have hs_gt : zLo < Real.sqrt r := by rw [← hsrLo]; exact Real.sqrt_lt_sqrt hrLo_pos.le hr.1
            have hs_le : Real.sqrt r ≤ Real.sqrt (rMinus p) := Real.sqrt_le_sqrt hr.2.le
            have hg_le : Gp p (Real.sqrt r) ≤ p / ν :=
              (Gp_strictAnti_left hp ⟨hzLo_pos, hzLo_lt.le⟩ ⟨Real.sqrt_pos.mpr (hrLo_pos.trans hr.1), hs_le⟩ hs_gt).le.trans hzLo_eq.le
            exact mul_nonneg (div_pos hν hp).le (by linarith)
        have hmono_cc2 : MonotoneOn (fun r => H0 r p ν) (Set.Icc (rMinus p) rHi) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          · exact fun r hr => (hasDerivAt_H0_r hp (hrm_pos.trans_le hr.1) (hr.2.trans_lt hrHi_lt).ne).continuousAt.continuousWithinAt
          · exact fun r hr => (hasDerivAt_H0_r hp (hrm_pos.trans_le (interior_subset hr).1) ((interior_subset hr).2.trans_lt hrHi_lt).ne).differentiableAt.differentiableWithinAt
          · intro r hr
            rw [interior_Icc] at hr
            rw [deriv_H0_eq_Gp hν.ne' hp (hrm_pos.trans hr.1) (hr.2.trans hrHi_lt).ne]
            have hs_ge : Real.sqrt (rMinus p) ≤ Real.sqrt r := Real.sqrt_le_sqrt hr.1.le
            have hs_lt : Real.sqrt r < zHi := by rw [← hsrHi]; exact Real.sqrt_lt_sqrt (hrm_pos.trans hr.1).le hr.2
            have hg_le : Gp p (Real.sqrt r) ≤ p / ν :=
              (Gp_strictMono_midL hp ⟨hs_ge, hs_lt.trans hzHi_lt⟩ ⟨hzHi_gt.le, hzHi_lt⟩ hs_lt).le.trans hzHi_eq.le
            exact mul_nonneg (div_pos hν hp).le (by linarith)
        by_cases hrm : r ≤ rMinus p
        · exact hmono_cc ⟨le_rfl, hrLo_lt.le⟩ ⟨(not_le.mp hle).le, hrm⟩ (not_le.mp hle).le
        · exact (hmono_cc ⟨le_rfl, hrLo_lt.le⟩ ⟨hrLo_lt.le, le_rfl⟩ hrLo_lt.le).trans
            (hmono_cc2 ⟨le_rfl, hrHi_gt.le⟩ ⟨(not_le.mp hrm).le, hr.2.le⟩ (not_le.mp hrm).le)
    have hmax : IsLocalMax (fun r => H0 r p ν) rHi := by
      have hmono_cc : MonotoneOn (fun r => H0 r p ν) (Set.Icc (rMinus p) rHi) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp (hrm_pos.trans_le hr.1) (hr.2.trans_lt hrHi_lt).ne).continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp (hrm_pos.trans_le (interior_subset hr).1) ((interior_subset hr).2.trans_lt hrHi_lt).ne).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp (hrm_pos.trans hr.1) (hr.2.trans hrHi_lt).ne]
          have hs_ge : Real.sqrt (rMinus p) ≤ Real.sqrt r := Real.sqrt_le_sqrt hr.1.le
          have hs_lt : Real.sqrt r < zHi := by rw [← hsrHi]; exact Real.sqrt_lt_sqrt (hrm_pos.trans hr.1).le hr.2
          have hg_le : Gp p (Real.sqrt r) ≤ p / ν :=
            (Gp_strictMono_midL hp ⟨hs_ge, hs_lt.trans hzHi_lt⟩ ⟨hzHi_gt.le, hzHi_lt⟩ hs_lt).le.trans hzHi_eq.le
          exact mul_nonneg (div_pos hν hp).le (by linarith)
      have hanti_cc : AntitoneOn (fun r => H0 r p ν) (Set.Icc rHi ((rHi + p ^ 2) / 2)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp ((hrm_pos.trans hrHi_gt).trans_le hr.1) (show r ≠ p ^ 2 by linarith [hr.2])).continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp ((hrm_pos.trans hrHi_gt).trans_le (interior_subset hr).1) (show r ≠ p ^ 2 by linarith [(interior_subset hr).2])).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp ((hrm_pos.trans hrHi_gt).trans hr.1) (show r ≠ p ^ 2 by linarith [hr.2])]
          have hs_gt : zHi < Real.sqrt r := by rw [← hsrHi]; exact Real.sqrt_lt_sqrt (hrm_pos.trans hrHi_gt).le hr.1
          have hs_lt_p : Real.sqrt r < p := (Real.sqrt_lt' hp).mpr (by linarith [hr.2])
          have hg_gt : p / ν < Gp p (Real.sqrt r) :=
            hzHi_eq ▸ Gp_strictMono_midL hp ⟨hzHi_gt.le, hzHi_lt⟩ ⟨hzHi_gt.le.trans hs_gt.le, hs_lt_p⟩ hs_gt
          exact mul_nonpos_of_nonneg_of_nonpos (div_pos hν hp).le (by linarith)
      filter_upwards [Ioo_mem_nhds hrHi_gt (show rHi < (rHi + p ^ 2) / 2 by linarith)] with r hr
      by_cases hle : r ≤ rHi
      · exact hmono_cc ⟨hr.1.le, hle⟩ ⟨hrHi_gt.le, le_rfl⟩ hle
      · exact hanti_cc ⟨le_rfl, by linarith⟩ ⟨(not_le.mp hle).le, hr.2.le⟩ (not_le.mp hle).le
    refine ⟨rLo, rHi, hrLo_pos, hrLo_lt, hrHi_gt, hrHi_lt, hmin, hmax, ?_⟩
    intro r hr hne
    rw [hzero_iff r hr hne]
    constructor
    · intro hG
      by_cases hrp : r < p ^ 2
      · have hsr_lt : Real.sqrt r < p := (Real.sqrt_lt' hp).mpr hrp
        by_cases hle : Real.sqrt r ≤ Real.sqrt (rMinus p)
        · left
          have := (Gp_strictAnti_left hp).injOn ⟨Real.sqrt_pos.mpr hr, hle⟩ ⟨hzLo_pos, hzLo_lt.le⟩ (hG.trans hzLo_eq.symm)
          rw [← Real.sq_sqrt hr.le, this]
        · right
          have := (Gp_strictMono_midL hp).injOn ⟨(not_le.mp hle).le, hsr_lt⟩ ⟨hzHi_gt.le, hzHi_lt⟩ (hG.trans hzHi_eq.symm)
          rw [← Real.sq_sqrt hr.le, this]
      · have hsr_gt : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr (lt_of_le_of_ne (not_lt.mp hrp) (Ne.symm hne))
        have := hGp_le_F2 (Real.sqrt r) hsr_gt
        linarith
    · rintro (rfl | rfl)
      · rw [hsrLo, hzLo_eq]
      · rw [hsrHi, hzHi_eq]
  · -- ν = ν1
    intro heq
    have hK_eq : p / ν = F1 := by rw [heq]; field_simp [hp.ne', hF1_pos.ne']
    constructor
    · intro r hr hne
      rw [hzero_iff r hr hne, hK_eq]
      constructor
      · intro hG
        by_cases hrp : r < p ^ 2
        · have hsr_lt : Real.sqrt r < p := (Real.sqrt_lt' hp).mpr hrp
          by_contra hne_rm
          have hsr_ne : Real.sqrt r ≠ Real.sqrt (rMinus p) := by
            intro h; apply hne_rm
            rw [← Real.sq_sqrt hr.le, h, Real.sq_sqrt hrm_pos.le]
          linarith [hGp_gt_F1 (Real.sqrt r) (Real.sqrt_pos.mpr hr) hsr_lt hsr_ne]
        · have hsr_gt : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr (lt_of_le_of_ne (not_lt.mp hrp) (Ne.symm hne))
          linarith [hGp_le_F2 (Real.sqrt r) hsr_gt]
      · rintro rfl; exact hG1
    · -- StrictAntiOn on Ioo 0 (p^2) by gluing (0, rMinus p] and [rMinus p, p^2)
      have hL : StrictAntiOn (fun r => H0 r p ν) (Set.Ioc 0 (rMinus p)) := by
        apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp hr.1 (hr.2.trans_lt hrm_lt).ne).continuousAt.continuousWithinAt
        · intro r hr
          rw [interior_Ioc] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp hr.1 (hr.2.trans hrm_lt).ne, hK_eq]
          apply mul_neg_of_pos_of_neg (div_pos hν hp)
          have hsr_lt : Real.sqrt r < Real.sqrt (rMinus p) := Real.sqrt_lt_sqrt hr.1.le hr.2
          have hsr_lt_p : Real.sqrt r < p := (Real.sqrt_lt' hp).mpr (hr.2.trans hrm_lt)
          linarith [hGp_gt_F1 (Real.sqrt r) (Real.sqrt_pos.mpr hr.1) hsr_lt_p hsr_lt.ne]
      have hR : StrictAntiOn (fun r => H0 r p ν) (Set.Ico (rMinus p) (p ^ 2)) := by
        apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp (hrm_pos.trans_le hr.1) hr.2.ne).continuousAt.continuousWithinAt
        · intro r hr
          rw [interior_Ico] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp (hrm_pos.trans hr.1) hr.2.ne, hK_eq]
          apply mul_neg_of_pos_of_neg (div_pos hν hp)
          have hsr_gt : Real.sqrt (rMinus p) < Real.sqrt r := Real.sqrt_lt_sqrt hrm_pos.le hr.1
          have hsr_lt_p : Real.sqrt r < p := (Real.sqrt_lt' hp).mpr hr.2
          linarith [hGp_gt_F1 (Real.sqrt r) (Real.sqrt_pos.mpr (hrm_pos.trans hr.1)) hsr_lt_p hsr_gt.ne']
      intro a ha b hb hab
      by_cases h1 : b ≤ rMinus p
      · exact hL ⟨ha.1, hab.le.trans h1⟩ ⟨hb.1, h1⟩ hab
      · by_cases h2 : rMinus p ≤ a
        · exact hR ⟨h2, ha.2⟩ ⟨h2.trans hab.le, hb.2⟩ hab
        · exact (hR ⟨le_rfl, hrm_lt⟩ ⟨(not_le.mp h1).le, hb.2⟩ (not_le.mp h1)).trans
            (hL ⟨ha.1, (not_le.mp h2).le⟩ ⟨hrm_pos, le_rfl⟩ (not_le.mp h2))
  · -- ν1 < ν < ν2
    rintro ⟨h1, h2⟩ r hr hne h0
    have hG := (hzero_iff r hr hne).mp h0
    have hK1 : p / ν < F1 := by
      have := (div_lt_iff₀ hF1_pos).mp h1
      exact (div_lt_iff₀ hν).mpr (by linarith)
    have hK2 : F2 < p / ν := by
      have := (lt_div_iff₀ hF2_pos).mp h2
      exact (lt_div_iff₀ hν).mpr (by linarith)
    by_cases hrp : r < p ^ 2
    · linarith [hGp_ge_F1 (Real.sqrt r) (Real.sqrt_pos.mpr hr) ((Real.sqrt_lt' hp).mpr hrp)]
    · have hsr_gt : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr (lt_of_le_of_ne (not_lt.mp hrp) (Ne.symm hne))
      linarith [hGp_le_F2 (Real.sqrt r) hsr_gt]
  · -- ν = ν2
    intro heq
    have hK_eq : p / ν = F2 := by rw [heq]; field_simp [hp.ne', hF2_pos.ne']
    constructor
    · intro r hr hne
      rw [hzero_iff r hr hne, hK_eq]
      constructor
      · intro hG
        by_cases hrp : r < p ^ 2
        · linarith [hGp_ge_F1 (Real.sqrt r) (Real.sqrt_pos.mpr hr) ((Real.sqrt_lt' hp).mpr hrp)]
        · have hsr_gt : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr (lt_of_le_of_ne (not_lt.mp hrp) (Ne.symm hne))
          by_contra hne_rp
          have hsr_ne : Real.sqrt r ≠ Real.sqrt (rPlus p) := by
            intro h; apply hne_rp
            rw [← Real.sq_sqrt hr.le, h, Real.sq_sqrt hrp_pos.le]
          linarith [hGp_lt_F2 (Real.sqrt r) hsr_gt hsr_ne]
      · rintro rfl; exact hG2
    · have hL : StrictMonoOn (fun r => H0 r p ν) (Set.Ioc (p ^ 2) (rPlus p)) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp ((sq_pos_of_pos hp).trans hr.1) hr.1.ne').continuousAt.continuousWithinAt
        · intro r hr
          rw [interior_Ioc] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp ((sq_pos_of_pos hp).trans hr.1) hr.1.ne', hK_eq]
          apply mul_pos (div_pos hν hp)
          have hsr_gt_p : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr hr.1
          have hsr_lt : Real.sqrt r < Real.sqrt (rPlus p) := Real.sqrt_lt_sqrt ((sq_pos_of_pos hp).trans hr.1).le hr.2
          linarith [hGp_lt_F2 (Real.sqrt r) hsr_gt_p hsr_lt.ne]
      have hR : StrictMonoOn (fun r => H0 r p ν) (Set.Ici (rPlus p)) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici _)
        · exact fun r hr => (hasDerivAt_H0_r hp (hrp_pos.trans_le hr) (hsq_lt.trans_le hr).ne').continuousAt.continuousWithinAt
        · intro r hr
          have hr' : rPlus p < r := by simpa [interior_Ici] using hr
          rw [deriv_H0_eq_Gp hν.ne' hp (hrp_pos.trans hr') (hsq_lt.trans hr').ne', hK_eq]
          apply mul_pos (div_pos hν hp)
          have hsr_gt_p : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr (hsq_lt.trans hr')
          have hsr_gt : Real.sqrt (rPlus p) < Real.sqrt r := Real.sqrt_lt_sqrt hrp_pos.le hr'
          linarith [hGp_lt_F2 (Real.sqrt r) hsr_gt_p hsr_gt.ne']
      intro a ha b hb hab
      by_cases h1 : b ≤ rPlus p
      · exact hL ⟨ha, hab.le.trans h1⟩ ⟨hb, h1⟩ hab
      · by_cases h2 : rPlus p ≤ a
        · exact hR h2 (h2.trans hab.le) hab
        · exact (hL ⟨ha, (not_le.mp h2).le⟩ ⟨hsq_lt, le_rfl⟩ (not_le.mp h2)).trans
            (hR (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (not_le.mp h1).le) (not_le.mp h1))
  · -- ν2 < ν => p / ν < F2
    intro hlt
    have hK_lt : p / ν < F2 := by
      have := (div_lt_iff₀ hF2_pos).mp hlt
      exact (div_lt_iff₀ hν).mpr (by linarith)
    have hK_pos : 0 < p / ν := div_pos hp hν
    have hzrp_gt : p < Real.sqrt (rPlus p) := (Real.lt_sqrt hp.le).mpr hsq_lt
    -- IVT on (p, √r_+)
    have hev_lo := (Gp_tendsto_p_right hp).eventually (eventually_lt_atBot (p / ν))
    obtain ⟨a, ha_gt, ha_lt, ha_val⟩ := (Filter.Eventually.and (show ∀ᶠ x in 𝓝[>] p, p < x from self_mem_nhdsWithin) (Filter.Eventually.and (nhdsWithin_le_nhds (gt_mem_nhds hzrp_gt)) hev_lo)).exists
    have hcont_L : ContinuousOn (Gp p) (Set.Icc a (Real.sqrt (rPlus p))) := by
      intro z hz
      have hgt := ha_gt.trans_le hz.1
      exact (hasDerivAt_Gp hp (hp.trans hgt) (by nlinarith)).continuousAt.continuousWithinAt
    obtain ⟨zHi, hzHi_mem, hzHi_eq⟩ := intermediate_value_Icc ha_lt.le hcont_L ⟨ha_val.le, hG2 ▸ hK_lt.le⟩
    have hzHi_lt : zHi < Real.sqrt (rPlus p) := lt_of_le_of_ne hzHi_mem.2 (by rintro rfl; linarith [hG2])
    have hzHi_gt : p < zHi := ha_gt.trans_le hzHi_mem.1
    -- IVT on (√r_+, ∞)
    have hev_hi := (Gp_tendsto_atTop hp).eventually (gt_mem_nhds hK_pos)
    obtain ⟨b, hb_gt, hb_val⟩ := ((eventually_gt_atTop (Real.sqrt (rPlus p))).and hev_hi).exists
    have hcont_R : ContinuousOn (Gp p) (Set.Icc (Real.sqrt (rPlus p)) b) := by
      intro z hz
      have hgt := hzrp_gt.trans_le hz.1
      exact (hasDerivAt_Gp hp (hp.trans hgt) (by nlinarith)).continuousAt.continuousWithinAt
    obtain ⟨zLo, hzLo_mem, hzLo_eq⟩ := intermediate_value_Icc' hb_gt.le hcont_R ⟨hb_val.le, hG2 ▸ hK_lt.le⟩
    have hzLo_gt : Real.sqrt (rPlus p) < zLo := lt_of_le_of_ne hzLo_mem.1 (by rintro rfl; linarith [hG2])
    set rHi := zHi ^ 2; set rLo := zLo ^ 2
    have hrHi_gt : p ^ 2 < rHi := by nlinarith
    have hrHi_lt : rHi < rPlus p := by
      have hms := mul_self_lt_mul_self (hp.trans hzHi_gt).le hzHi_lt
      rw [Real.mul_self_sqrt hrp_pos.le, ← sq] at hms; exact hms
    have hrLo_gt : rPlus p < rLo := by
      have hms := mul_self_lt_mul_self (Real.sqrt_nonneg _) hzLo_gt
      rw [Real.mul_self_sqrt hrp_pos.le, ← sq] at hms; exact hms
    have hsrHi : Real.sqrt rHi = zHi := Real.sqrt_sq (hp.trans hzHi_gt).le
    have hsrLo : Real.sqrt rLo = zLo := Real.sqrt_sq ((hp.trans hzrp_gt).trans hzLo_gt).le
    have hmax : IsLocalMax (fun r => H0 r p ν) rHi := by
      have hmono_cc : MonotoneOn (fun r => H0 r p ν) (Set.Icc ((p ^ 2 + rHi) / 2) rHi) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp (by linarith [hr.1, sq_pos_of_pos hp]) (show r ≠ p ^ 2 by linarith [hr.1])).continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp (by linarith [(interior_subset hr).1, sq_pos_of_pos hp]) (show r ≠ p ^ 2 by linarith [(interior_subset hr).1])).differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp (by linarith [hr.1, sq_pos_of_pos hp]) (show r ≠ p ^ 2 by linarith [hr.1])]
          have hs_gt : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr (by linarith [hr.1])
          have hs_lt : Real.sqrt r < zHi := by rw [← hsrHi]; exact Real.sqrt_lt_sqrt (by linarith [hr.1, sq_pos_of_pos hp]) hr.2
          have hg_le : Gp p (Real.sqrt r) ≤ p / ν :=
            (Gp_strictMono_midR hp ⟨hs_gt, hs_lt.le.trans hzHi_lt.le⟩ ⟨hzHi_gt, hzHi_lt.le⟩ hs_lt).le.trans hzHi_eq.le
          exact mul_nonneg (div_pos hν hp).le (by linarith)
      have hanti1 : AntitoneOn (fun r => H0 r p ν) (Set.Icc rHi (rPlus p)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp ((sq_pos_of_pos hp).trans (hrHi_gt.trans_le hr.1)) (hrHi_gt.trans_le hr.1).ne').continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp ((sq_pos_of_pos hp).trans (hrHi_gt.trans_le (interior_subset hr).1)) (hrHi_gt.trans_le (interior_subset hr).1).ne').differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp ((sq_pos_of_pos hp).trans (hrHi_gt.trans hr.1)) (hrHi_gt.trans hr.1).ne']
          have hs_gt : zHi < Real.sqrt r := by rw [← hsrHi]; exact Real.sqrt_lt_sqrt ((sq_pos_of_pos hp).trans hrHi_gt).le hr.1
          have hs_le : Real.sqrt r ≤ Real.sqrt (rPlus p) := Real.sqrt_le_sqrt hr.2.le
          have hg_gt : p / ν < Gp p (Real.sqrt r) :=
            hzHi_eq ▸ Gp_strictMono_midR hp ⟨hzHi_gt, hzHi_lt.le⟩ ⟨hzHi_gt.trans hs_gt, hs_le⟩ hs_gt
          exact mul_nonpos_of_nonneg_of_nonpos (div_pos hν hp).le (by linarith)
      filter_upwards [Ioo_mem_nhds (show (p ^ 2 + rHi) / 2 < rHi by linarith) hrHi_lt] with r hr
      by_cases hle : r ≤ rHi
      · exact hmono_cc ⟨hr.1.le, hle⟩ ⟨by linarith, le_rfl⟩ hle
      · exact hanti1 ⟨le_rfl, hrHi_lt.le⟩ ⟨(not_le.mp hle).le, hr.2.le⟩ (not_le.mp hle).le
    have hmin : IsLocalMin (fun r => H0 r p ν) rLo := by
      have hanti1 : AntitoneOn (fun r => H0 r p ν) (Set.Icc (rPlus p) rLo) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun r hr => (hasDerivAt_H0_r hp (hrp_pos.trans_le hr.1) (hsq_lt.trans_le hr.1).ne').continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp (hrp_pos.trans_le (interior_subset hr).1) (hsq_lt.trans_le (interior_subset hr).1).ne').differentiableAt.differentiableWithinAt
        · intro r hr
          rw [interior_Icc] at hr
          rw [deriv_H0_eq_Gp hν.ne' hp (hrp_pos.trans hr.1) (hsq_lt.trans hr.1).ne']
          have hs_ge : Real.sqrt (rPlus p) ≤ Real.sqrt r := Real.sqrt_le_sqrt hr.1.le
          have hs_lt : Real.sqrt r < zLo := by rw [← hsrLo]; exact Real.sqrt_lt_sqrt (hrp_pos.trans hr.1).le hr.2
          have hg_gt : p / ν < Gp p (Real.sqrt r) :=
            hzLo_eq ▸ Gp_strictAnti_right hp hs_ge hzLo_gt.le hs_lt
          exact mul_nonpos_of_nonneg_of_nonpos (div_pos hν hp).le (by linarith)
      have hmono1 : MonotoneOn (fun r => H0 r p ν) (Set.Ici rLo) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        · exact fun r hr => (hasDerivAt_H0_r hp ((hrp_pos.trans hrLo_gt).trans_le hr) ((hsq_lt.trans hrLo_gt).trans_le hr).ne').continuousAt.continuousWithinAt
        · exact fun r hr => (hasDerivAt_H0_r hp ((hrp_pos.trans hrLo_gt).trans_le (interior_subset hr)) ((hsq_lt.trans hrLo_gt).trans_le (interior_subset hr)).ne').differentiableAt.differentiableWithinAt
        · intro r hr
          have hr' : rLo < r := by simpa [interior_Ici] using hr
          rw [deriv_H0_eq_Gp hν.ne' hp ((hrp_pos.trans hrLo_gt).trans hr') ((hsq_lt.trans hrLo_gt).trans hr').ne']
          have hs_gt : zLo < Real.sqrt r := by rw [← hsrLo]; exact Real.sqrt_lt_sqrt (hrp_pos.trans hrLo_gt).le hr'
          have hg_lt : Gp p (Real.sqrt r) < p / ν :=
            hzLo_eq ▸ Gp_strictAnti_right hp hzLo_gt.le (hzLo_gt.le.trans hs_gt.le) hs_gt
          exact mul_nonneg (div_pos hν hp).le (by linarith)
      filter_upwards [Ioo_mem_nhds hrLo_gt (show rLo < rLo + 1 by linarith)] with r hr
      by_cases hle : r ≤ rLo
      · exact hanti1 ⟨hr.1.le, hle⟩ ⟨hrLo_gt.le, le_rfl⟩ hle
      · exact hmono1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (not_le.mp hle).le) (not_le.mp hle).le
    refine ⟨rHi, rLo, hrHi_gt, hrHi_lt, hrLo_gt, hmax, hmin, ?_⟩
    intro r hr hne
    rw [hzero_iff r hr hne]
    constructor
    · intro hG
      by_cases hrp : r < p ^ 2
      · linarith [hGp_ge_F1 (Real.sqrt r) (Real.sqrt_pos.mpr hr) ((Real.sqrt_lt' hp).mpr hrp)]
      · have hsr_gt : p < Real.sqrt r := (Real.lt_sqrt hp.le).mpr (lt_of_le_of_ne (not_lt.mp hrp) (Ne.symm hne))
        by_cases hle : Real.sqrt r ≤ Real.sqrt (rPlus p)
        · left
          have := (Gp_strictMono_midR hp).injOn ⟨hsr_gt, hle⟩ ⟨hzHi_gt, hzHi_lt.le⟩ (hG.trans hzHi_eq.symm)
          rw [← Real.sq_sqrt hr.le, this]
        · right
          have := (Gp_strictAnti_right hp).injOn (not_le.mp hle).le hzLo_gt.le (hG.trans hzLo_eq.symm)
          rw [← Real.sq_sqrt hr.le, this]
    · rintro (rfl | rfl)
      · rw [hsrHi, hzHi_eq]
      · rw [hsrLo, hzLo_eq]

end Part3



/-! ### Lemma 3.5: Uniqueness of critical point of `Hhat` -/

namespace Lemma35

private lemma xPlus_strictMonoOn {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun r => xPlus r p) (Set.Ici (rMin p)) := by
  intro r1 hr1 r2 hr2 hlt
  have h1 : 0 ≤ r1 := (rMin_nonneg hp).trans hr1
  have hA := coeffA_pos hp
  have hr1' : rMin p ≤ r1 := hr1
  have hAr1 : 0 ≤ coeffA p * r1 - coeffB p := by nlinarith [coeffB_le_coeffA_rMin hp, hr1']
  have hAr2 : coeffA p * r1 - coeffB p < coeffA p * r2 - coeffB p := by nlinarith [hA, hlt]
  have hs : Real.sqrt (coeffA p * r1 - coeffB p) < Real.sqrt (coeffA p * r2 - coeffB p) :=
    Real.sqrt_lt_sqrt hAr1 hAr2
  unfold xPlus
  exact Real.sqrt_lt_sqrt (by linarith [Real.sqrt_nonneg (coeffA p * r1 - coeffB p)]) (by linarith)

private lemma xPlus_strictConcaveOn {p : ℝ} (hp : 0 < p) :
    StrictConcaveOn ℝ (Set.Ici (rMin p)) (fun r => xPlus r p) := by
  have hA := coeffA_pos hp
  have hcont : ContinuousOn (fun r => xPlus r p) (Set.Ici (rMin p)) := by
    intro r _; unfold xPlus; fun_prop
  have hderiv_anti : StrictAntiOn
      (fun r => (1 + coeffA p / (2 * Real.sqrt (coeffA p * r - coeffB p))) / (4 * xPlus r p))
      (Set.Ioi (rMin p)) := by
    intro r1 hr1 r2 hr2 hlt
    have hr1' : rMin p < r1 := hr1
    have hAr1 : 0 < coeffA p * r1 - coeffB p := by nlinarith [coeffB_le_coeffA_rMin hp, hr1']
    have hAr2 : coeffA p * r1 - coeffB p < coeffA p * r2 - coeffB p := by nlinarith [hA, hlt]
    have hs1 : 0 < Real.sqrt (coeffA p * r1 - coeffB p) := Real.sqrt_pos.mpr hAr1
    have hs_lt : Real.sqrt (coeffA p * r1 - coeffB p) < Real.sqrt (coeffA p * r2 - coeffB p) :=
      Real.sqrt_lt_sqrt hAr1.le hAr2
    have hnum_lt : 1 + coeffA p / (2 * Real.sqrt (coeffA p * r2 - coeffB p)) <
        1 + coeffA p / (2 * Real.sqrt (coeffA p * r1 - coeffB p)) := by
      linarith [div_lt_div_of_pos_left hA (by positivity) (by linarith : 2 * Real.sqrt (coeffA p * r1 - coeffB p) < 2 * Real.sqrt (coeffA p * r2 - coeffB p))]
    have hnum2_pos : 0 < 1 + coeffA p / (2 * Real.sqrt (coeffA p * r2 - coeffB p)) := by positivity
    have hx1_pos : 0 < xPlus r1 p := xPlus_pos hp ((rMin_nonneg hp).trans hr1.le)
    have hx_lt : xPlus r1 p < xPlus r2 p := xPlus_strictMonoOn hp (Set.mem_Ici.mpr (Set.mem_Ioi.mp hr1).le) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hr2).le) hlt
    have hx2_pos : 0 < xPlus r2 p := hx1_pos.trans hx_lt
    calc (1 + coeffA p / (2 * Real.sqrt (coeffA p * r2 - coeffB p))) / (4 * xPlus r2 p)
        < (1 + coeffA p / (2 * Real.sqrt (coeffA p * r1 - coeffB p))) / (4 * xPlus r2 p) :=
          div_lt_div_of_pos_right hnum_lt (by positivity)
      _ < (1 + coeffA p / (2 * Real.sqrt (coeffA p * r1 - coeffB p))) / (4 * xPlus r1 p) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have hd : ∀ r : ℝ, rMin p < r →
      HasDerivAt (fun s => xPlus s p)
        ((1 + coeffA p / (2 * Real.sqrt (coeffA p * r - coeffB p))) / (4 * xPlus r p)) r := by
    intro r hr
    exact hasDerivAt_xPlus_r hp ((rMin_nonneg hp).trans hr.le) (by nlinarith [coeffB_le_coeffA_rMin hp, hr])
  have hstep : ∀ (x y : ℝ), x ∈ Set.Ici (rMin p) → y ∈ Set.Ici (rMin p) → x < y →
      ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 →
        a * xPlus x p + b * xPlus y p < xPlus (a * x + b * y) p := by
    intro x y hx _ hlt a b ha hb hab
    set z := a * x + b * y
    have hxz : x < z := by
      dsimp [z]
      calc x = (a + b) * x := by rw [hab, one_mul]
        _ = a * x + b * x := by ring
        _ < a * x + b * y := by linarith only [mul_lt_mul_of_pos_left hlt hb]
    have hzy : z < y := by
      dsimp [z]
      calc a * x + b * y < a * y + b * y := by linarith only [mul_lt_mul_of_pos_left hlt ha]
        _ = (a + b) * y := by ring
        _ = y := by rw [hab, one_mul]
    have hx_ge : rMin p ≤ x := hx
    obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope (fun s => xPlus s p)
      (fun r => (1 + coeffA p / (2 * Real.sqrt (coeffA p * r - coeffB p))) / (4 * xPlus r p)) hxz
      (hcont.mono (fun r hr => hx_ge.trans hr.1))
      (fun r hr => hd r (hx_ge.trans_lt hr.1))
    obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope (fun s => xPlus s p)
      (fun r => (1 + coeffA p / (2 * Real.sqrt (coeffA p * r - coeffB p))) / (4 * xPlus r p)) hzy
      (hcont.mono (fun r hr => (hx_ge.trans hxz.le).trans hr.1))
      (fun r hr => hd r ((hx_ge.trans hxz.le).trans_lt hr.1))
    have hc12 : c1 < c2 := hc1.2.trans hc2.1
    have hslope_lt : (xPlus y p - xPlus z p) / (y - z) < (xPlus z p - xPlus x p) / (z - x) := by
      rw [← hs1, ← hs2]
      exact hderiv_anti (hx_ge.trans_lt hc1.1) ((hx_ge.trans hxz.le).trans_lt hc2.1) hc12
    have hzx_eq : z - x = b * (y - x) := by
      dsimp [z]; calc a * x + b * y - x = a * x + b * y - (a + b) * x := by rw [hab, one_mul]
        _ = b * (y - x) := by ring
    have hyz_eq : y - z = a * (y - x) := by
      dsimp [z]; calc y - (a * x + b * y) = (a + b) * y - (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (y - x) := by ring
    have hmul : (xPlus y p - xPlus z p) * (z - x) < (xPlus z p - xPlus x p) * (y - z) :=
      (div_lt_div_iff₀ (by linarith) (by linarith)).mp hslope_lt
    rw [hzx_eq, hyz_eq] at hmul
    have hmul2 : (xPlus y p - xPlus z p) * b < (xPlus z p - xPlus x p) * a := by
      have hpos : 0 < y - x := sub_pos.mpr hlt
      nlinarith only [hmul, hpos]
    have hsum : (a + b) * xPlus z p = xPlus z p := by rw [hab, one_mul]
    linarith only [hmul2, hsum]
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · simpa [smul_eq_mul] using hstep x y hx hy hlt a b ha hb hab
  · simpa [smul_eq_mul, add_comm] using hstep y x hy hx hgt b a hb ha (by linarith)

private lemma crit_eq_phi {ν p r : ℝ} (hν : 0 < ν) (hp : 0 < p) (hr : 0 < r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) (hArB : coeffB p < coeffA p * r)
    (hd : HasDerivAt (fun s => Hhat s p ν) 0 r) :
    r = p ^ 2 + 2 * ν * xPlus r p - 2 * xPlus r p ^ 2 := by
  have hd' := hasDerivAt_Hhat_r hp hr.le hm (sub_pos.mpr hArB) (ν := ν)
  have hzero : 1 - 4 * ν * p * xPlus r p / denG (xPlus r p) r p = 0 := hd'.unique hd
  have hxge := sqrt_le_xPlus hp hr.le hm
  have hne : Real.sqrt r < xPlus r p ∨ r ≠ p ^ 2 := by
    by_cases h : r = p ^ 2
    · left; subst h; exact sqrt_lt_xPlus_of_mem_Ioo hp hr.le ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩
    · exact Or.inr h
  have hG := denG_pos hp hr.le hxge hne
  have hG1 : denG (xPlus r p) r p = 4 * ν * p * xPlus r p := by
    have := (eq_div_iff hG.ne').mp (by linarith : (1 : ℝ) = 4 * ν * p * xPlus r p / denG (xPlus r p) r p)
    linarith
  have hG2 := denG_xPlus_eq hp hr.le (sub_pos.mpr hArB).le
  nlinarith

private lemma lemma3_5 {ν p r1 r2 : ℝ} (hν : 0 < ν) (hp : 0 < p)
    (hm1 : r1 ∈ Set.Icc (rMin p) (rPlus p)) (hr1 : 0 < r1) (hA1 : coeffB p < coeffA p * r1)
    (hm2 : r2 ∈ Set.Icc (rMin p) (rPlus p)) (hr2 : 0 < r2) (hA2 : coeffB p < coeffA p * r2)
    (hd1 : HasDerivAt (fun s => Hhat s p ν) 0 r1)
    (hd2 : HasDerivAt (fun s => Hhat s p ν) 0 r2) : r1 = r2 := by
  wlog hle : r1 ≤ r2 generalizing r1 r2
  · exact (this hm2 hr2 hA2 hm1 hr1 hA1 hd2 hd1 (le_of_not_ge hle)).symm
  by_contra hne
  have hlt : r1 < r2 := lt_of_le_of_ne hle hne
  let φ : ℝ → ℝ := fun x => p ^ 2 + 2 * ν * x - 2 * x ^ 2
  have hφ1 : r1 = φ (xPlus r1 p) := crit_eq_phi hν hp hr1 hm1 hA1 hd1
  have hφ2 : r2 = φ (xPlus r2 p) := crit_eq_phi hν hp hr2 hm2 hA2 hd2
  set r0 := rMin p
  set x0 := xPlus r0 p
  set x1 := xPlus r1 p
  set x2 := xPlus r2 p
  have hx12 : x1 < x2 := xPlus_strictMonoOn hp hm1.1 hm2.1 hlt
  have hx01 : x0 ≤ x1 := (xPlus_strictMonoOn hp).monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hm1.1) hm1.1
  by_cases h01 : r0 = r1
  · -- Then r1 = rMin p, 0 < r1, coeffB < coeffA * r1 => p > √5 and r1 = rMinus p!
    have hge : Real.sqrt 5 ≤ p := by
      by_contra hlt5; push_neg at hlt5
      have hrmin_eq : r0 = max 0 (coeffB p / coeffA p) := by unfold r0 rMin; simp [hlt5]
      have hB_pos : coeffB p ≤ 0 := by
        by_contra h; push_neg at h
        have : r0 = coeffB p / coeffA p := by rw [hrmin_eq]; exact max_eq_right (div_pos h (coeffA_pos hp)).le
        have : coeffA p * r1 = coeffB p := by rw [← h01, this, mul_div_cancel₀ _ (coeffA_pos hp).ne']
        linarith
      have : r0 = 0 := by rw [hrmin_eq]; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg hB_pos (coeffA_pos hp).le)
      linarith
    have hr1_eq : r1 = rMinus p := by rw [← h01]; unfold r0 rMin; simp [not_lt.mpr hge]
    have hx1_eq : x1 = Real.sqrt r1 := by show xPlus r1 p = Real.sqrt r1; rw [hr1_eq]; exact xPlus_eq_sqrt_rMinus_of_ge hp hge
    have hx1_sq : x1 ^ 2 = r1 := by rw [hx1_eq, Real.sq_sqrt hr1.le]
    have h2ν : 2 * ν * x1 = 3 * r1 - p ^ 2 := by dsimp [φ] at hφ1; linarith
    have hneg : 2 * ν - 4 * x1 < 0 := by
      have hx1_pos : 0 < x1 := xPlus_pos hp hr1.le
      nlinarith [sq_pos_of_pos hp]
    have hφ_lt : φ x2 < φ x1 := by dsimp [φ]; nlinarith
    linarith
  · have hr01 : r0 < r1 := lt_of_le_of_ne hm1.1 h01
    have hx01_lt : x0 < x1 := xPlus_strictMonoOn hp (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hm1.1) hr01
    by_cases hφ0_lt : φ x0 < r0
    · -- φ(x0) < r0 < p^2 = φ(0) => x0 > ν => φ strictly decreasing on [x0, x2], contradiction!
      have hr0_lt : r0 < p ^ 2 := rMin_lt_sq hp
      have hx0_pos : 0 < x0 := xPlus_pos hp (rMin_nonneg hp)
      have hx0_gt_nu : ν < x0 := by dsimp [φ] at hφ0_lt; nlinarith
      have hφ_lt : φ x1 < φ x0 := by dsimp [φ]; nlinarith
      linarith
    · push_neg at hφ0_lt
      -- Use strict concavity of xPlus and concavity of φ!
      set t := (r1 - r0) / (r2 - r0)
      have ht0 : 0 < t := div_pos (by linarith) (by linarith)
      have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hcomb_r : (1 - t) * r0 + t * r2 = r1 := by
        dsimp [t]; field_simp [(sub_pos.mpr (hr01.trans hlt)).ne']; ring
      have hx_conc := (xPlus_strictConcaveOn hp).2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hm2.1) (hr01.trans hlt).ne
        (show 0 < 1 - t by linarith) ht0 (by ring : (1 - t) + t = 1)
      simp only [smul_eq_mul] at hx_conc
      rw [hcomb_r] at hx_conc
      -- x1 > (1 - t) * x0 + t * x2 => s := (x1 - x0)/(x2 - x0) > t!
      set s := (x1 - x0) / (x2 - x0)
      have hs0 : 0 < s := div_pos (by linarith) (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have ht_lt_s : t < s := by
        rw [lt_div_iff₀ (by linarith : 0 < x2 - x0)]
        linarith
      have hcomb_x : (1 - s) * x0 + s * x2 = x1 := by
        dsimp [s]; field_simp [(sub_pos.mpr (hx01_lt.trans hx12)).ne']; ring
      have hφ_conc : (1 - s) * φ x0 + s * φ x2 ≤ φ x1 := by
        have hdiff : φ x1 - ((1 - s) * φ x0 + s * φ x2) = 2 * s * (1 - s) * (x2 - x0) ^ 2 := by
          dsimp [φ]; rw [← hcomb_x]; ring
        have : 0 ≤ 2 * s * (1 - s) * (x2 - x0) ^ 2 := by positivity
        linarith
      have hlin : r1 < (1 - s) * r0 + s * r2 := by
        have : (1 - s) * r0 + s * r2 - r1 = (s - t) * (r2 - r0) := by
          rw [← hcomb_r]; ring
        nlinarith
      have h1 : (1 - s) * r0 + s * r2 ≤ (1 - s) * φ x0 + s * φ x2 := by
        nlinarith
      linarith

end Lemma35

/-! ### Part 4: Theorem 4.1, Section 4.1 critical points, and Theorem 4.2 (large `ν`) -/

namespace Part4

private lemma rMinus_ge_half_sq {p : ℝ} (hp4 : 4 ≤ p) : p ^ 2 / 2 ≤ rMinus p := by
  rw [rMinus_eq (by linarith)]
  have h1 : Real.sqrt (9 + 4 * p) ≤ 3 + p / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  nlinarith

private lemma sq_sub_rMinus_ge {p : ℝ} (hp4 : 4 ≤ p) : 2 * p ≤ p ^ 2 - rMinus p := by
  rw [rMinus_eq (by linarith)]
  have h1 : (5 : ℝ) ≤ Real.sqrt (9 + 4 * p) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  nlinarith

private lemma FpDeriv_rMinus_le_sqrt8 {p : ℝ} (hp4 : 4 ≤ p) :
    FpDeriv p (Real.sqrt (rMinus p)) ≤ Real.sqrt 8 := by
  have hp : 0 < p := by linarith
  rw [← Part3.Gp_eq_FpDeriv_at_rMinus hp]; unfold Part3.Gp
  have hrm_ge : p ^ 2 / 2 ≤ rMinus p := rMinus_ge_half_sq hp4
  have hgap : 2 * p ≤ p ^ 2 - rMinus p := sq_sub_rMinus_ge hp4
  have hrm_pos : 0 < rMinus p := by nlinarith
  have hz_pos : 0 < Real.sqrt (rMinus p) := Real.sqrt_pos.mpr hrm_pos
  have hz_ge : p / Real.sqrt 2 ≤ Real.sqrt (rMinus p) := by
    rw [Real.le_sqrt (by positivity) hrm_pos.le]
    have : (p / Real.sqrt 2) ^ 2 = p ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    rw [this]; exact hrm_ge
  have hz2 : Real.sqrt (rMinus p) ^ 2 = rMinus p := Real.sq_sqrt hrm_pos.le
  have ht1 : p / Real.sqrt (rMinus p) ≤ Real.sqrt 2 := by
    calc p / Real.sqrt (rMinus p) ≤ p / (p / Real.sqrt 2) :=
          div_le_div_of_nonneg_left hp.le (by positivity) hz_ge
      _ = Real.sqrt 2 := by field_simp [hp.ne']
  have ht2 : 2 * p ^ 2 / (Real.sqrt (rMinus p) * (p ^ 2 - Real.sqrt (rMinus p) ^ 2)) ≤ Real.sqrt 2 := by
    rw [hz2]
    calc 2 * p ^ 2 / (Real.sqrt (rMinus p) * (p ^ 2 - rMinus p))
        ≤ 2 * p ^ 2 / ((p / Real.sqrt 2) * (2 * p)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hz_ge hgap (by linarith) hz_pos.le)
      _ = Real.sqrt 2 := by field_simp [hp.ne']
  have h8 : Real.sqrt 2 + Real.sqrt 2 = Real.sqrt 8 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  linarith

-- For p > max 4 (√8 * ν), MFun has a unique global minimizer r_* < 4 ν^2 < rMinus p.
private lemma large_p_global_min {ν p : ℝ} (hν : 0 < ν) (hp_gt : max 4 (Real.sqrt 8 * ν) < p) :
    ∃ rStar : ℝ, 0 < rStar ∧ rStar < 4 * ν ^ 2 ∧ rStar < rMinus p ∧
      IsMinOn (fun r => MFun r p ν) (Set.Ici 0) rStar ∧
      ∀ r : ℝ, 0 ≤ r → MFun r p ν = MFun rStar p ν → r = rStar := by
  have hp4 : 4 < p := (le_max_left _ _).trans_lt hp_gt
  have hp_nu : Real.sqrt 8 * ν < p := (le_max_right _ _).trans_lt hp_gt
  have hp : 0 < p := by linarith
  have hge5 : Real.sqrt 5 ≤ p := by
    have : Real.sqrt 5 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
  have hF1_le : FpDeriv p (Real.sqrt (rMinus p)) ≤ Real.sqrt 8 := FpDeriv_rMinus_le_sqrt8 hp4.le
  have hF1_pos : 0 < FpDeriv p (Real.sqrt (rMinus p)) := by linarith [Part3.one_lt_FpDeriv_rMinus hp]
  have hν_lt1 : ν < p / FpDeriv p (Real.sqrt (rMinus p)) := by
    rw [lt_div_iff₀ hF1_pos]
    calc ν * FpDeriv p (Real.sqrt (rMinus p)) ≤ ν * Real.sqrt 8 := mul_le_mul_of_nonneg_left hF1_le hν.le
      _ = Real.sqrt 8 * ν := mul_comm _ _
      _ < p := hp_nu
  obtain ⟨_, hcase1, _, _, _, _⟩ := Part3.lemma3_4 ν p hν hp
  obtain ⟨rLo, rHi, hrLo_pos, hrLo_lt, hrHi_gt, hrHi_lt, hmin, _, hcrit⟩ := hcase1 hν_lt1
  have h1 := clause1 ν p hν hp
  have hM := (h1.2.2.2.2.2.2.2.2.2.1 hge5).1
  have hrm_pos := rMinus_pos hp
  have hrm_lt := rMinus_lt_sq hp
  have hsq_lt := sq_lt_rPlus hp
  have hrp_pos : 0 < rPlus p := (sq_pos_of_pos hp).trans hsq_lt
  have hK_gt_F1 : FpDeriv p (Real.sqrt (rMinus p)) < p / ν := by
    rw [lt_div_iff₀ hν]; linarith [(lt_div_iff₀ hF1_pos).mp hν_lt1]
  have hGp_Lo : Part3.Gp p (Real.sqrt rLo) = p / ν := by
    have h0 : deriv (fun t => H0 t p ν) rLo = 0 := (hcrit rLo hrLo_pos (hrLo_lt.trans hrm_lt).ne).mpr (Or.inl rfl)
    rw [Part3.deriv_H0_eq_Gp hν.ne' hp hrLo_pos (hrLo_lt.trans hrm_lt).ne, mul_eq_zero] at h0
    rcases h0 with h | h
    · exact absurd h (div_pos hν hp).ne'
    · linarith
  have hGp_Hi : Part3.Gp p (Real.sqrt rHi) = p / ν := by
    have h0 : deriv (fun t => H0 t p ν) rHi = 0 := (hcrit rHi (hrm_pos.trans hrHi_gt) hrHi_lt.ne).mpr (Or.inr rfl)
    rw [Part3.deriv_H0_eq_Gp hν.ne' hp (hrm_pos.trans hrHi_gt) hrHi_lt.ne, mul_eq_zero] at h0
    rcases h0 with h | h
    · exact absurd h (div_pos hν hp).ne'
    · linarith
  -- rLo < 4 * ν^2!
  have hrLo_lt_4nu : rLo < 4 * ν ^ 2 := by
    have hsr_pos : 0 < Real.sqrt rLo := Real.sqrt_pos.mpr hrLo_pos
    have hsr_eq : p / Real.sqrt rLo + 2 * p ^ 2 / (Real.sqrt rLo * (p ^ 2 - rLo)) = p / ν := by
      have := hGp_Lo; unfold Part3.Gp at this; rwa [Real.sq_sqrt hrLo_pos.le] at this
    have hgap : 2 * p < p ^ 2 - rLo := by linarith [sq_sub_rMinus_ge hp4.le]
    have h1' : p / ν = (p / Real.sqrt rLo) * (1 + 2 * p / (p ^ 2 - rLo)) := by
      rw [← hsr_eq]
      field_simp [hsr_pos.ne', (show p ^ 2 - rLo ≠ 0 by linarith)]
    have h2' : 1 + 2 * p / (p ^ 2 - rLo) < 2 := by
      have : 2 * p / (p ^ 2 - rLo) < 1 := (div_lt_one (by linarith)).mpr hgap
      linarith
    have h3' : Real.sqrt rLo < 2 * ν := by
      have heq : p / ν < (p / Real.sqrt rLo) * 2 := by rw [h1']; exact mul_lt_mul_of_pos_left h2' (div_pos hp hsr_pos)
      have h4 : p < 2 * ν * p / Real.sqrt rLo := by
        have h' := (div_lt_iff₀ hν).mp heq
        calc p < p / Real.sqrt rLo * 2 * ν := h'
          _ = 2 * ν * p / Real.sqrt rLo := by ring
      have h5 : p * Real.sqrt rLo < 2 * ν * p := (lt_div_iff₀ hsr_pos).mp h4
      nlinarith
    have hms := mul_self_lt_mul_self hsr_pos.le h3'
    rw [Real.mul_self_sqrt hrLo_pos.le] at hms
    calc rLo = Real.sqrt rLo * Real.sqrt rLo := (Real.mul_self_sqrt hrLo_pos.le).symm
      _ < 2 * ν * (2 * ν) := mul_self_lt_mul_self hsr_pos.le h3'
      _ = 4 * ν ^ 2 := by ring
  -- H0 strictly anti on [0, rLo], strictly mono on [rLo, rMinus p]
  have hH0_anti : StrictAntiOn (fun r => H0 r p ν) (Set.Icc 0 rLo) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (continuousOn_H0_Ico hp).mono (fun r hr => ⟨hr.1, hr.2.trans_lt (hrLo_lt.trans hrm_lt)⟩)
    · intro r hr
      rw [interior_Icc] at hr
      rw [Part3.deriv_H0_eq_Gp hν.ne' hp hr.1 (hr.2.trans (hrLo_lt.trans hrm_lt)).ne]
      have hs_lt : Real.sqrt r < Real.sqrt rLo := Real.sqrt_lt_sqrt hr.1.le hr.2
      have hgt := hGp_Lo ▸ Part3.Gp_strictAnti_left hp ⟨Real.sqrt_pos.mpr hr.1, hs_lt.le.trans (Real.sqrt_le_sqrt hrLo_lt.le)⟩
        ⟨Real.sqrt_pos.mpr hrLo_pos, Real.sqrt_le_sqrt hrLo_lt.le⟩ hs_lt
      exact mul_neg_of_pos_of_neg (div_pos hν hp) (by linarith)
  have hH0_mono : StrictMonoOn (fun r => H0 r p ν) (Set.Icc rLo (rMinus p)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (continuousOn_H0_Ico hp).mono (fun r hr => ⟨hrLo_pos.le.trans hr.1, hr.2.trans_lt hrm_lt⟩)
    · intro r hr
      rw [interior_Icc] at hr
      rw [Part3.deriv_H0_eq_Gp hν.ne' hp (hrLo_pos.trans hr.1) (hr.2.trans hrm_lt).ne]
      have hs_gt : Real.sqrt rLo < Real.sqrt r := Real.sqrt_lt_sqrt hrLo_pos.le hr.1
      have hlt' := hGp_Lo ▸ Part3.Gp_strictAnti_left hp ⟨Real.sqrt_pos.mpr hrLo_pos, Real.sqrt_le_sqrt hrLo_lt.le⟩
        ⟨Real.sqrt_pos.mpr (hrLo_pos.trans hr.1), Real.sqrt_le_sqrt hr.2.le⟩ hs_gt
      exact mul_pos (div_pos hν hp) (by linarith)
  -- H0 strictly mono on [rPlus p, ∞)
  have hH0_mono_hi : StrictMonoOn (fun r => H0 r p ν) (Set.Ici (rPlus p)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact (continuousOn_H0_Ioi hp).mono (fun r hr => hsq_lt.trans_le hr)
    · intro r hr
      have hr' : rPlus p < r := by simpa [interior_Ici] using hr
      rw [Part3.deriv_H0_eq_Gp hν.ne' hp (hrp_pos.trans hr') (hsq_lt.trans hr').ne']
      have hlt1 : Part3.Gp p (Real.sqrt r) ≤ FpDeriv p (Real.sqrt (rPlus p)) := by
        rw [← Part3.Gp_eq_FpDeriv_at_rPlus hp]
        exact (Part3.Gp_strictAnti_right hp).antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Real.sqrt_le_sqrt hr'.le)) (Real.sqrt_le_sqrt hr'.le)
      have hlt2 : FpDeriv p (Real.sqrt (rPlus p)) < 1 := Part3.FpDeriv_rPlus_lt_one hp
      have hlt3 : 1 < FpDeriv p (Real.sqrt (rMinus p)) := Part3.one_lt_FpDeriv_rMinus hp
      exact mul_pos (div_pos hν hp) (by linarith)
  -- On [rMinus p, rPlus p], Hhat(r) > Hhat(rMinus p) for r > rMinus p!
  have hHh_dpos_rm : 0 < deriv (fun r => Hhat r p ν) (rMinus p) := by
    rw [← (h1.2.2.2.2.2.2.1 hge5).2, Part3.deriv_H0_eq_Gp hν.ne' hp hrm_pos hrm_lt.ne, Part3.Gp_eq_FpDeriv_at_rMinus hp]
    exact mul_pos (div_pos hν hp) (by linarith)
  have hHh_dpos_rp : 0 < deriv (fun r => Hhat r p ν) (rPlus p) := by
    rw [← h1.2.2.2.2.2.1, Part3.deriv_H0_eq_Gp hν.ne' hp hrp_pos hsq_lt.ne', Part3.Gp_eq_FpDeriv_at_rPlus hp]
    have h1' := Part3.FpDeriv_rPlus_lt_one hp
    have h2' := Part3.one_lt_FpDeriv_rMinus hp
    exact mul_pos (div_pos hν hp) (by linarith)
  have hArB_pos_Icc : ∀ r ∈ Set.Icc (rMinus p) (rPlus p), 0 < coeffA p * r - coeffB p := by
    intro r hr
    have hpr : p < rMinus p := lt_of_le_of_ne ((p_le_rMinus_iff hp).mpr hge5)
      (Ne.symm (mt (rMinus_eq_p_iff hp).mp (by have : Real.sqrt 5 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith)))
    have hArB_rm : 0 < coeffA p * rMinus p - coeffB p := by rw [ArB_rMinus hp]; exact sq_pos_of_pos (sub_pos.mpr hpr)
    nlinarith [coeffA_pos hp, hr.1]
  have hrmin_eq : rMin p = rMinus p := by unfold rMin; simp [not_lt.mpr hge5]
  have hHh_gt_rm : ∀ r ∈ Set.Ioc (rMinus p) (rPlus p), Hhat (rMinus p) p ν < Hhat r p ν := by
    intro r hr
    by_contra hle; push_neg at hle
    have hcont : ContinuousOn (fun s => Hhat s p ν) (Set.Icc (rMinus p) (rPlus p)) :=
      hrmin_eq ▸ continuousOn_Hhat hp
    -- Step 1: pick x near rMinus+ with Hhat x > Hhat (rMinus), so max rd on [rMinus, r] lies in (rMinus, r).
    have hrm_up : ∃ x ∈ Set.Ioo (rMinus p) r, Hhat (rMinus p) p ν < Hhat x p ν := by
      have hd_rm := hasDerivAt_Hhat_r hp hrm_pos.le ⟨hrmin_eq.le, (rMinus_lt_rPlus hp).le⟩
        (hArB_pos_Icc _ ⟨le_rfl, (rMinus_lt_rPlus hp).le⟩) (ν := ν)
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hd_rm).mono_left
        (nhdsWithin_mono (rMinus p) (fun x (hx : x ∈ Set.Ioi (rMinus p)) => hx.ne'))
      rw [← hd_rm.deriv] at hlim
      obtain ⟨x, hx_gt, hx_lt, hx_sl⟩ := (Filter.Eventually.and (show ∀ᶠ x in 𝓝[>] (rMinus p), rMinus p < x from self_mem_nhdsWithin)
        (Filter.Eventually.and (nhdsWithin_le_nhds (gt_mem_nhds hr.1)) (hlim.eventually (lt_mem_nhds hHh_dpos_rm)))).exists
      rw [slope_def_field] at hx_sl
      have hpos : 0 < Hhat x p ν - Hhat (rMinus p) p ν := by
        have h := mul_pos hx_sl (sub_pos.mpr hx_gt)
        rwa [div_mul_cancel₀ _ (sub_pos.mpr hx_gt).ne'] at h
      exact ⟨x, ⟨hx_gt, hx_lt⟩, by linarith⟩
    obtain ⟨xr, hxr_mem, hxr_gt⟩ := hrm_up
    obtain ⟨rd, hrd_mem, hrd_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hr.1.le) (hcont.mono (Set.Icc_subset_Icc_right hr.2))
    have hrd_gt : Hhat (rMinus p) p ν < Hhat rd p ν :=
      hxr_gt.trans_le (hrd_max ⟨hxr_mem.1.le, hxr_mem.2.le⟩)
    have hrd_ne_rm : rd ≠ rMinus p := by intro h; rw [h] at hrd_gt; exact lt_irrefl _ hrd_gt
    have hrd_ne_r : rd ≠ r := by intro h; rw [h] at hrd_gt; linarith
    have hrd_ioo : rd ∈ Set.Ioo (rMinus p) r :=
      ⟨lt_of_le_of_ne hrd_mem.1 (Ne.symm hrd_ne_rm), lt_of_le_of_ne hrd_mem.2 hrd_ne_r⟩
    have hd_rd := hasDerivAt_Hhat_r hp (hrm_pos.trans hrd_ioo.1).le
      ⟨hrmin_eq ▸ hrd_ioo.1.le, (hrd_ioo.2.trans_le hr.2).le⟩
      (hArB_pos_Icc rd ⟨hrd_ioo.1.le, (hrd_ioo.2.trans_le hr.2).le⟩) (ν := ν)
    have hmax_rd : IsLocalMax (fun s => Hhat s p ν) rd := by
      filter_upwards [Ioo_mem_nhds hrd_ioo.1 hrd_ioo.2] with s hs
      exact hrd_max ⟨hs.1.le, hs.2.le⟩
    have hrd_crit : HasDerivAt (fun s => Hhat s p ν) 0 rd := by
      have h0 := hmax_rd.deriv_eq_zero; rw [← h0, hd_rd.deriv]; exact hd_rd
    -- Step 2: min rc on [rd, rPlus p] lies in (rd, rPlus p) since Hhat r < Hhat rd and Hhat'(rPlus) > 0!
    obtain ⟨rc, hrc_mem, hrc_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (hrd_ioo.2.trans_le hr.2).le)
      (hcont.mono (Set.Icc_subset_Icc_left hrd_ioo.1.le))
    have hrc_ne_rd : rc ≠ rd := by
      intro h; rw [h] at hrc_min
      have hmin_r : Hhat rd p ν ≤ Hhat r p ν := hrc_min ⟨hrd_ioo.2.le, hr.2⟩
      linarith only [hmin_r, hrd_gt, hle]
    have hrc_ne_rp : rc ≠ rPlus p := by
      intro h; rw [h] at hrc_min
      have hd_rp := hasDerivAt_Hhat_r hp hrp_pos.le ⟨hrmin_eq ▸ (rMinus_lt_rPlus hp).le, le_rfl⟩
        (hArB_pos_Icc _ ⟨(rMinus_lt_rPlus hp).le, le_rfl⟩) (ν := ν)
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hd_rp).mono_left
        (nhdsWithin_mono (rPlus p) (fun x (hx : x ∈ Set.Iio (rPlus p)) => hx.ne))
      rw [← hd_rp.deriv] at hlim
      obtain ⟨x, hx_lt, hx_gt, hx_sl⟩ := (Filter.Eventually.and (show ∀ᶠ x in 𝓝[<] (rPlus p), x < rPlus p from self_mem_nhdsWithin)
        (Filter.Eventually.and (nhdsWithin_le_nhds (lt_mem_nhds (hrd_ioo.2.trans_le hr.2))) (hlim.eventually (lt_mem_nhds hHh_dpos_rp)))).exists
      rw [slope_def_field] at hx_sl
      have hneg : Hhat x p ν - Hhat (rPlus p) p ν < 0 := by
        have h' := mul_neg_of_pos_of_neg hx_sl (sub_neg.mpr hx_lt)
        rwa [div_mul_cancel₀ _ (sub_neg.mpr hx_lt).ne] at h'
      have hmin_x : Hhat (rPlus p) p ν ≤ Hhat x p ν := hrc_min ⟨hx_gt.le, hx_lt.le⟩
      linarith only [hmin_x, hneg]
    have hrc_ioo : rc ∈ Set.Ioo rd (rPlus p) :=
      ⟨lt_of_le_of_ne hrc_mem.1 (Ne.symm hrc_ne_rd), lt_of_le_of_ne hrc_mem.2 hrc_ne_rp⟩
    have hd_rc := hasDerivAt_Hhat_r hp (hrm_pos.trans (hrd_ioo.1.trans hrc_ioo.1)).le
      ⟨hrmin_eq ▸ (hrd_ioo.1.trans hrc_ioo.1).le, hrc_ioo.2.le⟩
      (hArB_pos_Icc rc ⟨(hrd_ioo.1.trans hrc_ioo.1).le, hrc_ioo.2.le⟩) (ν := ν)
    have hmin_rc : IsLocalMin (fun s => Hhat s p ν) rc := by
      filter_upwards [Ioo_mem_nhds hrc_ioo.1 hrc_ioo.2] with s hs
      exact hrc_min ⟨hs.1.le, hs.2.le⟩
    have hrc_crit : HasDerivAt (fun s => Hhat s p ν) 0 rc := by
      have h0 := hmin_rc.deriv_eq_zero; rw [← h0, hd_rc.deriv]; exact hd_rc
    have heq_cd := Lemma35.lemma3_5 hν hp
      ⟨hrmin_eq ▸ hrd_ioo.1.le, (hrd_ioo.2.trans_le hr.2).le⟩ (hrm_pos.trans hrd_ioo.1)
      (sub_pos.mp (hArB_pos_Icc rd ⟨hrd_ioo.1.le, (hrd_ioo.2.trans_le hr.2).le⟩))
      ⟨hrmin_eq ▸ (hrd_ioo.1.trans hrc_ioo.1).le, hrc_ioo.2.le⟩ (hrm_pos.trans (hrd_ioo.1.trans hrc_ioo.1))
      (sub_pos.mp (hArB_pos_Icc rc ⟨(hrd_ioo.1.trans hrc_ioo.1).le, hrc_ioo.2.le⟩))
      hrd_crit hrc_crit
    exact hrc_ioo.1.ne heq_cd
  have hM_Lo : MFun rLo p ν = H0 rLo p ν := by rw [hM rLo hrLo_pos.le, if_neg (by intro h; linarith [h.1])]
  have hstrict : ∀ r : ℝ, 0 ≤ r → r ≠ rLo → MFun rLo p ν < MFun r p ν := by
    intro r hr hne
    rw [hM_Lo, hM r hr]
    by_cases h1 : r < rMinus p
    · rw [if_neg (by intro h; linarith [h.1])]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hH0_anti ⟨hr, hlt.le⟩ ⟨hrLo_pos.le, le_rfl⟩ hlt
      · exact hH0_mono ⟨le_rfl, hrLo_lt.le⟩ ⟨hgt.le, h1.le⟩ hgt
    · push_neg at h1
      have hrm_gt : H0 rLo p ν < H0 (rMinus p) p ν := hH0_mono ⟨le_rfl, hrLo_lt.le⟩ ⟨hrLo_lt.le, le_rfl⟩ hrLo_lt
      have hHh_rm : Hhat (rMinus p) p ν = H0 (rMinus p) p ν := (Hhat_eq_H0_at_rMinus_of_ge hp hge5).symm
      by_cases h2 : r ≤ rPlus p
      · rw [if_pos ⟨h1, h2⟩]
        by_cases heq : r = rMinus p
        · subst heq; linarith
        · exact (hrm_gt.trans_eq hHh_rm.symm).trans (hHh_gt_rm r ⟨lt_of_le_of_ne h1 (Ne.symm heq), h2⟩)
      · push_neg at h2
        rw [if_neg (by intro h; linarith [h.2])]
        have hrp_gt : Hhat (rMinus p) p ν < H0 (rPlus p) p ν := by
          rw [Hhat_eq_H0_at_rPlus hp]; exact hHh_gt_rm (rPlus p) ⟨rMinus_lt_rPlus hp, le_rfl⟩
        exact ((hrm_gt.trans_eq hHh_rm.symm).trans hrp_gt).trans (hH0_mono_hi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h2.le) h2)
  refine ⟨rLo, hrLo_pos, hrLo_lt_4nu, hrLo_lt, ?_, ?_⟩
  · intro r hr
    by_cases h : r = rLo
    · have heq : MFun r p ν = MFun rLo p ν := congrArg (fun t => MFun t p ν) h
      exact heq.ge
    · exact (hstrict r hr h).le
  · intro r hr heq
    by_contra hne; exact (hstrict r hr hne).ne' heq

-- Joint continuity of MFun on (Ici 0 ×ˢ Ici 0) for fixed ν > 0!
private lemma continuousOn_MFun_joint {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (fun q : ℝ × ℝ => MFun q.2 q.1 ν) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  -- Helper: MFun r 0 ν = r - 2 ν √r
  have hM0 : ∀ r : ℝ, 0 ≤ r → MFun r 0 ν = r - 2 * ν * Real.sqrt r := by
    intro r hr
    unfold MFun
    have hEq : ∀ x ∈ Set.Ioi (Real.sqrt r), hFun x r 0 ν = r - 2 * ν * x := by
      intro x hx
      unfold hFun
      have hx2 : r < x ^ 2 := by
        have hms := mul_self_lt_mul_self (Real.sqrt_nonneg r) hx
        rw [Real.mul_self_sqrt hr, ← sq] at hms; exact hms
      have hpos : 0 < 2 * x ^ 2 - r := by linarith
      have hsimp : ((0 - x) ^ 2 + x ^ 2 - r) / ((0 + x) ^ 2 + x ^ 2 - r) = 1 := by
        have : (0 - x) ^ 2 + x ^ 2 - r = 2 * x ^ 2 - r := by ring
        have : (0 + x) ^ 2 + x ^ 2 - r = 2 * x ^ 2 - r := by ring
        rw [‹(0 - x) ^ 2 + x ^ 2 - r = _›, ‹(0 + x) ^ 2 + x ^ 2 - r = _›, div_self hpos.ne']
      rw [hsimp, Real.log_one]; ring
    apply IsLUB.csSup_eq
    · constructor
      · rintro _ ⟨x, hx, rfl⟩
        dsimp only; rw [hEq x hx]
        have : Real.sqrt r < x := hx
        nlinarith [hν]
      · intro b hb
        have hlim : Tendsto (fun n : ℕ => r - 2 * ν * (Real.sqrt r + 1 / (n + 1 : ℝ))) atTop
            (𝓝 (r - 2 * ν * Real.sqrt r)) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using ((h0.const_add (Real.sqrt r)).const_mul (2 * ν)).const_sub r
        refine le_of_tendsto hlim (Eventually.of_forall fun n => hb ?_)
        exact ⟨Real.sqrt r + 1 / (n + 1 : ℝ), by show Real.sqrt r < _; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity],
          hEq _ (by show Real.sqrt r < _; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])⟩
    · exact ⟨_, ⟨Real.sqrt r + 1, by show Real.sqrt r < _; linarith, rfl⟩⟩
  -- For any (p0, r0) with p0 = 0, use the uniform squeeze bound on MFun r p ν!
  rintro ⟨p0, r0⟩ ⟨hp0, hr0⟩
  by_cases h0 : p0 = 0
  · subst h0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set R := r0 + 2
    set c := 4 * (Real.sqrt R + 1)
    have hc_pos : 0 < c := by positivity
    -- Pick δ so that for |r - r0| < δ and 0 ≤ p < δ:
    -- 1. |r - 2ν√r - (r0 - 2ν√r0)| < ε/2
    -- 2. 2 ν p^(1/4) < ε/4
    -- 3. ν * |log(1 - c * √p)| < ε/4
    have hc0 : ContinuousAt (fun r => r - 2 * ν * Real.sqrt r) r0 := by fun_prop
    obtain ⟨δ1, hδ1, hδ1_bd⟩ := Metric.continuousAt_iff.mp hc0 (ε / 2) (by linarith)
    set t := min (1 / (2 * c)) (min (ε / (8 * ν)) (ε / (8 * ν * c)))
    have ht_pos : 0 < t := by positivity
    set δ := min (min δ1 1) (t ^ 4)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, ?_⟩
    rintro ⟨p, r⟩ ⟨hp, hr⟩ hdist
    have hp_lt : p < δ := by
      have : |p - 0| < δ := (le_max_left _ _).trans_lt hdist
      rwa [sub_zero, abs_of_nonneg hp] at this
    have hr_lt : |r - r0| < δ := (le_max_right _ _).trans_lt hdist
    have hbase : |(r - 2 * ν * Real.sqrt r) - (r0 - 2 * ν * Real.sqrt r0)| < ε / 2 :=
      hδ1_bd (hr_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hdiff_M : |MFun r p ν - (r - 2 * ν * Real.sqrt r)| < ε / 2 := by
      by_cases hpeq : p = 0
      · subst hpeq; rw [hM0 r hr, sub_self, abs_zero]; linarith
      have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hpeq)
      have hM_le : MFun r p ν ≤ r - 2 * ν * Real.sqrt r := by
        apply csSup_le (⟨hFun (Real.sqrt r + 1) r p ν, Real.sqrt r + 1, by show Real.sqrt r < _; linarith, rfl⟩ : ((fun y => hFun y r p ν) '' Set.Ioi (Real.sqrt r)).Nonempty)
        rintro _ ⟨x, hx, rfl⟩
        dsimp only; unfold hFun
        have hlog := hFun_log_nonpos hν hp_pos hr (Set.mem_Ioi.mp hx).le
        have hx' : Real.sqrt r < x := hx
        nlinarith [hν, hlog, hx']
      -- Lower bound by evaluating at x = √r + s where s = √(√p) = p^(1/4)!
      set s := Real.sqrt (Real.sqrt p)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp_pos)
      have hs_lt_t : s < t := by
        have hpt : p < t ^ 4 := hp_lt.trans_le (min_le_right _ _)
        have hsp : Real.sqrt p < t ^ 2 := by
          rw [Real.sqrt_lt' (by positivity)]; nlinarith
        rw [Real.sqrt_lt' ht_pos]; exact hsp
      have hs2 : s ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
      have hr_le_R : r ≤ R := by
        have : |r - r0| < 1 := hr_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        linarith [(abs_lt.mp this).2]
      have hp_lt1 : p < 1 := hp_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hs_lt1 : s < 1 := by
        have : Real.sqrt p < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
        rw [Real.sqrt_lt' (by norm_num)]; simpa using this
      set x := Real.sqrt r + s
      have hx_gt : Real.sqrt r < x := by linarith
      have hx_le : x ≤ Real.sqrt R + 1 := by linarith [Real.sqrt_le_sqrt hr_le_R]
      have hx2_sub : Real.sqrt p ≤ x ^ 2 - r := by
        have h1 : x ^ 2 = r + 2 * Real.sqrt r * s + s ^ 2 := by
          dsimp [x]; have := Real.sq_sqrt hr; nlinarith
        rw [h1, hs2]; nlinarith [Real.sqrt_nonneg r]
      have hden_ge : Real.sqrt p ≤ (p + x) ^ 2 + x ^ 2 - r := by
        nlinarith [sq_nonneg (p + x)]
      have hratio_ge : 1 - c * Real.sqrt p ≤ ((p - x) ^ 2 + x ^ 2 - r) / ((p + x) ^ 2 + x ^ 2 - r) := by
        have hD := hDen_pos hp_pos hr hx_gt.le
        have hdif : ((p - x) ^ 2 + x ^ 2 - r) / ((p + x) ^ 2 + x ^ 2 - r) =
            1 - 4 * p * x / ((p + x) ^ 2 + x ^ 2 - r) := by
          field_simp [hD.ne']; ring
        rw [hdif]
        have hfrac : 4 * p * x / ((p + x) ^ 2 + x ^ 2 - r) ≤ c * Real.sqrt p := by
          calc 4 * p * x / ((p + x) ^ 2 + x ^ 2 - r)
              ≤ 4 * p * x / Real.sqrt p := div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hp_pos) hden_ge
            _ = 4 * x * Real.sqrt p := by
                have hsp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
                field_simp [(Real.sqrt_pos.mpr hp_pos).ne']; nlinarith
            _ ≤ c * Real.sqrt p := by dsimp [c]; nlinarith [Real.sqrt_nonneg p]
        linarith
      have hcs_lt : c * Real.sqrt p ≤ 1 / 2 := by
        have hsp_lt : Real.sqrt p < t ^ 2 := by
          rw [← hs2]; exact pow_lt_pow_left₀ hs_lt_t hs_pos.le (by norm_num)
        have ht_le : t ≤ 1 / (2 * c) := min_le_left _ _
        have ht1 : t ≤ 1 := ht_le.trans (by rw [div_le_one (by positivity)]; dsimp [c]; linarith only [Real.sqrt_nonneg R])
        have ht2_le : t ^ 2 ≤ 1 / (2 * c) := by
          calc t ^ 2 = t * t := sq t
            _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht1 ht_pos.le
            _ = t := mul_one t
            _ ≤ 1 / (2 * c) := ht_le
        calc c * Real.sqrt p ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left (hsp_lt.le.trans ht2_le) hc_pos.le
          _ = 1 / 2 := by field_simp [hc_pos.ne']
      have hlog_ge : -2 * c * Real.sqrt p ≤ Real.log (1 - c * Real.sqrt p) := by
        have hu_nn : 0 ≤ c * Real.sqrt p := by positivity
        have hden_ge_half : (1 / 2 : ℝ) ≤ 1 - c * Real.sqrt p := by linarith only [hcs_lt]
        have hinv : Real.log ((1 - c * Real.sqrt p)⁻¹) ≤ (1 - c * Real.sqrt p)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith only [hden_ge_half]))
        rw [Real.log_inv] at hinv
        have h2 : (1 - c * Real.sqrt p)⁻¹ - 1 = c * Real.sqrt p / (1 - c * Real.sqrt p) := by
          field_simp [(show 1 - c * Real.sqrt p ≠ 0 by linarith only [hden_ge_half])]; ring
        have h3 : c * Real.sqrt p / (1 - c * Real.sqrt p) ≤ 2 * c * Real.sqrt p := by
          rw [div_le_iff₀ (by linarith only [hden_ge_half])]
          calc c * Real.sqrt p = 2 * c * Real.sqrt p * (1 / 2) := by ring
            _ ≤ 2 * c * Real.sqrt p * (1 - c * Real.sqrt p) :=
                mul_le_mul_of_nonneg_left hden_ge_half (by positivity)
        linarith only [hinv, h2, h3]
      have hbdd : BddAbove ((fun y => hFun y r p ν) '' Set.Ici (Real.sqrt r)) :=
        ⟨r - 2 * ν * Real.sqrt r, by
          rintro _ ⟨y, hy, rfl⟩; dsimp only; unfold hFun
          have hy' : Real.sqrt r ≤ y := hy
          nlinarith only [hν, hFun_log_nonpos hν hp_pos hr hy', hy']⟩
      have hM_ge : hFun x r p ν ≤ MFun r p ν :=
        le_csSup (hbdd.mono (Set.image_mono Set.Ioi_subset_Ici_self)) ⟨x, hx_gt, rfl⟩
      have hlog_mono : Real.log (1 - c * Real.sqrt p) ≤
          Real.log (((p - x) ^ 2 + x ^ 2 - r) / ((p + x) ^ 2 + x ^ 2 - r)) :=
        Real.log_le_log (by linarith) hratio_ge
      have hs_bd : 2 * ν * s < ε / 4 := by
        have hs' : s < ε / (8 * ν) := hs_lt_t.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h := mul_lt_mul_of_pos_left hs' (by positivity : 0 < 2 * ν)
        have hrhs : 2 * ν * (ε / (8 * ν)) = ε / 4 := by field_simp [hν.ne']; ring
        linarith only [h, hrhs]
      have hlog_bd : 2 * ν * c * Real.sqrt p < ε / 4 := by
        have ht1 : t ≤ 1 := (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; dsimp [c]; linarith only [Real.sqrt_nonneg R])
        have hsp_lt2 : Real.sqrt p < t ^ 2 := by rw [← hs2]; exact pow_lt_pow_left₀ hs_lt_t hs_pos.le (by norm_num)
        have hsp_lt : Real.sqrt p < t := hsp_lt2.trans_le (by nlinarith only [ht_pos, ht1])
        have hsp' : Real.sqrt p < ε / (8 * ν * c) := hsp_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have h := mul_lt_mul_of_pos_left hsp' (by positivity : 0 < 2 * ν * c)
        have hrhs : 2 * ν * c * (ε / (8 * ν * c)) = ε / 4 := by field_simp [hν.ne', hc_pos.ne']; ring
        linarith only [h, hrhs]
      have hlow : r - 2 * ν * Real.sqrt r - ε / 2 < MFun r p ν := by
        have hlog_tot : -2 * ν * c * Real.sqrt p ≤ ν * Real.log (((p - x) ^ 2 + x ^ 2 - r) / ((p + x) ^ 2 + x ^ 2 - r)) := by
          have := mul_le_mul_of_nonneg_left (hlog_ge.trans hlog_mono) hν.le
          linarith only [this]
        have hfx : r - 2 * ν * Real.sqrt r - 2 * ν * s - 2 * ν * c * Real.sqrt p ≤ hFun x r p ν := by
          unfold hFun; dsimp only [x]; linarith only [hlog_tot]
        linarith only [hfx, hM_ge, hs_bd, hlog_bd]
      rw [abs_lt]; constructor <;> linarith only [hlow, hM_le, hε]
    rw [Real.dist_eq, hM0 r0 hr0]
    have htri := abs_sub_le (MFun r p ν) (r - 2 * ν * Real.sqrt r) (r0 - 2 * ν * Real.sqrt r0)
    linarith only [htri, hdiff_M, hbase]
  · -- p0 > 0: MFun is continuous jointly by the piecewise formula!
    have hp0_pos : 0 < p0 := lt_of_le_of_ne hp0 (Ne.symm h0)
    have hcont_rm : ContinuousAt rMinus p0 := by
      unfold rMinus coeffA coeffB; fun_prop
    have hcont_rp : ContinuousAt rPlus p0 := by
      unfold rPlus coeffA coeffB; fun_prop
    have hcont_rmin : ContinuousAt rMin p0 := by
      have hcont_BA : ContinuousAt (fun p => max 0 (coeffB p / coeffA p)) p0 :=
        continuousAt_const.max ((by unfold coeffB; fun_prop : ContinuousAt coeffB p0).div
          (by unfold coeffA; fun_prop) (coeffA_pos hp0_pos).ne')
      by_cases hlt : p0 < Real.sqrt 5
      · exact hcont_BA.congr (by filter_upwards [gt_mem_nhds hlt] with p hp; unfold rMin; simp [hp])
      · by_cases hgt : Real.sqrt 5 < p0
        · exact hcont_rm.congr (by filter_upwards [lt_mem_nhds hgt] with p hp; unfold rMin; simp [not_lt.mpr hp.le])
        · have heq5 : p0 = Real.sqrt 5 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          rw [heq5] at hcont_BA hcont_rm ⊢
          have hval : max 0 (coeffB (Real.sqrt 5) / coeffA (Real.sqrt 5)) = rMinus (Real.sqrt 5) := by
            have hp5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
            have hA5 := coeffA_pos hp5
            have hB5 : coeffB (Real.sqrt 5) / coeffA (Real.sqrt 5) = Real.sqrt 5 := by
              rw [div_eq_iff hA5.ne']
              have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
              unfold coeffA coeffB; nlinarith [h5]
            rw [hB5, max_eq_right hp5.le, (rMinus_eq_p_iff hp5).mpr rfl]
          rw [continuousAt_iff_continuous_left_right]
          constructor
          · exact (hcont_BA.continuousWithinAt.congr_of_eventuallyEq
              (by
                filter_upwards [self_mem_nhdsWithin] with p hp
                unfold rMin; split_ifs with hlt
                · rfl
                · have hp5 : p = Real.sqrt 5 := le_antisymm (Set.mem_Iic.mp hp) (not_lt.mp hlt)
                  rw [hp5, hval])
              (by unfold rMin; rw [if_neg (lt_irrefl _), hval]))
          · exact (hcont_rm.continuousWithinAt.congr_of_eventuallyEq
              (by filter_upwards [self_mem_nhdsWithin] with p hp; unfold rMin; rw [if_neg (not_lt.mpr hp)])
              (by unfold rMin; rw [if_neg (lt_irrefl _)]))
    have hcont_Hh : ∀ r' p', 0 < p' → 0 ≤ r' → r' ∈ Set.Icc (rMin p') (rPlus p') →
        ContinuousAt (fun q : ℝ × ℝ => Hhat q.2 q.1 ν) (p', r') := by
      intro r' p' hp' hr' hm'
      have hxge := sqrt_le_xPlus hp' hr' hm'
      have hne : Real.sqrt r' < xPlus r' p' ∨ r' ≠ p' ^ 2 := by
        by_cases h : r' = p' ^ 2
        · left; subst h; exact sqrt_lt_xPlus_of_mem_Ioo hp' hr' ⟨rMinus_lt_sq hp', sq_lt_rPlus hp'⟩
        · exact Or.inr h
      have hN := hNum_pos hr' hxge hne
      have hD := hDen_pos hp' hr' hxge
      have hcx : ContinuousAt (fun q : ℝ × ℝ => xPlus q.2 q.1) (p', r') := by
        unfold xPlus coeffA coeffB; fun_prop
      have hcN : ContinuousAt (fun q : ℝ × ℝ => (q.1 - xPlus q.2 q.1) ^ 2 + xPlus q.2 q.1 ^ 2 - q.2) (p', r') := by fun_prop
      have hcD : ContinuousAt (fun q : ℝ × ℝ => (q.1 + xPlus q.2 q.1) ^ 2 + xPlus q.2 q.1 ^ 2 - q.2) (p', r') := by fun_prop
      have hclog : ContinuousAt (fun q : ℝ × ℝ => Real.log (((q.1 - xPlus q.2 q.1) ^ 2 + xPlus q.2 q.1 ^ 2 - q.2) /
          ((q.1 + xPlus q.2 q.1) ^ 2 + xPlus q.2 q.1 ^ 2 - q.2))) (p', r') :=
        (hcN.div hcD hD.ne').log (div_pos hN hD).ne'
      exact ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => q.2 - 2 * ν * xPlus q.2 q.1) (p', r')).add (hclog.const_mul ν))
    have hcont_H0 : ∀ r' p', 0 < p' → 0 ≤ r' → r' ≠ p' ^ 2 →
        ContinuousWithinAt (fun q : ℝ × ℝ => H0 q.2 q.1 ν) (Set.Ici 0 ×ˢ Set.Ici 0) (p', r') := by
      intro r' p' hp' hr' hne
      have hsub_ne : p' - Real.sqrt r' ≠ 0 := by
        intro h; apply hne; rw [← Real.sq_sqrt hr', show Real.sqrt r' = p' by linarith]
      have hadd_pos : 0 < p' + Real.sqrt r' := by linarith [Real.sqrt_nonneg r']
      have hc : ContinuousAt (fun q : ℝ × ℝ => q.2 - 2 * ν * Real.sqrt q.2 +
          ν * Real.log ((q.1 - Real.sqrt q.2) ^ 2 / (q.1 + Real.sqrt q.2) ^ 2)) (p', r') := by
        refine (by fun_prop : ContinuousAt (fun q : ℝ × ℝ => q.2 - 2 * ν * Real.sqrt q.2) (p', r')).add ?_
        refine ContinuousAt.const_mul ?_ ν
        exact ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => (q.1 - Real.sqrt q.2) ^ 2) (p', r')).div
          (by fun_prop) (sq_pos_of_pos hadd_pos).ne').log
          (div_pos (sq_pos_of_ne_zero hsub_ne) (sq_pos_of_pos hadd_pos)).ne'
      exact hc.continuousWithinAt.congr (fun q hq => H0_eq hq.2) (H0_eq hr')
    -- Formula: MFun r p ν = if r ∈ Icc (rMin p) (rPlus p) then (if r = p^2 then Hhat else max H0 Hhat) else H0.
    have hM_form : ∀ (q : ℝ × ℝ), 0 < q.1 → 0 ≤ q.2 →
        MFun q.2 q.1 ν =
          if q.2 ∈ Set.Icc (rMin q.1) (rPlus q.1) then
            if q.2 = q.1 ^ 2 then Hhat q.2 q.1 ν else max (H0 q.2 q.1 ν) (Hhat q.2 q.1 ν)
          else H0 q.2 q.1 ν := by
      intro q hp hr
      split_ifs with hm hrp
      · rw [MFun_eq_max_in hν hp hr hm, if_pos hrp]
      · rw [MFun_eq_max_in hν hp hr hm, if_neg hrp]
      · exact MFun_eq_of_outside hν hp hr hm
    -- Split into 5 regions for r0 relative to rMin p0 and rPlus p0!
    have hrm_lt_sq0 := rMinus_lt_sq hp0_pos
    have hsq_lt_rp0 := sq_lt_rPlus hp0_pos
    have hrmin_le0 := rMin_le_rMinus hp0_pos
    have hc_proj1 : ContinuousAt (fun q : ℝ × ℝ => q.1) (p0, r0) := continuousAt_fst
    have hc_proj2 : ContinuousAt (fun q : ℝ × ℝ => q.2) (p0, r0) := continuousAt_snd
    by_cases h1 : r0 < rMin p0
    · have hne0 : r0 ≠ p0 ^ 2 := (h1.trans_le hrmin_le0 |>.trans hrm_lt_sq0).ne
      refine (hcont_H0 r0 p0 hp0_pos hr0 hne0).congr_of_eventuallyEq ?_ (by rw [hM_form (p0, r0) hp0_pos hr0, if_neg (by intro h; linarith [h.1])])
      have hev1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (p0, r0), 0 < q.1 ∧ q.2 < rMin q.1 :=
        (Filter.Eventually.and (hc_proj1.eventually (lt_mem_nhds hp0_pos))
          ((hc_proj2.sub (ContinuousAt.comp (g := rMin) hcont_rmin hc_proj1)).eventually (gt_mem_nhds (sub_neg.mpr h1)))).mono
          (fun q ⟨hpq, hsq⟩ => ⟨hpq, sub_neg.mp hsq⟩)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev1] with q hq ⟨hpq, hltq⟩
      rw [hM_form q hpq hq.2, if_neg (by intro h; linarith [h.1])]
    · push_neg at h1
      by_cases h2 : r0 = rMin p0
      · -- At r0 = rMin p0: Hhat ≤ H0 (equality if p0 ≥ √5, ≤ if p0 < √5)!
        have hHh_le0 : Hhat r0 p0 ν ≤ H0 r0 p0 ν := by
          rw [h2]; by_cases hlt5 : p0 < Real.sqrt 5
          · exact Hhat_rMin_le_H0 hν hp0_pos hlt5
          · have hrmin_eq : rMin p0 = rMinus p0 := by unfold rMin; simp [hlt5]
            rw [hrmin_eq, Hhat_eq_H0_at_rMinus_of_ge hp0_pos (not_lt.mp hlt5)]
        have hne0 : r0 ≠ p0 ^ 2 := (h2.le.trans hrmin_le0 |>.trans_lt hrm_lt_sq0).ne
        have hval0 : MFun r0 p0 ν = H0 r0 p0 ν := by
          rw [hM_form (p0, r0) hp0_pos hr0, if_pos ⟨h1, h2.le.trans (hrmin_le0.trans (rMinus_lt_rPlus hp0_pos).le)⟩,
              if_neg hne0, max_eq_left hHh_le0]
        have hcH0 := hcont_H0 r0 p0 hp0_pos hr0 hne0
        have hcHh := (hcont_Hh r0 p0 hp0_pos hr0 ⟨h1, h2.le.trans (hrmin_le0.trans (rMinus_lt_rPlus hp0_pos).le)⟩).continuousWithinAt (s := Set.Ici 0 ×ˢ Set.Ici 0)
        -- Use squeeze: H0 ≤ MFun ≤ max H0 Hhat for q near (p0, r0)!
        have hmax_lim : Tendsto (fun q : ℝ × ℝ => max (H0 q.2 q.1 ν) (Hhat q.2 q.1 ν))
            (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (p0, r0)) (𝓝 (H0 r0 p0 ν)) := by
          rw [← max_eq_left hHh_le0]
          exact hcH0.tendsto.max (hcHh.tendsto : Tendsto (fun q : ℝ × ℝ => Hhat q.2 q.1 ν) _ (𝓝 (Hhat r0 p0 ν)))
        rw [ContinuousWithinAt, hval0]
        have hmax_lim' : Tendsto (fun q : ℝ × ℝ => max (H0 q.2 q.1 ν) (Hhat q.2 q.1 ν))
            (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (p0, r0)) (𝓝 (H0 r0 p0 ν)) := hmax_lim
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcH0.tendsto hmax_lim' ?_ ?_
        all_goals
          have hev_p : ∀ᶠ q : ℝ × ℝ in 𝓝 (p0, r0), 0 < q.1 ∧ q.2 < q.1 ^ 2 ∧ q.2 < rPlus q.1 := by
            have hlt_sq : r0 < p0 ^ 2 := lt_of_le_of_ne (h2.le.trans (hrmin_le0.trans hrm_lt_sq0.le)) hne0
            have hlt_rp : r0 < rPlus p0 := hlt_sq.trans hsq_lt_rp0
            refine (Filter.Eventually.and (hc_proj1.eventually (lt_mem_nhds hp0_pos))
              (Filter.Eventually.and ((hc_proj2.sub (hc_proj1.pow 2)).eventually (gt_mem_nhds (sub_neg.mpr hlt_sq)))
               ((hc_proj2.sub (ContinuousAt.comp (g := rPlus) hcont_rp hc_proj1)).eventually (gt_mem_nhds (sub_neg.mpr hlt_rp))))).mono
              (fun q ⟨a, b, c⟩ => ⟨a, sub_neg.mp b, sub_neg.mp c⟩)
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_p] with q hq ⟨hpq, hlt_sq, hlt_rp⟩
          rw [hM_form q hpq hq.2]; split_ifs with hm hrp
          · exact absurd hrp hlt_sq.ne
          · first | exact le_max_left _ _ | exact le_rfl
          · first | exact le_rfl | exact le_max_left _ _
      · have hgt1 : rMin p0 < r0 := lt_of_le_of_ne h1 (Ne.symm h2)
        by_cases h3 : r0 < rPlus p0
        · have hm0 : r0 ∈ Set.Icc (rMin p0) (rPlus p0) := ⟨hgt1.le, h3.le⟩
          have hcHh := (hcont_Hh r0 p0 hp0_pos hr0 hm0).continuousWithinAt (s := Set.Ici 0 ×ˢ Set.Ici 0)
          have hev_in : ∀ᶠ q : ℝ × ℝ in 𝓝 (p0, r0), 0 < q.1 ∧ q.2 ∈ Set.Ioo (rMin q.1) (rPlus q.1) :=
            (Filter.Eventually.and (hc_proj1.eventually (lt_mem_nhds hp0_pos))
              (Filter.Eventually.and ((hc_proj2.sub (ContinuousAt.comp (g := rMin) hcont_rmin hc_proj1)).eventually (lt_mem_nhds (sub_pos.mpr hgt1)))
               ((hc_proj2.sub (ContinuousAt.comp (g := rPlus) hcont_rp hc_proj1)).eventually (gt_mem_nhds (sub_neg.mpr h3))))).mono
              (fun q ⟨a, b, c⟩ => ⟨a, ⟨sub_pos.mp b, sub_neg.mp c⟩⟩)
          by_cases hrp0 : r0 = p0 ^ 2
          · refine hcHh.congr_of_eventuallyEq ?_ (by rw [hM_form (p0, r0) hp0_pos hr0, if_pos hm0, if_pos hrp0])
            have hev_rm : ∀ᶠ q : ℝ × ℝ in 𝓝 (p0, r0), 0 < q.1 ∧ q.2 ∈ Set.Ioo (rMinus q.1) (rPlus q.1) := by
              have hlt1 : rMinus p0 < r0 := hrp0 ▸ hrm_lt_sq0
              refine (Filter.Eventually.and (hc_proj1.eventually (lt_mem_nhds hp0_pos))
                (Filter.Eventually.and ((hc_proj2.sub (ContinuousAt.comp (g := rMinus) hcont_rm hc_proj1)).eventually (lt_mem_nhds (sub_pos.mpr hlt1)))
                 ((hc_proj2.sub (ContinuousAt.comp (g := rPlus) hcont_rp hc_proj1)).eventually (gt_mem_nhds (sub_neg.mpr h3))))).mono
                (fun q ⟨a, b, c⟩ => ⟨a, ⟨sub_pos.mp b, sub_neg.mp c⟩⟩)
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_rm] with q hq ⟨hpq, hioo⟩
            rw [hM_form q hpq hq.2, if_pos ⟨(rMin_le_rMinus hpq).trans hioo.1.le, hioo.2.le⟩]
            split_ifs with heq
            · rfl
            · exact max_eq_right (H0_lt_Hhat_of_mem_Ioo hν hpq hioo heq).le
          · have hcH0 := hcont_H0 r0 p0 hp0_pos hr0 hrp0
            refine ContinuousWithinAt.congr_of_eventuallyEq (hcH0.max hcHh) ?_ (by rw [hM_form (p0, r0) hp0_pos hr0, if_pos hm0, if_neg hrp0])
            have hev_ne : ∀ᶠ q : ℝ × ℝ in 𝓝 (p0, r0), q.2 ≠ q.1 ^ 2 :=
              (hc_proj2.sub (hc_proj1.pow 2)).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hrp0)) |>.mono
                (fun q hq => sub_ne_zero.mp hq)
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hev_in.and hev_ne)] with q hq ⟨⟨hpq, hioo⟩, hneq⟩
            rw [hM_form q hpq hq.2, if_pos ⟨hioo.1.le, hioo.2.le⟩, if_neg hneq]
        · push_neg at h3
          by_cases h4 : r0 = rPlus p0
          · have hne0 : r0 ≠ p0 ^ 2 := (h4 ▸ hsq_lt_rp0).ne'
            have heq0 : Hhat r0 p0 ν = H0 r0 p0 ν := by rw [h4]; exact (Hhat_eq_H0_at_rPlus hp0_pos).symm
            have hval0 : MFun r0 p0 ν = H0 r0 p0 ν := by
              rw [hM_form (p0, r0) hp0_pos hr0, if_pos ⟨hgt1.le, h4.le⟩, if_neg hne0, heq0, max_self]
            have hcH0 := hcont_H0 r0 p0 hp0_pos hr0 hne0
            have hcHh := (hcont_Hh r0 p0 hp0_pos hr0 ⟨hgt1.le, h4.le⟩).continuousWithinAt (s := Set.Ici 0 ×ˢ Set.Ici 0)
            have hmax_lim : Tendsto (fun q : ℝ × ℝ => max (H0 q.2 q.1 ν) (Hhat q.2 q.1 ν))
                (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (p0, r0)) (𝓝 (H0 r0 p0 ν)) := by
              have hcHh' : Tendsto (fun q : ℝ × ℝ => Hhat q.2 q.1 ν) (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (p0, r0)) (𝓝 (H0 r0 p0 ν)) := by
                rw [← heq0]; exact hcHh.tendsto
              rw [← max_self (H0 r0 p0 ν)]
              exact hcH0.tendsto.max hcHh'
            rw [ContinuousWithinAt, hval0]
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcH0.tendsto (by simpa only using hmax_lim) ?_ ?_
            all_goals
              have hgt_sq : p0 ^ 2 < r0 := h4 ▸ hsq_lt_rp0
              have hev_p : ∀ᶠ q : ℝ × ℝ in 𝓝 (p0, r0), 0 < q.1 ∧ q.1 ^ 2 < q.2 :=
                (Filter.Eventually.and (hc_proj1.eventually (lt_mem_nhds hp0_pos))
                  ((hc_proj2.sub (hc_proj1.pow 2)).eventually (lt_mem_nhds (sub_pos.mpr hgt_sq)))).mono
                  (fun q ⟨a, b⟩ => ⟨a, sub_pos.mp b⟩)
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_p] with q hq ⟨hpq, hgtq⟩
              rw [hM_form q hpq hq.2]; split_ifs with hm hrp
              · exact absurd hrp hgtq.ne'
              · first | exact le_max_left _ _ | exact le_rfl
              · first | exact le_rfl | exact le_max_left _ _
          · have hgt3 : rPlus p0 < r0 := lt_of_le_of_ne h3 (Ne.symm h4)
            have hne0 : r0 ≠ p0 ^ 2 := (hsq_lt_rp0.trans hgt3).ne'
            refine (hcont_H0 r0 p0 hp0_pos hr0 hne0).congr_of_eventuallyEq ?_ (by rw [hM_form (p0, r0) hp0_pos hr0, if_neg (by intro h; linarith [h.2])])
            have hev_hi : ∀ᶠ q : ℝ × ℝ in 𝓝 (p0, r0), 0 < q.1 ∧ rPlus q.1 < q.2 :=
              (Filter.Eventually.and (hc_proj1.eventually (lt_mem_nhds hp0_pos))
                ((hc_proj2.sub (ContinuousAt.comp (g := rPlus) hcont_rp hc_proj1)).eventually (lt_mem_nhds (sub_pos.mpr hgt3)))).mono
                (fun q ⟨a, b⟩ => ⟨a, sub_pos.mp b⟩)
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_hi] with q hq ⟨hpq, hltq⟩
            rw [hM_form q hpq hq.2, if_neg (by intro h; linarith [h.2])]

private lemma theorem4_1 (ν : ℝ) (hν : 0 < ν) :
    let P := max 4 (Real.sqrt 8 * ν)
    (∀ p : ℝ, P < p →
      ∀ rP : ℝ, 0 ≤ rP → IsMinOn (fun r => MFun r P ν) (Set.Ici 0) rP →
      ∀ rp : ℝ, 0 ≤ rp → IsMinOn (fun r => MFun r p ν) (Set.Ici 0) rp →
        MFun rP P ν < MFun rp p ν) ∧
    (∃ pStar ∈ Set.Ioc 0 P, ∃ rStar ∈ Set.Ioi 0,
      IsMinOn (fun r => MFun r pStar ν) (Set.Ici 0) rStar ∧
      ∀ p : ℝ, 0 ≤ p → ∀ r : ℝ, 0 ≤ r → MFun rStar pStar ν ≤ MFun r p ν) := by
  set P := max 4 (Real.sqrt 8 * ν)
  have hP4 : 4 ≤ P := le_max_left _ _
  have hP_nu : Real.sqrt 8 * ν ≤ P := le_max_right _ _
  have hP_pos : 0 < P := by linarith
  have hP_ge5 : Real.sqrt 5 ≤ P := by
    have : Real.sqrt 5 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
  have h4nu_le_rm : 4 * ν ^ 2 ≤ rMinus P := by
    have h1 : 8 * ν ^ 2 ≤ P ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hP_nu
      have hs : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      nlinarith
    linarith [rMinus_ge_half_sq hP4]
  have hbound : ∀ p : ℝ, P < p →
      ∀ rP : ℝ, 0 ≤ rP → IsMinOn (fun r => MFun r P ν) (Set.Ici 0) rP →
      ∀ rp : ℝ, 0 ≤ rp → IsMinOn (fun r => MFun r p ν) (Set.Ici 0) rp →
        MFun rP P ν < MFun rp p ν := by
    intro p hp_gt rP hrP hminP rp hrp hminp
    have hp_pos : 0 < p := hP_pos.trans hp_gt
    have hp_ge5 : Real.sqrt 5 ≤ p := hP_ge5.trans hp_gt.le
    obtain ⟨rs, hrs_pos, hrs_lt4, hrs_lt_rm, hrs_min, _⟩ := large_p_global_min hν hp_gt
    have hrs_lt_rmP : rs < rMinus P := hrs_lt4.trans_le h4nu_le_rm
    have hrs_lt_P2 : rs < P ^ 2 := hrs_lt_rmP.trans (rMinus_lt_sq hP_pos)
    have h1P := (clause1 ν P hν hP_pos).2.2.2.2.2.2.2.2.2.1 hP_ge5 |>.1
    have h1p := (clause1 ν p hν hp_pos).2.2.2.2.2.2.2.2.2.1 hp_ge5 |>.1
    have hMP_eq : MFun rs P ν = H0 rs P ν := by rw [h1P rs hrs_pos.le, if_neg (by intro h; linarith [h.1])]
    have hMp_eq : MFun rs p ν = H0 rs p ν := by rw [h1p rs hrs_pos.le, if_neg (by intro h; linarith [h.1])]
    have hH0_lt : H0 rs P ν < H0 rs p ν := by
      rw [H0_eq hrs_pos.le, H0_eq hrs_pos.le]
      have hsr_pos : 0 < Real.sqrt rs := Real.sqrt_pos.mpr hrs_pos
      have hsr_lt_P : Real.sqrt rs < P := (Real.sqrt_lt' hP_pos).mpr hrs_lt_P2
      have hratio_lt : (P - Real.sqrt rs) ^ 2 / (P + Real.sqrt rs) ^ 2 <
          (p - Real.sqrt rs) ^ 2 / (p + Real.sqrt rs) ^ 2 := by
        have hpos1 : 0 < P - Real.sqrt rs := by linarith
        have hpos2 : 0 < p - Real.sqrt rs := by linarith
        have hq_lt : (P - Real.sqrt rs) / (P + Real.sqrt rs) < (p - Real.sqrt rs) / (p + Real.sqrt rs) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have hsq := pow_lt_pow_left₀ hq_lt (div_pos hpos1 (by linarith)).le (by norm_num : 2 ≠ 0)
        rw [div_pow, div_pow] at hsq; exact hsq
      have hlog_lt := Real.log_lt_log (div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))) hratio_lt
      nlinarith
    calc MFun rP P ν ≤ MFun rs P ν := hminP hrs_pos.le
      _ = H0 rs P ν := hMP_eq
      _ < H0 rs p ν := hH0_lt
      _ = MFun rs p ν := hMp_eq.symm
      _ ≤ MFun rp p ν := hrs_min hrp
  refine ⟨hbound, ?_⟩
  set R := max (ν ^ 2) (rPlus P)
  have hR_pos : 0 < R := lt_of_lt_of_le ((sq_pos_of_pos hP_pos).trans (sq_lt_rPlus hP_pos)) (le_max_right _ _)
  have hcont := continuousOn_MFun_joint hν
  obtain ⟨⟨pStar, rStar⟩, ⟨hpS, hrS⟩, hmin_box⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
      ((Set.nonempty_Icc.mpr hP_pos.le).prod (Set.nonempty_Icc.mpr hR_pos.le))
      (hcont.mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self))
  -- Global min over [0, P] × [0, ∞)
  have hmin_strip : ∀ p ∈ Set.Icc 0 P, ∀ r : ℝ, 0 ≤ r → MFun rStar pStar ν ≤ MFun r p ν := by
    intro p hp r hr
    by_cases hle : r ≤ R
    · exact hmin_box (Set.mk_mem_prod hp ⟨hr, hle⟩)
    · push_neg at hle
      have hrp_le : rPlus p ≤ rPlus P := by
        by_cases h0 : p = 0
        · subst h0; unfold rPlus coeffA coeffB; simp; positivity
        · have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm h0)
          rw [rPlus_eq hp_pos, rPlus_eq hP_pos]
          have : Real.sqrt (9 + 4 * p) ≤ Real.sqrt (9 + 4 * P) := Real.sqrt_le_sqrt (by linarith [hp.2])
          nlinarith [hp.2, Real.sqrt_nonneg (9 + 4 * p)]
      have hge_R : MFun R p ν ≤ MFun r p ν := by
        by_cases h0 : p = 0
        · subst h0
          have hM0_eq : ∀ s : ℝ, 0 ≤ s → MFun s 0 ν = s - 2 * ν * Real.sqrt s := by
            intro s hs
            unfold MFun
            have hEq : ∀ x ∈ Set.Ioi (Real.sqrt s), hFun x s 0 ν = s - 2 * ν * x := by
              intro x hx; unfold hFun
              have hx2 : s < x ^ 2 := by
                have hms := mul_self_lt_mul_self (Real.sqrt_nonneg s) hx
                rw [Real.mul_self_sqrt hs, ← sq] at hms; exact hms
              have hpos : 0 < 2 * x ^ 2 - s := by linarith
              have h1 : (0 - x) ^ 2 + x ^ 2 - s = 2 * x ^ 2 - s := by ring
              have h2 : (0 + x) ^ 2 + x ^ 2 - s = 2 * x ^ 2 - s := by ring
              rw [h1, h2, div_self hpos.ne', Real.log_one]; ring
            apply IsLUB.csSup_eq
            · constructor
              · rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hEq x hx]; have : Real.sqrt s < x := hx; nlinarith [hν]
              · intro b hb
                have hlim : Tendsto (fun n : ℕ => s - 2 * ν * (Real.sqrt s + 1 / (n + 1 : ℝ))) atTop
                    (𝓝 (s - 2 * ν * Real.sqrt s)) := by
                  simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (Real.sqrt s)).const_mul (2 * ν)).const_sub s
                exact le_of_tendsto hlim (Eventually.of_forall fun n => hb
                  ⟨Real.sqrt s + 1 / (n + 1 : ℝ), by show Real.sqrt s < _; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity],
                    hEq _ (by show Real.sqrt s < _; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])⟩)
            · exact ⟨_, ⟨Real.sqrt s + 1, by show Real.sqrt s < _; linarith, rfl⟩⟩
          rw [hM0_eq R hR_pos.le, hM0_eq r hr]
          have hsrR : ν ≤ Real.sqrt R := (Real.le_sqrt hν.le hR_pos.le).mpr (le_max_left _ _)
          have hsrr : Real.sqrt R ≤ Real.sqrt r := Real.sqrt_le_sqrt hle.le
          have := Real.sq_sqrt hR_pos.le; have := Real.sq_sqrt hr
          nlinarith
        · have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm h0)
          have hM_hi : ∀ s : ℝ, R ≤ s → MFun s p ν = H0 s p ν := by
            intro s hs
            have h1 := clause1 ν p hν hp_pos
            have hs_ge : rPlus p ≤ s := (le_max_right (ν ^ 2) (rPlus P)).trans hs |> hrp_le.trans
            by_cases hge5 : Real.sqrt 5 ≤ p
            · rw [(h1.2.2.2.2.2.2.2.2.2.1 hge5).1 s (hR_pos.le.trans hs)]
              split_ifs with hm
              · have : s = rPlus p := le_antisymm hm.2 hs_ge; subst this; exact (Hhat_eq_H0_at_rPlus hp_pos).symm
              · rfl
            · obtain ⟨_, _, rX, ⟨_, _, _, hMlt, _, _⟩, _⟩ := h1.2.2.2.2.2.2.2.2.2.2 (not_le.mp hge5)
              rw [hMlt s (hR_pos.le.trans hs)]
              split_ifs with hm
              · have : s = rPlus p := le_antisymm hm.2 hs_ge; subst this; exact (Hhat_eq_H0_at_rPlus hp_pos).symm
              · rfl
          rw [hM_hi R le_rfl, hM_hi r hle.le]
          have hmono : MonotoneOn (fun s => H0 s p ν) (Set.Ici R) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ici _)
            · exact (continuousOn_H0_Ioi hp_pos).mono (fun s hs => ((sq_lt_rPlus hp_pos).trans_le (hrp_le.trans (le_max_right _ _))).trans_le hs)
            · exact fun s hs => (hasDerivAt_H0_r hp_pos (hR_pos.trans_le (interior_subset hs))
                (((sq_lt_rPlus hp_pos).trans_le (hrp_le.trans (le_max_right _ _))).trans_le (interior_subset hs)).ne').differentiableAt.differentiableWithinAt
            · intro s hs
              have hs' : R < s := by simpa [interior_Ici] using hs
              rw [Part3.deriv_H0_eq_Gp hν.ne' hp_pos (hR_pos.trans hs') (((sq_lt_rPlus hp_pos).trans_le (hrp_le.trans (le_max_right _ _))).trans hs').ne']
              have hz_gt_p : p < Real.sqrt s := (Real.lt_sqrt hp_pos.le).mpr (((sq_lt_rPlus hp_pos).trans_le (hrp_le.trans (le_max_right _ _))).trans hs')
              have hz_gt_nu : ν < Real.sqrt s := (Real.lt_sqrt hν.le).mpr ((le_max_left _ _).trans_lt hs')
              have h1 := Part3.Gp_lt_div hp_pos hz_gt_p
              have h2 := div_lt_div_of_pos_left hp_pos hν hz_gt_nu
              exact mul_nonneg (div_pos hν hp_pos).le (by linarith)
          exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle.le) hle.le
      exact (hmin_box (Set.mk_mem_prod hp ⟨hR_pos.le, le_rfl⟩)).trans hge_R
  have hglobal : ∀ p : ℝ, 0 ≤ p → ∀ r : ℝ, 0 ≤ r → MFun rStar pStar ν ≤ MFun r p ν := by
    intro p hp r hr
    by_cases hle : p ≤ P
    · exact hmin_strip p ⟨hp, hle⟩ r hr
    · push_neg at hle
      obtain ⟨rP, hrP_mem, hrP_min⟩ := Part3.H0_global_min hν hP_pos
      obtain ⟨rp, hrp_mem, hrp_min⟩ := Part3.H0_global_min hν (hP_pos.trans hle)
      exact (hmin_strip P ⟨hP_pos.le, le_rfl⟩ rP hrP_mem.1.le).trans
        ((hbound p hle rP hrP_mem.1.le hrP_min rp hrp_mem.1.le hrp_min).le.trans (hrp_min hr))
  have hpStar_pos : 0 < pStar := by
    refine lt_of_le_of_ne hpS.1 (Ne.symm ?_)
    intro h0; subst h0
    have hM0_ge : -ν ^ 2 ≤ MFun rStar 0 ν := by
      have hEq : MFun rStar 0 ν = rStar - 2 * ν * Real.sqrt rStar := by
        unfold MFun
        have hEq' : ∀ x ∈ Set.Ioi (Real.sqrt rStar), hFun x rStar 0 ν = rStar - 2 * ν * x := by
          intro x hx; unfold hFun
          have hx2 : rStar < x ^ 2 := by
            have hms := mul_self_lt_mul_self (Real.sqrt_nonneg rStar) hx
            rw [Real.mul_self_sqrt hrS.1, ← sq] at hms; exact hms
          have hpos : 0 < 2 * x ^ 2 - rStar := by linarith only [hx2, hrS.1]
          have h1 : (0 - x) ^ 2 + x ^ 2 - rStar = 2 * x ^ 2 - rStar := by ring
          have h2 : (0 + x) ^ 2 + x ^ 2 - rStar = 2 * x ^ 2 - rStar := by ring
          rw [h1, h2, div_self hpos.ne', Real.log_one]; ring
        apply IsLUB.csSup_eq
        · constructor
          · rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hEq' x hx]; have : Real.sqrt rStar < x := hx; nlinarith [hν]
          · intro b hb
            have hlim : Tendsto (fun n : ℕ => rStar - 2 * ν * (Real.sqrt rStar + 1 / (n + 1 : ℝ))) atTop
                (𝓝 (rStar - 2 * ν * Real.sqrt rStar)) := by
              simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add (Real.sqrt rStar)).const_mul (2 * ν)).const_sub rStar
            exact le_of_tendsto hlim (Eventually.of_forall fun n => hb
              ⟨Real.sqrt rStar + 1 / (n + 1 : ℝ), by show Real.sqrt rStar < _; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity],
                hEq' _ (by show Real.sqrt rStar < _; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])⟩)
        · exact ⟨_, ⟨Real.sqrt rStar + 1, by show Real.sqrt rStar < _; linarith, rfl⟩⟩
      rw [hEq]; have := Real.sq_sqrt hrS.1; nlinarith [sq_nonneg (Real.sqrt rStar - ν)]
    have hMP_lt : MFun (ν ^ 2) P ν < -ν ^ 2 := by
      have h1P := (clause1 ν P hν hP_pos).2.2.2.2.2.2.2.2.2.1 hP_ge5 |>.1
      rw [h1P (ν ^ 2) (sq_nonneg ν), if_neg (by intro h; linarith [h.1, h4nu_le_rm, sq_pos_of_pos hν])]
      have hlt_sq : ν ^ 2 < P ^ 2 := (by linarith [sq_pos_of_pos hν] : ν ^ 2 < 4 * ν ^ 2).trans_le (h4nu_le_rm.trans (rMinus_lt_sq hP_pos).le)
      have hlog := hFun_log_neg hν hP_pos (sq_nonneg ν) le_rfl (by rw [Real.sqrt_sq hν.le]; exact hν) (Or.inr hlt_sq.ne)
      rw [Real.sqrt_sq hν.le] at hlog
      unfold H0 hFun; rw [Real.sqrt_sq hν.le]; linarith
    linarith [hglobal P hP_pos.le (ν ^ 2) (sq_nonneg ν)]
  have hrStar_pos : 0 < rStar := by
    obtain ⟨r', hr'_mem, hr'_min⟩ := Part3.H0_global_min hν hpStar_pos
    have hM0 : MFun 0 pStar ν = 0 := by
      have h1 := clause1 ν pStar hν hpStar_pos
      by_cases hge5 : Real.sqrt 5 ≤ pStar
      · rw [(h1.2.2.2.2.2.2.2.2.2.1 hge5).1 0 le_rfl, if_neg (by intro h; linarith [h.1]), H0_zero_r pStar ν hpStar_pos]
      · obtain ⟨_, _, rX, ⟨_, _, hrX_pos, hMlt, _, _⟩, _⟩ := h1.2.2.2.2.2.2.2.2.2.2 (not_le.mp hge5)
        rw [hMlt 0 le_rfl, if_neg (by intro h; linarith [h.1]), H0_zero_r pStar ν hpStar_pos]
    refine lt_of_le_of_ne hrS.1 (Ne.symm ?_)
    intro h0; subst h0
    have hlt_0 : ∃ r'' > 0, MFun r'' pStar ν < 0 := by
      have h1 := clause1 ν pStar hν hpStar_pos
      set r1 := min (min (rMinus pStar / 2) (ν ^ 2 / 2)) (pStar ^ 2 / 2)
      have hr1_pos : 0 < r1 := by have := rMinus_pos hpStar_pos; positivity
      have hr1_lt_rm : r1 < rMinus pStar := by
        have : r1 ≤ rMinus pStar / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith [rMinus_pos hpStar_pos]
      have hr1_lt_nu : r1 < ν ^ 2 := by
        have : r1 ≤ ν ^ 2 / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith [sq_pos_of_pos hν]
      by_cases hge5 : Real.sqrt 5 ≤ pStar
      · refine ⟨r1, hr1_pos, ?_⟩
        rw [(h1.2.2.2.2.2.2.2.2.2.1 hge5).1 r1 hr1_pos.le, if_neg (by intro h; linarith [h.1])]
        have hsr : Real.sqrt r1 < ν := (Real.sqrt_lt' hν).mpr hr1_lt_nu
        have hlog := hFun_log_nonpos hν hpStar_pos hr1_pos.le le_rfl
        unfold H0 hFun; have := Real.sq_sqrt hr1_pos.le; nlinarith [Real.sqrt_pos.mpr hr1_pos]
      · obtain ⟨_, _, rX, ⟨_, _, hrX_pos, hMlt, _, _⟩, _⟩ := h1.2.2.2.2.2.2.2.2.2.2 (not_le.mp hge5)
        set r2 := min r1 (rX / 2)
        have hr2_pos : 0 < r2 := by positivity
        refine ⟨r2, hr2_pos, ?_⟩
        rw [hMlt r2 hr2_pos.le, if_neg (by intro h; have : r2 ≤ rX / 2 := min_le_right _ _; linarith [h.1])]
        have hsr : Real.sqrt r2 < ν := (Real.sqrt_lt' hν).mpr ((min_le_left _ _).trans_lt hr1_lt_nu)
        have hlog := hFun_log_nonpos hν hpStar_pos hr2_pos.le le_rfl
        unfold H0 hFun; have := Real.sq_sqrt hr2_pos.le; nlinarith [Real.sqrt_pos.mpr hr2_pos]
    obtain ⟨r'', hr''_pos, hr''_neg⟩ := hlt_0
    linarith [hglobal pStar hpStar_pos.le r'' hr''_pos.le]
  exact ⟨pStar, ⟨hpStar_pos, hpS.2⟩, rStar, hrStar_pos, fun r hr => hglobal pStar hpStar_pos.le r hr, hglobal⟩

private lemma clause4a (ν p r : ℝ) (hν : 0 < ν) (hp : 0 < p) (hr : 0 < r)
    (hm : r ∈ Set.Icc (rMin p) (rPlus p)) (hArB : coeffB p < coeffA p * r) :
    (HasDerivAt (fun t => Hhat t p ν) 0 r ∧ HasDerivAt (fun q => Hhat r q ν) 0 p) ↔
      (p ^ 4 = ν ^ 2 * (p + 1) * (p + 2) ∧ r = ν ^ 2 * (1 + 1 / p) ∧ xPlus r p = ν * (1 + 1 / p)) := by
  have hArB_pos : 0 < coeffA p * r - coeffB p := sub_pos.mpr hArB
  have hxp_pos : 0 < xPlus r p := xPlus_pos hp hr.le
  have hxge := sqrt_le_xPlus hp hr.le hm
  have hne : Real.sqrt r < xPlus r p ∨ r ≠ p ^ 2 := by
    by_cases h : r = p ^ 2
    · left; subst h; exact sqrt_lt_xPlus_of_mem_Ioo hp hr.le ⟨rMinus_lt_sq hp, sq_lt_rPlus hp⟩
    · exact Or.inr h
  have hG_pos := denG_pos hp hr.le hxge hne
  have hG_eq := denG_xPlus_eq hp hr.le hArB_pos.le
  have hdr := hasDerivAt_Hhat_r hp hr.le hm hArB_pos (ν := ν)
  have hdp := hasDerivAt_Hhat_p hp hr.le hm hArB_pos (ν := ν)
  constructor
  · rintro ⟨h1, h2⟩
    have hr0 : 1 - 4 * ν * p * xPlus r p / denG (xPlus r p) r p = 0 := hdr.unique h1
    have hp0 : 4 * ν * xPlus r p * (p ^ 2 + r - 2 * xPlus r p ^ 2) / denG (xPlus r p) r p = 0 := hdp.unique h2
    have hp_eq : p ^ 2 + r - 2 * xPlus r p ^ 2 = 0 := by
      have hnum : 4 * ν * xPlus r p * (p ^ 2 + r - 2 * xPlus r p ^ 2) = 0 := by
        have := (div_eq_zero_iff.mp hp0); exact this.resolve_right hG_pos.ne'
      exact (mul_eq_zero.mp hnum).resolve_left (by positivity)
    have hG1 : denG (xPlus r p) r p = 4 * ν * p * xPlus r p := by
      have := (eq_div_iff hG_pos.ne').mp (by linarith : (1 : ℝ) = 4 * ν * p * xPlus r p / denG (xPlus r p) r p)
      linarith
    have hG_eq2 : denG (xPlus r p) r p = 4 * p * r := by rw [hG_eq]; nlinarith [hp_eq]
    have hx_eq : xPlus r p = r / ν := by
      have : r = ν * xPlus r p := by nlinarith
      field_simp [hν.ne']; linarith
    have hsqrt_eq : Real.sqrt (coeffA p * r - coeffB p) = p ^ 2 - p := by
      linarith [two_xPlus_sq_sub hp hr.le]
    have hAB_eq : coeffA p * r - coeffB p = (p ^ 2 - p) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt hArB_pos.le]
    have hr_p : p ^ 4 = r * (p ^ 2 + 2 * p) := by
      unfold coeffA coeffB at hAB_eq; linarith
    have hr_nu : p ^ 2 = r * (2 * r / ν ^ 2 - 1) := by
      have hx2 : xPlus r p ^ 2 = r ^ 2 / ν ^ 2 := by rw [hx_eq, div_pow]
      rw [hx2] at hp_eq
      field_simp [hν.ne'] at hp_eq ⊢; linarith
    have hr_val : r = ν ^ 2 * (1 + 1 / p) := by
      have h1' : r * (p ^ 2 + 2 * p) = r * (p ^ 2 * (2 * r / ν ^ 2 - 1)) := by
        calc r * (p ^ 2 + 2 * p) = p ^ 4 := hr_p.symm
          _ = p ^ 2 * p ^ 2 := by ring
          _ = p ^ 2 * (r * (2 * r / ν ^ 2 - 1)) := by rw [← hr_nu]
          _ = r * (p ^ 2 * (2 * r / ν ^ 2 - 1)) := by ring
      have h2' : p ^ 2 + 2 * p = p ^ 2 * (2 * r / ν ^ 2 - 1) := mul_left_cancel₀ hr.ne' h1'
      have h3' : p + 2 = p * (2 * r / ν ^ 2 - 1) := mul_left_cancel₀ hp.ne' (by linear_combination h2')
      field_simp [hp.ne', hν.ne'] at h3' ⊢; linarith only [h3']
    have hp4 : p ^ 4 = ν ^ 2 * (p + 1) * (p + 2) := by
      rw [hr_val] at hr_p; field_simp [hp.ne'] at hr_p ⊢; linarith
    have hx_val : xPlus r p = ν * (1 + 1 / p) := by
      rw [hx_eq, hr_val]; field_simp [hν.ne']
    exact ⟨hp4, hr_val, hx_val⟩
  · rintro ⟨hp4, hr_val, hx_val⟩
    have hx2 : xPlus r p ^ 2 = ν ^ 2 * (1 + 1 / p) ^ 2 := by rw [hx_val, mul_pow]
    have hp_eq : p ^ 2 + r - 2 * xPlus r p ^ 2 = 0 := by
      rw [hx2, hr_val]; field_simp [hp.ne'] at hp4 ⊢; nlinarith [hp4]
    have hG1 : denG (xPlus r p) r p = 4 * ν * p * xPlus r p := by
      rw [hG_eq, hx_val, hr_val]; field_simp [hp.ne'] at hp4 ⊢; nlinarith [hp4]
    constructor
    · convert hdr using 1; rw [hG1, div_self (by positivity), sub_self]
    · convert hdp using 1; rw [hp_eq, mul_zero, zero_div]

private lemma clause4b (ν : ℝ) (hν : 0 < ν) : ∃! p : ℝ, IsStatP ν p := by
  let g : ℝ → ℝ := fun p => p ^ 4 / ((p + 1) * (p + 2))
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · intro p hp
      have hp' : 0 < p := hp
      have hden : (p + 1) * (p + 2) ≠ 0 := by positivity
      exact ((hasDerivAt_pow 4 p).div (((hasDerivAt_id p).add_const 1).mul ((hasDerivAt_id p).add_const 2)) hden).continuousAt.continuousWithinAt
    · intro p hp
      rw [interior_Ioi] at hp
      have hp' : 0 < p := hp
      have hden : (p + 1) * (p + 2) ≠ 0 := by positivity
      have hd : HasDerivAt (fun x : ℝ => x ^ 4 / ((x + 1) * (x + 2)))
          ((4 * p ^ 3 * ((p + 1) * (p + 2)) - p ^ 4 * (1 * (p + 2) + (p + 1) * 1)) /
            ((p + 1) * (p + 2)) ^ 2) p :=
        (hasDerivAt_pow 4 p).div (((hasDerivAt_id p).add_const 1).mul ((hasDerivAt_id p).add_const 2)) hden
      change 0 < deriv (fun x : ℝ => x ^ 4 / ((x + 1) * (x + 2))) p
      rw [hd.deriv]
      have hnum : 4 * p ^ 3 * ((p + 1) * (p + 2)) - p ^ 4 * (1 * (p + 2) + (p + 1) * 1) =
          p ^ 3 * (2 * p ^ 2 + 9 * p + 8) := by ring
      rw [hnum]; positivity
  have hcont : ContinuousOn g (Set.Icc 0 (max 1 (6 * ν ^ 2))) := by
    intro p hp
    have hden : (p + 1) * (p + 2) ≠ 0 := by have := hp.1; positivity
    exact ((hasDerivAt_pow 4 p).div (((hasDerivAt_id p).add_const 1).mul ((hasDerivAt_id p).add_const 2)) hden).continuousAt.continuousWithinAt
  have hg0 : g 0 = 0 := by simp [g]
  have hg_hi : ν ^ 2 ≤ g (max 1 (6 * ν ^ 2)) := by
    set M := max 1 (6 * ν ^ 2)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : 6 * ν ^ 2 ≤ M := le_max_right _ _
    dsimp [g]; rw [le_div_iff₀ (by positivity)]
    have hden_le : (M + 1) * (M + 2) ≤ 6 * M ^ 2 := by nlinarith
    nlinarith
  obtain ⟨p, hp_mem, hp_eq⟩ := intermediate_value_Icc (show 0 ≤ max 1 (6 * ν ^ 2) by positivity) hcont ⟨by linarith [sq_pos_of_pos hν], hg_hi⟩
  have hp_pos : 0 < p := lt_of_le_of_ne hp_mem.1 (by rintro rfl; linarith [hg0, sq_pos_of_pos hν])
  have hp4 : p ^ 4 = ν ^ 2 * (p + 1) * (p + 2) := by
    dsimp [g] at hp_eq
    have := (div_eq_iff (show (p + 1) * (p + 2) ≠ 0 by positivity)).mp hp_eq
    linarith
  refine ⟨p, ⟨hp_pos, hp4⟩, ?_⟩
  rintro p' ⟨hp'_pos, hp'4⟩
  have hp'_eq : g p' = ν ^ 2 := by
    dsimp [g]; rw [div_eq_iff (by positivity)]; linarith
  exact hg_mono.injOn hp'_pos hp_pos (hp'_eq.trans hp_eq.symm)

private lemma tendsto_mul_log_one_add {a : ℝ} {f : ℝ → ℝ}
    (hf : Tendsto (fun t => t * f t) atTop (𝓝 a)) :
    Tendsto (fun t => t * Real.log (1 + f t)) atTop (𝓝 a) := by
  have hf0 : Tendsto f atTop (𝓝 0) := by
    have := hf.mul tendsto_inv_atTop_zero
    simp only [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
  -- quadratic bound for log(1+u) - u on [-1/2, ∞)
  have hbound : ∀ u : ℝ, -1 / 2 ≤ u → |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
    intro u hu
    have hlo : -u / (1 + u) ≤ -u + 2 * u ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg u]
    have h1 : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
    rw [Real.log_inv, show (1 + u)⁻¹ - 1 = -u / (1 + u) by field_simp [(show 1 + u ≠ 0 by linarith)]; ring] at h1
    have h2 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
    rw [abs_le]; exact ⟨by linarith [h1, hlo], by linarith [h2, sq_nonneg u]⟩
  have hrem' : Tendsto (fun t => t * (Real.log (1 + f t) - f t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hf.mul hf0).norm.const_mul (2 : ℝ))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hf0.eventually (le_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))] with t ht hft
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
    calc t * |Real.log (1 + f t) - f t| ≤ t * (2 * f t ^ 2) := mul_le_mul_of_nonneg_left (hbound _ (by linarith)) ht.le
      _ = 2 * (t * |f t| * |f t|) := by rw [mul_assoc, ← sq, sq_abs]; ring
  have hsum := hf.add hrem'
  rw [add_zero] at hsum
  exact hsum.congr fun t => by ring

private lemma clause4c :
    ∃ pInf : ℝ → ℝ,
      (∀ ν : ℝ, 0 < ν → IsStatP ν (pInf ν)) ∧
      (let rInf := fun ν => ν ^ 2 * (1 + 1 / pInf ν)
       (∀ᶠ ν in Filter.atTop,
         Real.sqrt 5 ≤ pInf ν ∧
         rInf ν ∈ Set.Ioo (rMinus (pInf ν)) (rPlus (pInf ν)) ∧
         rInf ν ≠ pInf ν ^ 2 ∧
         H0 (rInf ν) (pInf ν) ν < Hhat (rInf ν) (pInf ν) ν ∧
         MFun (rInf ν) (pInf ν) ν = Hhat (rInf ν) (pInf ν) ν) ∧
       Asymptotics.IsBigO Filter.atTop (fun ν => pInf ν - (ν + 3 / 2)) (fun ν => ν⁻¹) ∧
       Asymptotics.IsBigO Filter.atTop (fun ν => rInf ν - (ν ^ 2 + ν)) (fun _ : ℝ => (1 : ℝ)) ∧
       Filter.Tendsto
         (fun ν => Hhat (rInf ν) (pInf ν) ν + ν ^ 2 + ν * Real.log (4 * Real.exp 1 * ν))
         Filter.atTop (nhds (-(3 / 2 : ℝ)))) := by
  let pInf : ℝ → ℝ := fun ν => if h : 0 < ν then Classical.choose (clause4b ν h) else 1
  have hpInf_stat : ∀ ν : ℝ, 0 < ν → IsStatP ν (pInf ν) := fun ν hν => by
    dsimp [pInf]; rw [dif_pos hν]; exact (Classical.choose_spec (clause4b ν hν)).1
  -- Sharp bracket for ν ≥ 10: ν + 3/2 - 3/ν < pInf ν < ν + 3/2
  have hbracket : ∀ ν : ℝ, 10 ≤ ν →
      ν + 3 / 2 - 3 / ν < pInf ν ∧ pInf ν < ν + 3 / 2 := by
    intro ν hν10
    have hν : 0 < ν := by linarith
    obtain ⟨hp_pos, hp4⟩ := hpInf_stat ν hν
    set p := pInf ν
    have hg_mono : StrictMonoOn (fun q : ℝ => q ^ 4 / ((q + 1) * (q + 2))) (Set.Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      · intro q hq
        have hq' : 0 < q := hq
        have hden : (q + 1) * (q + 2) ≠ 0 := by positivity
        exact ((hasDerivAt_pow 4 q).div (((hasDerivAt_id q).add_const 1).mul ((hasDerivAt_id q).add_const 2)) hden).continuousAt.continuousWithinAt
      · intro q hq
        rw [interior_Ioi] at hq
        have hq' : 0 < q := hq
        have hdq : HasDerivAt (fun x : ℝ => x ^ 4 / ((x + 1) * (x + 2)))
            ((4 * q ^ 3 * ((q + 1) * (q + 2)) - q ^ 4 * (1 * (q + 2) + (q + 1) * 1)) /
              ((q + 1) * (q + 2)) ^ 2) q :=
          (hasDerivAt_pow 4 q).div (((hasDerivAt_id q).add_const 1).mul ((hasDerivAt_id q).add_const 2)) (by positivity)
        change 0 < deriv (fun x => x ^ 4 / ((x + 1) * (x + 2))) q
        rw [hdq.deriv]
        have : 4 * q ^ 3 * ((q + 1) * (q + 2)) - q ^ 4 * (1 * (q + 2) + (q + 1) * 1) =
            q ^ 3 * (2 * q ^ 2 + 9 * q + 8) := by ring
        rw [this]; positivity
    have hgp : p ^ 4 / ((p + 1) * (p + 2)) = ν ^ 2 := by rw [div_eq_iff (by positivity)]; linarith
    constructor
    · by_contra hle; push_neg at hle
      set q := ν + 3 / 2 - 3 / ν
      have hq_pos : 0 < q := by
        have : 3 / ν ≤ 3 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hν10
        linarith
      have hpoly : q ^ 4 < ν ^ 2 * ((q + 1) * (q + 2)) := by
        have hqν : q * ν = ν ^ 2 + 3 / 2 * ν - 3 := by dsimp [q]; field_simp [hν.ne']
        have hpos : 0 < ν ^ 4 * (ν ^ 2 * ((q + 1) * (q + 2)) - q ^ 4) := by
          have heq : ν ^ 4 * (ν ^ 2 * ((q + 1) * (q + 2)) - q ^ 4) =
              ν ^ 4 * ((q * ν + ν) * (q * ν + 2 * ν)) - (q * ν) ^ 4 := by ring
          rw [heq, hqν]
          set u := ν - 10
          have hu : 0 ≤ u := by linarith
          have hνu : ν = u + 10 := by dsimp [u]; ring
          rw [hνu]
          have hpoly_eq : (u + 10) ^ 4 * (((u + 10) ^ 2 + 3 / 2 * (u + 10) - 3 + (u + 10)) *
              ((u + 10) ^ 2 + 3 / 2 * (u + 10) - 3 + 2 * (u + 10))) -
              ((u + 10) ^ 2 + 3 / 2 * (u + 10) - 3) ^ 4 =
              5 / 4 * u ^ 6 + 195 / 2 * u ^ 5 + 48495 / 16 * u ^ 4 + 48616 * u ^ 3 +
              427404 * u ^ 2 + 1962192 * u + 3688064 := by ring
          rw [hpoly_eq]; positivity
        nlinarith [pow_pos hν 4]
      have hgq : q ^ 4 / ((q + 1) * (q + 2)) < ν ^ 2 := (div_lt_iff₀ (by positivity)).mpr hpoly
      linarith [hg_mono.monotoneOn hp_pos hq_pos hle]
    · by_contra hle; push_neg at hle
      set q := ν + 3 / 2
      have hq_pos : 0 < q := by dsimp [q]; linarith
      have hpoly : ν ^ 2 * ((q + 1) * (q + 2)) < q ^ 4 := by
        dsimp [q]
        have hdif : (ν + 3 / 2) ^ 4 - ν ^ 2 * ((ν + 3 / 2 + 1) * (ν + 3 / 2 + 2)) =
            19 / 4 * ν ^ 2 + 27 / 2 * ν + 81 / 16 := by ring
        have hpos : 0 < 19 / 4 * ν ^ 2 + 27 / 2 * ν + 81 / 16 := by positivity
        linarith only [hdif, hpos]
      have hgq : ν ^ 2 < q ^ 4 / ((q + 1) * (q + 2)) := (lt_div_iff₀ (by positivity)).mpr hpoly
      linarith [hg_mono.monotoneOn hq_pos hp_pos hle]
  set rInf : ℝ → ℝ := fun ν => ν ^ 2 * (1 + 1 / pInf ν)
  have hmem : ∀ᶠ ν in Filter.atTop,
      Real.sqrt 5 ≤ pInf ν ∧
      rInf ν ∈ Set.Ioo (rMinus (pInf ν)) (rPlus (pInf ν)) ∧
      rInf ν ≠ pInf ν ^ 2 ∧
      H0 (rInf ν) (pInf ν) ν < Hhat (rInf ν) (pInf ν) ν ∧
      MFun (rInf ν) (pInf ν) ν = Hhat (rInf ν) (pInf ν) ν := by
    filter_upwards [eventually_ge_atTop (20 : ℝ)] with ν hν20
    have hν : 0 < ν := by linarith
    obtain ⟨hlo, hhi⟩ := hbracket ν (by linarith)
    set p := pInf ν; set r := rInf ν
    have hp_gt : 10 < p := by
      have : 3 / ν ≤ 3 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hν20
      linarith
    have hp_pos : 0 < p := by linarith
    have hp_ge5 : Real.sqrt 5 ≤ p := by
      have : Real.sqrt 5 < 10 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
    have hrm_lt : rMinus p < r := by
      rw [rMinus_eq hp_pos]
      have hsq : 3 + Real.sqrt (9 + 4 * p) > 9 := by
        have : (6 : ℝ) < Real.sqrt (9 + 4 * p) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
        linarith
      -- rMinus p = p^2 - p*(√(9+4p) - 3) < p^2 - 6*p; while r = ν^2 + ν^2/p > p^2 - 3*p!
      have hr_gt : ν ^ 2 < r := by
        dsimp [r, rInf]
        have hpos : 0 < ν ^ 2 * (1 / pInf ν) := mul_pos (sq_pos_of_pos hν) (div_pos one_pos hp_pos)
        linarith only [hpos]
      have hp_lt_rm : p * (3 + p - Real.sqrt (9 + 4 * p)) < ν ^ 2 := by
        have h1 : p - ν < 3 / 2 := by linarith
        have h2 : p ^ 2 - ν ^ 2 < 3 * p := by nlinarith
        have h3 : 6 * p < p * Real.sqrt (9 + 4 * p) := by
          have : (6 : ℝ) < Real.sqrt (9 + 4 * p) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
          nlinarith
        nlinarith
      linarith
    have hr_lt_sq : r < p ^ 2 := by
      have hr_eq : r = p ^ 3 / (p + 2) := by
        obtain ⟨_, hp4⟩ := hpInf_stat ν hν
        dsimp [r, rInf]; field_simp [hp_pos.ne']; linarith
      rw [hr_eq, div_lt_iff₀ (by positivity)]; nlinarith
    have hr_lt_rp : r < rPlus p := hr_lt_sq.trans (sq_lt_rPlus hp_pos)
    have hH0_lt : H0 r p ν < Hhat r p ν := H0_lt_Hhat_of_mem_Ioo hν hp_pos ⟨hrm_lt, hr_lt_rp⟩ hr_lt_sq.ne
    have hM_eq : MFun r p ν = Hhat r p ν := by
      have h1 := (clause1 ν p hν hp_pos).2.2.2.2.2.2.2.2.2.1 hp_ge5 |>.1
      rw [h1 r ((rMinus_pos hp_pos).trans hrm_lt).le, if_pos ⟨hrm_lt.le, hr_lt_rp.le⟩]
    exact ⟨hp_ge5, ⟨hrm_lt, hr_lt_rp⟩, hr_lt_sq.ne, hH0_lt, hM_eq⟩
  have hO_p : Asymptotics.IsBigO Filter.atTop (fun ν => pInf ν - (ν + 3 / 2)) (fun ν => ν⁻¹) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3, ?_⟩
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
    obtain ⟨hlo, hhi⟩ := hbracket ν hν10
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith : 0 < ν)),
        abs_of_neg (by linarith)]
    have : 3 / ν = 3 * ν⁻¹ := div_eq_mul_inv 3 ν
    linarith
  have hO_r : Asymptotics.IsBigO Filter.atTop (fun ν => rInf ν - (ν ^ 2 + ν)) (fun _ : ℝ => (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
    obtain ⟨hlo, hhi⟩ := hbracket ν hν10
    have hν : 0 < ν := by linarith
    have hp_pos : 0 < pInf ν := by
      have : 3 / ν ≤ 3 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hν10; linarith
    have heq : rInf ν - (ν ^ 2 + ν) = -ν * (pInf ν - ν) / pInf ν := by
      dsimp [rInf]; field_simp [hp_pos.ne']; ring
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_div, abs_of_pos hp_pos,
        abs_mul, abs_neg, abs_of_pos hν, abs_of_pos (by
          have : 3 / ν ≤ 3 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hν10; linarith)]
    rw [div_le_iff₀ hp_pos]
    have : 3 / ν ≤ 3 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hν10
    nlinarith
  have hlim_Hhat : Filter.Tendsto
      (fun ν => Hhat (rInf ν) (pInf ν) ν + ν ^ 2 + ν * Real.log (4 * Real.exp 1 * ν))
      Filter.atTop (nhds (-(3 / 2 : ℝ))) := by
    have hδ_lim : Tendsto (fun ν => pInf ν - (ν + 3 / 2)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun ν : ℝ => 3 * ν⁻¹) (by
        filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
        obtain ⟨hlo, hhi⟩ := hbracket ν hν10
        rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
        have : -(pInf ν - (ν + 3 / 2)) < 3 / ν := by linarith
        rw [div_eq_mul_inv] at this; exact this.le)
        (by
          have hinv : Tendsto (fun ν : ℝ => ν⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
          simpa only [mul_zero] using hinv.const_mul (3 : ℝ))
    have hxp_eq10 : ∀ ν : ℝ, 10 ≤ ν → xPlus (rInf ν) (pInf ν) = ν * (1 + 1 / pInf ν) := by
      intro ν hν10
      have hν : 0 < ν := by linarith
      obtain ⟨hp_pos, hp4⟩ := hpInf_stat ν hν
      obtain ⟨hlo, _⟩ := hbracket ν hν10
      have hp_gt1 : 1 < pInf ν := by
        have : 3 / ν ≤ 3 / 10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hν10; linarith
      set p := pInf ν; set r := rInf ν
      have hrp : r * p = ν ^ 2 * (p + 1) := by
        calc r * p = ν ^ 2 * (1 + 1 / p) * p := rfl
          _ = ν ^ 2 * (p + 1) := by field_simp [hp_pos.ne']
      have hArB : coeffA p * r - coeffB p = (p ^ 2 - p) ^ 2 := by
        unfold coeffA coeffB
        calc (4 * p + 2 * p ^ 2) * r - (p ^ 4 + 2 * p ^ 3 - p ^ 2)
            = 2 * (p + 2) * (r * p) - (p ^ 4 + 2 * p ^ 3 - p ^ 2) := by ring
          _ = 2 * (ν ^ 2 * (p + 1) * (p + 2)) - (p ^ 4 + 2 * p ^ 3 - p ^ 2) := by rw [hrp]; ring
          _ = 2 * p ^ 4 - (p ^ 4 + 2 * p ^ 3 - p ^ 2) := by rw [← hp4]
          _ = (p ^ 2 - p) ^ 2 := by ring
      unfold xPlus; rw [hArB, Real.sqrt_sq (by nlinarith)]
      rw [show (r + p + (p ^ 2 - p)) / 2 = (ν * (1 + 1 / p)) ^ 2 by
        have hmul : (r + p + (p ^ 2 - p)) / 2 * p ^ 2 = (ν * (1 + 1 / p)) ^ 2 * p ^ 2 := by
          calc (r + p + (p ^ 2 - p)) / 2 * p ^ 2
              = (p * (r * p) + p ^ 4) / 2 := by ring
            _ = (p * (ν ^ 2 * (p + 1)) + ν ^ 2 * (p + 1) * (p + 2)) / 2 := by rw [hrp, hp4]
            _ = ν ^ 2 * (p + 1) ^ 2 := by ring
            _ = (ν * (1 + 1 / p)) ^ 2 * p ^ 2 := by field_simp [hp_pos.ne']
        exact mul_right_cancel₀ (sq_pos_of_pos hp_pos).ne' hmul]
      exact Real.sqrt_sq (by positivity)
    have hr_lim : Tendsto (fun ν => -(rInf ν - (ν ^ 2 + ν))) atTop (𝓝 (3 / 2 : ℝ)) := by
      have heq : ∀ᶠ ν in atTop, -(rInf ν - (ν ^ 2 + ν)) = ν / pInf ν * (pInf ν - ν) := by
        filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
        have hp_pos : 0 < pInf ν := by linarith [(hbracket ν hν10).1, div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) < 10) hν10]
        dsimp [rInf]; field_simp [hp_pos.ne']; ring
      have hνp : Tendsto (fun ν => ν / pInf ν) atTop (𝓝 1) := by
        have hp1 : Tendsto (fun ν => pInf ν / ν) atTop (𝓝 1) := by
          have : Tendsto (fun ν => (pInf ν - (ν + 3 / 2)) / ν + (1 + 3 / 2 * ν⁻¹)) atTop (𝓝 1) := by
            have ha : Tendsto (fun ν => (pInf ν - (ν + 3 / 2)) / ν) atTop (𝓝 0) := by
              have hinv : Tendsto (fun ν : ℝ => ν⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
              simpa [div_eq_mul_inv] using hδ_lim.mul hinv
            have hb : Tendsto (fun ν : ℝ => 1 + 3 / 2 * ν⁻¹) atTop (𝓝 1) := by
              have hinv : Tendsto (fun ν : ℝ => ν⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
              have h1 := (hinv.const_mul (3 / 2 : ℝ)).const_add (1 : ℝ)
              rwa [mul_zero, add_zero] at h1
            simpa using ha.add hb
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν; field_simp [hν.ne']; ring
        simpa using (hp1.inv₀ one_ne_zero).congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν; field_simp [hν.ne'])
      have hdiff : Tendsto (fun ν => pInf ν - ν) atTop (𝓝 (3 / 2 : ℝ)) := by
        have := hδ_lim.add_const (3 / 2 : ℝ)
        simpa [sub_eq_add_neg, add_assoc] using this
      exact (by simpa using hνp.mul hdiff : Tendsto (fun ν => ν / pInf ν * (pInf ν - ν)) atTop (𝓝 (3 / 2))).congr' (heq.mono fun _ h => h.symm)
    -- Now compute ν * log (4 ν * num / den) -> -3!
    let fN : ℝ → ℝ := fun ν => 4 * ν * ((pInf ν - xPlus (rInf ν) (pInf ν)) ^ 2 + xPlus (rInf ν) (pInf ν) ^ 2 - rInf ν) / (4 * ν ^ 2) - 1
    let fD : ℝ → ℝ := fun ν => ((pInf ν + xPlus (rInf ν) (pInf ν)) ^ 2 + xPlus (rInf ν) (pInf ν) ^ 2 - rInf ν) / (4 * ν ^ 2) - 1
    have hνp_lim : Tendsto (fun ν => ν / pInf ν) atTop (𝓝 1) := by
      have hp1 : Tendsto (fun ν => pInf ν / ν) atTop (𝓝 1) := by
        have ha : Tendsto (fun ν => (pInf ν - (ν + 3 / 2)) / ν) atTop (𝓝 0) := by
          have hinv : Tendsto (fun ν : ℝ => ν⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
          simpa [div_eq_mul_inv] using hδ_lim.mul hinv
        have hb : Tendsto (fun ν : ℝ => 1 + 3 / 2 * ν⁻¹) atTop (𝓝 1) := by
          have hinv : Tendsto (fun ν : ℝ => ν⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
          have h1 := (hinv.const_mul (3 / 2 : ℝ)).const_add (1 : ℝ)
          rwa [mul_zero, add_zero] at h1
        refine (by simpa using ha.add hb : Tendsto (fun ν => (pInf ν - (ν + 3 / 2)) / ν + (1 + 3 / 2 * ν⁻¹)) atTop (𝓝 1)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν; field_simp [hν.ne']; ring
      have hinv := hp1.inv₀ one_ne_zero
      rw [inv_one] at hinv
      exact hinv.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν; field_simp [hν.ne'])
    have hfN_lim : Tendsto (fun ν => ν * fN ν) atTop (𝓝 (-(1 / 4 : ℝ))) := by
      have heq : ∀ᶠ ν in atTop, ν * fN ν =
          (pInf ν - ν * (1 + 1 / pInf ν)) ^ 2 + (ν ^ 2 / pInf ν - ν) + ν ^ 2 / pInf ν ^ 2 := by
        filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
        have hν : 0 < ν := by linarith
        have hp_pos : 0 < pInf ν := by linarith [(hbracket ν hν10).1, div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) < 10) hν10]
        dsimp [fN]; rw [hxp_eq10 ν hν10]; dsimp [rInf]
        field_simp [hν.ne', hp_pos.ne']; ring
      have ht1 : Tendsto (fun ν => (pInf ν - ν * (1 + 1 / pInf ν)) ^ 2) atTop (𝓝 ((1 / 2 : ℝ) ^ 2)) := by
        have h := (hδ_lim.add_const (3 / 2 : ℝ)).sub hνp_lim
        have : Tendsto (fun ν => (pInf ν - (ν + 3 / 2)) + 3 / 2 - ν / pInf ν) atTop (𝓝 (1 / 2 : ℝ)) := by
          norm_num at h ⊢; exact h
        exact (this.pow 2).congr' (by
          filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
          have hp_pos : 0 < pInf ν := by linarith [(hbracket ν hν10).1, div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) < 10) hν10]
          congr 1; field_simp [hp_pos.ne']; ring)
      have ht2 : Tendsto (fun ν => ν ^ 2 / pInf ν - ν) atTop (𝓝 (-(3 / 2 : ℝ))) := by
        exact hr_lim.neg.congr' (by
          filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
          have hp_pos : 0 < pInf ν := by linarith [(hbracket ν hν10).1, div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) < 10) hν10]
          dsimp [rInf]; field_simp [hp_pos.ne']; ring)
      have ht3 : Tendsto (fun ν => ν ^ 2 / pInf ν ^ 2) atTop (𝓝 1) := by
        simpa [div_pow] using hνp_lim.pow 2
      have htot := (ht1.add ht2).add ht3
      norm_num at htot
      have htot' : Tendsto (fun ν => (pInf ν - ν * (1 + 1 / pInf ν)) ^ 2 + (ν ^ 2 / pInf ν - ν) + ν ^ 2 / pInf ν ^ 2) atTop (𝓝 (-(1 / 4 : ℝ))) := by
        simpa only [one_div] using htot
      exact htot'.congr' (heq.mono fun _ h => h.symm)
    have hfD_lim : Tendsto (fun ν => ν * fD ν) atTop (𝓝 (11 / 4 : ℝ)) := by
      have h1 : Tendsto (fun ν => (pInf ν - (ν + 3 / 2)) + 3 / 2) atTop (𝓝 (3 / 2 : ℝ)) := by
        simpa using hδ_lim.add_const (3 / 2 : ℝ)
      have hsum : Tendsto (fun ν => (pInf ν - (ν + 3 / 2)) + 3 / 2 + ν / pInf ν) atTop (𝓝 (5 / 2 : ℝ)) := by
        have := h1.add hνp_lim; norm_num at this; exact this
      have ht_mid : Tendsto (fun ν => 4 + ((pInf ν - (ν + 3 / 2)) + 3 / 2 + ν / pInf ν) * ν⁻¹) atTop (𝓝 4) := by
        simpa using (hsum.mul tendsto_inv_atTop_zero).const_add 4
      have ht_tail : Tendsto (fun ν => (ν / pInf ν) ^ 2 * ν⁻¹) atTop (𝓝 0) := by
        simpa using (hνp_lim.pow 2).mul tendsto_inv_atTop_zero
      have htot := ((hsum.mul ht_mid).add hνp_lim |>.add ht_tail).div_const 4
      norm_num at htot
      refine htot.congr' ?_
      filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
      have hν : 0 < ν := by linarith
      have hp_pos : 0 < pInf ν := by linarith [(hbracket ν hν10).1, div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) < 10) hν10]
      dsimp [fD]; rw [hxp_eq10 ν hν10]; dsimp [rInf]
      field_simp [hν.ne', hp_pos.ne']; ring
    have hlogN := tendsto_mul_log_one_add hfN_lim
    have hlogD := tendsto_mul_log_one_add hfD_lim
    have hsum_all := (hr_lim.add hlogN).sub hlogD
    norm_num at hsum_all
    refine hsum_all.congr' ?_
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with ν hν10
    have hν : 0 < ν := by linarith
    have hp_pos : 0 < pInf ν := by linarith [(hbracket ν hν10).1, div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) < 10) hν10]
    have hxp := hxp_eq10 ν hν10
    have hr_pos : 0 < rInf ν := by dsimp [rInf]; positivity
    have hxp_gt : Real.sqrt (rInf ν) < xPlus (rInf ν) (pInf ν) := by
      have : rInf ν < (ν * (1 + 1 / pInf ν)) ^ 2 := by dsimp [rInf]; nlinarith [div_pos (by norm_num : (0:ℝ) < 1) hp_pos]
      rw [hxp]; exact (Real.sqrt_lt' (by positivity)).mpr this
    have hN_pos := hNum_pos hr_pos.le hxp_gt.le (Or.inl hxp_gt) (p := pInf ν)
    have hD_pos := hDen_pos hp_pos hr_pos.le hxp_gt.le
    have h1N : 1 + fN ν = 4 * ν * ((pInf ν - xPlus (rInf ν) (pInf ν)) ^ 2 + xPlus (rInf ν) (pInf ν) ^ 2 - rInf ν) / (4 * ν ^ 2) := by
      dsimp [fN]; ring
    have h1D : 1 + fD ν = ((pInf ν + xPlus (rInf ν) (pInf ν)) ^ 2 + xPlus (rInf ν) (pInf ν) ^ 2 - rInf ν) / (4 * ν ^ 2) := by
      dsimp [fD]; ring
    rw [h1N, h1D]
    have hlog_id : Real.log (((pInf ν - xPlus (rInf ν) (pInf ν)) ^ 2 + xPlus (rInf ν) (pInf ν) ^ 2 - rInf ν) /
          ((pInf ν + xPlus (rInf ν) (pInf ν)) ^ 2 + xPlus (rInf ν) (pInf ν) ^ 2 - rInf ν)) +
        Real.log (4 * Real.exp 1 * ν) =
        Real.log (4 * ν * ((pInf ν - xPlus (rInf ν) (pInf ν)) ^ 2 + xPlus (rInf ν) (pInf ν) ^ 2 - rInf ν) / (4 * ν ^ 2)) -
        Real.log (((pInf ν + xPlus (rInf ν) (pInf ν)) ^ 2 + xPlus (rInf ν) (pInf ν) ^ 2 - rInf ν) / (4 * ν ^ 2)) + 1 := by
      rw [Real.log_div hN_pos.ne' hD_pos.ne',
          Real.log_div (by positivity) (by positivity),
          Real.log_div hD_pos.ne' (by positivity),
          Real.log_mul (by positivity) hN_pos.ne',
          show 4 * Real.exp 1 * ν = (4 * ν) * Real.exp 1 by ring,
          Real.log_mul (by positivity) (Real.exp_pos 1).ne',
          Real.log_exp]
      ring
    unfold Hhat hFun
    have h2vx : 2 * ν * xPlus (rInf ν) (pInf ν) = 2 * rInf ν := by rw [hxp]; dsimp [rInf]; ring
    have hνlog := congrArg (ν * ·) hlog_id
    linarith only [hνlog, h2vx]
  exact ⟨pInf, hpInf_stat, hmem, hO_p, hO_r, hlim_Hhat⟩

end Part4



/-! ### Part 5: Lemma 4.3, equioscillation scaling limit, and Theorem 4.4 -/

namespace Part5

private lemma rMinus_div_sq_lt_inv_sqrt5 {p : ℝ} (hp : 0 < p) (hlt : p < Real.sqrt 5) :
    rMinus p / p ^ 2 < 1 / Real.sqrt 5 := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [rMinus_eq hp]
  rw [show p * (3 + p - Real.sqrt (9 + 4 * p)) / p ^ 2 = (3 + p - Real.sqrt (9 + 4 * p)) / p by
    field_simp [hp.ne']]
  rw [div_lt_div_iff₀ hp hs5]
  have h1 : 3 * Real.sqrt 5 + p * (Real.sqrt 5 - 1) < Real.sqrt 5 * Real.sqrt (9 + 4 * p) := by
    have hlhs_pos : 0 < 3 * Real.sqrt 5 + p * (Real.sqrt 5 - 1) := by
      have : (1 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num); nlinarith
    have hsq_lt : (3 * Real.sqrt 5 + p * (Real.sqrt 5 - 1)) ^ 2 < 5 * (9 + 4 * p) := by
      have hdiff' : 5 * (9 + 4 * p) - (3 * Real.sqrt 5 + p * (Real.sqrt 5 - 1)) ^ 2 =
          p * (Real.sqrt 5 - 1) ^ 2 * (Real.sqrt 5 - p) := by
        calc 5 * (9 + 4 * p) - (3 * Real.sqrt 5 + p * (Real.sqrt 5 - 1)) ^ 2
            = 45 + 20 * p - (9 * (Real.sqrt 5 ^ 2) + 6 * p * (Real.sqrt 5 ^ 2 - Real.sqrt 5) +
                p ^ 2 * (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1)) := by ring
          _ = 45 + 20 * p - (9 * 5 + 6 * p * (5 - Real.sqrt 5) + p ^ 2 * (5 - 2 * Real.sqrt 5 + 1)) := by rw [hs5_sq]
          _ = p * ((6 - 2 * Real.sqrt 5) * Real.sqrt 5 - (6 - 2 * Real.sqrt 5) * p) := by
                linear_combination 2 * p * hs5_sq
          _ = p * (Real.sqrt 5 - 1) ^ 2 * (Real.sqrt 5 - p) := by
                have : (Real.sqrt 5 - 1) ^ 2 = 6 - 2 * Real.sqrt 5 := by linear_combination hs5_sq
                rw [this]; ring
      have : (1 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hpos : 0 < p * (Real.sqrt 5 - 1) ^ 2 * (Real.sqrt 5 - p) := by positivity
      linarith
    have hmul : Real.sqrt 5 * Real.sqrt (9 + 4 * p) = Real.sqrt (5 * (9 + 4 * p)) :=
      (Real.sqrt_mul (by norm_num) _).symm
    rw [hmul, Real.lt_sqrt hlhs_pos.le]
    exact hsq_lt
  linarith

private lemma equi_xPlus_bounds {p r : ℝ} (heq : IsEquiPoint p r) :
    0 < r ∧ r < p ^ 2 / Real.sqrt 5 ∧ p / 2 ≤ xPlus r p ^ 2 ∧ xPlus r p ^ 2 < p := by
  obtain ⟨hp, hlt, hm, hH⟩ := heq
  have hrm_lt_sq := rMinus_lt_sq hp
  have hr_ge0 : 0 ≤ r := (rMin_nonneg hp).trans hm.1
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_ge0 (Ne.symm ?_)
    intro h0; subst h0
    rw [H0_zero_r p 1 hp] at hH
    have hxp0 := xPlus_pos hp le_rfl
    have hlog := hFun_log_neg zero_lt_one hp le_rfl (by simpa using hxp0.le) hxp0 (Or.inr (by positivity))
    unfold Hhat hFun at hH; linarith
  have hr_small : r < p ^ 2 / Real.sqrt 5 := by
    have h := rMinus_div_sq_lt_inv_sqrt5 hp hlt
    have h1 : rMinus p < p ^ 2 / Real.sqrt 5 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hp) (Real.sqrt_pos.mpr (by norm_num))] at h
      exact (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
    exact hm.2.trans_lt h1
  have hArB_nn : 0 ≤ coeffA p * r - coeffB p := by
    nlinarith [coeffB_le_coeffA_rMin hp, hm.1, coeffA_pos hp]
  have hx2_eq := xPlus_sq hp hr_pos.le
  have hx2_ge : p / 2 ≤ xPlus r p ^ 2 := by linarith [Real.sqrt_nonneg (coeffA p * r - coeffB p)]
  -- Prove xPlus^2 < p by contradiction: if xPlus^2 ≥ p, then √(Ar-B) ≥ p - r, so xm^2 = (r+p-√(Ar-B))/2 ≤ r,
  -- hence hFun is strictly increasing on [√r, xPlus] (except possibly at endpoints), contradicting H0(r) = Hhat(r)!
  have hx2_lt : xPlus r p ^ 2 < p := by
    by_contra hge; push_neg at hge
    have hge_s : p - r ≤ Real.sqrt (coeffA p * r - coeffB p) := by linarith
    have hr_lt_sq : r < p ^ 2 := hm.2.trans_lt hrm_lt_sq
    have hsr_lt_xp : Real.sqrt r < xPlus r p := by
      have hr_lt_p : r < p := hm.2.trans_lt ((rMinus_lt_p_iff hp).mpr hlt)
      have : r < xPlus r p ^ 2 := by linarith
      have := (Real.sqrt_lt' (xPlus_pos hp hr_pos.le)).mpr this
      exact this
    have hmono : StrictMonoOn (fun t => hFun t r p 1) (Set.Icc (Real.sqrt r) (xPlus r p)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun t ht => (hasDerivAt_hFun_x hp hr_pos.le ht.1 (Or.inr hr_lt_sq.ne)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hasDerivAt_hFun_x hp hr_pos.le ht.1.le (Or.inr hr_lt_sq.ne)).deriv]
        apply div_pos _ (denG_pos hp hr_pos.le ht.1.le (Or.inr hr_lt_sq.ne))
        apply mul_pos (by norm_num)
        have ht2_gt : r < t ^ 2 := by
          have := mul_self_lt_mul_self (Real.sqrt_nonneg r) ht.1; simpa [sq, Real.mul_self_sqrt hr_pos.le] using this
        have ht2_lt : t ^ 2 < xPlus r p ^ 2 := by
          have := mul_self_lt_mul_self ((Real.sqrt_nonneg r).trans ht.1.le) ht.2; simpa [sq] using this
        have habs : |2 * t ^ 2 - r - p| < Real.sqrt (coeffA p * r - coeffB p) := by
          rw [abs_lt]; constructor <;> linarith [two_xPlus_sq_sub hp hr_pos.le]
        have hsq := mul_self_lt_mul_self (abs_nonneg _) habs
        simpa [sq, sq_abs, Real.mul_self_sqrt hArB_nn] using sub_pos.mpr hsq
    have hlt_H := hmono ⟨le_rfl, hsr_lt_xp.le⟩ ⟨hsr_lt_xp.le, le_rfl⟩ hsr_lt_xp
    unfold H0 Hhat at hH; linarith
  exact ⟨hr_pos, hr_small, hx2_ge, hx2_lt⟩

private lemma lemma4_3 {p r : ℝ} (heq : IsEquiPoint p r) :
    constC1 * p ^ 3 ≤ r ∧ r ≤ constC2 * p ^ 3 := by
  obtain ⟨hr_pos, hr_small, hx2_ge, hx2_lt⟩ := equi_xPlus_bounds heq
  obtain ⟨hp, hlt, hm, hH⟩ := heq
  set xp := xPlus r p
  set sr := Real.sqrt r
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hr_pos
  have hxp_pos : 0 < xp := xPlus_pos hp hr_pos.le
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsr_div_lt : sr / p < 1 := by
    rw [div_lt_one hp]
    have : r < p ^ 2 := hr_small.trans (div_lt_self (sq_pos_of_pos hp) (by linarith))
    exact (Real.sqrt_lt' hp).mpr this
  have hsr_div_sq : (sr / p) ^ 2 < 1 / Real.sqrt 5 := by
    rw [div_pow, Real.sq_sqrt hr_pos.le, div_lt_div_iff₀ (sq_pos_of_pos hp) hs5]
    calc r * Real.sqrt 5 < p ^ 2 := (lt_div_iff₀ hs5).mp hr_small
      _ = 1 * p ^ 2 := (one_mul _).symm
  -- Equation: sr - log((1 - sr/p)/(1 + sr/p)) = xp - (1/2) * log(((p-xp)^2+xp^2-r)/((p+xp)^2+xp^2-r))
  have heq_log : sr - Real.log ((1 - sr / p) / (1 + sr / p)) =
      xp - (1 / 2) * Real.log (((p - xp) ^ 2 + xp ^ 2 - r) / ((p + xp) ^ 2 + xp ^ 2 - r)) := by
    rw [H0_eq hr_pos.le] at hH; unfold Hhat hFun at hH
    have h1 : (p - sr) ^ 2 / (p + sr) ^ 2 = ((1 - sr / p) / (1 + sr / p)) ^ 2 := by
      field_simp [hp.ne', (show p + sr ≠ 0 by linarith), (show 1 + sr / p ≠ 0 by positivity)]
    rw [h1, Real.log_pow] at hH; push_cast at hH; linarith
  have hlb_a1 := log_ratio_bounds (div_pos hsr_pos hp).le hsr_div_lt
  constructor
  · -- Lower bound: constC1 * p^3 ≤ r
    have hlog2_le : Real.log (((p - xp) ^ 2 + xp ^ 2 - r) / ((p + xp) ^ 2 + xp ^ 2 - r)) ≤ 0 := by
      have := hFun_log_nonpos zero_lt_one hp hr_pos.le (sqrt_le_xPlus hp hr_pos.le ⟨hm.1, hm.2.trans (rMinus_lt_rPlus hp).le⟩)
      simpa using this
    have hxp_lt : xp ≤ sr - Real.log ((1 - sr / p) / (1 + sr / p)) := by linarith only [heq_log, hlog2_le]
    have hlog1_bd : -Real.log ((1 - sr / p) / (1 + sr / p)) ≤ 2 * (sr / p) / (1 - 1 / Real.sqrt 5) :=
      hlb_a1.2.trans (div_le_div_of_nonneg_left (by positivity)
        (by have : 1 / Real.sqrt 5 < 1 := (div_lt_one hs5).mpr (by linarith); linarith only [this])
        (by linarith only [hsr_div_sq]))
    have hC_eq : 1 + 2 / (p * (1 - 1 / Real.sqrt 5)) ≤ (5 + 3 * Real.sqrt 5) / (2 * p) := by
      have hval : 2 / (1 - 1 / Real.sqrt 5) = (5 + Real.sqrt 5) / 2 := by
        field_simp [hs5.ne', (show Real.sqrt 5 - 1 ≠ 0 by linarith)]
        calc 2 ^ 2 * Real.sqrt 5 = (Real.sqrt 5 - 1) * (5 + Real.sqrt 5) - (Real.sqrt 5 ^ 2 - 5) := by ring
          _ = (Real.sqrt 5 - 1) * (5 + Real.sqrt 5) := by rw [hs5_sq]; ring
      calc 1 + 2 / (p * (1 - 1 / Real.sqrt 5))
          = 1 + (2 / (1 - 1 / Real.sqrt 5)) / p := by rw [div_div, mul_comm p]
        _ = (p + (5 + Real.sqrt 5) / 2) / p := by rw [hval]; field_simp [hp.ne']
        _ ≤ (Real.sqrt 5 + (5 + Real.sqrt 5) / 2) / p :=
            div_le_div_of_nonneg_right (by linarith) hp.le
        _ = (5 + 3 * Real.sqrt 5) / (2 * p) := by ring
    have hxp_le_C : xp ≤ ((5 + 3 * Real.sqrt 5) / 2) * (sr / p) := by
      calc xp ≤ sr + 2 * (sr / p) / (1 - 1 / Real.sqrt 5) := by linarith only [hxp_lt, hlog1_bd]
        _ = sr * (1 + 2 / (p * (1 - 1 / Real.sqrt 5))) := by field_simp [hp.ne']
        _ ≤ sr * ((5 + 3 * Real.sqrt 5) / (2 * p)) := mul_le_mul_of_nonneg_left hC_eq hsr_pos.le
        _ = ((5 + 3 * Real.sqrt 5) / 2) * (sr / p) := by ring
    have hsq := mul_self_le_mul_self hxp_pos.le hxp_le_C
    have hsq' : xp ^ 2 ≤ ((5 + 3 * Real.sqrt 5) / 2) ^ 2 * (r / p ^ 2) := by
      calc xp ^ 2 = xp * xp := sq xp
        _ ≤ (((5 + 3 * Real.sqrt 5) / 2) * (sr / p)) * (((5 + 3 * Real.sqrt 5) / 2) * (sr / p)) := hsq
        _ = ((5 + 3 * Real.sqrt 5) / 2) ^ 2 * (sr ^ 2 / p ^ 2) := by ring
        _ = ((5 + 3 * Real.sqrt 5) / 2) ^ 2 * (r / p ^ 2) := by rw [Real.sq_sqrt hr_pos.le]
    have hC1_eq : constC1 = 1 / (2 * ((5 + 3 * Real.sqrt 5) / 2) ^ 2) := by
      unfold constC1
      have hden_eq : 2 * ((5 + 3 * Real.sqrt 5) / 2) ^ 2 = 35 + 15 * Real.sqrt 5 := by
        linear_combination (9 / 2 : ℝ) * hs5_sq
      rw [hden_eq]
      field_simp [(show 35 + 15 * Real.sqrt 5 ≠ 0 by positivity)]
      calc (7 - 3 * Real.sqrt 5) * (35 + Real.sqrt 5 * 15) = 245 - 45 * (Real.sqrt 5 ^ 2) := by ring
        _ = 20 := by rw [hs5_sq]; norm_num
    rw [hC1_eq]
    have hCpos : 0 < ((5 + 3 * Real.sqrt 5) / 2) ^ 2 := by positivity
    have h1 : p / 2 ≤ ((5 + 3 * Real.sqrt 5) / 2) ^ 2 * (r / p ^ 2) := hx2_ge.trans hsq'
    have h2 : p ^ 2 * (p / 2) ≤ ((5 + 3 * Real.sqrt 5) / 2) ^ 2 * r := by
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg p)
      calc p ^ 2 * (p / 2) ≤ p ^ 2 * (((5 + 3 * Real.sqrt 5) / 2) ^ 2 * (r / p ^ 2)) := hm
        _ = ((5 + 3 * Real.sqrt 5) / 2) ^ 2 * r := by field_simp [hp.ne']
    rw [show 1 / (2 * ((5 + 3 * Real.sqrt 5) / 2) ^ 2) * p ^ 3 =
        p ^ 2 * (p / 2) / ((5 + 3 * Real.sqrt 5) / 2) ^ 2 by field_simp [hCpos.ne'], div_le_iff₀ hCpos]
    linarith only [h2]
  · -- Upper bound: r ≤ constC2 * p^3
    set d := 1 - 1 / Real.sqrt 5
    have hd_pos : 0 < d := by dsimp [d]; have : 1 / Real.sqrt 5 < 1 := (div_lt_one hs5).mpr (by linarith); linarith
    have hden_lb : d * p ^ 2 + 2 * xp ^ 2 ≤ p ^ 2 + 2 * xp ^ 2 - r := by
      dsimp [d]
      have hsub : (1 - 1 / Real.sqrt 5) * p ^ 2 = p ^ 2 - p ^ 2 / Real.sqrt 5 := by ring
      linarith only [hr_small, hsub]
    have hden_pos : 0 < p ^ 2 + 2 * xp ^ 2 - r := by nlinarith [sq_pos_of_pos hp, sq_nonneg xp]
    set a2 := 2 * p * xp / (p ^ 2 + 2 * xp ^ 2 - r)
    have ha2_nn : 0 ≤ a2 := by positivity
    have h2d_pos : 0 < 2 * d := by positivity
    have ham_gm : 2 * Real.sqrt (2 * d) * p * xp ≤ d * p ^ 2 + 2 * xp ^ 2 := by
      have : (Real.sqrt d * p - Real.sqrt 2 * xp) ^ 2 ≥ 0 := sq_nonneg _
      have hs1 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hmul : Real.sqrt d * Real.sqrt 2 = Real.sqrt (2 * d) := by
        rw [← Real.sqrt_mul hd_pos.le, mul_comm]
      nlinarith
    have ha2_max_sq : 1 / (2 * d) < 1 := by
      have h1 : 1 / 2 < d := by
        dsimp [d]; have : 1 / Real.sqrt 5 < 1 / 2 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs5_gt2
        linarith
      exact (div_lt_one h2d_pos).mpr (by linarith)
    have ha2_le : a2 ≤ 1 / Real.sqrt (2 * d) := by
      dsimp [a2]
      rw [div_le_div_iff₀ hden_pos (Real.sqrt_pos.mpr h2d_pos)]
      nlinarith
    have ha2_lt1 : a2 < 1 := ha2_le.trans_lt (by
      rw [div_lt_one (Real.sqrt_pos.mpr h2d_pos), Real.lt_sqrt (by norm_num)]
      have h1 : 1 / 2 < d := by
        dsimp [d]; have : 1 / Real.sqrt 5 < 1 / 2 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hs5_gt2
        linarith
      linarith)
    have hlog2_id : ((p - xp) ^ 2 + xp ^ 2 - r) / ((p + xp) ^ 2 + xp ^ 2 - r) = (1 - a2) / (1 + a2) := by
      have h1m : 1 - a2 = ((p - xp) ^ 2 + xp ^ 2 - r) / (p ^ 2 + 2 * xp ^ 2 - r) := by
        dsimp [a2]; rw [one_sub_div hden_pos.ne']; congr 1; ring
      have h1p : 1 + a2 = ((p + xp) ^ 2 + xp ^ 2 - r) / (p ^ 2 + 2 * xp ^ 2 - r) := by
        dsimp [a2]; rw [one_add_div hden_pos.ne']; congr 1; ring
      rw [h1m, h1p, div_div_div_cancel_right₀ hden_pos.ne']
    have hlog2_ub := (log_ratio_bounds ha2_nn ha2_lt1).2
    have h1sub_eq : 1 / (1 - (1 / Real.sqrt (2 * d)) ^ 2) = 6 + 2 * Real.sqrt 5 := by
      rw [div_pow, one_pow, Real.sq_sqrt h2d_pos.le]
      dsimp [d]
      have hden1 : Real.sqrt 5 - 1 ≠ 0 := by linarith only [hs5_gt2]
      have hden2 : Real.sqrt 5 - 2 ≠ 0 := by linarith only [hs5_gt2]
      have hden3 : 2 * (Real.sqrt 5 - 1) - Real.sqrt 5 ≠ 0 := by linarith only [hs5_gt2]
      field_simp [hs5.ne', hden1, hden2, hden3]
      calc 2 * (Real.sqrt 5 - 1) = (2 * (Real.sqrt 5 - 1) - Real.sqrt 5) * (6 + 2 * Real.sqrt 5) - 2 * (Real.sqrt 5 ^ 2 - 5) := by ring
        _ = (2 * (Real.sqrt 5 - 1) - Real.sqrt 5) * (6 + 2 * Real.sqrt 5) := by rw [hs5_sq]; ring
    have hlog2_bd : -(1 / 2) * Real.log (((p - xp) ^ 2 + xp ^ 2 - r) / ((p + xp) ^ 2 + xp ^ 2 - r)) ≤
        (12 + 4 * Real.sqrt 5) * p * xp / (d * p ^ 2 + 2 * xp ^ 2) := by
      rw [hlog2_id]
      have ha2_sq : a2 ^ 2 ≤ (1 / Real.sqrt (2 * d)) ^ 2 := by
        have := mul_self_le_mul_self ha2_nn ha2_le; simpa [sq] using this
      calc -(1 / 2) * Real.log ((1 - a2) / (1 + a2))
          = (1 / 2) * (-Real.log ((1 - a2) / (1 + a2))) := by ring
        _ ≤ (1 / 2) * (2 * a2 / (1 - a2 ^ 2)) := mul_le_mul_of_nonneg_left hlog2_ub (by norm_num)
        _ = a2 * (1 / (1 - a2 ^ 2)) := by ring
        _ ≤ a2 * (1 / (1 - (1 / Real.sqrt (2 * d)) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num)
                (by rw [div_pow, one_pow, Real.sq_sqrt h2d_pos.le]; linarith only [ha2_max_sq])
                (by linarith only [ha2_sq])) ha2_nn
        _ = (6 + 2 * Real.sqrt 5) * (2 * p * xp / (p ^ 2 + 2 * xp ^ 2 - r)) := by
            rw [h1sub_eq]; dsimp [a2]; ring
        _ ≤ (6 + 2 * Real.sqrt 5) * (2 * p * xp / (d * p ^ 2 + 2 * xp ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb) (by positivity)
        _ = (12 + 4 * Real.sqrt 5) * p * xp / (d * p ^ 2 + 2 * xp ^ 2) := by ring
    have hlhs_lb : sr * (1 + 2 / p) ≤ sr - Real.log ((1 - sr / p) / (1 + sr / p)) := by
      calc sr * (1 + 2 / p) = sr + 2 * (sr / p) := by ring
        _ ≤ sr - Real.log ((1 - sr / p) / (1 + sr / p)) := by linarith only [hlb_a1.1]
    have hsr_le : sr * (1 + 2 / p) ≤ xp + (12 + 4 * Real.sqrt 5) * p * xp / (d * p ^ 2 + 2 * xp ^ 2) := by
      linarith only [hlhs_lb, heq_log, hlog2_bd]
    have hden_ge_p : p ≤ d * p ^ 2 + 2 * xp ^ 2 := by nlinarith [sq_nonneg p]
    have hsr_le2 : sr * ((2 + p) / p) ≤ xp * (1 + (12 + 4 * Real.sqrt 5)) := by
      have h1 : (12 + 4 * Real.sqrt 5) * p * xp / (d * p ^ 2 + 2 * xp ^ 2) ≤ (12 + 4 * Real.sqrt 5) * xp := by
        calc (12 + 4 * Real.sqrt 5) * p * xp / (d * p ^ 2 + 2 * xp ^ 2)
            ≤ (12 + 4 * Real.sqrt 5) * p * xp / p := div_le_div_of_nonneg_left (by positivity) hp hden_ge_p
          _ = (12 + 4 * Real.sqrt 5) * xp := by field_simp [hp.ne']
      have h2 : sr * ((2 + p) / p) = sr * (1 + 2 / p) := by
        congr 1; rw [add_div, div_self hp.ne', add_comm]
      linarith only [hsr_le, h1, h2]
    have hsr_le3 : sr ≤ (13 / 2 + 2 * Real.sqrt 5) * p * xp := by
      have h2p : (2 : ℝ) ≤ 2 + p := by linarith
      calc sr = sr * (((2 + p) / p) * (p / (2 + p))) := by
            rw [div_mul_div_cancel₀ hp.ne', div_self (show 2 + p ≠ 0 by linarith only [hp]), mul_one]
        _ = sr * ((2 + p) / p) * (p / (2 + p)) := (mul_assoc _ _ _).symm
        _ ≤ (xp * (13 + 4 * Real.sqrt 5)) * (p / 2) :=
            mul_le_mul (by linarith only [hsr_le2]) (div_le_div_of_nonneg_left hp.le (by norm_num) h2p)
              (by positivity) (by positivity)
        _ = (13 / 2 + 2 * Real.sqrt 5) * p * xp := by ring
    have hsq := mul_self_le_mul_self hsr_pos.le hsr_le3
    have hsq' : r ≤ constC2 * p ^ 2 * xp ^ 2 := by
      unfold constC2
      calc r = sr * sr := (Real.mul_self_sqrt hr_pos.le).symm
        _ ≤ ((13 / 2 + 2 * Real.sqrt 5) * p * xp) * ((13 / 2 + 2 * Real.sqrt 5) * p * xp) := hsq
        _ = (13 / 2 + 2 * Real.sqrt 5) ^ 2 * p ^ 2 * xp ^ 2 := by ring
    calc r ≤ constC2 * p ^ 2 * xp ^ 2 := hsq'
      _ ≤ constC2 * p ^ 2 * p := mul_le_mul_of_nonneg_left hx2_lt.le (by unfold constC2; positivity)
      _ = constC2 * p ^ 3 := by ring

private lemma rx_exists (p : ℝ) (hp : 0 < p) (hlt : p < Real.sqrt 5) :
    ∃! r : ℝ, IsEquiPoint p r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hlt5⟩ := clause1 1 p zero_lt_one hp
  obtain ⟨_, _, rX, ⟨hrX_mem, hrX_eq, _⟩, hrX_uniq⟩ := hlt5 hlt
  refine ⟨rX, ⟨hp, hlt, hrX_mem, hrX_eq⟩, ?_⟩
  rintro r' ⟨_, _, hm', heq'⟩
  have hmono := Hhat_sub_H0_strictMonoOn zero_lt_one hp hlt
  exact hmono.injOn hm' hrX_mem (by linarith)

noncomputable def rxFun (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < Real.sqrt 5 then Classical.choose (rx_exists p h.1 h.2) else 0

private lemma rxFun_spec {p : ℝ} (hp : 0 < p) (hlt : p < Real.sqrt 5) :
    IsEquiPoint p (rxFun p) := by
  dsimp [rxFun]; rw [dif_pos ⟨hp, hlt⟩]; exact (Classical.choose_spec (rx_exists p hp hlt)).1

private lemma rxFun_uniq {p r : ℝ} (heq : IsEquiPoint p r) : r = rxFun p := by
  dsimp [rxFun]; rw [dif_pos ⟨heq.1, heq.2.1⟩]
  exact (Classical.choose_spec (rx_exists p heq.1 heq.2.1)).2 r heq

private lemma rxFun_tendsto_scaling :
    Tendsto (fun p => rxFun p / p ^ 3) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun p => xPlus (rxFun p) p / Real.sqrt p) (𝓝[>] 0) (𝓝 1) := by
  have hC1_pos : 0 < constC1 := by
    unfold constC1
    have : 3 * Real.sqrt 5 < 7 := by
      have : (3 * Real.sqrt 5) ^ 2 = 45 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    linarith
  have hC2_pos : 0 < constC2 := by unfold constC2; positivity
  have hxi_lim : Tendsto (fun p => xPlus (rxFun p) p / Real.sqrt p) (𝓝[>] 0) (𝓝 1) := by
    have hxi2_lim : Tendsto (fun p => (xPlus (rxFun p) p / Real.sqrt p) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      have hlo : Tendsto (fun p : ℝ => (1 + Real.sqrt (max 0 (1 - 2 * p - p ^ 2))) / 2) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun p : ℝ => (1 + Real.sqrt (max 0 (1 - 2 * p - p ^ 2))) / 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hhi : Tendsto (fun p : ℝ => (1 + constC2 * p ^ 2 + Real.sqrt (constC2 * (4 * p ^ 2 + 2 * p ^ 3) + 1)) / 2)
          (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun p : ℝ => (1 + constC2 * p ^ 2 + Real.sqrt (constC2 * (4 * p ^ 2 + 2 * p ^ 3) + 1)) / 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)))] with p hp hlt
        obtain ⟨hlo_r, hhi_r⟩ := lemma4_3 (rxFun_spec hp hlt)
        have hr_pos : 0 < rxFun p := (equi_xPlus_bounds (rxFun_spec hp hlt)).1
        rw [div_pow, Real.sq_sqrt hp.le, xPlus_sq hp hr_pos.le]
        have hArB : p ^ 2 * (1 - 2 * p - p ^ 2) ≤ coeffA p * rxFun p - coeffB p := by
          unfold coeffA coeffB
          have hp' : 0 < p := hp
          have h1 : 0 ≤ (4 * p + 2 * p ^ 2) * rxFun p := mul_nonneg (by positivity) hr_pos.le
          have h2 : p ^ 2 * (1 - 2 * p - p ^ 2) = -(p ^ 4 + 2 * p ^ 3 - p ^ 2) := by ring
          linarith only [h1, h2]
        have h1 : Real.sqrt (max 0 (1 - 2 * p - p ^ 2)) * p ≤ Real.sqrt (coeffA p * rxFun p - coeffB p) := by
          calc Real.sqrt (max 0 (1 - 2 * p - p ^ 2)) * p
              = Real.sqrt (p ^ 2 * max 0 (1 - 2 * p - p ^ 2)) := by
                rw [Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le]; ring
            _ ≤ Real.sqrt (coeffA p * rxFun p - coeffB p) := by
                apply Real.sqrt_le_sqrt
                by_cases h0 : 0 ≤ 1 - 2 * p - p ^ 2
                · rw [max_eq_right h0]; exact hArB
                · rw [max_eq_left (le_of_not_ge h0), mul_zero]
                  have h1 : rMin p ≤ rxFun p := (rxFun_spec hp hlt).2.2.1.1
                  have h2 := mul_le_mul_of_nonneg_left h1 (coeffA_pos hp).le
                  linarith only [coeffB_le_coeffA_rMin hp, h2]
        rw [show (rxFun p + p + Real.sqrt (coeffA p * rxFun p - coeffB p)) / 2 / p =
            (1 + rxFun p / p + Real.sqrt (coeffA p * rxFun p - coeffB p) / p) / 2 by field_simp [(Set.mem_Ioi.mp hp).ne']; ring]
        have h2 : Real.sqrt (max 0 (1 - 2 * p - p ^ 2)) ≤ Real.sqrt (coeffA p * rxFun p - coeffB p) / p :=
          (le_div_iff₀ hp).mpr h1
        have h3 : 0 ≤ rxFun p / p := div_nonneg hr_pos.le (Set.mem_Ioi.mp hp).le
        linarith
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)))] with p hp hlt
        have hp' : 0 < p := hp
        obtain ⟨_, hhi_r⟩ := lemma4_3 (rxFun_spec hp' hlt)
        have hr_pos : 0 < rxFun p := (equi_xPlus_bounds (rxFun_spec hp' hlt)).1
        rw [div_pow, Real.sq_sqrt hp'.le, xPlus_sq hp' hr_pos.le]
        have hArB : coeffA p * rxFun p - coeffB p ≤ p ^ 2 * (constC2 * (4 * p ^ 2 + 2 * p ^ 3) + 1) := by
          unfold coeffA coeffB
          have h1 : (4 * p + 2 * p ^ 2) * rxFun p ≤ (4 * p + 2 * p ^ 2) * (constC2 * p ^ 3) :=
            mul_le_mul_of_nonneg_left hhi_r (by positivity)
          have h2 : (4 * p + 2 * p ^ 2) * (constC2 * p ^ 3) = p ^ 2 * (constC2 * (4 * p ^ 2 + 2 * p ^ 3)) := by ring
          have h3 : 0 ≤ p ^ 4 + 2 * p ^ 3 := by positivity
          linarith only [h1, h2, h3]
        have h1 : Real.sqrt (coeffA p * rxFun p - coeffB p) / p ≤
            Real.sqrt (constC2 * (4 * p ^ 2 + 2 * p ^ 3) + 1) := by
          rw [div_le_iff₀ hp']
          calc Real.sqrt (coeffA p * rxFun p - coeffB p)
              ≤ Real.sqrt (p ^ 2 * (constC2 * (4 * p ^ 2 + 2 * p ^ 3) + 1)) := Real.sqrt_le_sqrt hArB
            _ = Real.sqrt (constC2 * (4 * p ^ 2 + 2 * p ^ 3) + 1) * p := by
                rw [Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp'.le, mul_comm]
        have h2 : rxFun p / p ≤ constC2 * p ^ 2 := by
          rw [div_le_iff₀ hp]; linarith
        rw [show (rxFun p + p + Real.sqrt (coeffA p * rxFun p - coeffB p)) / 2 / p =
            (1 + rxFun p / p + Real.sqrt (coeffA p * rxFun p - coeffB p) / p) / 2 by field_simp [(Set.mem_Ioi.mp hp).ne']; ring]
        linarith
    have hsqrt := hxi2_lim.sqrt
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)))] with p hp hlt
    exact Real.sqrt_sq (div_pos (xPlus_pos hp (equi_xPlus_bounds (rxFun_spec hp hlt)).1.le) (Real.sqrt_pos.mpr hp)).le
  have hc_lim : Tendsto (fun p => Real.sqrt (rxFun p / p ^ 3)) (𝓝[>] 0) (𝓝 1) := by
    let c := fun p => Real.sqrt (rxFun p / p ^ 3)
    let ξ := fun p => xPlus (rxFun p) p / Real.sqrt p
    -- From eq:pxi3: 2 * c = ξ - c * p - (1/(2√p)) * log(num/den) + remainder → 1 - 0 + 1 + 0 = 2!
    have hcp0 : Tendsto (fun p => c p * p) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun p : ℝ => Real.sqrt constC2 * p) ?_ (by
        have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [mul_zero] using hid.const_mul (Real.sqrt constC2))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)))] with p hp hlt
      have hp' : 0 < p := hp
      have hhi := (lemma4_3 (rxFun_spec hp' hlt)).2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hp'.le)]
      have hc_le : c p ≤ Real.sqrt constC2 := Real.sqrt_le_sqrt ((div_le_iff₀ (pow_pos hp' 3)).mpr hhi)
      exact mul_le_mul_of_nonneg_right hc_le hp.le
    have hterm1 : Tendsto (fun p => -(1 / (2 * Real.sqrt p)) *
        Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
          ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p))) (𝓝[>] 0) (𝓝 1) := by
      let a1 := fun p => 2 * Real.sqrt p * ξ p / (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2)
      have hden_lim : Tendsto (fun p => p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2) (𝓝[>] 0) (𝓝 2) := by
        have h1 : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun p => 2 * ξ p ^ 2) (𝓝[>] 0) (𝓝 2) := by simpa using (hxi_lim.pow 2).const_mul 2
        have h3 : Tendsto (fun p => c p ^ 2 * p ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa [mul_pow] using hcp0.pow 2
        simpa using (h1.add h2).sub h3
      have ha1_div : Tendsto (fun p => a1 p / Real.sqrt p) (𝓝[>] 0) (𝓝 1) := by
        have h := (hxi_lim.const_mul 2).div hden_lim (by norm_num : (2 : ℝ) ≠ 0)
        norm_num at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp' : 0 < p := hp
        have hsp' : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
        dsimp [a1, ξ]; field_simp [hsp'.ne']
      have ha1_lim : Tendsto a1 (𝓝[>] 0) (𝓝 0) := by
        have hsp : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (by simpa using ha1_div.mul hsp : Tendsto (fun p => a1 p / Real.sqrt p * Real.sqrt p) (𝓝[>] 0) (𝓝 0)).congr'
          (by filter_upwards [self_mem_nhdsWithin] with p hp; have hp' : 0 < p := hp; field_simp [(Real.sqrt_pos.mpr hp').ne'])
      have hlo := ha1_div
      have hhi : Tendsto (fun p => (a1 p / Real.sqrt p) / (1 - a1 p ^ 2)) (𝓝[>] 0) (𝓝 1) := by
        have hd1 : Tendsto (fun p => 1 - a1 p ^ 2) (𝓝[>] 0) (𝓝 1) := by
          have := (ha1_lim.pow 2).const_sub (1 : ℝ); norm_num at this; exact this
        have h := ha1_div.div hd1 one_ne_zero
        change Tendsto (fun p => (a1 p / Real.sqrt p) / (1 - a1 p ^ 2)) (𝓝[>] 0) (𝓝 (1 / 1)) at h
        simpa only [div_one] using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5))),
          ha1_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)),
          hden_lim.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 2))] with p hp hlt ha1_lt hden_pos
        have hp' : 0 < p := hp
        have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
        have hrx_pos := (equi_xPlus_bounds (rxFun_spec hp' hlt)).1
        have hξ_pos : 0 < ξ p := by dsimp [ξ]; exact div_pos (xPlus_pos hp' hrx_pos.le) hsp
        have hc2 : c p ^ 2 = rxFun p / p ^ 3 := Real.sq_sqrt (div_nonneg hrx_pos.le (pow_pos hp' 3).le)
        have hξ2 : ξ p ^ 2 = xPlus (rxFun p) p ^ 2 / p := by dsimp [ξ]; rw [div_pow, Real.sq_sqrt hp'.le]
        have hratio_eq : ((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
            ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) = (1 - a1 p) / (1 + a1 p) := by
          dsimp [a1]
          have hxp_eq : xPlus (rxFun p) p = ξ p * Real.sqrt p := by dsimp [ξ]; field_simp [hsp.ne']
          have hr_eq : rxFun p = c p ^ 2 * p ^ 3 := by rw [hc2]; field_simp [hp'.ne']
          rw [hxp_eq, hr_eq]
          have hs2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp'.le
          have hden_gt0 : 0 < p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 := by linarith only [hden_pos]
          have hden_ne : p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 ≠ 0 := hden_gt0.ne'
          have hden2_ne : p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 + 2 * Real.sqrt p * ξ p ≠ 0 := by positivity
          have hN_eq : (p - ξ p * Real.sqrt p) ^ 2 + (ξ p * Real.sqrt p) ^ 2 - c p ^ 2 * p ^ 3 =
              p * (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 - 2 * Real.sqrt p * ξ p) := by
            calc (p - ξ p * Real.sqrt p) ^ 2 + (ξ p * Real.sqrt p) ^ 2 - c p ^ 2 * p ^ 3
                = p ^ 2 - 2 * p * ξ p * Real.sqrt p + 2 * (ξ p ^ 2 * Real.sqrt p ^ 2) - c p ^ 2 * p ^ 3 := by ring
              _ = p ^ 2 - 2 * p * ξ p * Real.sqrt p + 2 * (ξ p ^ 2 * p) - c p ^ 2 * p ^ 3 := by rw [hs2]
              _ = p * (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 - 2 * Real.sqrt p * ξ p) := by ring
          have hD_eq : (p + ξ p * Real.sqrt p) ^ 2 + (ξ p * Real.sqrt p) ^ 2 - c p ^ 2 * p ^ 3 =
              p * (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 + 2 * Real.sqrt p * ξ p) := by
            calc (p + ξ p * Real.sqrt p) ^ 2 + (ξ p * Real.sqrt p) ^ 2 - c p ^ 2 * p ^ 3
                = p ^ 2 + 2 * p * ξ p * Real.sqrt p + 2 * (ξ p ^ 2 * Real.sqrt p ^ 2) - c p ^ 2 * p ^ 3 := by ring
              _ = p ^ 2 + 2 * p * ξ p * Real.sqrt p + 2 * (ξ p ^ 2 * p) - c p ^ 2 * p ^ 3 := by rw [hs2]
              _ = p * (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 + 2 * Real.sqrt p * ξ p) := by ring
          rw [hN_eq, hD_eq, mul_div_mul_left _ _ hp'.ne']
          have h1m : 1 - 2 * Real.sqrt p * ξ p / (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2) =
              (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 - 2 * Real.sqrt p * ξ p) / (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2) := by
            rw [one_sub_div hden_ne]
          have h1p : 1 + 2 * Real.sqrt p * ξ p / (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2) =
              (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2 + 2 * Real.sqrt p * ξ p) / (p + 2 * ξ p ^ 2 - c p ^ 2 * p ^ 2) := by
            rw [one_add_div hden_ne]
          rw [h1m, h1p, div_div_div_cancel_right₀ hden_ne]
        rw [hratio_eq]
        have ha1_nn : 0 ≤ a1 p := by dsimp [a1]; positivity
        have hbd := log_ratio_bounds ha1_nn (by linarith)
        have heq_f : -(1 / (2 * Real.sqrt p)) * Real.log ((1 - a1 p) / (1 + a1 p)) =
            (1 / (2 * Real.sqrt p)) * (-Real.log ((1 - a1 p) / (1 + a1 p))) := by ring
        rw [heq_f]
        first
        | calc a1 p / Real.sqrt p = (1 / (2 * Real.sqrt p)) * (2 * a1 p) := by field_simp [hsp.ne']
            _ ≤ (1 / (2 * Real.sqrt p)) * (-Real.log ((1 - a1 p) / (1 + a1 p))) :=
                mul_le_mul_of_nonneg_left hbd.1 (by positivity)
        | calc (1 / (2 * Real.sqrt p)) * (-Real.log ((1 - a1 p) / (1 + a1 p)))
            ≤ (1 / (2 * Real.sqrt p)) * (2 * a1 p / (1 - a1 p ^ 2)) :=
                mul_le_mul_of_nonneg_left hbd.2 (by positivity)
            _ = a1 p / Real.sqrt p / (1 - a1 p ^ 2) := by field_simp [hsp.ne']
    have hterm2_ratio : Tendsto (fun p =>
        (-(1 / (2 * Real.sqrt p)) * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2)) / (2 * c p))
        (𝓝[>] 0) (𝓝 1) := by
      have ha2_lim : Tendsto (fun p => c p * Real.sqrt p) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using (Real.continuous_sqrt.tendsto 0 |>.mono_left nhdsWithin_le_nhds).const_mul (Real.sqrt constC2))
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)))] with p hp hlt
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((div_le_iff₀ (pow_pos hp 3)).mpr (lemma4_3 (rxFun_spec hp hlt)).2)) (Real.sqrt_nonneg p)
      have hhi : Tendsto (fun p => 1 / (1 - (c p * Real.sqrt p) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
        have hd1 : Tendsto (fun p => 1 - (c p * Real.sqrt p) ^ 2) (𝓝[>] 0) (𝓝 1) := by
          have := (ha2_lim.pow 2).const_sub (1 : ℝ); norm_num at this; exact this
        have h := (tendsto_const_nhds (x := (1 : ℝ))).div hd1 one_ne_zero
        change Tendsto (fun p => 1 / (1 - (c p * Real.sqrt p) ^ 2)) (𝓝[>] 0) (𝓝 (1 / 1)) at h
        simpa only [div_one] using h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_ <;>
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5))),
          ha2_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))] with p hp hlt ha2_lt
        have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
        have hlo_r := (lemma4_3 (rxFun_spec hp hlt)).1
        have hc_pos : 0 < c p := Real.sqrt_pos.mpr (div_pos ((mul_pos hC1_pos (pow_pos hp 3)).trans_le hlo_r) (pow_pos hp 3))
        have hcp_nn : 0 ≤ c p * Real.sqrt p := mul_nonneg hc_pos.le hsp.le
        have h1m_pos : 0 < 1 - c p * Real.sqrt p := by linarith only [ha2_lt]
        have h1p_pos : 0 < 1 + c p * Real.sqrt p := by linarith only [hcp_nn]
        have hbd := log_ratio_bounds hcp_nn (by linarith only [ha2_lt])
        rw [Real.log_div (pow_ne_zero 2 h1m_pos.ne') (pow_ne_zero 2 h1p_pos.ne'),
            Real.log_pow, Real.log_pow]
        push_cast
        have heq_f : (-(1 / (2 * Real.sqrt p)) * (2 * Real.log (1 - c p * Real.sqrt p) - 2 * Real.log (1 + c p * Real.sqrt p))) / (2 * c p) =
            (-Real.log ((1 - c p * Real.sqrt p) / (1 + c p * Real.sqrt p))) / (2 * c p * Real.sqrt p) := by
          rw [Real.log_div h1m_pos.ne' h1p_pos.ne']
          field_simp [hsp.ne', hc_pos.ne']
        rw [heq_f]
        first
        | exact (le_div_iff₀ (by positivity)).mpr (by linarith [hbd.1])
        | exact (div_le_iff₀ (by positivity)).mpr (by
            have := hbd.2; rw [show 1 / (1 - (c p * Real.sqrt p) ^ 2) * (2 * c p * Real.sqrt p) =
              2 * (c p * Real.sqrt p) / (1 - (c p * Real.sqrt p) ^ 2) by ring]; exact this)
    have h2c_lim : Tendsto (fun p => 2 * c p) (𝓝[>] 0) (𝓝 2) := by
      have hnum_lim : Tendsto (fun p => ξ p - c p * p +
          (-(1 / (2 * Real.sqrt p)) * Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
            ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p)))) (𝓝[>] 0) (𝓝 2) := by
        have h := (hxi_lim.sub hcp0).add hterm1
        change Tendsto _ (𝓝[>] 0) (𝓝 (1 - 0 + 1)) at h
        rw [show (1 : ℝ) - 0 + 1 = 2 by norm_num] at h; exact h
      have hdiv := hnum_lim.div hterm2_ratio one_ne_zero
      norm_num at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5))),
        hterm2_ratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with p hp hlt htr_pos
      have hp' : 0 < p := hp
      have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
      have heq := (rxFun_spec hp' hlt).2.2.2
      have hlo_r := (lemma4_3 (rxFun_spec hp' hlt)).1
      have hc_pos : 0 < c p := Real.sqrt_pos.mpr (div_pos ((mul_pos hC1_pos (pow_pos hp' 3)).trans_le hlo_r) (pow_pos hp' 3))
      have hsr_eq : Real.sqrt (rxFun p) = c p * p * Real.sqrt p := by
        have hr_nn : 0 ≤ rxFun p := (equi_xPlus_bounds (rxFun_spec hp' hlt)).1.le
        have h1 : rxFun p = (c p * p * Real.sqrt p) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hr_nn (pow_pos hp' 3).le), Real.sq_sqrt hp'.le]
          field_simp [hp'.ne']
        rw [h1, Real.sqrt_sq (by positivity)]
      have hH_eq : ξ p - c p * p +
          (-(1 / (2 * Real.sqrt p)) * Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
            ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p))) =
          -(1 / (2 * Real.sqrt p)) * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2) := by
        rw [H0_eq ((mul_pos hC1_pos (pow_pos hp' 3)).trans_le hlo_r).le] at heq
        unfold Hhat hFun at heq
        have h1 : (p - Real.sqrt (rxFun p)) ^ 2 / (p + Real.sqrt (rxFun p)) ^ 2 =
            (1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2 := by
          rw [hsr_eq]
          have : p - c p * p * Real.sqrt p = p * (1 - c p * Real.sqrt p) := by ring
          have : p + c p * p * Real.sqrt p = p * (1 + c p * Real.sqrt p) := by ring
          rw [‹p - _ = _›, ‹p + _ = _›, mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hp'.ne')]
        rw [h1] at heq
        have hxp_eq : xPlus (rxFun p) p = ξ p * Real.sqrt p := by dsimp [ξ]; field_simp [hsp.ne']
        rw [hsr_eq, hxp_eq] at heq
        have heq' := congrArg (· / (2 * Real.sqrt p)) heq
        have h2sp : 2 * Real.sqrt p ≠ 0 := by positivity
        have hL : (rxFun p - 2 * 1 * (ξ p * Real.sqrt p) + 1 * Real.log (((p - ξ p * Real.sqrt p) ^ 2 + (ξ p * Real.sqrt p) ^ 2 - rxFun p) /
            ((p + ξ p * Real.sqrt p) ^ 2 + (ξ p * Real.sqrt p) ^ 2 - rxFun p))) / (2 * Real.sqrt p) =
            c p ^ 2 * p ^ 2 * Real.sqrt p / 2 - ξ p + (1 / (2 * Real.sqrt p)) *
              Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
                ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p)) := by
          have hlog_eq : Real.log (((p - ξ p * Real.sqrt p) ^ 2 + (ξ p * Real.sqrt p) ^ 2 - rxFun p) /
              ((p + ξ p * Real.sqrt p) ^ 2 + (ξ p * Real.sqrt p) ^ 2 - rxFun p)) =
              Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
                ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p)) := by
            rw [← hxp_eq]
          have hr_eq : rxFun p = c p ^ 2 * p ^ 3 := by
            have := Real.sq_sqrt (div_nonneg ((equi_xPlus_bounds (rxFun_spec hp' hlt)).1.le) (pow_pos hp' 3).le)
            change c p ^ 2 = rxFun p / p ^ 3 at this
            rw [this]; field_simp [hp'.ne']
          have hterm_r : rxFun p / (2 * Real.sqrt p) = c p ^ 2 * p ^ 2 * Real.sqrt p / 2 := by
            rw [hr_eq, div_eq_div_iff h2sp (by norm_num : (2 : ℝ) ≠ 0)]
            calc c p ^ 2 * p ^ 3 * 2 = c p ^ 2 * p ^ 2 * p * 2 := by ring
              _ = c p ^ 2 * p ^ 2 * Real.sqrt p ^ 2 * 2 := by rw [Real.sq_sqrt hp'.le]
              _ = c p ^ 2 * p ^ 2 * Real.sqrt p * (2 * Real.sqrt p) := by ring
          have hterm_x : 2 * 1 * (ξ p * Real.sqrt p) / (2 * Real.sqrt p) = ξ p := by
            rw [div_eq_iff h2sp]; ring
          rw [hlog_eq]
          calc (rxFun p - 2 * 1 * (ξ p * Real.sqrt p) + 1 * Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
                  ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p))) / (2 * Real.sqrt p)
              = rxFun p / (2 * Real.sqrt p) - 2 * 1 * (ξ p * Real.sqrt p) / (2 * Real.sqrt p) +
                  (1 / (2 * Real.sqrt p)) * Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
                    ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p)) := by ring
            _ = c p ^ 2 * p ^ 2 * Real.sqrt p / 2 - ξ p + (1 / (2 * Real.sqrt p)) *
                  Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
                    ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p)) := by
                  rw [hterm_r, hterm_x]
        have hR : (rxFun p - 2 * 1 * (c p * p * Real.sqrt p) + 1 * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2)) / (2 * Real.sqrt p) =
            c p ^ 2 * p ^ 2 * Real.sqrt p / 2 - c p * p + (1 / (2 * Real.sqrt p)) *
              Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2) := by
          have hr_eq : rxFun p = c p ^ 2 * p ^ 3 := by
            have := Real.sq_sqrt (div_nonneg ((equi_xPlus_bounds (rxFun_spec hp' hlt)).1.le) (pow_pos hp' 3).le)
            change c p ^ 2 = rxFun p / p ^ 3 at this
            rw [this]; field_simp [hp'.ne']
          have hterm_r : rxFun p / (2 * Real.sqrt p) = c p ^ 2 * p ^ 2 * Real.sqrt p / 2 := by
            rw [hr_eq, div_eq_div_iff h2sp (by norm_num : (2 : ℝ) ≠ 0)]
            calc c p ^ 2 * p ^ 3 * 2 = c p ^ 2 * p ^ 2 * p * 2 := by ring
              _ = c p ^ 2 * p ^ 2 * Real.sqrt p ^ 2 * 2 := by rw [Real.sq_sqrt hp'.le]
              _ = c p ^ 2 * p ^ 2 * Real.sqrt p * (2 * Real.sqrt p) := by ring
          have hterm_c : 2 * 1 * (c p * p * Real.sqrt p) / (2 * Real.sqrt p) = c p * p := by
            rw [div_eq_iff h2sp]; ring
          calc (rxFun p - 2 * 1 * (c p * p * Real.sqrt p) + 1 * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2)) / (2 * Real.sqrt p)
              = rxFun p / (2 * Real.sqrt p) - 2 * 1 * (c p * p * Real.sqrt p) / (2 * Real.sqrt p) +
                  (1 / (2 * Real.sqrt p)) * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2) := by ring
            _ = c p ^ 2 * p ^ 2 * Real.sqrt p / 2 - c p * p + (1 / (2 * Real.sqrt p)) *
                  Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2) := by
                  rw [hterm_r, hterm_c]
        linarith only [heq', hL, hR]
      have hinv_eq : (Real.sqrt p)⁻¹ * (1 / 2) = 1 / (2 * Real.sqrt p) := by
        rw [inv_eq_one_div, one_div_mul_one_div, mul_comm (Real.sqrt p) 2]
      change (ξ p - c p * p + -((Real.sqrt p)⁻¹ * (1 / 2) *
          Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
            ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p)))) /
        (-((Real.sqrt p)⁻¹ * (1 / 2) * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2)) / (2 * c p)) = 2 * c p
      rw [hinv_eq, show -(1 / (2 * Real.sqrt p) * Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
            ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p))) =
          -(1 / (2 * Real.sqrt p)) * Real.log (((p - xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p) /
            ((p + xPlus (rxFun p) p) ^ 2 + xPlus (rxFun p) p ^ 2 - rxFun p)) by ring,
          show -(1 / (2 * Real.sqrt p) * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2)) =
          -(1 / (2 * Real.sqrt p)) * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2) by ring,
          hH_eq]
      have hne0 : -(1 / (2 * Real.sqrt p)) * Real.log ((1 - c p * Real.sqrt p) ^ 2 / (1 + c p * Real.sqrt p) ^ 2) ≠ 0 := by
        intro h0; rw [h0, zero_div] at htr_pos; linarith only [htr_pos]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hne0]
    have h := h2c_lim.div_const 2
    norm_num at h; exact h
  refine ⟨?_, hxi_lim⟩
  have hsq := hc_lim.pow 2
  norm_num at hsq
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 0 < p := hp
  have hr_nn : 0 ≤ rxFun p := by
    by_cases hlt : p < Real.sqrt 5
    · exact (equi_xPlus_bounds (rxFun_spec hp' hlt)).1.le
    · unfold rxFun; rw [dif_neg (fun h => hlt h.2)]
  exact Real.sq_sqrt (div_nonneg hr_nn (pow_pos hp' 3).le)

private lemma continuousOn_rxFun : ContinuousOn rxFun (Set.Ioo 0 (Real.sqrt 5)) := by
  intro p0 hp0
  -- Proof by contradiction using compactness of [C1*(p0/2)^3, rMinus(p)]!
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra hbad
  push_neg at hbad
  have hseq : ∀ n : ℕ, ∃ p ∈ Set.Ioo (0 : ℝ) (Real.sqrt 5),
      |p - p0| < 1 / (n + 1 : ℝ) ∧ ε ≤ |rxFun p - rxFun p0| := fun n => by
    obtain ⟨p, hp, hd, hr⟩ := hbad (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨p, hp, by simpa [Real.dist_eq] using hd, by simpa [Real.dist_eq] using hr⟩
  choose p hp_mem hp_dist hr_far using hseq
  have hp_lim : Tendsto p atTop (𝓝 p0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |p n - p0| < 1 / (n + 1 : ℝ) := hp_dist n
      _ ≤ 1 / (N + 1 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      _ < η := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 / η < (N + 1 : ℝ) := hN.trans (by linarith)
        nlinarith [div_mul_cancel₀ (1 : ℝ) hη.ne']
  have hrm_cont : ContinuousAt rMinus p0 := by unfold rMinus coeffA coeffB; fun_prop
  have hrm_lim : Tendsto (fun n => rMinus (p n)) atTop (𝓝 (rMinus p0)) := hrm_cont.tendsto.comp hp_lim
  -- Restrict to n ≥ N0 where rMinus (p n) ≤ rMinus p0 + 1
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hrm_lim.eventually (ge_mem_nhds (by linarith : rMinus p0 < rMinus p0 + 1)))
  let q := fun n => rxFun (p (n + N0))
  have hq_mem : ∀ n, q n ∈ Set.Icc (0 : ℝ) (rMinus p0 + 1) := fun n => by
    have hs := rxFun_spec (hp_mem (n + N0)).1 (hp_mem (n + N0)).2
    exact ⟨(rMin_nonneg (hp_mem (n + N0)).1).trans hs.2.2.1.1, hs.2.2.1.2.trans (hN0 (n + N0) (Nat.le_add_left _ _))⟩
  obtain ⟨rLim, _, φ, hφ_mono, hq_lim⟩ := isCompact_Icc.tendsto_subseq hq_mem
  have hpφ_lim : Tendsto (fun k => p (φ k + N0)) atTop (𝓝 p0) :=
    hp_lim.comp ((tendsto_add_atTop_nat N0).comp hφ_mono.tendsto_atTop)
  have h_rMin_cont : ContinuousAt rMin p0 := by
    have hcont_BA : ContinuousAt (fun t => max 0 (coeffB t / coeffA t)) p0 :=
      continuousAt_const.max ((by unfold coeffB; fun_prop : ContinuousAt coeffB p0).div
        (by unfold coeffA; fun_prop) (coeffA_pos hp0.1).ne')
    exact hcont_BA.congr (by filter_upwards [gt_mem_nhds hp0.2] with t ht; unfold rMin; simp [ht])
  have hrLim_mem : rLim ∈ Set.Icc (rMin p0) (rMinus p0) :=
    ⟨le_of_tendsto_of_tendsto (h_rMin_cont.tendsto.comp hpφ_lim) hq_lim
      (Eventually.of_forall fun k => (rxFun_spec (hp_mem (φ k + N0)).1 (hp_mem (φ k + N0)).2).2.2.1.1),
     le_of_tendsto_of_tendsto hq_lim (hrm_cont.tendsto.comp hpφ_lim)
      (Eventually.of_forall fun k => (rxFun_spec (hp_mem (φ k + N0)).1 (hp_mem (φ k + N0)).2).2.2.1.2)⟩
  have hrLim_ge0 : 0 ≤ rLim := (rMin_nonneg hp0.1).trans hrLim_mem.1
  have hrLim_lt_sq : rLim < p0 ^ 2 := hrLim_mem.2.trans_lt (rMinus_lt_sq hp0.1)
  have hH0_lim : Tendsto (fun k => H0 (q (φ k)) (p (φ k + N0)) 1) atTop (𝓝 (H0 rLim p0 1)) := by
    have hsub_pos : 0 < p0 - Real.sqrt rLim := by linarith [(Real.sqrt_lt' hp0.1).mpr hrLim_lt_sq]
    have hadd_pos : 0 < p0 + Real.sqrt rLim := by linarith [Real.sqrt_nonneg rLim]
    have hc : ContinuousAt (fun z : ℝ × ℝ => z.2 - 2 * 1 * Real.sqrt z.2 +
        1 * Real.log ((z.1 - Real.sqrt z.2) ^ 2 / (z.1 + Real.sqrt z.2) ^ 2)) (p0, rLim) := by
      refine (by fun_prop : ContinuousAt (fun z : ℝ × ℝ => z.2 - 2 * 1 * Real.sqrt z.2) (p0, rLim)).add ?_
      refine ContinuousAt.const_mul ?_ 1
      exact ((by fun_prop : ContinuousAt (fun z : ℝ × ℝ => (z.1 - Real.sqrt z.2) ^ 2) (p0, rLim)).div
        (by fun_prop) (sq_pos_of_pos hadd_pos).ne').log
        (div_pos (sq_pos_of_pos hsub_pos) (sq_pos_of_pos hadd_pos)).ne'
    rw [H0_eq hrLim_ge0]
    refine (hc.tendsto.comp (hpφ_lim.prodMk_nhds hq_lim)).congr fun k => ?_
    change (q (φ k) - 2 * 1 * Real.sqrt (q (φ k)) +
        1 * Real.log ((p (φ k + N0) - Real.sqrt (q (φ k))) ^ 2 / (p (φ k + N0) + Real.sqrt (q (φ k))) ^ 2)) =
      H0 (q (φ k)) (p (φ k + N0)) 1
    exact (H0_eq (hq_mem (φ k)).1).symm
  have hHh_lim : Tendsto (fun k => Hhat (q (φ k)) (p (φ k + N0)) 1) atTop (𝓝 (Hhat rLim p0 1)) := by
    have hm_lim : rLim ∈ Set.Icc (rMin p0) (rPlus p0) := ⟨hrLim_mem.1, hrLim_mem.2.trans (rMinus_lt_rPlus hp0.1).le⟩
    have hxge := sqrt_le_xPlus hp0.1 hrLim_ge0 hm_lim
    have hN := hNum_pos hrLim_ge0 hxge (Or.inr hrLim_lt_sq.ne)
    have hD := hDen_pos hp0.1 hrLim_ge0 hxge
    have hcx : ContinuousAt (fun z : ℝ × ℝ => xPlus z.2 z.1) (p0, rLim) := by unfold xPlus coeffA coeffB; fun_prop
    have hc : ContinuousAt (fun z : ℝ × ℝ => z.2 - 2 * 1 * xPlus z.2 z.1 +
        1 * Real.log (((z.1 - xPlus z.2 z.1) ^ 2 + xPlus z.2 z.1 ^ 2 - z.2) /
          ((z.1 + xPlus z.2 z.1) ^ 2 + xPlus z.2 z.1 ^ 2 - z.2))) (p0, rLim) := by
      refine (by fun_prop : ContinuousAt (fun z : ℝ × ℝ => z.2 - 2 * 1 * xPlus z.2 z.1) (p0, rLim)).add ?_
      refine ContinuousAt.const_mul ?_ 1
      exact ((by fun_prop : ContinuousAt (fun z : ℝ × ℝ => (z.1 - xPlus z.2 z.1) ^ 2 + xPlus z.2 z.1 ^ 2 - z.2) (p0, rLim)).div
        (by fun_prop) hD.ne').log (div_pos hN hD).ne'
    exact hc.tendsto.comp (hpφ_lim.prodMk_nhds hq_lim)
  have hH_eq : H0 rLim p0 1 = Hhat rLim p0 1 := by
    have heq_seq : (fun k => H0 (q (φ k)) (p (φ k + N0)) 1) = (fun k => Hhat (q (φ k)) (p (φ k + N0)) 1) := by
      ext k; exact (rxFun_spec (hp_mem (φ k + N0)).1 (hp_mem (φ k + N0)).2).2.2.2
    exact tendsto_nhds_unique hH0_lim (heq_seq ▸ hHh_lim)
  have hrLim_eq : rLim = rxFun p0 := rxFun_uniq ⟨hp0.1, hp0.2, hrLim_mem, hH_eq⟩
  rw [hrLim_eq] at hq_lim
  have hlim_abs : Tendsto (fun k => |q (φ k) - rxFun p0|) atTop (𝓝 0) := by
    simpa using (hq_lim.sub_const (rxFun p0)).abs
  obtain ⟨k, hk⟩ := (hlim_abs.eventually (gt_mem_nhds hε)).exists
  linarith [hr_far (φ k + N0)]

private noncomputable def t44_q0 : ℝ := (2 / 3 : ℝ) ^ ((2 : ℝ) / 5)
private noncomputable def t44_s0 : ℝ := (2 / 3 : ℝ) ^ ((1 : ℝ) / 5)
private noncomputable abbrev t44_qMin : ℝ := 1 / 10000
private abbrev t44_qMax : ℝ := 1000000
private noncomputable def t44_g (q : ℝ) : ℝ := q ^ 3 - 4 * Real.sqrt q

private lemma t44_s0_pos : 0 < t44_s0 := Real.rpow_pos_of_pos (by norm_num) _

private lemma t44_s0_pow5 : t44_s0 ^ 5 = 2 / 3 := by
  unfold t44_s0; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2 / 3)]
  norm_num

private lemma t44_q0_eq : t44_q0 = t44_s0 ^ 2 := by
  unfold t44_q0 t44_s0; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2 / 3)]
  norm_num

private lemma t44_q0_pos : 0 < t44_q0 := by rw [t44_q0_eq]; exact sq_pos_of_pos t44_s0_pos

private lemma t44_C3_eq : t44_g t44_q0 = -constC3 := by
  unfold t44_g constC3
  rw [t44_q0_eq, Real.sqrt_sq t44_s0_pos.le]
  change (t44_s0 ^ 2) ^ 3 - 4 * t44_s0 = -(10 / 3 * t44_s0)
  have h : (t44_s0 ^ 2) ^ 3 = t44_s0 ^ 5 * t44_s0 := by ring
  rw [h, t44_s0_pow5]; ring

private lemma t44_C3_gt3 : 3 < constC3 := by
  unfold constC3
  change 3 < 10 / 3 * t44_s0
  have h5 : (9 / 10 : ℝ) ^ 5 < t44_s0 ^ 5 := by rw [t44_s0_pow5]; norm_num
  have hs : (9 / 10 : ℝ) < t44_s0 := by
    by_contra h; push_neg at h
    have hle := pow_le_pow_left₀ t44_s0_pos.le h 5; linarith only [h5, hle]
  linarith only [hs]

private lemma t44_g_uniq_min (q : ℝ) (hq : 0 < q) (hne : q ≠ t44_q0) :
    -constC3 < t44_g q := by
  set s := Real.sqrt q
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
  have hs_ne : s ≠ t44_s0 := fun h => hne (by rw [← Real.sq_sqrt hq.le]; change s ^ 2 = t44_q0; rw [h, t44_q0_eq])
  have hgq : t44_g q = s ^ 6 - 4 * s := by
    unfold t44_g; rw [show q ^ 3 = (s ^ 2) ^ 3 by rw [Real.sq_sqrt hq.le]]; ring
  have hg0 : -constC3 = t44_s0 ^ 6 - 4 * t44_s0 := by
    rw [← t44_C3_eq]; unfold t44_g; rw [t44_q0_eq, Real.sqrt_sq t44_s0_pos.le]; ring
  rw [hgq, hg0]
  have hfac : s ^ 6 - 4 * s - (t44_s0 ^ 6 - 4 * t44_s0) =
      (s - t44_s0) ^ 2 * (s ^ 4 + 2 * s ^ 3 * t44_s0 + 3 * s ^ 2 * t44_s0 ^ 2 + 4 * s * t44_s0 ^ 3 + 5 * t44_s0 ^ 4) := by
    have h6 : 6 * t44_s0 ^ 5 - 4 = 0 := by linarith only [t44_s0_pow5]
    calc s ^ 6 - 4 * s - (t44_s0 ^ 6 - 4 * t44_s0)
        = (s - t44_s0) ^ 2 * (s ^ 4 + 2 * s ^ 3 * t44_s0 + 3 * s ^ 2 * t44_s0 ^ 2 + 4 * s * t44_s0 ^ 3 + 5 * t44_s0 ^ 4) +
            (s - t44_s0) * (6 * t44_s0 ^ 5 - 4) := by ring
      _ = (s - t44_s0) ^ 2 * (s ^ 4 + 2 * s ^ 3 * t44_s0 + 3 * s ^ 2 * t44_s0 ^ 2 + 4 * s * t44_s0 ^ 3 + 5 * t44_s0 ^ 4) := by
          rw [h6, mul_zero, add_zero]
  have hpos : 0 < (s - t44_s0) ^ 2 * (s ^ 4 + 2 * s ^ 3 * t44_s0 + 3 * s ^ 2 * t44_s0 ^ 2 + 4 * s * t44_s0 ^ 3 + 5 * t44_s0 ^ 4) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs_ne)) (by have := t44_s0_pos; positivity)
  linarith only [hfac, hpos]

private lemma t44_q0_mem : t44_q0 ∈ Set.Icc t44_qMin t44_qMax := by
  constructor
  · have hs : (1 / 100 : ℝ) < t44_s0 := by
      by_contra h; push_neg at h; have hle := pow_le_pow_left₀ t44_s0_pos.le h 5; linarith only [hle, t44_s0_pow5]
    rw [t44_q0_eq]; unfold t44_qMin
    calc (1 / 10000 : ℝ) = (1 / 100 : ℝ) ^ 2 := by norm_num
      _ ≤ t44_s0 ^ 2 := pow_le_pow_left₀ (by norm_num) hs.le 2
  · have hs : t44_s0 < 1 := by
      by_contra h; push_neg at h; have hle := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 5; linarith only [hle, t44_s0_pow5]
    rw [t44_q0_eq]; unfold t44_qMax
    calc t44_s0 ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ t44_s0_pos.le hs.le 2
      _ ≤ 1000000 := by norm_num

private lemma t44_tail : ∀ ν : ℝ, 0 < ν → ν ≤ 1 → ∀ p ∈ Set.Ioo 0 (Real.sqrt 5),
    let q := p / ν ^ ((2 : ℝ) / 5)
    q ∉ Set.Icc t44_qMin t44_qMax → -2 < H0 (rxFun p) p ν / ν ^ ((6 : ℝ) / 5) := by
  let qMin := t44_qMin; let qMax := t44_qMax
  intro ν hν hν1 p hp q hnot
  set ν25 := ν ^ ((2 : ℝ) / 5)
  set ν65 := ν ^ ((6 : ℝ) / 5)
  have hν25_pos : 0 < ν25 := Real.rpow_pos_of_pos hν _
  have hν65_pos : 0 < ν65 := Real.rpow_pos_of_pos hν _
  have hν25_le1 : ν25 ≤ 1 := Real.rpow_le_one hν.le hν1 (by norm_num)
  have hν65_eq : ν65 = ν25 ^ 3 := by
    dsimp [ν65, ν25]; rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
  have hν_eq : ν = ν25 ^ 2 * Real.sqrt ν25 := by
    dsimp [ν25]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hν.le, ← Real.rpow_mul hν.le,
        ← Real.rpow_add hν]; norm_num
  set q := p / ν25
  have hq_pos : 0 < q := div_pos hp.1 hν25_pos
  have hp_eq : p = q * ν25 := by dsimp [q]; field_simp [hν25_pos.ne']
  obtain ⟨hC1_r, hC2_r⟩ := lemma4_3 (rxFun_spec hp.1 hp.2)
  obtain ⟨hr_pos, hr_small, _, _⟩ := equi_xPlus_bounds (rxFun_spec hp.1 hp.2)
  have hC1_gt : (1 : ℝ) / 100 < constC1 := by
    unfold constC1
    have : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hC2_lt : constC2 < 121 := by
    unfold constC2
    have h5 : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h1 : 13 / 2 + 2 * Real.sqrt 5 < 11 := by linarith only [h5]
    have h2 : 0 ≤ 13 / 2 + 2 * Real.sqrt 5 := by positivity
    calc (13 / 2 + 2 * Real.sqrt 5) ^ 2 < 11 ^ 2 := pow_lt_pow_left₀ h1 h2 (by norm_num)
      _ = 121 := by norm_num
  set sr := Real.sqrt (rxFun p)
  have hp' : 0 < p := hp.1
  have hsr_le : sr ≤ 11 * p * Real.sqrt p := by
    rw [show 11 * p * Real.sqrt p = Real.sqrt (121 * p ^ 3) by
      rw [show (121 : ℝ) * p ^ 3 = (11 * p * Real.sqrt p) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp'.le]; ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by
      have h1 : constC2 * p ^ 3 ≤ 121 * p ^ 3 := mul_le_mul_of_nonneg_right hC2_lt.le (by positivity)
      linarith only [hC2_r, h1])
  have ha_lt : sr / p < 1 := by
    rw [div_lt_one hp.1]
    have : rxFun p < p ^ 2 := hr_small.trans (div_lt_self (sq_pos_of_pos hp.1) (by
      have : (1 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num); exact this))
    exact (Real.sqrt_lt' hp.1).mpr this
  have ha2_lt : (sr / p) ^ 2 < 1 / 2 := by
    have : (sr / p) ^ 2 = rxFun p / p ^ 2 := by rw [div_pow, Real.sq_sqrt hr_pos.le]
    rw [this]
    have : rxFun p / p ^ 2 < 1 / Real.sqrt 5 := (div_lt_div_iff₀ (sq_pos_of_pos hp') (Real.sqrt_pos.mpr (by norm_num))).mpr (by
      calc rxFun p * Real.sqrt 5 < p ^ 2 := (lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hr_small
        _ = 1 * p ^ 2 := (one_mul _).symm)
    have h1 : 1 / Real.sqrt 5 < 1 / 2 := div_lt_div_of_pos_left (by norm_num) (by norm_num)
      ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
    linarith
  have hlog_lb : -8 * (sr / p) ≤ Real.log ((p - sr) ^ 2 / (p + sr) ^ 2) := by
    have heq : (p - sr) ^ 2 / (p + sr) ^ 2 = ((1 - sr / p) / (1 + sr / p)) ^ 2 := by
      field_simp [hp'.ne', (show p + sr ≠ 0 by linarith only [hp', Real.sqrt_nonneg (rxFun p)]), (show 1 + sr / p ≠ 0 by positivity)]
    rw [heq, Real.log_pow]; push_cast
    have hbd := (log_ratio_bounds (div_nonneg (Real.sqrt_nonneg _) hp'.le) ha_lt).2
    have : 2 * (sr / p) / (1 - (sr / p) ^ 2) ≤ 4 * (sr / p) := by
      rw [div_le_iff₀ (by linarith only [ha2_lt])]
      have h1 : (1 / 2 : ℝ) ≤ 1 - (sr / p) ^ 2 := by linarith only [ha2_lt]
      calc 2 * (sr / p) = 4 * (sr / p) * (1 / 2) := by ring
        _ ≤ 4 * (sr / p) * (1 - (sr / p) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hH_lb154 : constC1 * p ^ 3 - 154 * ν * Real.sqrt p ≤ H0 (rxFun p) p ν := by
    rw [H0_eq hr_pos.le]
    have hp_lt3 : p < 3 := hp.2.trans ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
    have h1 : -22 * ν * p * Real.sqrt p ≤ -2 * ν * sr := by
      have := mul_le_mul_of_nonneg_left hsr_le (by positivity : 0 ≤ 2 * ν)
      linarith only [this]
    have h2 : -66 * ν * Real.sqrt p ≤ -22 * ν * p * Real.sqrt p := by
      have := mul_le_mul_of_nonneg_left hp_lt3.le (by positivity : 0 ≤ 22 * ν * Real.sqrt p)
      linarith only [this]
    have h3 : -88 * ν * Real.sqrt p ≤ ν * Real.log ((p - sr) ^ 2 / (p + sr) ^ 2) := by
      have hsrp : sr / p ≤ 11 * Real.sqrt p := (div_le_iff₀ hp.1).mpr (by linarith only [hsr_le])
      have hlog' : -88 * Real.sqrt p ≤ Real.log ((p - sr) ^ 2 / (p + sr) ^ 2) := by linarith only [hlog_lb, hsrp]
      have := mul_le_mul_of_nonneg_left hlog' hν.le
      linarith only [this]
    linarith only [hC1_r, h1, h2, h3]
  have hdiv_lb : constC1 * q ^ 3 - 154 * Real.sqrt q ≤ H0 (rxFun p) p ν / ν65 := by
    rw [le_div_iff₀ hν65_pos]
    have ht1 : constC1 * q ^ 3 * ν65 = constC1 * p ^ 3 := by rw [hν65_eq, hp_eq]; ring
    have ht2 : Real.sqrt q * ν65 = ν * Real.sqrt p := by
      calc Real.sqrt q * ν65 = Real.sqrt q * ν25 ^ 3 := by rw [hν65_eq]
        _ = (ν25 ^ 2 * Real.sqrt ν25) * (Real.sqrt q * Real.sqrt ν25) := by
            have := Real.sq_sqrt hν25_pos.le
            calc Real.sqrt q * ν25 ^ 3 = Real.sqrt q * ν25 ^ 2 * ν25 := by ring
              _ = Real.sqrt q * ν25 ^ 2 * (Real.sqrt ν25 ^ 2) := by rw [this]
              _ = (ν25 ^ 2 * Real.sqrt ν25) * (Real.sqrt q * Real.sqrt ν25) := by ring
        _ = ν * Real.sqrt p := by rw [← hν_eq, ← Real.sqrt_mul hq_pos.le, ← hp_eq]
    linarith only [hH_lb154, ht1, ht2]
  have hq_out : q < qMin ∨ qMax < q := by
    by_contra h; push_neg at h; exact hnot h
  rcases hq_out with hlo | hhi
  · have hsq_lt : Real.sqrt q < 1 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by change q < 1 / 10000 at hlo; linarith only [hlo])
    have hq3_nn : 0 ≤ constC1 * q ^ 3 := by positivity
    linarith only [hdiv_lb, hsq_lt, hq3_nn]
  · have hq_gt : 1000000 < q := hhi
    have hsq_gt : 1000 < Real.sqrt q := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
    have hq3_gt : 154 * Real.sqrt q < constC1 * q ^ 3 := by
      have h1 : q ^ 3 = Real.sqrt q * (q ^ 2 * Real.sqrt q) := by
        calc q ^ 3 = q ^ 2 * q := by ring
          _ = q ^ 2 * (Real.sqrt q ^ 2) := by rw [Real.sq_sqrt hq_pos.le]
          _ = Real.sqrt q * (q ^ 2 * Real.sqrt q) := by ring
      have hq2_gt : (1000000 : ℝ) ^ 2 < q ^ 2 := pow_lt_pow_left₀ hq_gt (by norm_num) (by norm_num)
      have h2 : (1000000 : ℝ) ^ 2 * 1000 < q ^ 2 * Real.sqrt q :=
        mul_lt_mul hq2_gt hsq_gt.le (by norm_num) (by positivity)
      have h3 : (15400 : ℝ) < q ^ 2 * Real.sqrt q := by linarith only [h2]
      have h4 : 154 * Real.sqrt q < (1 / 100 : ℝ) * (Real.sqrt q * (q ^ 2 * Real.sqrt q)) := by
        have hm := mul_lt_mul_of_pos_left h3 (Real.sqrt_pos.mpr hq_pos)
        linarith only [hm]
      have h5 : (1 / 100 : ℝ) * q ^ 3 < constC1 * q ^ 3 :=
        mul_lt_mul_of_pos_right hC1_gt (pow_pos hq_pos 3)
      rw [h1] at h5 ⊢; linarith only [h4, h5]
    linarith only [hdiv_lb, hq3_gt]

private lemma t44_unif : ∀ ε > 0, ∀ᶠ ν in 𝓝[>] 0, ∀ q ∈ Set.Icc t44_qMin t44_qMax,
    q * ν ^ ((2 : ℝ) / 5) < Real.sqrt 5 ∧
    |H0 (rxFun (q * ν ^ ((2 : ℝ) / 5))) (q * ν ^ ((2 : ℝ) / 5)) ν / ν ^ ((6 : ℝ) / 5) - t44_g q| < ε := by
  let qMin := t44_qMin; let qMax := t44_qMax; let g := t44_g
  intro ε hε
  obtain ⟨hc_lim, _⟩ := rxFun_tendsto_scaling
  set M := 2 * qMax ^ 3 + 2 * Real.sqrt qMax * qMax + 20 * Real.sqrt qMax + 1
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds] at hc_lim
  obtain ⟨δ1, hδ1, hδ1_bd⟩ := hc_lim (min (1 / 2) (ε / (10 * M))) (by positivity)
  -- Use simple small ν condition: ν^(2/5) < η
  set η := min (min (δ1 / qMax) (1 / (4 * qMax))) (min (min (2 / qMax) (ε / (10 * M))) ((ε / (10 * M)) ^ 2))
  have hη_pos : 0 < η := by positivity
  have hν25_lim : Tendsto (fun ν : ℝ => ν ^ ((2 : ℝ) / 5)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ν : ℝ => ν ^ ((2 : ℝ) / 5)) := Real.continuous_rpow_const (by norm_num)
    simpa [Real.zero_rpow (by norm_num : (2 : ℝ) / 5 ≠ 0)] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hν25_lim.eventually (gt_mem_nhds hη_pos),
    hν25_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ν hν hν_lt hν_lt1
  intro q hq
  set ν25 := ν ^ ((2 : ℝ) / 5)
  set ν65 := ν ^ ((6 : ℝ) / 5)
  have hν25_pos : 0 < ν25 := Real.rpow_pos_of_pos hν _
  have hν65_pos : 0 < ν65 := Real.rpow_pos_of_pos hν _
  have hν65_eq : ν65 = ν25 ^ 3 := by
    dsimp [ν65, ν25]; rw [← Real.rpow_natCast, ← Real.rpow_mul hν.le]; norm_num
  have hν_eq : ν = ν25 ^ 2 * Real.sqrt ν25 := by
    dsimp [ν25]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hν.le, ← Real.rpow_mul hν.le,
        ← Real.rpow_add hν]; norm_num
  set p := q * ν25
  have hp_eq : p = q * ν25 := rfl
  have hq_pos : 0 < q := lt_of_lt_of_le (by change (0 : ℝ) < 1 / 10000; norm_num) hq.1
  have hp_pos : 0 < p := mul_pos hq_pos hν25_pos
  have hp_lt_d1 : p < δ1 := by
    have : ν25 < δ1 / qMax := hν_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    calc p = q * ν25 := rfl
      _ ≤ qMax * ν25 := mul_le_mul_of_nonneg_right hq.2 hν25_pos.le
      _ < qMax * (δ1 / qMax) := mul_lt_mul_of_pos_left this (by norm_num)
      _ = δ1 := by field_simp [(show qMax ≠ 0 by change (1000000 : ℝ) ≠ 0; norm_num)]
  have hp_lt_s5 : p < Real.sqrt 5 := by
    have : ν25 < 2 / qMax := hν_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h1 : p < 2 := by
      calc p ≤ qMax * ν25 := mul_le_mul_of_nonneg_right hq.2 hν25_pos.le
        _ < qMax * (2 / qMax) := mul_lt_mul_of_pos_left this (by norm_num)
        _ = 2 := by field_simp [(show qMax ≠ 0 by change (1000000 : ℝ) ≠ 0; norm_num)]
    have h2 : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  refine ⟨hp_lt_s5, ?_⟩
  set ρ := rxFun p / p ^ 3
  have hρ_err : |ρ - 1| < min (1 / 2) (ε / (10 * M)) := by
    simpa [Real.dist_eq, abs_of_pos hp_pos] using hδ1_bd hp_pos (by simpa [Real.dist_eq, abs_of_pos hp_pos] using hp_lt_d1)
  have hρ_lo : 1 / 2 < ρ := by linarith [(abs_lt.mp (hρ_err.trans_le (min_le_left _ _))).1]
  have hρ_hi : ρ < 3 / 2 := by linarith [(abs_lt.mp (hρ_err.trans_le (min_le_left _ _))).2]
  have hρ_eps : |ρ - 1| < ε / (10 * M) := hρ_err.trans_le (min_le_right _ _)
  have hsqrt_ρ_err : |Real.sqrt ρ - 1| ≤ |ρ - 1| := by
    have h1 : 1 ≤ Real.sqrt ρ + 1 := by linarith only [Real.sqrt_nonneg ρ]
    have h2 : |Real.sqrt ρ - 1| * (Real.sqrt ρ + 1) = |ρ - 1| := by
      rw [← abs_of_pos (by linarith only [h1] : 0 < Real.sqrt ρ + 1), ← abs_mul]
      congr 1
      calc (Real.sqrt ρ - 1) * (Real.sqrt ρ + 1) = Real.sqrt ρ ^ 2 - 1 := by ring
        _ = ρ - 1 := by rw [Real.sq_sqrt (by linarith only [hρ_lo])]
    calc |Real.sqrt ρ - 1| = |Real.sqrt ρ - 1| * 1 := (mul_one _).symm
      _ ≤ |Real.sqrt ρ - 1| * (Real.sqrt ρ + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |ρ - 1| := h2
  have hp_lt_q4 : p < 1 / 4 := by
    have : ν25 < 1 / (4 * qMax) := hν_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc p ≤ qMax * ν25 := mul_le_mul_of_nonneg_right hq.2 hν25_pos.le
      _ < qMax * (1 / (4 * qMax)) := mul_lt_mul_of_pos_left this (by norm_num)
      _ = 1 / 4 := by field_simp [(show qMax ≠ 0 by change (1000000 : ℝ) ≠ 0; norm_num)]
  set sr := Real.sqrt (rxFun p)
  set a := sr / p
  have hsr_eq : sr = Real.sqrt ρ * p * Real.sqrt p := by
    have h1 : rxFun p = (Real.sqrt ρ * p * Real.sqrt p) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hρ_lo] : 0 ≤ ρ), Real.sq_sqrt hp_pos.le]
      dsimp [ρ]; field_simp [hp_pos.ne']
    dsimp only [sr]; rw [h1, Real.sqrt_sq (by positivity)]
  have ha_eq : a = Real.sqrt ρ * Real.sqrt p := by dsimp [a]; rw [hsr_eq]; field_simp [hp_pos.ne']
  have ha_nn : 0 ≤ a := by positivity
  have ha2_lt : a ^ 2 < 3 / 8 := by
    rw [ha_eq, mul_pow, Real.sq_sqrt (by linarith only [hρ_lo] : 0 ≤ ρ), Real.sq_sqrt hp_pos.le]
    calc ρ * p < (3 / 2) * (1 / 4) := mul_lt_mul hρ_hi hp_lt_q4.le hp_pos (by norm_num)
      _ = 3 / 8 := by norm_num
  have ha_lt1 : a < 1 := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_nn).symm
      _ < Real.sqrt (3 / 8) := Real.sqrt_lt_sqrt (sq_nonneg a) ha2_lt
      _ < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlog_bd := log_ratio_bounds ha_nn ha_lt1
  have hlog_eq : Real.log ((p - sr) ^ 2 / (p + sr) ^ 2) = 2 * Real.log ((1 - a) / (1 + a)) := by
    have h1 : (p - sr) ^ 2 / (p + sr) ^ 2 = ((1 - a) / (1 + a)) ^ 2 := by
      have hsr_a : sr = a * p := by dsimp [a]; field_simp [hp_pos.ne']
      rw [hsr_a, show p - a * p = p * (1 - a) by ring, show p + a * p = p * (1 + a) by ring,
          mul_pow p (1 - a), mul_pow p (1 + a), mul_div_mul_left _ _ (pow_ne_zero 2 hp_pos.ne'), div_pow]
    rw [h1, Real.log_pow]; push_cast; rfl
  have hrx_nn : 0 ≤ rxFun p :=
    ((div_pos_iff_of_pos_right (pow_pos hp_pos 3)).mp (by linarith only [hρ_lo])).le
  have hdiv_eq : H0 (rxFun p) p ν / ν65 =
      ρ * q ^ 3 - 2 * ν25 * Real.sqrt ρ * q * Real.sqrt q +
        2 * Real.log ((1 - a) / (1 + a)) * Real.sqrt q / Real.sqrt p := by
    rw [H0_eq hrx_nn, hlog_eq]
    have ht1 : rxFun p / ν65 = ρ * q ^ 3 := by dsimp [ρ]; rw [hν65_eq, hp_eq]; field_simp [hp_pos.ne', hν25_pos.ne']
    have ht2 : 2 * ν * sr / ν65 = 2 * ν25 * Real.sqrt ρ * q * Real.sqrt q := by
      rw [hsr_eq, hν65_eq, hν_eq, hp_eq, Real.sqrt_mul hq_pos.le]
      rw [div_eq_iff (pow_ne_zero 3 hν25_pos.ne')]
      calc 2 * (ν25 ^ 2 * Real.sqrt ν25) * (Real.sqrt ρ * (q * ν25) * (Real.sqrt q * Real.sqrt ν25))
          = 2 * ν25 ^ 3 * Real.sqrt ν25 ^ 2 * Real.sqrt ρ * q * Real.sqrt q := by ring
        _ = 2 * ν25 ^ 3 * ν25 * Real.sqrt ρ * q * Real.sqrt q := by rw [Real.sq_sqrt hν25_pos.le]
        _ = 2 * ν25 * Real.sqrt ρ * q * Real.sqrt q * ν25 ^ 3 := by ring
    have ht3 : ν * (2 * Real.log ((1 - a) / (1 + a))) / ν65 =
        2 * Real.log ((1 - a) / (1 + a)) * Real.sqrt q / Real.sqrt p := by
      rw [hν65_eq, hν_eq, hp_eq, Real.sqrt_mul hq_pos.le]
      rw [div_eq_div_iff (pow_ne_zero 3 hν25_pos.ne')
        (mul_ne_zero (Real.sqrt_pos.mpr hq_pos).ne' (Real.sqrt_pos.mpr hν25_pos).ne')]
      calc ν25 ^ 2 * Real.sqrt ν25 * (2 * Real.log ((1 - a) / (1 + a))) * (Real.sqrt q * Real.sqrt ν25)
          = 2 * Real.log ((1 - a) / (1 + a)) * Real.sqrt q * ν25 ^ 2 * Real.sqrt ν25 ^ 2 := by ring
        _ = 2 * Real.log ((1 - a) / (1 + a)) * Real.sqrt q * ν25 ^ 2 * ν25 := by rw [Real.sq_sqrt hν25_pos.le]
        _ = 2 * Real.log ((1 - a) / (1 + a)) * Real.sqrt q * ν25 ^ 3 := by ring
    rw [show (rxFun p - 2 * ν * sr + ν * (2 * Real.log ((1 - a) / (1 + a)))) / ν65 =
        rxFun p / ν65 - 2 * ν * sr / ν65 + ν * (2 * Real.log ((1 - a) / (1 + a))) / ν65 by ring, ht1, ht2, ht3]
  have hlog_err20 : |2 * Real.log ((1 - a) / (1 + a)) / Real.sqrt p - (-4)| ≤
      4 * |ρ - 1| + 18 * p := by
    have h1 : 2 * Real.log ((1 - a) / (1 + a)) / Real.sqrt p - (-4) =
        -4 * (Real.sqrt ρ - 1) - 2 * (-Real.log ((1 - a) / (1 + a)) - 2 * a) / Real.sqrt p := by
      rw [ha_eq]; field_simp [(Real.sqrt_pos.mpr hp_pos).ne']; ring
    have h2 : 0 ≤ -Real.log ((1 - a) / (1 + a)) - 2 * a := by linarith [hlog_bd.1]
    have h3 : -Real.log ((1 - a) / (1 + a)) - 2 * a ≤ 4 * a ^ 3 := by
      have hsub_pos : 0 < 1 - a ^ 2 := by linarith only [ha2_lt]
      have heq_a : 2 * a / (1 - a ^ 2) - 2 * a = 2 * a ^ 3 / (1 - a ^ 2) := by
        field_simp [hsub_pos.ne']; ring
      have hle_a : 2 * a ^ 3 / (1 - a ^ 2) ≤ 4 * a ^ 3 := by
        rw [div_le_iff₀ hsub_pos]
        calc 2 * a ^ 3 = 4 * a ^ 3 * (1 / 2) := by ring
          _ ≤ 4 * a ^ 3 * (1 - a ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [ha2_lt]) (by positivity)
      linarith only [hlog_bd.2, heq_a, hle_a]
    have h4 : 2 * (-Real.log ((1 - a) / (1 + a)) - 2 * a) / Real.sqrt p ≤ 18 * p := by
      have ha3 : a ^ 3 = Real.sqrt ρ * ρ * p * Real.sqrt p := by
        rw [ha_eq, mul_pow]
        have h1' : Real.sqrt ρ ^ 3 = Real.sqrt ρ * ρ := by
          calc Real.sqrt ρ ^ 3 = Real.sqrt ρ * Real.sqrt ρ ^ 2 := by ring
            _ = Real.sqrt ρ * ρ := by rw [Real.sq_sqrt (by linarith only [hρ_lo])]
        have h2' : Real.sqrt p ^ 3 = p * Real.sqrt p := by
          calc Real.sqrt p ^ 3 = Real.sqrt p ^ 2 * Real.sqrt p := by ring
            _ = p * Real.sqrt p := by rw [Real.sq_sqrt hp_pos.le]
        rw [h1', h2']; ring
      have hsρ_le : Real.sqrt ρ ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hρ_hi])
      calc 2 * (-Real.log ((1 - a) / (1 + a)) - 2 * a) / Real.sqrt p
          ≤ 2 * (4 * a ^ 3) / Real.sqrt p := div_le_div_of_nonneg_right (by linarith only [h3]) (Real.sqrt_nonneg p)
        _ = 8 * Real.sqrt ρ * ρ * p := by rw [ha3]; field_simp [(Real.sqrt_pos.mpr hp_pos).ne']; ring
        _ ≤ 18 * p := by
            have hm : 8 * Real.sqrt ρ * ρ ≤ 18 := by
              calc 8 * Real.sqrt ρ * ρ ≤ 8 * (3 / 2) * (3 / 2) := by
                    have h1m := mul_le_mul hsρ_le hρ_hi.le (by linarith only [hρ_lo]) (by norm_num)
                    linarith only [h1m]
                _ = 18 := by norm_num
            exact mul_le_mul_of_nonneg_right hm hp_pos.le
    rw [h1, abs_le]
    have hrem_nn : 0 ≤ 2 * (-Real.log ((1 - a) / (1 + a)) - 2 * a) / Real.sqrt p :=
      div_nonneg (by linarith only [h2]) (Real.sqrt_nonneg p)
    have hsρ_ab := abs_le.mp hsqrt_ρ_err
    constructor <;> linarith only [h4, hrem_nn, hsρ_ab.1, hsρ_ab.2]
  rw [hdiv_eq]
  have hsum_eq : (ρ * q ^ 3 - 2 * ν25 * Real.sqrt ρ * q * Real.sqrt q +
        2 * Real.log ((1 - a) / (1 + a)) * Real.sqrt q / Real.sqrt p) - g q =
      (ρ - 1) * q ^ 3 - 2 * ν25 * Real.sqrt ρ * q * Real.sqrt q +
        (2 * Real.log ((1 - a) / (1 + a)) / Real.sqrt p - (-4)) * Real.sqrt q := by
    dsimp [g]; unfold t44_g; ring
  rw [hsum_eq]
  have hν25_eps : ν25 < ε / (10 * M) :=
    hν_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsρ_le2 : Real.sqrt ρ ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hρ_hi])
  have hpart1 : |(ρ - 1) * q ^ 3| ≤ qMax ^ 3 * (ε / (10 * M)) := by
    rw [abs_mul, abs_of_pos (pow_pos hq_pos 3)]
    calc |ρ - 1| * q ^ 3 ≤ (ε / (10 * M)) * qMax ^ 3 :=
          mul_le_mul hρ_eps.le (pow_le_pow_left₀ hq_pos.le hq.2 3) (pow_pos hq_pos 3).le (by positivity)
      _ = qMax ^ 3 * (ε / (10 * M)) := by ring
  have hpart2 : |2 * ν25 * Real.sqrt ρ * q * Real.sqrt q| ≤
      4 * qMax * Real.sqrt qMax * (ε / (10 * M)) := by
    rw [abs_of_nonneg (by positivity)]
    have hsq : Real.sqrt q ≤ Real.sqrt qMax := Real.sqrt_le_sqrt hq.2
    have hqq : q * Real.sqrt q ≤ qMax * Real.sqrt qMax :=
      mul_le_mul hq.2 hsq (Real.sqrt_nonneg q) (by change (0 : ℝ) ≤ 1000000; norm_num)
    have h2ns : 2 * ν25 * Real.sqrt ρ ≤ 4 * (ε / (10 * M)) := by
      calc 2 * ν25 * Real.sqrt ρ ≤ 2 * (ε / (10 * M)) * 2 := by
            have h1m := mul_le_mul hν25_eps.le hsρ_le2 (Real.sqrt_nonneg ρ) (by positivity)
            linarith only [h1m]
        _ = 4 * (ε / (10 * M)) := by ring
    calc 2 * ν25 * Real.sqrt ρ * q * Real.sqrt q
        = (2 * ν25 * Real.sqrt ρ) * (q * Real.sqrt q) := by ring
      _ ≤ (4 * (ε / (10 * M))) * (qMax * Real.sqrt qMax) :=
          mul_le_mul h2ns hqq (by positivity) (by positivity)
      _ = 4 * qMax * Real.sqrt qMax * (ε / (10 * M)) := by ring
  have hpart3 : |(2 * Real.log ((1 - a) / (1 + a)) / Real.sqrt p - (-4)) * Real.sqrt q| ≤
      (4 * (ε / (10 * M)) + 18 * qMax * (ε / (10 * M))) * Real.sqrt qMax := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg q)]
    have hsq : Real.sqrt q ≤ Real.sqrt qMax := Real.sqrt_le_sqrt hq.2
    have hp_eps : p ≤ qMax * (ε / (10 * M)) :=
      mul_le_mul hq.2 hν25_eps.le hν25_pos.le (by change (0 : ℝ) ≤ 1000000; norm_num)
    exact mul_le_mul (by linarith only [hlog_err20, hρ_eps, hp_eps]) hsq (Real.sqrt_nonneg q) (by positivity)
  calc |(ρ - 1) * q ^ 3 - 2 * ν25 * Real.sqrt ρ * q * Real.sqrt q +
          (2 * Real.log ((1 - a) / (1 + a)) / Real.sqrt p - (-4)) * Real.sqrt q|
      ≤ |(ρ - 1) * q ^ 3| + |2 * ν25 * Real.sqrt ρ * q * Real.sqrt q| +
          |(2 * Real.log ((1 - a) / (1 + a)) / Real.sqrt p - (-4)) * Real.sqrt q| := by
        have ha1 := abs_add_le ((ρ - 1) * q ^ 3 - 2 * ν25 * Real.sqrt ρ * q * Real.sqrt q)
          ((2 * Real.log ((1 - a) / (1 + a)) / Real.sqrt p - (-4)) * Real.sqrt q)
        have ha2 := abs_sub ((ρ - 1) * q ^ 3) (2 * ν25 * Real.sqrt ρ * q * Real.sqrt q)
        linarith only [ha1, ha2]
    _ ≤ (qMax ^ 3 + 4 * qMax * Real.sqrt qMax + (4 + 18 * qMax) * Real.sqrt qMax) * (ε / (10 * M)) := by
        linarith only [hpart1, hpart2, hpart3]
    _ < (10 * M) * (ε / (10 * M)) := by
        have hlt_M : qMax ^ 3 + 4 * qMax * Real.sqrt qMax + (4 + 18 * qMax) * Real.sqrt qMax < 10 * M := by
          dsimp [M]
          have hs : Real.sqrt qMax = 1000 := by
            change Real.sqrt 1000000 = 1000; rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hs]
          change (1000000 : ℝ) ^ 3 + 4 * 1000000 * 1000 + (4 + 18 * 1000000) * 1000 <
            10 * (2 * 1000000 ^ 3 + 2 * 1000 * 1000000 + 20 * 1000 + 1)
          norm_num
        exact mul_lt_mul_of_pos_right hlt_M (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma theorem4_4 :
    ∃ p0 : ℝ → ℝ,
      (∀ᶠ ν in 𝓝[>] 0,
        p0 ν ∈ Set.Ioo 0 (Real.sqrt 5) ∧
        ∀ p ∈ Set.Ioo 0 (Real.sqrt 5),
          H0 (rxFun (p0 ν)) (p0 ν) ν ≤ H0 (rxFun p) p ν) ∧
      Tendsto (fun ν => p0 ν / ν ^ ((2 : ℝ) / 5)) (𝓝[>] 0) (𝓝 ((2 / 3 : ℝ) ^ ((2 : ℝ) / 5))) ∧
      Tendsto (fun ν => H0 (rxFun (p0 ν)) (p0 ν) ν / ν ^ ((6 : ℝ) / 5)) (𝓝[>] 0) (𝓝 (-constC3)) := by
  let q0 := t44_q0; let qMin := t44_qMin; let qMax := t44_qMax; let g := t44_g
  have hq0_pos : 0 < q0 := t44_q0_pos
  have hq0_mem : q0 ∈ Set.Icc qMin qMax := t44_q0_mem
  have hC3_eq : g q0 = -constC3 := t44_C3_eq
  have hC3_gt3 : 3 < constC3 := t44_C3_gt3
  have hg_uniq_min : ∀ q : ℝ, 0 < q → q ≠ q0 → -constC3 < g q := t44_g_uniq_min
  have htail := t44_tail
  have hUnif := t44_unif
  -- Pick p0(ν) as global minimizer of H0(rxFun p, p, ν) on (0, √5) when it exists!
  have hex_min : ∀ᶠ ν in 𝓝[>] 0,
      ∃ p ∈ Set.Icc (qMin * ν ^ ((2 : ℝ) / 5)) (qMax * ν ^ ((2 : ℝ) / 5)),
        p ∈ Set.Ioo 0 (Real.sqrt 5) ∧
        ∀ p' ∈ Set.Ioo 0 (Real.sqrt 5), H0 (rxFun p) p ν ≤ H0 (rxFun p') p' ν := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hUnif (1 / 2) (by norm_num)] with ν hν hν1 hu
    set ν25 := ν ^ ((2 : ℝ) / 5)
    set ν65 := ν ^ ((6 : ℝ) / 5)
    have hν25_pos : 0 < ν25 := Real.rpow_pos_of_pos hν _
    have hν65_pos : 0 < ν65 := Real.rpow_pos_of_pos hν _
    have hhi_s5 : qMax * ν25 < Real.sqrt 5 := (hu qMax ⟨by change (1 / 10000 : ℝ) ≤ 1000000; norm_num, le_rfl⟩).1
    have hlo_pos : 0 < qMin * ν25 := mul_pos (by change (0 : ℝ) < 1 / 10000; norm_num) hν25_pos
    have hcont : ContinuousOn (fun p => H0 (rxFun p) p ν) (Set.Icc (qMin * ν25) (qMax * ν25)) := by
      intro p hp
      have hp_ioo : p ∈ Set.Ioo 0 (Real.sqrt 5) := ⟨hlo_pos.trans_le hp.1, hp.2.trans_lt hhi_s5⟩
      have hcr := (continuousOn_rxFun p hp_ioo).continuousAt (Ioo_mem_nhds hp_ioo.1 hp_ioo.2)
      have hspec := rxFun_spec hp_ioo.1 hp_ioo.2
      have hr_pos := (equi_xPlus_bounds hspec).1
      have hr_lt_sq := hspec.2.2.1.2.trans_lt (rMinus_lt_sq hp_ioo.1)
      have hsub_pos : 0 < p - Real.sqrt (rxFun p) := by linarith [(Real.sqrt_lt' hp_ioo.1).mpr hr_lt_sq]
      have hadd_pos : 0 < p + Real.sqrt (rxFun p) := by linarith [Real.sqrt_nonneg (rxFun p)]
      have hc : ContinuousAt (fun t => rxFun t - 2 * ν * Real.sqrt (rxFun t) +
          ν * Real.log ((t - Real.sqrt (rxFun t)) ^ 2 / (t + Real.sqrt (rxFun t)) ^ 2)) p := by
        refine ((hcr.sub ((hcr.sqrt).const_mul (2 * ν))).add ?_)
        refine ContinuousAt.const_mul ?_ ν
        exact (((continuousAt_id.sub hcr.sqrt).pow 2).div ((continuousAt_id.add hcr.sqrt).pow 2)
          (sq_pos_of_pos hadd_pos).ne').log (div_pos (sq_pos_of_pos hsub_pos) (sq_pos_of_pos hadd_pos)).ne'
      refine hc.continuousWithinAt.congr (fun t ht => H0_eq ?_) (H0_eq hr_pos.le)
      exact (equi_xPlus_bounds (rxFun_spec (hlo_pos.trans_le ht.1) (ht.2.trans_lt hhi_s5))).1.le
    obtain ⟨pm, hpm_mem, hpm_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (mul_le_mul_of_nonneg_right (by change (1 / 10000 : ℝ) ≤ 1000000; norm_num) hν25_pos.le)) hcont
    refine ⟨pm, hpm_mem, ⟨hlo_pos.trans_le hpm_mem.1, hpm_mem.2.trans_lt hhi_s5⟩, ?_⟩
    intro p' hp'
    by_cases hmem : p' / ν25 ∈ Set.Icc qMin qMax
    · apply hpm_min
      constructor
      · exact (le_div_iff₀ hν25_pos).mp hmem.1
      · exact (div_le_iff₀ hν25_pos).mp hmem.2
    · have h1 := htail ν hν hν1.le p' hp' hmem
      have h2 := (hu q0 hq0_mem).2
      rw [abs_lt] at h2
      have h3 : H0 (rxFun (q0 * ν25)) (q0 * ν25) ν / ν65 < -2.5 := by
        have hg0 : g q0 = -constC3 := hC3_eq
        linarith only [h2.2, hC3_gt3, hg0]
      have h4 : H0 (rxFun pm) pm ν ≤ H0 (rxFun (q0 * ν25)) (q0 * ν25) ν :=
        hpm_min ⟨mul_le_mul_of_nonneg_right hq0_mem.1 hν25_pos.le, mul_le_mul_of_nonneg_right hq0_mem.2 hν25_pos.le⟩
      have h5 : H0 (rxFun (q0 * ν25)) (q0 * ν25) ν < H0 (rxFun p') p' ν := by
        have hlt_q : H0 (rxFun (q0 * ν25)) (q0 * ν25) ν / ν65 < H0 (rxFun p') p' ν / ν65 :=
          (h3.trans (by norm_num : (-2.5 : ℝ) < -2)).trans h1
        exact (div_lt_div_iff_of_pos_right hν65_pos).mp hlt_q
      exact h4.trans h5.le
  let p0 : ℝ → ℝ := fun ν => by
    classical
    exact if h : ∃ p ∈ Set.Icc (qMin * ν ^ ((2 : ℝ) / 5)) (qMax * ν ^ ((2 : ℝ) / 5)),
        p ∈ Set.Ioo 0 (Real.sqrt 5) ∧
        ∀ p' ∈ Set.Ioo 0 (Real.sqrt 5), H0 (rxFun p) p ν ≤ H0 (rxFun p') p' ν
    then Classical.choose h else 1
  have hp0_spec : ∀ᶠ ν in 𝓝[>] 0,
      p0 ν ∈ Set.Icc (qMin * ν ^ ((2 : ℝ) / 5)) (qMax * ν ^ ((2 : ℝ) / 5)) ∧
      p0 ν ∈ Set.Ioo 0 (Real.sqrt 5) ∧
      ∀ p' ∈ Set.Ioo 0 (Real.sqrt 5), H0 (rxFun (p0 ν)) (p0 ν) ν ≤ H0 (rxFun p') p' ν := by
    filter_upwards [hex_min] with ν h
    dsimp [p0]; rw [dif_pos h]; exact Classical.choose_spec h
  have hval_lim : Tendsto (fun ν => H0 (rxFun (p0 ν)) (p0 ν) ν / ν ^ ((6 : ℝ) / 5)) (𝓝[>] 0) (𝓝 (-constC3)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ1, h1, h1p⟩ := Metric.mem_nhdsWithin_iff.mp (hUnif (ε / 2) (by linarith))
    obtain ⟨δ2, h2, h2p⟩ := Metric.mem_nhdsWithin_iff.mp hp0_spec
    let δ := min δ1 δ2
    have hδ : 0 < δ := lt_min h1 h2
    have hδ_bd : ∀ ν, ν ∈ Set.Ioi 0 → dist ν 0 < δ →
        (∀ q ∈ Set.Icc qMin qMax,
          q * ν ^ ((2 : ℝ) / 5) < Real.sqrt 5 ∧
          |H0 (rxFun (q * ν ^ ((2 : ℝ) / 5))) (q * ν ^ ((2 : ℝ) / 5)) ν / ν ^ ((6 : ℝ) / 5) - g q| < ε / 2) ∧
        (p0 ν ∈ Set.Icc (qMin * ν ^ ((2 : ℝ) / 5)) (qMax * ν ^ ((2 : ℝ) / 5)) ∧
          p0 ν ∈ Set.Ioo 0 (Real.sqrt 5) ∧
          ∀ p' ∈ Set.Ioo 0 (Real.sqrt 5), H0 (rxFun (p0 ν)) (p0 ν) ν ≤ H0 (rxFun p') p' ν) :=
      fun ν hν hd => ⟨h1p ⟨by simpa [Metric.mem_ball] using hd.trans_le (min_le_left _ _), hν⟩,
        h2p ⟨by simpa [Metric.mem_ball] using hd.trans_le (min_le_right _ _), hν⟩⟩
    exact ⟨δ, hδ, fun ν hν hd => by
      obtain ⟨hu, ⟨hp0_box, _, hp0_min⟩⟩ := hδ_bd ν hν hd
      set ν25 := ν ^ ((2 : ℝ) / 5); set ν65 := ν ^ ((6 : ℝ) / 5)
      have hν25_pos : 0 < ν25 := Real.rpow_pos_of_pos hν _
      have hν65_pos : 0 < ν65 := Real.rpow_pos_of_pos hν _
      set q := p0 ν / ν25
      have hq_box : q ∈ Set.Icc qMin qMax := ⟨(le_div_iff₀ hν25_pos).mpr hp0_box.1, (div_le_iff₀ hν25_pos).mpr hp0_box.2⟩
      have h1 := (hu q hq_box).2
      have h2 := (hu q0 hq0_mem).2
      have hp_eq : q * ν25 = p0 ν := by dsimp [q]; field_simp [hν25_pos.ne']
      rw [hp_eq] at h1
      have hlo : -constC3 - ε / 2 < H0 (rxFun (p0 ν)) (p0 ν) ν / ν65 := by
        have hg_ge : -constC3 ≤ g q := by
          by_cases h : q = q0
          · rw [h, hC3_eq]
          · exact (hg_uniq_min q (lt_of_lt_of_le (by change (0 : ℝ) < 1 / 10000; norm_num) hq_box.1) h).le
        linarith only [(abs_lt.mp h1).1, hg_ge]
      have hhi : H0 (rxFun (p0 ν)) (p0 ν) ν / ν65 < -constC3 + ε / 2 := by
        have hle := div_le_div_of_nonneg_right (hp0_min (q0 * ν25) ⟨mul_pos hq0_pos hν25_pos, (hu q0 hq0_mem).1⟩) hν65_pos.le
        have hg0 : g q0 = -constC3 := hC3_eq
        linarith only [(abs_lt.mp h2).2, hg0, hle]
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hlo, hhi]⟩
  have hq_lim : Tendsto (fun ν => p0 ν / ν ^ ((2 : ℝ) / 5)) (𝓝[>] 0) (𝓝 q0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set S := Set.Icc qMin qMax \ Set.Ioo (q0 - ε) (q0 + ε)
    have hS_comp : IsCompact S := isCompact_Icc.diff isOpen_Ioo
    have hg_cont : ContinuousOn g S := by
      intro q _; dsimp [g]; unfold t44_g; fun_prop
    have hgap : ∃ η > 0, ∀ q ∈ S, -constC3 + η ≤ g q := by
      by_cases hne : S.Nonempty
      · obtain ⟨qm, hqm, hqm_min⟩ := hS_comp.exists_isMinOn hne hg_cont
        have hqm_ne : qm ≠ q0 := fun h => hqm.2 (by rw [h]; exact ⟨by linarith only [hε], by linarith only [hε]⟩)
        have hqm_pos : 0 < qm := lt_of_lt_of_le (by change (0 : ℝ) < 1 / 10000; norm_num) hqm.1.1
        have hlt := hg_uniq_min qm hqm_pos hqm_ne
        exact ⟨g qm - (-constC3), by linarith only [hlt], fun q hq => by have hm : g qm ≤ g q := hqm_min hq; linarith only [hm]⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, by norm_num, fun q hq => by rw [hne] at hq; exact hq.elim⟩
    obtain ⟨η, hη, hη_bd⟩ := hgap
    obtain ⟨δ1, h1, h1p⟩ := Metric.mem_nhdsWithin_iff.mp (hUnif (η / 3) (by linarith))
    obtain ⟨δ2, h2, h2p⟩ := Metric.mem_nhdsWithin_iff.mp hp0_spec
    obtain ⟨δ3, h3, h3p⟩ := Metric.tendsto_nhdsWithin_nhds.mp hval_lim (η / 3) (by linarith)
    refine ⟨min δ1 (min δ2 δ3), lt_min h1 (lt_min h2 h3), fun ν hν hd => ?_⟩
    have hu := h1p ⟨by simpa [Metric.mem_ball] using hd.trans_le (min_le_left _ _), hν⟩
    have ⟨hp0_box, _, _⟩ := h2p ⟨by simpa [Metric.mem_ball] using hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)), hν⟩
    have hv := h3p hν (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    set ν25 := ν ^ ((2 : ℝ) / 5); set ν65 := ν ^ ((6 : ℝ) / 5)
    have hν25_pos : 0 < ν25 := Real.rpow_pos_of_pos hν _
    set q := p0 ν / ν25
    have hq_box : q ∈ Set.Icc qMin qMax := ⟨(le_div_iff₀ hν25_pos).mpr hp0_box.1, (div_le_iff₀ hν25_pos).mpr hp0_box.2⟩
    have hq_ioo : q ∈ Set.Ioo (q0 - ε) (q0 + ε) := by
      by_contra hnot
      have hgq := hη_bd q ⟨hq_box, hnot⟩
      have h1q := (hu q hq_box).2
      have hp_eq : q * ν25 = p0 ν := by dsimp [q]; field_simp [hν25_pos.ne']
      rw [hp_eq] at h1q
      rw [Real.dist_eq, abs_lt] at hv
      have h1l : -(η / 3) < H0 (rxFun (p0 ν)) (p0 ν) ν / ν65 - g q := (abs_lt.mp h1q).1
      linarith only [h1l, hgq, hv.2, hη]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith only [hq_ioo.1, hq_ioo.2]
  exact ⟨p0, hp0_spec.mono fun ν h => ⟨h.2.1, h.2.2⟩, hq_lim, hval_lim⟩

end Part5

end OMA.P_arxiv_2611_05576_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05576_c2.main :=
  ⟨OMA.P_arxiv_2611_05576_c2.parent_main,
   OMA.P_arxiv_2611_05576_c2.clause1,
   fun ν p hν hp =>
     ⟨OMA.P_arxiv_2611_05576_c2.Part3.H0_global_min hν hp,
      OMA.P_arxiv_2611_05576_c2.Part3.lemma3_4 ν p hν hp,
      fun _ _ hr1m hr1p hr1A hr2m hr2p hr2A hd1 hd2 =>
        OMA.P_arxiv_2611_05576_c2.Lemma35.lemma3_5 hν hp hr1m hr1p hr1A hr2m hr2p hr2A hd1 hd2⟩,
   OMA.P_arxiv_2611_05576_c2.Part4.theorem4_1,
   OMA.P_arxiv_2611_05576_c2.Part4.clause4a,
   OMA.P_arxiv_2611_05576_c2.Part4.clause4b,
   OMA.P_arxiv_2611_05576_c2.Part4.clause4c,
   fun _ _ h => OMA.P_arxiv_2611_05576_c2.Part5.lemma4_3 h,
   ⟨OMA.P_arxiv_2611_05576_c2.Part5.rxFun,
    fun _ hp => OMA.P_arxiv_2611_05576_c2.Part5.rxFun_spec hp.1 hp.2,
    OMA.P_arxiv_2611_05576_c2.Part5.rxFun_tendsto_scaling.1,
    OMA.P_arxiv_2611_05576_c2.Part5.rxFun_tendsto_scaling.2,
    OMA.P_arxiv_2611_05576_c2.Part5.theorem4_4⟩⟩
