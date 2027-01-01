import OMAStatements.S_mo_138395

open scoped BigOperators

/-!
For a nonnegative geometric mass vector m of total mass K, the scaled entropy is
K times the unnormalized entropy of m minus K times the entropy of the one mass K.
Adapted from the proof on main. Minimize over rescalings preserving both endpoint
masses. Above three atoms we can also preserve overlap along a tangent direction,
so strict negative curvature forces a boundary minimum. Drop a zero atom and repeat.
On three atoms, bounded surprisal variance rules out a negative interior minimum
along a line preserving the endpoint masses. The remaining binary case follows
from convexity and slope bounds in log odds.
-/

section BridgeSection

open scoped BigOperators
open Finset

namespace EntropyBridge

noncomputable def entropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

noncomputable def geom (x y a : ℝ) : ℝ :=
  x ^ a * y ^ (1 - a)

lemma q45 (q x y a : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ 1-a) :
    geom (q*x) (q*y) a = q * geom x y a := by
  unfold geom
  rw [Real.mul_rpow hq hx, Real.mul_rpow hq hy]
  have h := Real.rpow_add_of_nonneg hq ha hb
  rw [show a + (1-a) = 1 by ring, Real.rpow_one] at h
  calc
    _ = (q^a * q^(1-a)) * (x^a * y^(1-a)) := by ring
    _ = _ := by rw [← h]

lemma q9 {ι : Type*} [Fintype ι] (m : ι → ℝ) {K : ℝ}
    (hK : K ≠ 0) (hs : ∑ i, m i = K) :
    K^2 * entropy (fun i => m i / K) = K * entropy m - K * Real.negMulLog K := by
  have hn : ∑ i, m i / K = 1 := by rw [← Finset.sum_div, hs, div_self hK]
  have ht : entropy m = K * entropy (fun i => m i / K) + Real.negMulLog K := by
    unfold entropy
    calc
      (∑ i, Real.negMulLog (m i)) =
          ∑ i, ((m i / K) * Real.negMulLog K + K * Real.negMulLog (m i / K)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Real.negMulLog_mul]
        congr 1
        field_simp
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hn, one_mul]
        ring
  rw [ht]
  ring

lemma q36 {ι : Type*} [Fintype ι] (x y : ι → ℝ) {a : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsx : ∑ i, x i = 1)
    (hsy : ∑ i, y i = 1) (ha : 0 ≤ a) (hb : 0 ≤ 1-a) :
    ∑ i, geom (x i) (y i) a ≤ 1 := by
  calc
    _ ≤ (∑ i, (a * x i + (1-a) * y i)) :=
      Finset.sum_le_sum fun i _ =>
        Real.geom_mean_le_arith_mean2_weighted ha hb (hx i) (hy i) (by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsx, hsy]
      ring

noncomputable def affinity {ι : Type*} [Fintype ι] (x y : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i, geom (x i) (y i) a

noncomputable def deficit {ι : Type*} [Fintype ι] (x y : ι → ℝ) (a : ℝ) : ℝ :=
  a * entropy x + (1-a) * entropy y -
    (affinity x y a)^2 * entropy (fun i => geom (x i) (y i) a / affinity x y a)

lemma q16 {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (a : ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 1) (sy : ∑ i, y i = 1) (ha : 0 < a) (hb : 0 < 1-a)
    (hK : affinity x y a = 1) : x = y := by
  classical
  have hle (i : ι) : geom (x i) (y i) a ≤ a * x i + (1-a) * y i :=
    Real.geom_mean_le_arith_mean2_weighted ha.le hb.le (hx i) (hy i) (by ring)
  have hsum : (∑ i, (a * x i + (1-a) * y i)) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sx, sy]
    ring
  funext i
  apply (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos ha hb (hx i) (hy i) (by ring)).mp
  change geom (x i) (y i) a = _
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun j (_ : j ∈ univ) => hle j)
    ⟨i, mem_univ _, lt_of_le_of_ne (hle i) hne⟩
  change affinity x y a < (∑ i, (a * x i + (1-a) * y i)) at hlt
  rw [hK, hsum] at hlt
  exact (lt_irrefl _) hlt

private lemma q38 {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hd (x : ℝ) : HasDerivAt (fun x => Real.sinh x - x) (Real.cosh x - 1) x :=
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hm := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; exact sub_nonneg.mpr (Real.one_le_cosh x))
  simpa only [Real.sinh_zero, sub_zero, sub_nonneg] using hm ht

private lemma q39 (u : ℝ) : 2 * u ^ 2 ≤ (Real.cosh u)^2 := by
  have hh : 2 * (|u| / 2) = |u| := by ring
  have hc := Real.cosh_two_mul (|u| / 2)
  rw [hh, Real.cosh_abs, Real.cosh_sq'] at hc
  have hs := q38 (t := |u| / 2) (by positivity)
  have hs0 : 0 ≤ Real.sinh (|u| / 2) := le_trans (by positivity) hs
  have hs2 := pow_le_pow_left₀ (by positivity : 0 ≤ |u| / 2) hs 2
  have hu : |u|^2 = u^2 := sq_abs u
  have hcosh : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
    nlinarith only [hc, hs2, hu]
  have hp : 0 ≤ 1 + u^2/2 := by positivity
  have hsq := pow_le_pow_left₀ hp hcosh 2
  nlinarith only [hsq, sq_nonneg (u^2/2-1)]

lemma q4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y * (Real.log x - Real.log y)^2 ≤ (x+y)^2 / 2 := by
  rcases hx.eq_or_lt with hx | hx
  · simpa [← hx] using (by positivity : 0 ≤ y^2/2)
  rcases hy.eq_or_lt with hy | hy
  · simpa [← hy] using (by positivity : 0 ≤ x^2/2)
  let u := (Real.log x - Real.log y)/2
  let t := Real.exp u
  have ht : 0 < t := Real.exp_pos _
  have ht2 : t^2 * y = x := by
    rw [pow_two]
    change Real.exp u * Real.exp u * y = x
    rw [← Real.exp_add, show u+u = Real.log x - Real.log y by dsimp [u]; ring,
      Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
    field_simp
  have hcosh : 2 * Real.cosh u = t + 1/t := by
    rw [Real.cosh_eq, Real.exp_neg]
    dsimp [t]
    ring
  have hprod : 4*x*y*(Real.cosh u)^2 = (x+y)^2 := by
    have h : 4 * (Real.cosh u)^2 = (t + 1/t)^2 := by
      nlinarith only [congrArg (fun x : ℝ => x ^ 2) hcosh]
    calc
      _ = x*y*(4*(Real.cosh u)^2) := by ring
      _ = _ := by rw [h, ← ht2]; field_simp
  have hmul := mul_le_mul_of_nonneg_left (q39 u)
    (show 0 ≤ 4*x*y by positivity)
  change 4*x*y*(2*u^2) ≤ 4*x*y*(Real.cosh u)^2 at hmul
  rw [hprod] at hmul
  dsimp [u] at hmul
  nlinarith only [hmul]

/-- The variance of natural-log surprisal is at most one on three atoms. -/
lemma q25 (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : (∑ i, p i) = 1) :
    (∑ i, p i * (-Real.log (p i) - (∑ j, p j * -Real.log (p j)))^2) ≤ 1 := by
  have hp2 : p 2 = 1 - p 0 - p 1 := by
    rw [Fin.sum_univ_three] at h1
    linarith only [h1]
  have hvar :
      (∑ i, p i * (-Real.log (p i) - (∑ j, p j * -Real.log (p j)))^2) =
        p 0 * p 1 * (Real.log (p 0)-Real.log (p 1))^2 +
        p 0 * p 2 * (Real.log (p 0)-Real.log (p 2))^2 +
        p 1 * p 2 * (Real.log (p 1)-Real.log (p 2))^2 := by
    simp only [Fin.sum_univ_three]
    generalize Real.log (p 0) = l₀
    generalize Real.log (p 1) = l₁
    generalize Real.log (p 2) = l₂
    rw [hp2]
    ring
  have hineq : (p 0+p 1)^2/2 + (p 0+p 2)^2/2 + (p 1+p 2)^2/2 ≤ 1 := by
    rw [Fin.sum_univ_three] at h1
    have hp01 : 0 ≤ p 0 * p 1 := mul_nonneg (hp 0) (hp 1)
    have hp02 : 0 ≤ p 0 * p 2 := mul_nonneg (hp 0) (hp 2)
    have hp12 : 0 ≤ p 1 * p 2 := mul_nonneg (hp 1) (hp 2)
    have hs := congrArg (fun t : ℝ => t^2) h1
    nlinarith only [hs, hp01, hp02, hp12]
  rw [hvar]
  linarith only [hineq, q4 (hp 0) (hp 1),
    q4 (hp 0) (hp 2), q4 (hp 1) (hp 2)]

end EntropyBridge

end BridgeSection

section LogOddsSection

namespace EntropyBridge

open Real Set

noncomputable def oddsEntropy (u : ℝ) : ℝ :=
  (1 + exp u) * log (1 + exp (-u)) + (1 + exp (-u)) * log (1 + exp u)

noncomputable def oddsEnergy (u : ℝ) : ℝ :=
  log (1 + exp u) + log (1 + exp (-u))

noncomputable def oddsEntropySlope (u : ℝ) : ℝ :=
  exp u * log (1 + exp (-u)) - exp (-u) * log (1 + exp u)

private lemma q11 {t : ℝ} (ht : 0 ≤ t) : t / (1+t) ≤ log (1+t) := by
  have h := one_sub_inv_le_log_of_pos (show 0 < 1 + t by positivity)
  convert h using 1
  field_simp
  ring

private lemma q27 (u : ℝ) :
    HasDerivAt (fun u => exp (-u)) (-exp (-u)) u := by
  convert (hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg using 1 <;>
    first | rfl | simp

private lemma q26 (u : ℝ) :
    HasDerivAt (fun u => log (1 + exp u)) (exp u / (1 + exp u)) u :=
  ((hasDerivAt_exp u).const_add 1).log (by positivity)

private lemma q12 (u : ℝ) :
    HasDerivAt (fun u => log (1 + exp (-u))) (-exp (-u) / (1 + exp (-u))) u :=
  ((q27 u).const_add 1).log (by positivity)

private lemma q49 (u : ℝ) : exp u * exp (-u) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

lemma q35 (u : ℝ) : oddsEntropy (-u) = oddsEntropy u := by
  simp [oddsEntropy, add_comm]

lemma q55 (u : ℝ) : oddsEnergy (-u) = oddsEnergy u := by
  simp [oddsEnergy, add_comm]

lemma q2 (u : ℝ) : HasDerivAt oddsEntropy (oddsEntropySlope u) u := by
  have h := (((hasDerivAt_exp u).const_add 1).mul (q12 u)).add
    (((q27 u).const_add 1).mul (q26 u))
  convert h using 1 <;> try rfl
  unfold oddsEntropySlope
  have hpos : 0 < exp u := exp_pos _
  rw [exp_neg]
  field_simp
  ring

lemma q13 (u : ℝ) :
    HasDerivAt oddsEntropySlope
      (exp u * log (1 + exp (-u)) + exp (-u) * log (1 + exp u) - 1) u := by
  have h := ((hasDerivAt_exp u).mul (q12 u)).sub
    ((q27 u).mul (q26 u))
  convert h using 1 <;> try rfl
  have hpos : 0 < exp u := exp_pos _
  rw [exp_neg]
  field_simp
  ring

lemma q1 (u : ℝ) :
    HasDerivAt oddsEnergy ((exp u - 1) / (exp u + 1)) u := by
  have h := (q26 u).add (q12 u)
  convert h using 1 <;> try rfl
  have hpos : 0 < exp u := exp_pos _
  rw [exp_neg]
  field_simp
  ring

lemma q24 : ConvexOn ℝ univ oddsEntropy := by
  have hderiv : deriv oddsEntropy = oddsEntropySlope :=
    funext fun u => (q2 u).deriv
  apply convexOn_of_deriv2_nonneg' convex_univ
  · exact fun u _ => (q2 u).differentiableAt.differentiableWithinAt
  · rw [hderiv]
    exact fun u _ => (q13 u).differentiableAt.differentiableWithinAt
  · intro u _
    change 0 ≤ deriv (deriv oddsEntropy) u
    rw [hderiv, (q13 u).deriv]
    have h₀ := mul_le_mul_of_nonneg_left (q11 (exp_nonneg (-u))) (exp_nonneg u)
    have h₁ := mul_le_mul_of_nonneg_left (q11 (exp_nonneg u)) (exp_nonneg (-u))
    rw [← mul_div_assoc, q49] at h₀
    rw [← mul_div_assoc, mul_comm (exp (-u)) (exp u), q49] at h₁
    have hs : 1/(1+exp (-u)) + 1/(1+exp u) = 1 := by
      have hpos : 0 < exp u := exp_pos _
      rw [exp_neg]
      field_simp
      ring
    linarith only [h₀, h₁, hs]

lemma q42 (u : ℝ) : 2 ≤ oddsEntropy u := by
  have h₀ := q24.2 (mem_univ u) (mem_univ (-u))
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  simp only [smul_eq_mul, q35, show (1/2 : ℝ)*u + (1/2 : ℝ)*(-u) = 0 by ring] at h₀
  have h₁ := q11 (show (0:ℝ) ≤ 1 by norm_num)
  norm_num [oddsEntropy] at h₀ h₁
  unfold oddsEntropy
  linarith only [h₀, h₁]

private lemma q46 (r : ℝ) (hr : 1 ≤ r) :
    r * log (1 + r⁻¹) - r⁻¹ * log (1 + r) ≤ (r-1)/(r+1) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let F (t : ℝ) := t*((r-1)/(r+1)) - r*log (1+t/r) + r⁻¹*log (1+r*t)
  have hF (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt F (r*(r-1)*(1-t)^2 / ((r+1)*(r+t)*(1+r*t))) t := by
    have hleft := ((hasDerivAt_id t).div_const r).const_add 1
    have hright := ((hasDerivAt_id t).const_mul r).const_add 1
    have h₀ : 0 < 1+t/r := by positivity
    have h₁ : 0 < 1+r*t := by positivity
    have h := (((hasDerivAt_id t).mul_const ((r-1)/(r+1))).sub
      ((hleft.log h₀.ne').const_mul r)).add ((hright.log h₁.ne').const_mul r⁻¹)
    convert h using 1 <;> try rfl
    have h₂ : 0 < r+t := by positivity
    change _ = 1*((r-1)/(r+1)) - r*(1/r/(1+t/r)) + r⁻¹*(r*1/(1+r*t))
    have htR : 1+t/r=(r+t)/r := by field_simp
    rw [htR]
    field_simp [hr0.ne', h₂.ne', h₁.ne']
    ring
  have hmono : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Ici (0:ℝ) := interior_subset ht
      exact (hF t ht').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := @interior_subset ℝ _ (Ici 0) t ht
      rw [(hF t ht').deriv]
      exact div_nonneg (by have := sub_nonneg.mpr hr; positivity) (by positivity)
  have h := hmono (show (0:ℝ) ∈ Ici 0 by simp) (show (1:ℝ) ∈ Ici 0 by simp) zero_le_one
  simp [F, one_div] at h
  linarith only [h]

lemma q51 : MonotoneOn oddsEnergy (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun u _ => (q1 u).continuousAt.continuousWithinAt
  · exact fun u _ => (q1 u).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : u ∈ Ici (0:ℝ) := interior_subset hu
    rw [(q1 u).deriv]
    exact div_nonneg (sub_nonneg.mpr (by simpa using exp_le_exp.mpr hu')) (by positivity)

lemma q22 : MonotoneOn (fun u => oddsEnergy u - oddsEntropy u) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun u _ => ((q1 u).sub (q2 u)).continuousAt.continuousWithinAt
  · exact fun u _ => ((q1 u).sub (q2 u)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : u ∈ Ici (0:ℝ) := interior_subset hu
    change 0 ≤ deriv (oddsEnergy - oddsEntropy) u
    rw [((q1 u).sub (q2 u)).deriv]
    apply sub_nonneg.mpr
    have hr : 1 ≤ exp u := by simpa using exp_le_exp.mpr hu'
    simpa only [oddsEntropySlope, exp_neg] using q46 _ hr

lemma q56 (u : ℝ) : oddsEnergy |u| = oddsEnergy u := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, q55]

lemma q50 (u : ℝ) : oddsEntropy |u| = oddsEntropy u := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, q35]

lemma q17 {u v : ℝ} (huv : |u| ≤ |v|) :
    oddsEnergy u ≤ oddsEnergy v ∧
      oddsEntropy v ≤ oddsEntropy u + (oddsEnergy v - oddsEnergy u) := by
  have h₀ := q51 (abs_nonneg u) (abs_nonneg v) huv
  have h₁ := q22 (abs_nonneg u) (abs_nonneg v) huv
  simp only [q56, q50] at h₀ h₁
  exact ⟨h₀, by linarith only [h₁]⟩

end EntropyBridge

end LogOddsSection

section WeightSection

namespace EntropyBridge

open Real Set

private lemma q31 {x : ℝ} (hx : 0 ≤ x) : x ≤ sinh x := by
  have hd (x : ℝ) : HasDerivAt (fun x => sinh x - x) (cosh x - 1) x :=
    (hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hm := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; exact sub_nonneg.mpr (one_le_cosh x))
  simpa only [sinh_zero, sub_zero, sub_nonneg] using hm hx

private lemma q29 {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  let f (t : ℝ) := t * cosh t - sinh t
  have hd (t : ℝ) : HasDerivAt f (t * sinh t) t := by
    have h := ((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
    convert h using 1 <;> try rfl
    simp
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := @interior_subset ℝ _ (Ici 0) t ht
      rw [(hd t).deriv]
      exact mul_nonneg ht' (ht'.trans (q31 ht'))
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simpa [f, sub_nonneg] using h

private lemma q57 : MonotoneOn (fun t : ℝ => sinh t / t) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => sinh t / t) ((cosh t*t - sinh t)/t^2) t := by
    convert (hasDerivAt_sinh t).div (hasDerivAt_id t) ht.ne' using 1 <;> first | rfl | simp
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 < t := @interior_subset ℝ _ (Ioi 0) t ht
    rw [(hd t ht').deriv, mul_comm (cosh t)]
    exact div_nonneg (sub_nonneg.mpr (q29 ht'.le)) (by positivity)

private lemma q21 (x : ℝ) : exp (2*x) - 1 = 2 * exp x * sinh x := by
  rw [show 2*x=x+x by ring, exp_add, sinh_eq, exp_neg]
  have hx := (exp_pos x).ne'
  field_simp

private lemma q19 (x : ℝ) : 1 - exp (-(2*x)) = 2 * exp (-x) * sinh x := by
  have h := q21 (-x)
  rw [sinh_neg, show 2 * (-x) = -(2*x) by ring] at h
  linarith only [h]

private lemma q37 {a b ℓ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hℓ : 0 < ℓ) :
    b * (1 - exp (-a*ℓ)) * (1 + ℓ/2) ≤ a * (exp (b*ℓ)-1) := by
  let x := ℓ/2
  have hx : 0 < x := by dsimp [x]; positivity
  have hp : 0 < b*x := mul_pos hb hx
  have hq : 0 < a*x := mul_pos ha hx
  have haq : a*x ≤ x := by
    calc
      a*x ≤ (a+b)*x := by gcongr; linarith
      _ = x := by rw [hab, one_mul]
  have hmono := q57 hq hx haq
  have hq' : sinh (a*x) * x ≤ sinh x * (a*x) := (div_le_div_iff₀ hq hx).mp hmono
  have hp' : b*x ≤ sinh (b*x) := q31 hp.le
  have hsx : 0 ≤ sinh x := hx.le.trans (q31 hx.le)
  have hprod : b * sinh (a*x) * x ≤ a * sinh (b*x) * sinh x := by
    calc
      _ = b * (sinh (a*x) * x) := by ring
      _ ≤ b * (sinh x * (a*x)) := mul_le_mul_of_nonneg_left hq' hb.le
      _ = a * (b*x) * sinh x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' ha.le) hsx
  have heq : exp (b*x) * exp (-x) = exp (-(a*x)) := by
    rw [← exp_add]
    congr 1
    linear_combination x * hab
  have heL : exp (b*ℓ) - 1 = 2 * exp (b*x) * sinh (b*x) := by
    rw [← q21]
    congr 2
    dsimp [x]
    ring
  have heR : 1 - exp (-a*ℓ) = 2 * exp (-(a*x)) * sinh (a*x) := by
    rw [← q19]
    congr 2
    dsimp [x]
    ring
  have heX : 1 - exp (-ℓ) = 2 * exp (-x) * sinh x := by
    rw [← q19]
    congr 2
    dsimp [x]
    ring
  have hcross :
      b*(1-exp (-a*ℓ))*ℓ ≤ a*(exp (b*ℓ)-1)*(1-exp (-ℓ)) := by
    rw [heR, heL, heX]
    rw [show ℓ=2*x by dsimp [x]; ring]
    calc
      _ = (4*exp (-(a*x))) * (b*sinh (a*x)*x) := by ring
      _ ≤ (4*exp (-(a*x))) * (a*sinh (b*x)*sinh x) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by rw [← heq]; ring
  have hden : 0 < 1-exp (-ℓ) := by
    have := exp_lt_exp.mpr (show -ℓ < 0 by linarith)
    simpa using sub_pos.mpr (show exp (-ℓ) < 1 by simpa using this)
  have htanh : (1+x)*sinh x ≤ x*exp x := by
    have hh := q29 hx.le
    rw [← cosh_add_sinh]
    nlinarith only [hh]
  have hden' : (1+ℓ/2)*(1-exp (-ℓ)) ≤ ℓ := by
    change (1+x)*(1-exp (-ℓ)) ≤ ℓ
    rw [heX, show ℓ=2*x by dsimp [x]; ring]
    calc
      _ = (2*exp (-x))*((1+x)*sinh x) := by ring
      _ ≤ (2*exp (-x))*(x*exp x) := mul_le_mul_of_nonneg_left htanh (by positivity)
      _ = _ := by
        have hh : exp (-x)*exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        calc
          _ = 2*x*(exp (-x)*exp x) := by ring
          _ = _ := by rw [hh, mul_one]
  have hA : 0 ≤ b*(1-exp (-a*ℓ)) := by
    have h : exp (-a*ℓ) ≤ 1 := by
      simpa using exp_le_exp.mpr (show -a*ℓ ≤ 0 by nlinarith only [mul_pos ha hℓ])
    exact mul_nonneg hb.le (sub_nonneg.mpr h)
  apply le_of_mul_le_mul_right _ hden
  calc
    _ = (b*(1-exp (-a*ℓ)))*((1+ℓ/2)*(1-exp (-ℓ))) := by ring
    _ ≤ b*(1-exp (-a*ℓ))*ℓ := mul_le_mul_of_nonneg_left hden' hA
    _ ≤ _ := hcross

lemma q30 {a b ℓ g₀ g₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hℓ : 0 ≤ ℓ) (hg₀ : 2 ≤ g₀) (hg₁ : g₁ ≤ g₀+ℓ) :
    a*g₀ + b*g₁ ≤ a*exp (b*ℓ)*g₀ + b*exp (-a*ℓ)*g₁ := by
  rcases hℓ.eq_or_lt with h | h
  · rw [← h]
    simp
  have hg₀' : 0 ≤ g₀ := by linarith only [hg₀]
  have hb' : 0 ≤ b*(1-exp (-a*ℓ)) := by
    have hh : exp (-a*ℓ) ≤ 1 := by
      simpa using exp_le_exp.mpr (show -a*ℓ ≤ 0 by nlinarith only [mul_pos ha h])
    exact mul_nonneg hb.le (sub_nonneg.mpr hh)
  have hgg : g₁ ≤ (1+ℓ/2)*g₀ := by
    nlinarith only [hg₁, mul_nonneg h.le (sub_nonneg.mpr hg₀)]
  have h₁ := mul_le_mul_of_nonneg_left hgg hb'
  have h₂ := mul_le_mul_of_nonneg_right (q37 ha hb hab h) hg₀'
  linarith only [h₁, h₂]

end EntropyBridge

end WeightSection

section BinarySection

namespace EntropyBridge

open Real Set

private lemma q20 {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (huv : |u| ≤ |v|) :
    exp (-(a*oddsEnergy u+b*oddsEnergy v)) * oddsEntropy (a*u+b*v) ≤
      a*(exp (-oddsEnergy u)*oddsEntropy u) + b*(exp (-oddsEnergy v)*oddsEntropy v) := by
  let ℓ := oddsEnergy v - oddsEnergy u
  obtain ⟨hAB, hG⟩ := q17 huv
  have hbound := q30 ha hb hab (show 0 ≤ ℓ from sub_nonneg.mpr hAB)
    (q42 u) hG
  have hconv := q24.2 (mem_univ u) (mem_univ v) ha.le hb.le hab
  simp only [smul_eq_mul] at hconv
  let s := exp (-(a*oddsEnergy u+b*oddsEnergy v))
  have hs : 0 ≤ s := (exp_pos _).le
  have hu : s*exp (b*ℓ) = exp (-oddsEnergy u) := by
    unfold s
    rw [← exp_add]
    congr 1
    dsimp [ℓ]
    linear_combination -(oddsEnergy u) * hab
  have hv : s*exp (-a*ℓ) = exp (-oddsEnergy v) := by
    unfold s
    rw [← exp_add]
    congr 1
    dsimp [ℓ]
    linear_combination -(oddsEnergy v) * hab
  change s * oddsEntropy (a*u+b*v) ≤ _
  calc
    _ ≤ s*(a*oddsEntropy u+b*oddsEntropy v) := mul_le_mul_of_nonneg_left hconv hs
    _ ≤ s*(a*exp (b*ℓ)*oddsEntropy u+b*exp (-a*ℓ)*oddsEntropy v) :=
      mul_le_mul_of_nonneg_left hbound hs
    _ = a*((s*exp (b*ℓ))*oddsEntropy u)+b*((s*exp (-a*ℓ))*oddsEntropy v) := by ring
    _ = _ := by rw [hu,hv]

lemma q58 {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    exp (-(a*oddsEnergy u+b*oddsEnergy v)) * oddsEntropy (a*u+b*v) ≤
      a*(exp (-oddsEnergy u)*oddsEntropy u) + b*(exp (-oddsEnergy v)*oddsEntropy v) := by
  rcases le_total |u| |v| with h | h
  · exact q20 ha hb hab h
  · rw [add_comm (a*oddsEnergy u), add_comm (a*u), add_comm (a * _)]
    exact q20 hb ha (by linarith only [hab]) h

private lemma q6 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x+y=1) :
    exp (-oddsEnergy (log x-log y)) = x*y ∧
      x*y*oddsEntropy (log x-log y) = negMulLog x + negMulLog y := by
  have h₀ : exp (log x-log y) = x/y := by rw [exp_sub, exp_log hx, exp_log hy]
  have h₁ : exp (-(log x-log y)) = y/x := by
    rw [neg_sub, exp_sub, exp_log hx, exp_log hy]
  have h₂ : 1 + x/y = 1/y := by
    field_simp
    linarith only [hxy]
  have h₃ : 1 + y/x = 1/x := by
    field_simp
    linarith only [hxy]
  constructor
  · rw [oddsEnergy,h₀,h₁,h₂,h₃,one_div,one_div,log_inv,log_inv,
      neg_add, neg_neg, neg_neg, exp_add, exp_log hy, exp_log hx, mul_comm]
  · rw [oddsEntropy,h₀,h₁,h₂,h₃,one_div,one_div,log_inv,log_inv]
    simp only [negMulLog_def]
    field_simp

lemma q3 {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : (∑ i,x i) = 1) : 0 ≤ entropy x := by
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg (hx i)
  rw [← hs]
  exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)

theorem q41 (x y : Fin 2 → ℝ) (a : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : (∑ i,x i) = 1) (sy : (∑ i,y i) = 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hK : 0 < affinity x y a) :
    0 ≤ deficit x y a := by
  by_cases ha0 : a=0
  · subst a
    simp [deficit, affinity, geom, sy]
  by_cases ha1 : a=1
  · subst a
    simp [deficit, affinity, geom, sx]
  have ha0' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb : 0 < 1-a := sub_pos.mpr (lt_of_le_of_ne ha' ha1)
  let m (i : Fin 2) := geom (x i) (y i) a
  let K := affinity x y a
  let z (i : Fin 2) := m i / K
  have hm0 (i : Fin 2) : 0 ≤ m i :=
    mul_nonneg (rpow_nonneg (hx i) _) (rpow_nonneg (hy i) _)
  have hm_eq : m 0 + m 1 = K := by simp [K, affinity, Fin.sum_univ_two, m]
  have hpos : 0 < K := hK
  by_cases hp : ∀ i, 0 < x i ∧ 0 < y i
  · have hm (i : Fin 2) : 0 < m i :=
      mul_pos (rpow_pos_of_pos (hp i).1 _) (rpow_pos_of_pos (hp i).2 _)
    have hz (i : Fin 2) : 0 < z i := div_pos (hm i) hpos
    have hzx : z 0 + z 1 = 1 := by
      dsimp [z]
      rw [← add_div, hm_eq, div_self hpos.ne']
    let u := log (x 0)-log (x 1)
    let v := log (y 0)-log (y 1)
    let w := log (z 0)-log (z 1)
    have hrepX := q6 (hp 0).1 (hp 1).1 (by simpa [Fin.sum_univ_two] using sx)
    have hrepY := q6 (hp 0).2 (hp 1).2 (by simpa [Fin.sum_univ_two] using sy)
    have hrepZ := q6 (hz 0) (hz 1) hzx
    have hentX : exp (-oddsEnergy u)*oddsEntropy u = entropy x := by
      rw [show exp (-oddsEnergy u)=x 0*x 1 from hrepX.1]
      simpa [entropy, Fin.sum_univ_two] using hrepX.2
    have hentY : exp (-oddsEnergy v)*oddsEntropy v = entropy y := by
      rw [show exp (-oddsEnergy v)=y 0*y 1 from hrepY.1]
      simpa [entropy, Fin.sum_univ_two] using hrepY.2
    have hentZ : z 0*z 1*oddsEntropy w = entropy z := by
      simpa [entropy, Fin.sum_univ_two] using hrepZ.2
    have hw : w = a*u+(1-a)*v := by
      have hlog (i : Fin 2) : log (z i) = a*log (x i)+(1-a)*log (y i)-log K := by
        change log (m i / K) = _
        rw [log_div (hm i).ne' hpos.ne']
        unfold m geom
        rw [log_mul (rpow_pos_of_pos (hp i).1 _).ne' (rpow_pos_of_pos (hp i).2 _).ne',
          log_rpow (hp i).1, log_rpow (hp i).2]
      dsimp [w, u, v]
      rw [hlog 0, hlog 1]
      ring
    have hmprod : m 0*m 1 = (x 0*x 1)^a * (y 0*y 1)^(1-a) := by
      unfold m geom
      rw [mul_rpow (hx 0) (hx 1), mul_rpow (hy 0) (hy 1)]
      ring
    have hpexp : exp (-(a*oddsEnergy u+(1-a)*oddsEnergy v)) = m 0*m 1 := by
      rw [hmprod, ← (show exp (-oddsEnergy u)=x 0*x 1 from hrepX.1),
        ← (show exp (-oddsEnergy v)=y 0*y 1 from hrepY.1),
        ← exp_mul, ← exp_mul, ← exp_add]
      congr 1
      ring
    have hscaled : K^2 * entropy z = (m 0*m 1) * oddsEntropy w := by
      rw [← hentZ]
      dsimp [z]
      field_simp
    have hI := q58 ha0' hb (by ring : a+(1-a)=1) (u := u) (v := v)
    rw [hentX, hentY, hpexp, ← hw, ← hscaled] at hI
    exact sub_nonneg.mpr hI
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    have hz0 : m i = 0 := by
      by_cases hz : x i = 0
      · simp [m, geom, hz, Real.zero_rpow ha0'.ne']
      · have hzi : y i = 0 := by
          have ht : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hz)
          exact le_antisymm (hi ht) (hy i)
        simp [m, geom, hzi, Real.zero_rpow hb.ne']
    have hZ : entropy z = 0 := by
      fin_cases i
      · change m 0 = 0 at hz0
        have hm1 : m 1 = K := by simpa [hz0] using hm_eq
        simp [entropy, Fin.sum_univ_two, z, hz0, hm1, hpos.ne']
      · change m 1 = 0 at hz0
        have hm1 : m 0 = K := by simpa [hz0] using hm_eq
        simp [entropy, Fin.sum_univ_two, z, hz0, hm1, hpos.ne']
    change 0 ≤ a * entropy x + (1-a) * entropy y - K^2 * entropy z
    rw [hZ, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg ha (q3 x hx sx))
      (mul_nonneg hb.le (q3 y hy sy))

end EntropyBridge

end BinarySection

section CurvatureSection

open scoped BigOperators Topology
open Filter Real

namespace EntropyBridge

noncomputable def scaleLine {ι : Type*} (p d : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (1+t*d i)*p i

@[simp] lemma scaleLine_zero {ι : Type*} (p d : ι → ℝ) : scaleLine p d 0 = p := by
  ext i
  simp [scaleLine]

lemma q23 {ι : Type*} [Fintype ι] (p d : ι → ℝ) (t : ℝ) :
    (∑ i, scaleLine p d t i) = (∑ i,p i) + t*(∑ i,d i*p i) := by
  simp only [scaleLine, add_mul, one_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private lemma q10 (r k t : ℝ) :
    HasDerivAt (fun t => r+t*k) k t := by
  convert ((hasDerivAt_id t).mul_const k).const_add r using 1 <;> first | rfl | simp

private lemma q34 {ι : Type*} (p d : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun t => scaleLine p d t i) (d i*p i) t :=
  (q10 1 (d i) t).mul_const (p i)

private lemma q7 {f : ℝ → ℝ} {t s : ℝ} (hf : HasDerivAt f s t)
    (h0 : f t ≠ 0) :
    HasDerivAt (fun t => negMulLog (f t)) (s*(-log (f t)-1)) t := by
  convert (hasDerivAt_negMulLog h0).comp t hf using 1 <;>
    first | rfl | ring

private noncomputable def lineSlope {ι : Type*} [Fintype ι]
    (p d : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, d i*p i*(-log (scaleLine p d t i)-1)

private lemma q5 {ι : Type*} [Fintype ι] (p d : ι → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 < 1+t*d i) :
    HasDerivAt (fun t => entropy (scaleLine p d t)) (lineSlope p d t) t := by
  apply HasDerivAt.fun_sum
  intro i _
  rcases (hp i).eq_or_lt with h | h
  · simp [scaleLine, ← h, hasDerivAt_const]
  · exact q7 (q34 p d t i) (mul_pos (ht i) h).ne'

private lemma q18 {ι : Type*} [Fintype ι] (p d : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    HasDerivAt (lineSlope p d) (-(∑ i,p i*(d i)^2)) 0 := by
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  rcases (hp i).eq_or_lt with h | h
  · simp [← h, hasDerivAt_const]
  · have hpos : 0 < scaleLine p d 0 i := by simpa using h
    have hd := ((((q34 p d 0 i).log hpos.ne').neg).sub_const 1).const_mul
      (d i*p i)
    convert hd using 1 <;> try rfl
    rw [scaleLine_zero]
    field_simp

noncomputable def lineMass {ι : Type*} [Fintype ι] (m d : ι → ℝ) (t : ℝ) : ℝ :=
  (∑ i,m i) + t*(∑ i,d i*m i)

@[simp] lemma lineMass_zero {ι : Type*} [Fintype ι] (m d : ι → ℝ) :
    lineMass m d 0 = ∑ i,m i := by simp [lineMass]

noncomputable def lineDeficit {ι : Type*} [Fintype ι] (x y m d : ι → ℝ) (a t : ℝ) : ℝ :=
  a*entropy (scaleLine x d t)+(1-a)*entropy (scaleLine y d t) -
    lineMass m d t * entropy (scaleLine m d t) + lineMass m d t * negMulLog (lineMass m d t)

private noncomputable def lineDeficitSlope {ι : Type*} [Fintype ι]
    (x y m d : ι → ℝ) (a t : ℝ) : ℝ :=
  let k := ∑ i,d i*m i
  let K := lineMass m d t
  a*lineSlope x d t+(1-a)*lineSlope y d t -
    (k*entropy (scaleLine m d t)+K*lineSlope m d t) +
    (k*negMulLog K+K*(k*(-log K-1)))

private lemma q44 {ι : Type*} [Fintype ι]
    (x y m d : ι → ℝ) (a t : ℝ)
    (hx : ∀ i,0 ≤ x i) (hy : ∀ i,0 ≤ y i) (hm : ∀ i,0 ≤ m i)
    (ht : ∀ i,0 < 1+t*d i) (hK : 0 < lineMass m d t) :
    HasDerivAt (lineDeficit x y m d a) (lineDeficitSlope x y m d a t) t := by
  have hK' : HasDerivAt (lineMass m d) (∑ i,d i*m i) t := q10 _ _ _
  have hh := q7 hK' hK.ne'
  have h := (((q5 x d t hx ht).const_mul a).add
    ((q5 y d t hy ht).const_mul (1-a))).sub
      (hK'.mul (q5 m d t hm ht)) |>.add (hK'.mul hh)
  exact h

private lemma q33 {ι : Type*} [Fintype ι]
    (x y m d : ι → ℝ) (a : ℝ)
    (hx : ∀ i,0 ≤ x i) (hy : ∀ i,0 ≤ y i) (hm : ∀ i,0 ≤ m i)
    {K : ℝ} (hK : 0 < K) (hs : (∑ i,m i) = K) :
    let k := ∑ i,d i*m i
    HasDerivAt (lineDeficitSlope x y m d a)
      (-(a*(∑ i,x i*(d i)^2)+(1-a)*(∑ i,y i*(d i)^2)-K*(∑ i,m i*(d i)^2)) -
        2*k*lineSlope m d 0 + 2*k^2*(-log K-1) - k^2) 0 := by
  have hK0 : lineMass m d 0 = K := by simpa using hs
  have hK' : HasDerivAt (lineMass m d) (∑ i,d i*m i) 0 := q10 _ _ _
  have hk0 : lineMass m d 0 ≠ 0 := hK0 ▸ hK.ne'
  have hh := q7 hK' hk0
  have hh' := (((hK'.log hk0).neg).sub_const 1).const_mul (∑ i,d i*m i)
  have h := (((q18 x d hx).const_mul a).add
    ((q18 y d hy).const_mul (1-a))).sub
      (((q5 m d 0 hm (by simp)).const_mul (∑ i,d i*m i)).add
        (hK'.mul (q18 m d hm))) |>.add
      ((hh.const_mul (∑ i,d i*m i)).add (hK'.mul hh'))
  dsimp only
  convert h using 1 <;> try rfl
  simp only [Pi.neg_apply, hK0]
  field_simp [hK.ne']
  ring

lemma q32 {ι : Type*} [Fintype ι]
    (x y m d : ι → ℝ) (a : ℝ) : Continuous (lineDeficit x y m d a) := by
  unfold lineDeficit lineMass entropy scaleLine
  fun_prop

lemma q43 {ι : Type*} [Fintype ι] (x y m d : ι → ℝ) (a : ℝ)
    (hx : ∀ i,0 ≤ x i) (hy : ∀ i,0 ≤ y i) (hm : ∀ i,0 ≤ m i)
    {K : ℝ} (hK : 0 < K) (hs : (∑ i,m i) = K) :
    let k := ∑ i,d i*m i
    deriv (deriv (lineDeficit x y m d a)) 0 =
      -(∑ i,(a*x i+(1-a)*y i-K*m i)*(d i)^2) -
        2*k*(∑ i,m i*d i*(-log (m i/K))) - k^2 := by
  have hzero : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuousAt_const
  have hqt : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1+t*d i := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun t : ℝ => 1+t*d i) 0 :=
      (q10 1 (d i) 0).continuousAt
    exact hzero.eventually_lt hc (by simp)
  have hKt : ∀ᶠ t : ℝ in 𝓝 0, 0 < lineMass m d t := by
    have hc : ContinuousAt (lineMass m d) 0 := (q10 _ _ _).continuousAt
    exact hzero.eventually_lt hc (by simpa [hs] using hK)
  have heq : deriv (lineDeficit x y m d a) =ᶠ[𝓝 0] lineDeficitSlope x y m d a := by
    filter_upwards [hqt, hKt] with t hqt hKt
    exact (q44 x y m d a t hx hy hm hqt hKt).deriv
  let k := ∑ i,d i*m i
  have hslope : lineSlope m d 0 = (∑ i,m i*d i*(-log (m i/K))) + k*(-log K-1) := by
    unfold lineSlope
    rw [scaleLine_zero]
    dsimp [k]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases (hm i).eq_or_lt with h | h
    · simp [← h]
    · rw [log_div h.ne' hK.ne']
      ring
  have hcoeff :
      (∑ i,(a*x i+(1-a)*y i-K*m i)*(d i)^2) =
        a*(∑ i,x i*(d i)^2)+(1-a)*(∑ i,y i*(d i)^2)-K*(∑ i,m i*(d i)^2) := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_assoc, Finset.mul_sum]
  change deriv (deriv (lineDeficit x y m d a)) 0 = _
  rw [heq.deriv_eq, (q33 x y m d a hx hy hm hK hs).deriv, hslope,
    hcoeff]
  change _ - 2*k*(_+k*_) + 2*k^2*_ - k^2 = _ - 2*k*_ - k^2
  ring

end EntropyBridge

end CurvatureSection

section CurvatureSignSection

open scoped BigOperators
open Real Finset

namespace EntropyBridge

private lemma q48 {ι : Type*} [Fintype ι] (w u v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i,w i*u i*v i)^2 ≤ (∑ i,w i*(u i)^2)*(∑ i,w i*(v i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => sqrt (w i)*u i) (fun i => sqrt (w i)*v i)
  have hL (i : ι) : (sqrt (w i)*u i)*(sqrt (w i)*v i) = w i*u i*v i := by
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (hw i)]
    ring
  have hR (z : ι → ℝ) (i : ι) : (sqrt (w i)*z i)^2 = w i*(z i)^2 := by
    rw [mul_pow, sq_sqrt (hw i)]
  simpa only [hL, hR] using h

private lemma q47 {K A B k V : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hk : k^2 ≤ (1-K)*A) (hV : V^2 ≤ K*B)
    (hpos : 0 < A+(1-K)*B) :
    -(A+(1-K)*B) < 2*k*V := by
  let C := (1+K)/2
  let D := A+(1-K)*B
  have hcd : 0 ≤ C*D := mul_nonneg (by dsimp [C]; positivity) hpos.le
  have hkV := mul_le_mul hk hV (sq_nonneg V) (by positivity : 0 ≤ (1-K)*A)
  have hD2 : 4*(1-K)*A*B ≤ D^2 := by
    dsimp [D]
    nlinarith only [sq_nonneg (A-(1-K)*B)]
  have hC : K ≤ C^2 := by
    dsimp [C]
    nlinarith only [sq_nonneg (1-K)]
  have hbound : (2*k*V)^2 ≤ (C*D)^2 := calc
    _ ≤ K*(4*(1-K)*A*B) := by nlinarith only [hkV]
    _ ≤ K*D^2 := mul_le_mul_of_nonneg_left hD2 hK0
    _ ≤ C^2*D^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg D)
    _ = _ := by ring
  have habs : |2*k*V| ≤ C*D := by
    apply (sq_le_sq₀ (abs_nonneg _) hcd).mp
    rwa [sq_abs]
  have hsmall : C*D < D := by
    have hC1 : C < 1 := by dsimp [C]; linarith only [hK1]
    simpa using mul_lt_mul_of_pos_right hC1 hpos
  change -D < 2*k*V
  linarith only [neg_abs_le (2*k*V), habs, hsmall]

lemma q15 {n : ℕ} (x y m d : Fin n → ℝ) (a : ℝ)
    (hx : ∀ i,0 ≤ x i) (hy : ∀ i,0 ≤ y i) (hm : ∀ i,0 ≤ m i)
    (hxy : ∀ i,0 < x i+y i)
    (sx : (∑ i,x i)=1) (sy : (∑ i,y i)=1)
    (ha : 0 < a) (hb : 0 < 1-a)
    (hamgm : ∀ i, m i ≤ a*x i+(1-a)*y i)
    (hdx : (∑ i,d i*x i)=0) (hdy : (∑ i,d i*y i)=0) (hd : ∃ i,d i ≠ 0)
    (hdim : n = 3 ∨ (∑ i,d i*m i)=0)
    {K : ℝ} (hK : 0 < K) (hK1 : K < 1) (hKsum : (∑ i,m i)=K) :
    deriv (deriv (lineDeficit x y m d a)) 0 < 0 := by
  let δ (i : Fin n) := a*x i+(1-a)*y i-m i
  let p (i : Fin n) := m i/K
  let L (i : Fin n) := -log (p i)
  let H := ∑ i,p i*L i
  let A := ∑ i,δ i*(d i)^2
  let B := ∑ i,m i*(d i)^2
  let k := ∑ i,d i*m i
  let V := ∑ i,m i*d i*(L i-H)
  have hδ (i : Fin n) : 0 ≤ δ i := sub_nonneg.mpr (hamgm i)
  have hp (i : Fin n) : 0 ≤ p i := div_nonneg (hm i) hK.le
  have hpM (i : Fin n) : m i = K*p i := by dsimp [p]; field_simp
  have hp1 : (∑ i,p i) = 1 := by dsimp [p]; rw [← Finset.sum_div, hKsum, div_self hK.ne']
  have hL (i : Fin n) : p i*L i = negMulLog (p i) := by dsimp [L, negMulLog]; ring
  have hH : 0 ≤ H := by
    dsimp [H]
    simp only [hL]
    apply sum_nonneg
    intro i _
    apply negMulLog_nonneg (hp i)
    rw [← hp1]
    exact single_le_sum (fun j _ => hp j) (mem_univ i)
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (hδ i) (sq_nonneg _)
  have hB : 0 ≤ B := sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
  have hsumδ : (∑ i,δ i)=1-K := by
    simp only [δ, sum_sub_distrib, sum_add_distrib, ← mul_sum, sx, sy, hKsum]
    ring
  have hkδ : (∑ i,δ i*d i) = -k := by
    simp only [δ, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
    have hₓ : (∑ i,x i*d i)=0 := by simpa only [mul_comm] using hdx
    have hᵧ : (∑ i,y i*d i)=0 := by simpa only [mul_comm] using hdy
    have hₘ : (∑ i,m i*d i)=k := by simp only [k, mul_comm]
    rw [hₓ,hᵧ,hₘ]
    ring
  have hkBound : k^2 ≤ (1-K)*A := by
    have h := q48 δ d (fun _ => 1) hδ
    simp only [mul_one, one_pow, hkδ, neg_sq, hsumδ] at h
    simpa only [A, mul_comm] using h
  have hCoeff :
      (∑ i,(a*x i+(1-a)*y i-K*m i)*(d i)^2) = A+(1-K)*B := by
    dsimp [A,B]
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [δ]
    ring
  have hD : 0 < A+(1-K)*B := by
    rw [← hCoeff]
    obtain ⟨i,hi⟩ := hd
    have hstrict (j : Fin n) : 0 < a*x j+(1-a)*y j-K*m j := by
      have hM : 0 < a*x j+(1-a)*y j := by
        rcases (hx j).eq_or_lt with h | h
        · have hy' : 0 < y j := by linarith only [hxy j,h]
          rw [← h, mul_zero, zero_add]
          exact mul_pos hb hy'
        · exact add_pos_of_pos_of_nonneg (mul_pos ha h) (mul_nonneg hb.le (hy j))
      have h₀ := mul_lt_mul_of_pos_right hK1 hM
      have h₁ := mul_le_mul_of_nonneg_left (hamgm j) hK.le
      linarith only [h₀,h₁]
    exact sum_pos' (fun j _ => mul_nonneg (hstrict j).le (sq_nonneg _))
      ⟨i,mem_univ i,mul_pos (hstrict i) (sq_pos_of_ne_zero hi)⟩
  have hcenter : (∑ i,m i*d i*L i) = V + k*H := by
    dsimp [V,k]
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [q43 x y m d a hx hy hm hK hKsum, hCoeff]
  change -(A+(1-K)*B) - 2*k*(∑ i,m i*d i*L i) - k^2 < 0
  rw [hcenter]
  rcases hdim with e | e
  · subst n
    have hvar : (∑ i,m i*(L i-H)^2) ≤ K := by
      have hh := q25 p hp hp1
      have h := mul_le_mul_of_nonneg_left hh hK.le
      change K * (∑ i,p i*(L i-H)^2) ≤ K*1 at h
      simp only [mul_one, Finset.mul_sum, ← mul_assoc, ← hpM] at h
      exact h
    have hV : V^2 ≤ K*B := by
      have h := q48 m d (fun i => L i-H) hm
      exact h.trans (by rw [mul_comm K B]; exact mul_le_mul_of_nonneg_left hvar hB)
    have hcross := q47 hK.le hK1 hA hB hkBound hV hD
    have hl := mul_nonneg hH (sq_nonneg k)
    nlinarith only [hcross, hl, sq_nonneg k]
  · change k = 0 at e
    rw [e]
    linarith only [hD]

end EntropyBridge

end CurvatureSignSection

section TernarySection

open scoped Topology BigOperators
open Real Filter Finset Set

namespace EntropyBridge

private noncomputable def deficitFromMass {ι : Type*} [Fintype ι]
    (x y m : ι → ℝ) (a : ℝ) : ℝ :=
  a * entropy x + (1-a) * entropy y -
    (∑ i,m i) * entropy m + (∑ i,m i) * negMulLog (∑ i,m i)

private lemma q8 {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (a : ℝ) (hK : 0 < affinity x y a) :
    deficitFromMass x y (fun i => geom (x i) (y i) a) a = deficit x y a := by
  unfold deficitFromMass deficit
  have h := q9 (fun i => geom (x i) (y i) a) hK.ne'
    (rfl : (∑ i,geom (x i) (y i) a) = affinity x y a)
  rw [h]
  simp only [affinity]
  ring

private lemma dropZero {n : ℕ} (ih : ∀ (x y : Fin n → ℝ) (a : ℝ),
      (∀ i,0 ≤ x i) → (∀ i,0 ≤ y i) → (∑ i,x i)=1 → (∑ i,y i)=1 →
      0 ≤ a → a ≤ 1 → 0 < affinity x y a → 0 ≤ deficit x y a)
    (x y : Fin (n+1) → ℝ) (a : ℝ) (i : Fin (n+1))
    (hx : ∀ j,0 ≤ x j) (hy : ∀ j,0 ≤ y j) (hxi : x i=0) (hyi : y i=0)
    (sx : (∑ j,x j)=1) (sy : (∑ j,y j)=1)
    (ha : 0 < a) (hb : 0 < 1-a) (hK : 0 < affinity x y a) :
    0 ≤ deficit x y a := by
  let X (j : Fin n) := x (i.succAbove j)
  let Y (j : Fin n) := y (i.succAbove j)
  have hsum (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) :
      (∑ j,f (x j) (y j)) = ∑ j,f (X j) (Y j) := by
    rw [Fin.sum_univ_succAbove _ i, hxi, hyi, hf, zero_add]
  have hsX := (hsum (fun x _ => x) rfl).symm.trans sx
  have hsY := (hsum (fun _ y => y) rfl).symm.trans sy
  have hg : geom 0 0 a = 0 := by simp [geom, Real.zero_rpow ha.ne']
  have hAff : affinity x y a = affinity X Y a := hsum (fun x y => geom x y a) hg
  have hd : deficit x y a = deficit X Y a := by
    unfold deficit entropy
    rw [hAff, hsum (fun x _ => negMulLog x) negMulLog_zero,
      hsum (fun _ y => negMulLog y) negMulLog_zero,
      hsum (fun x y => negMulLog (geom x y a / affinity X Y a)) (by simp [hg])]
  rw [hd]
  exact ih X Y a (fun j => hx _) (fun j => hy _) hsX hsY ha.le
    (by linarith only [hb]) (hAff ▸ hK)

private lemma q14 {f : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hneg : deriv (deriv f) 0 < 0) : ¬ IsLocalMin f 0 := by
  intro hmin
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hf
  have hconst : f =ᶠ[𝓝 0] (fun _ : ℝ => f 0) := by
    filter_upwards [hmin, hmax] with t h₁ h₂
    exact le_antisymm h₂ h₁
  have h := hconst.deriv.deriv_eq
  simp at h
  exact hneg.ne h

private theorem direction {n : ℕ} (hn : 3 ≤ n) (x y m : Fin n → ℝ) :
    ∃ d : Fin n → ℝ, (∑ i,d i*x i)=0 ∧ (∑ i,d i*y i)=0 ∧
      (∃ i,d i ≠ 0) ∧ (n = 3 ∨ (∑ i,d i*m i)=0) := by
  by_cases e : n = 3
  · let v (i : Fin n) : Fin 2 → ℝ := ![x i,y i]
    have hDep : ¬ LinearIndependent ℝ v := by
      intro h
      have hh := h.fintype_card_le_finrank
      simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hh
      omega
    obtain ⟨d,h,hd⟩ := Fintype.not_linearIndependent_iff.mp hDep
    exact ⟨d, by simpa [Finset.sum_apply,v] using congrFun h 0,
      by simpa [Finset.sum_apply,v] using congrFun h 1,hd,Or.inl e⟩
  let v (i : Fin n) : Fin 3 → ℝ := ![x i,y i,m i]
  have hDep : ¬ LinearIndependent ℝ v := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hh
    omega
  obtain ⟨d,h,hd⟩ := Fintype.not_linearIndependent_iff.mp hDep
  exact ⟨d, by simpa [Finset.sum_apply,v] using congrFun h 0,
    by simpa [Finset.sum_apply,v] using congrFun h 1,hd,
    Or.inr (by simpa [Finset.sum_apply,v] using congrFun h 2)⟩

theorem step {n : ℕ} (hn : 2 ≤ n) (ih : ∀ (x y : Fin n → ℝ) (a : ℝ),
      (∀ i,0 ≤ x i) → (∀ i,0 ≤ y i) → (∑ i,x i)=1 → (∑ i,y i)=1 →
      0 ≤ a → a ≤ 1 → 0 < affinity x y a → 0 ≤ deficit x y a)
    (x y : Fin (n+1) → ℝ) (a : ℝ)
    (hx : ∀ i,0 ≤ x i) (hy : ∀ i,0 ≤ y i)
    (sx : (∑ i,x i)=1) (sy : (∑ i,y i)=1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hK : 0 < affinity x y a) :
    0 ≤ deficit x y a := by
  classical
  by_cases ha0 : a = 0
  · subst a
    simp [deficit, affinity, geom, sy]
  by_cases ha1 : a = 1
  · subst a
    simp [deficit, affinity, geom, sx]
  have ha0' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb : 0 < 1-a := sub_pos.mpr (lt_of_le_of_ne ha' ha1)
  by_cases hzero : ∃ i, x i = 0 ∧ y i = 0
  · obtain ⟨i,hxi,hyi⟩ := hzero
    exact dropZero ih x y a i hx hy hxi hyi sx sy ha0' hb hK
  have hxy (i : Fin (n+1)) : 0 < x i+y i := by
    by_contra! h
    exact hzero ⟨i,by linarith only [h,hx i,hy i],by linarith only [h,hx i,hy i]⟩
  let m (i : Fin (n+1)) := geom (x i) (y i) a
  let X (q : Fin (n+1) → ℝ) (i : Fin (n+1)) := q i*x i
  let Y (q : Fin (n+1) → ℝ) (i : Fin (n+1)) := q i*y i
  let M (q : Fin (n+1) → ℝ) (i : Fin (n+1)) := q i*m i
  let F (q : Fin (n+1) → ℝ) := deficitFromMass (X q) (Y q) (M q) a
  let S := Set.Icc (0 : Fin (n+1) → ℝ) (fun i => 2/(x i+y i)) ∩
    ({q | (∑ i, X q i)=1} ∩ {q | (∑ i,Y q i)=1})
  have hm (i : Fin (n+1)) : 0 ≤ m i :=
    mul_nonneg (rpow_nonneg (hx i) _) (rpow_nonneg (hy i) _)
  have memS (q : Fin (n+1) → ℝ) (hq : ∀ i,0 ≤ q i)
      (hxq : (∑ i,X q i)=1) (hyq : (∑ i,Y q i)=1) : q ∈ S := by
    have hmass : (∑ i,q i*(x i+y i)) = 2 := by
      simp only [mul_add, sum_add_distrib]
      change (∑ i,X q i)+(∑ i,Y q i) = 2
      rw [hxq,hyq]
      norm_num
    refine ⟨⟨hq,fun i => ?_⟩,hxq,hyq⟩
    apply (le_div_iff₀ (hxy i)).mpr
    rw [← hmass]
    exact single_le_sum (fun j _ => mul_nonneg (hq j) (hxy j).le) (mem_univ i)
  have hF : Continuous F := by
    unfold F deficitFromMass entropy X Y M
    fun_prop
  have hX : Continuous (fun q => ∑ i,X q i) := by unfold X; fun_prop
  have hY : Continuous (fun q => ∑ i,Y q i) := by unfold Y; fun_prop
  have hS : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_singleton.preimage hX).inter (isClosed_singleton.preimage hY))
  have hOne : (fun _ => (1:ℝ)) ∈ S :=
    memS _ (fun _ => zero_le_one) (by simpa [X] using sx) (by simpa [Y] using sy)
  obtain ⟨q,hq,hmin⟩ := hS.exists_isMinOn ⟨_,hOne⟩ hF.continuousOn
  have hFone : F (fun _ => 1) = deficit x y a := by
    simpa [F,X,Y,M,m] using q8 x y a hK
  by_contra! hbad
  have hminneg : F q < 0 := by
    have h := hmin hOne
    change F q ≤ F (fun _ => 1) at h
    rw [hFone] at h
    exact h.trans_lt hbad
  have hq0 (i : Fin (n+1)) : 0 ≤ q i := hq.1.1 i
  have hXq (i : Fin (n+1)) : 0 ≤ X q i := mul_nonneg (hq0 i) (hx i)
  have hYq (i : Fin (n+1)) : 0 ≤ Y q i := mul_nonneg (hq0 i) (hy i)
  have hMq (i : Fin (n+1)) : 0 ≤ M q i := mul_nonneg (hq0 i) (hm i)
  have sxq : (∑ i,X q i)=1 := hq.2.1
  have syq : (∑ i,Y q i)=1 := hq.2.2
  have hgeom (i : Fin (n+1)) : geom (X q i) (Y q i) a = M q i :=
    q45 _ _ _ _ (hq0 i) (hx i) (hy i) ha hb.le
  let K := affinity (X q) (Y q) a
  have hsumK : (∑ i,M q i)=K := by simp only [K,affinity,hgeom]
  have hKq : 0 < K := by
    by_contra! h
    have h₀ : 0 ≤ K := hsumK ▸ sum_nonneg fun i _ => hMq i
    have heq := le_antisymm h h₀
    have hf : F q = a*entropy (X q)+(1-a)*entropy (Y q) := by
      simp [F,deficitFromMass,hsumK,heq]
    rw [hf] at hminneg
    exact (not_lt_of_ge (add_nonneg (mul_nonneg ha (q3 _ hXq sxq))
      (mul_nonneg hb.le (q3 _ hYq syq)))) hminneg
  have hfq : F q = deficit (X q) (Y q) a := by
    simpa only [hgeom] using q8 (X q) (Y q) a hKq
  have hKlt : K < 1 := by
    have hle := q36 (X q) (Y q) hXq hYq sxq syq ha hb.le
    rcases hle.eq_or_lt with he | hh
    · have hxyeq := q16 (X q) (Y q) a hXq hYq sxq syq ha0' hb he
      have hh (i : Fin (n+1)) : geom (X q i) (X q i) a = X q i := by
        unfold geom
        rw [← rpow_add_of_nonneg (hXq i) ha hb.le,show a+(1-a)=1 by ring,rpow_one]
      rw [hfq,← hxyeq] at hminneg
      simp only [deficit,affinity,hh,sxq,one_pow,div_one,one_mul] at hminneg
      linarith only [hminneg]
    · exact hh
  have hXqYq (i : Fin (n+1)) : 0 < X q i+Y q i := by
    by_contra! hh
    have h₁ : X q i=0 := by linarith only [hh,hXq i,hYq i]
    have h₂ : Y q i=0 := by linarith only [hh,hXq i,hYq i]
    have h := dropZero ih (X q) (Y q) a i hXq hYq h₁ h₂ sxq syq ha0' hb hKq
    rw [← hfq] at h
    exact (not_lt_of_ge h) hminneg
  obtain ⟨d,hdx,hdy,hd,hdim⟩ := direction (by omega : 3 ≤ n+1) (X q) (Y q) (M q)
  have hamgm (i : Fin (n+1)) : M q i ≤ a*X q i+(1-a)*Y q i := by
    rw [← hgeom]
    exact geom_mean_le_arith_mean2_weighted ha hb.le (hXq i) (hYq i) (by ring)
  have hcurv := q15 (X q) (Y q) (M q) d a hXq hYq hMq
    hXqYq sxq syq ha0' hb hamgm hdx hdy hd hdim hKq hKlt hsumK
  have hforbid := q14
    (q32 (X q) (Y q) (M q) d a).continuousAt hcurv
  apply hforbid
  let q' := scaleLine q d
  have hX' (t : ℝ) : X (q' t) = scaleLine (X q) d t := by ext i; simp only [X,q',scaleLine,mul_assoc]
  have hY' (t : ℝ) : Y (q' t) = scaleLine (Y q) d t := by ext i; simp only [Y,q',scaleLine,mul_assoc]
  have hM' (t : ℝ) : M (q' t) = scaleLine (M q) d t := by ext i; simp only [M,q',scaleLine,mul_assoc]
  have hline (t : ℝ) : F (q' t) = lineDeficit (X q) (Y q) (M q) d a t := by
    unfold F deficitFromMass lineDeficit lineMass
    rw [hX',hY',hM',q23]
  change ∀ᶠ t : ℝ in 𝓝 0, lineDeficit (X q) (Y q) (M q) d a 0 ≤
      lineDeficit (X q) (Y q) (M q) d a t
  have hc0 : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0 := continuousAt_const
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i,0 < 1+t*d i := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun t : ℝ => 1+t*d i) 0 := by fun_prop
    exact hc0.eventually_lt hc (by simp)
  filter_upwards [hnear] with t ht
  rw [← hline 0,← hline t,show q' 0=q from scaleLine_zero _ _]
  apply hmin
  apply memS _ (fun i => mul_nonneg (ht i).le (hq0 i))
  · change (∑ i, X (q' t) i) = 1
    rw [hX', q23, sxq, hdx, mul_zero, add_zero]
  · change (∑ i, Y (q' t) i) = 1
    rw [hY', q23, syq, hdy, mul_zero, add_zero]

end EntropyBridge

end TernarySection

section SolutionTailSection

namespace EntropyBridge

lemma small (n : ℕ) (hn : n ≤ 2) (x y : Fin n → ℝ) (a : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : (∑ i,x i)=1) (sy : (∑ i,y i)=1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hK : 0 < affinity x y a) : 0 ≤ deficit x y a := by
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl | rfl | rfl
  · simp at sx
  · have hx' : x = fun _ => 1 := by
      ext i
      fin_cases i
      simpa [Fin.sum_univ_one] using sx
    have hy' : y = fun _ => 1 := by
      ext i
      fin_cases i
      simpa [Fin.sum_univ_one] using sy
    rw [hx', hy']
    simp [deficit, affinity, geom, entropy]
  · exact q41 x y a hx hy sx sy ha ha' hK


end EntropyBridge

theorem OMA.solution : type_of% @OMA.S_mo_138395.main := by
  intro n
  suffices h : ∀ (x y : Fin n → ℝ) (a : ℝ),
      (∀ i,0 ≤ x i) → (∀ i,0 ≤ y i) → (∑ i,x i)=1 → (∑ i,y i)=1 →
      0 ≤ a → a ≤ 1 → 0 < EntropyBridge.affinity x y a → 0 ≤ EntropyBridge.deficit x y a by
    intro X Y hX sX hY sY a ha hb hK
    exact sub_nonneg.mp (h X Y a hX hY sX sY ha hb hK)
  induction n with
  | zero => exact EntropyBridge.small 0 (by decide)
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · exact EntropyBridge.step hn ih
    · exact EntropyBridge.small _ (by omega)

end SolutionTailSection

