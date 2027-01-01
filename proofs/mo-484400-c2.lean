import OMAStatements.S_mo_484400_c2
import Mathlib

open Set

private lemma diffs {u : ℝ → ℝ} (h : ContDiff ℝ 2 u) :
    Differentiable ℝ u ∧ Differentiable ℝ (deriv u) := by
  refine ⟨h.differentiable two_ne_zero, ?_⟩
  have : ContDiff ℝ 1 (deriv u) := by
    have h' : ContDiff ℝ (1 + 1) u := by simpa [one_add_one_eq_two] using h
    exact (contDiff_succ_iff_deriv.mp h').2.2
  exact this.differentiable one_ne_zero

/-- A bound from below for the second derivative makes `u' + m x` monotone. -/
private lemma mono {u : ℝ → ℝ} {m : ℝ} (h : ContDiff ℝ 2 u) (hm : ∀ x, -m ≤ deriv (deriv u) x)
    {x y : ℝ} (hxy : x ≤ y) : -(m * (y - x)) ≤ deriv u y - deriv u x := by
  have hd := (diffs h).2
  have := monotone_of_deriv_nonneg (f := fun t => deriv u t + m * t) (by fun_prop) (by
    intro t
    have e : HasDerivAt (fun t => deriv u t + m * t) (deriv (deriv u) t + m * 1) t :=
      (hd t).hasDerivAt.add ((hasDerivAt_id t).const_mul m)
    rw [e.deriv]; linarith [hm t])
  have := this hxy
  simp only at this
  linarith

private lemma crit {u : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (h : ContDiff ℝ 2 u)
    (hp : Function.Periodic u L) (x : ℝ) : ∃ c ∈ Ioo x (x + L), deriv u c = 0 :=
  exists_deriv_eq_zero (by linarith) (diffs h).1.continuous.continuousOn (hp x).symm

private lemma dper {u : ℝ → ℝ} {L : ℝ} (hp : Function.Periodic u L) (x : ℝ) :
    deriv u (x + L) = deriv u x := by
  rw [← deriv_comp_add_const]
  exact congrArg (fun f => deriv f x) (funext hp)

private lemma grad {u : ℝ → ℝ} {L m : ℝ} (hL : 0 < L) (h : ContDiff ℝ 2 u)
    (hp : Function.Periodic u L) (hm : ∀ x, -m ≤ deriv (deriv u) x) (x : ℝ) :
    |deriv u x| ≤ m * L := by
  obtain ⟨c, hc, h0⟩ := crit hL h hp x
  have h1 := mono h hm hc.1.le
  have h2 := mono h hm hc.2.le
  rw [dper hp, h0] at h2
  rw [h0] at h1
  have hm0 : 0 ≤ m := by
    by_contra hneg
    push Not at hneg
    nlinarith [hc.1, hc.2]
  rw [abs_le]
  constructor <;> nlinarith [hc.1, hc.2]

private lemma sup {u : ℝ → ℝ} {L K : ℝ} (hL : 0 < L) (h : ContDiff ℝ 2 u)
    (hp : Function.Periodic u L) (hg : ∀ x, |deriv u x| ≤ K * L) (x : ℝ) :
    |u x| ≤ (∫ t in (0 : ℝ)..L, |u t|) / L + K * L * L := by
  have hc : Continuous u := (diffs h).1.continuous
  have lip : ∀ t ∈ Icc x (x + L), |u x| - K * L * L ≤ |u t| := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := u) (C := K * L) (s := univ)
      (fun y _ => (diffs h).1 y) (fun y _ => hg y) convex_univ (mem_univ x) (mem_univ t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - x)] at this
    have hK : 0 ≤ K * L := (abs_nonneg _).trans (hg x)
    have h2 : K * L * (t - x) ≤ K * L * L := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK
    have h3 := abs_sub_abs_le_abs_sub (u x) (u t)
    rw [abs_sub_comm] at h3
    linarith
  have hi : ∫ t in x..(x + L), |u t| = ∫ t in (0 : ℝ)..L, |u t| := by
    have hq : Function.Periodic (fun t => |u t|) L := fun t => by simp only [hp t]
    simpa using hq.intervalIntegral_add_eq x 0
  have := intervalIntegral.integral_mono_on (a := x) (b := x + L) (by linarith)
    ((continuous_const (y := |u x| - K * L * L)).intervalIntegrable (μ := MeasureTheory.volume) _ _) (hc.abs.intervalIntegrable _ _) lip
  rw [hi, intervalIntegral.integral_const, smul_eq_mul] at this
  rw [← sub_le_iff_le_add, le_div_iff₀ hL]
  linarith

private lemma hoelder {L K a p q d : ℝ} (hL : 0 < L) (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 < d)
    (h1 : |p - q| ≤ K * d) (hp : |p| ≤ K * L) (hq : |q| ≤ K * L) :
    |p - q| / d ^ a ≤ K * (2 * L ^ (1 - a)) := by
  have hK : 0 ≤ K := by
    by_contra hn
    push Not at hn
    nlinarith [abs_nonneg p]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hd a)]
  have e : ∀ s : ℝ, 0 < s → s ^ (1 - a) * s ^ a = s := fun s hs => by
    rw [← Real.rpow_add hs]; simp
  have hL' := Real.rpow_pos_of_pos hL (1 - a)
  rcases le_total d L with hdl | hdl
  · have : d ^ (1 - a) ≤ L ^ (1 - a) := Real.rpow_le_rpow hd.le hdl (by linarith)
    have h2 : d ≤ L ^ (1 - a) * d ^ a := by
      calc d = d ^ (1 - a) * d ^ a := (e d hd).symm
        _ ≤ _ := by gcongr
    have h3 : 0 ≤ L ^ (1 - a) * d ^ a := hd.le.trans h2
    calc |p - q| ≤ K * d := h1
      _ ≤ K * (2 * (L ^ (1 - a) * d ^ a)) := by gcongr; linarith
      _ = _ := by ring
  · have : L ^ a ≤ d ^ a := Real.rpow_le_rpow hL.le hdl ha.le
    have h2 : L ≤ L ^ (1 - a) * d ^ a := by
      calc L = L ^ (1 - a) * L ^ a := (e L hL).symm
        _ ≤ _ := by gcongr
    calc |p - q| ≤ |p| + |q| := abs_sub _ _
      _ ≤ K * (2 * L) := by linarith
      _ ≤ K * (2 * (L ^ (1 - a) * d ^ a)) := by gcongr
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_484400_c2.main := by
  intro L hL
  refine ⟨fun a ha ha1 => ?_, fun u m h hp hm x => grad hL h hp hm x⟩
  have hL' := Real.rpow_pos_of_pos hL (1 - a)
  refine ⟨1 / L + L * L + L + 2 * L ^ (1 - a), by positivity, ?_⟩
  intro u K h hp hK x y z w hzw
  have low : ∀ t, -K ≤ deriv (deriv u) t := fun t => (abs_le.mp (hK t)).1
  have g := grad hL h hp low
  have s := sup hL h hp g x
  have lip := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv u) (C := K) (s := univ)
      (fun y _ => (diffs h).2 y) (fun y _ => hK y) convex_univ (mem_univ w) (mem_univ z)
  have ho := hoelder hL ha ha1 (abs_pos.mpr (sub_ne_zero.mpr hzw)) lip (g z) (g w)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hI : 0 ≤ ∫ t in (0 : ℝ)..L, |u t| :=
    intervalIntegral.integral_nonneg hL.le fun t _ => abs_nonneg _
  have gy := g y
  set I := ∫ t in (0 : ℝ)..L, |u t|
  have p1 : 0 ≤ (1 / L) * K := by positivity
  have p2 : 0 ≤ (L * L + L + 2 * L ^ (1 - a)) * I := by positivity
  have e : I / L = (1 / L) * I := by ring
  rw [e] at s
  nlinarith
