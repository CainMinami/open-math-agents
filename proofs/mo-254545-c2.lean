import OMAStatements.S_mo_254545_c2

open Real OMA.S_mo_254545_c2

namespace Modes

noncomputable def wave (A w : ℝ) (f : ℝ → ℝ) (t x : ℝ) := A * cosh (w*t) * f x

lemma piece {A w a ε B : ℝ} {D : Set ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hε : A ≤ ε) (hB : A * B ≤ ε)
    (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt (fun y => a * g y) (w^2 * f x) x)
    (hb : ∀ x ∈ D, |f x| ≤ 1 ∧ |g x| ≤ B) :
    OnPiece a ε D (wave A w f) (wave A w (fun y => a * g y)) := by
  intro x hx
  have hd (t : ℝ) : HasDerivAt (wave A w f t) (A * cosh (w*t) * g x) x :=
    (hf x).const_mul _
  have dt (t : ℝ) : HasDerivAt (fun s => wave A w f s x)
      (A * (sinh (w*t) * (w * 1)) * f x) t :=
    ((((hasDerivAt_id' t).const_mul w).cosh).const_mul A).mul_const _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have dq := (hg x).const_mul (A * cosh (w*t))
    refine ⟨(hd t).differentiableAt.hasDerivAt, ?_, (dt t).differentiableAt, ?_,
      dq.differentiableAt⟩
    · rw [(hd t).deriv]
      unfold wave
      ring
    · rw [show deriv (fun s => wave A w f s x) =
          (fun s => A * (sinh (w*s) * (w*1)) * f x) from funext (fun s => (dt s).deriv)]
      change HasDerivAt _ (deriv (fun y => A * cosh (w*t) * (a * g y)) x) t
      rw [dq.deriv]
      convert (((((hasDerivAt_id' t).const_mul w).sinh.mul_const (w*1)).const_mul A).mul_const (f x)) using 1
      <;> first | rfl | ring
  · simp only [wave, mul_zero, cosh_zero, mul_one, abs_mul, abs_of_pos hA]
    exact (mul_le_of_le_one_right hA.le (hb x hx).1).trans hε
  · rw [(hd 0).deriv]
    simp only [mul_zero, cosh_zero, mul_one, abs_mul, abs_of_pos hA]
    exact (mul_le_mul_of_nonneg_left (hb x hx).2 hA.le).trans hB
  · rw [(dt 0).deriv]
    simp

lemma frequency (R c H : ℝ) (hR : 0 < R) (hc : 0 < c) :
    ∃ k : ℝ, H < k ∧ c * sin (k*R) = -cos (k*R) := by
  let θ := arctan (-1 / c)
  obtain ⟨n, hn⟩ := exists_nat_gt ((H*R - θ) / (2*π))
  refine ⟨(θ + n * (2*π)) / R, (lt_div_iff₀ hR).2 ?_, ?_⟩
  · linarith [(div_lt_iff₀ (by positivity : 0 < 2*π)).1 hn]
  · rw [div_mul_cancel₀ _ hR.ne', sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]
    have ht : sin θ / cos θ = -1 / c := by rw [← tan_eq_sin_div_cos]; exact tan_arctan _
    have he := (div_eq_div_iff (cos_arctan_pos _).ne' hc.ne').mp ht
    change sin θ * c = -1 * cos θ at he
    linarith

lemma growth (z : ℝ) (hz : 0 < z) : z^2 / 8 ≤ cosh z := by
  have h : z/2 ≤ exp (z/2) := by linarith [add_one_le_exp (z/2)]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ z/2) h 2
  rw [sq (exp _), ← exp_add, add_halves] at hs
  rw [cosh_eq]
  linarith [exp_pos (-z)]

end Modes

open Modes

private lemma outside {A w ε B b d C : ℝ} {D : Set ℝ}
    (hA : 0 < A) (hε : A ≤ ε) (hB : A * B ≤ ε)
    (hb : b^2 = w^2) (hb' : |b| ≤ B) (hC : |C| ≤ 1)
    (hs : ∀ x ∈ D, b * (x-d) ≤ 0) :
    OnPiece 1 ε D (wave A w (fun x => C * exp (b*(x-d))))
      (wave A w (fun x => 1 * (b * (C * exp (b*(x-d))))) ) := by
  have h (x : ℝ) : HasDerivAt (fun y => C * exp (b*(y-d))) (b * (C * exp (b*(x-d)))) x := by
    convert ((((hasDerivAt_id' x).sub_const d).const_mul b).exp.const_mul C) using 1
    <;> first | rfl | ring
  apply piece hA hε hB h
  · intro x
    rw [← hb]
    convert (((h x).const_mul b).const_mul 1) using 1
    <;> first | rfl | ring
  · intro x hx
    have h1 : |C * exp (b*(x-d))| ≤ 1 := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg C) (exp_le_one_iff.mpr (hs x hx))).trans hC
    refine ⟨h1, ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg b) h1).trans hb'

theorem OMA.solution : type_of% @OMA.S_mo_254545_c2.main := by
  intro R c T ε M hR hc hT he hM
  obtain ⟨k, hk, phase⟩ := frequency R c (max 1 (8*M*(1+c)/(ε*(c*T)^2))) hR hc
  obtain ⟨hk1, hk2⟩ := max_lt_iff.mp hk
  have hk0 : 0 < k := by linarith
  let w := c*k
  let B := (1+c)*k
  let A := ε/B
  have hw : 0 < w := by unfold w; positivity
  have hBk : k ≤ B := by unfold B; nlinarith
  have hBw : w ≤ B := by unfold B w; linarith
  have hB : 0 < B := hk0.trans_le hBk
  have hA : 0 < A := div_pos he hB
  have hAB : A*B = ε := div_mul_cancel₀ _ hB.ne'
  have ha : A ≤ ε := by
    calc
      A ≤ A*B := le_mul_of_one_le_right hA.le (hk1.le.trans hBk)
      _ = ε := hAB
  have left := outside (D := Set.Iic (-R)) (d := -R) (b := w) (w := w)
    hA ha hAB.le rfl (by rwa [abs_of_pos hw]) (abs_cos_le_one (k*R))
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr hx))
  have right := outside (D := Set.Ici R) (d := R) (b := -w) (w := w)
    hA ha hAB.le (neg_sq w) (by rwa [abs_neg, abs_of_pos hw]) (abs_cos_le_one (k*R))
    (fun x hx => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (sub_nonneg.mpr hx))
  have mid : OnPiece (-(c^2)) ε (Set.Icc (-R) R)
      (wave A w (fun x => cos (k*x)))
      (wave A w (fun x => -(c^2) * (-sin (k*x) * k))) := by
    apply piece hA ha hAB.le (g := fun x => -sin (k*x) * k)
    · intro x
      simpa using ((hasDerivAt_id' x).const_mul k).cos
    · intro x
      unfold w
      convert (((((hasDerivAt_id' x).const_mul k).sin.neg).mul_const k).const_mul (-(c^2))) using 1
      <;> first | rfl | ring
    · intro x _
      refine ⟨abs_cos_le_one _, ?_⟩
      rw [abs_mul, abs_neg, abs_of_pos hk0]
      exact (mul_le_of_le_one_left hk0.le (abs_sin_le_one _)).trans hBk
  refine ⟨_, _, _, _, _, _, left, mid, right, ?_, ?_⟩
  · intro t
    simp only [wave, sub_self, mul_zero, exp_zero, mul_one, one_mul, mul_neg,
      cos_neg, sin_neg, neg_neg]
    unfold w
    rw [← neg_eq_iff_eq_neg.mpr phase]
    exact ⟨trivial, by ring, trivial, by ring⟩
  · simp only [wave, mul_zero, cos_zero, mul_one]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (growth (w*T) (by positivity)) hA.le)
    unfold A
    rw [div_mul_eq_mul_div, lt_div_iff₀ hB]
    unfold B w
    have hh := (div_lt_iff₀ (by positivity : 0 < ε*(c*T)^2)).mp hk2
    linarith only [mul_lt_mul_of_pos_right hh hk0]
