import OMAStatements.S_mo_397531_c2

open OMA.S_mo_397531_c2 Set Filter

namespace MomentumBounds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem remainder (u d : ℝ → E) {t h M : ℝ} (hh : 0 < h) (hm : 0 ≤ M)
    (hd : ∀ s ∈ Icc t (t+h), HasDerivAt u (d s) s)
    (hl : ∀ s ∈ Icc t (t+h), ‖d s - d t‖ ≤ M*(s-t)) :
    ‖u t + h • d t - u (t+h)‖ ≤ M*h^2 := by
  have H : ∀ s ∈ Icc t (t+h),
      HasDerivWithinAt (fun r => u r - (r-t) • d t) (d s - d t) (Icc t (t+h)) s := by
    intro s hs
    simpa [Pi.sub_def] using ((hd s hs).sub (((hasDerivAt_id' s).sub_const t).smul_const (d t))).hasDerivWithinAt
      (s := Icc t (t+h))
  have B : ∀ s ∈ Ico t (t+h), ‖d s - d t‖ ≤ M*h := by
    intro s hs
    exact (hl s ⟨hs.1,hs.2.le⟩).trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hm)
  have R := norm_image_sub_le_of_norm_deriv_le_segment' H B (t+h) ⟨by linarith,le_rfl⟩
  simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at R
  rw [norm_sub_rev, show u (t+h) - (u t + h • d t) = u (t+h) - h • d t - u t by abel,
    sq, ← mul_assoc]
  exact R

private theorem advance (u w y b r : E) {h : ℝ} (hh : 0 < h) :
    ‖u + h • w - r‖ ≤ ‖u-y‖ + h*‖w-b‖ + ‖y + h • b - r‖ := by
  calc
    _ = ‖(u-y + h • (w-b)) + (y + h • b - r)‖ := by rw [smul_sub]; congr 1; abel
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      apply add_le_add_left
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hh] using norm_add_le (u-y) (h • (w-b))

private theorem localBound (f : ℝ → E → E → E) (x v a : ℝ → E) (T L M θ h t : ℝ)
    (hL : 0 ≤ L) (hm : 0 ≤ M) (htheta : θ ∈ Icc 0 1) (hh : 0 < h) (h1 : h ≤ 1)
    (ode : ∀ t ∈ Icc 0 T, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
        a t = f t (x t) (v t) ∧ ‖a t‖ ≤ M)
    (reg : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc t T,
        ‖v s - v t‖ ≤ M*(s-t) ∧ ‖a s - a t‖ ≤ M*(s-t))
    (lip : ∀ t ∈ Icc 0 T, ∀ u w y b : E,
        ‖f t u w - f t y b‖ ≤ L*(‖u-y‖ + ‖w-b‖))
    (ht : 0 ≤ t) (htT : t+h ≤ T) (z : E × E) :
    error (step f θ h t z) (x (t+h), v (t+h)) ≤
      (1+(1+2*L)*h)*error z (x t,v t) + 3*M*h^2 := by
  have it : t ∈ Icc 0 T := ⟨ht, by linarith⟩
  have sub : Icc t (t+h) ⊆ Icc 0 T := Icc_subset_Icc ht htT
  have sub' : Icc t (t+h) ⊆ Icc t T := Icc_subset_Icc le_rfl htT
  have rx := remainder x v hh hm (fun s hs => (ode s (sub hs)).1)
    (fun s hs => (reg t it s (sub' hs)).1)
  have rv := remainder v a hh hm (fun s hs => (ode s (sub hs)).2.1)
    (fun s hs => (reg t it s (sub' hs)).2)
  let F := f t z.1 z.2
  let D := ‖z.1-x t‖ + ‖z.2-v t‖
  have dpos : 0 ≤ D := by unfold D; positivity
  have df : ‖F-a t‖ ≤ L*D := by rw [(ode t it).2.2.1]; exact lip t it _ _ _ _
  have nf : ‖F‖ ≤ L*D+M := by
    calc
      _ = ‖F-a t+a t‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add df (ode t it).2.2.2)
  have extra : ‖(θ*h^2) • F‖ ≤ h*(L*D)+h^2*M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg htheta.1 (sq_nonneg h))]
    have hs : θ*h^2 ≤ h^2 := mul_le_of_le_one_left (sq_nonneg _) htheta.2
    apply (mul_le_mul hs nf (norm_nonneg _) (sq_nonneg _)).trans
    nlinarith [mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith) (mul_nonneg hL dpos)]
  have X := advance z.1 z.2 (x t) (v t) (x (t+h)) hh
  have V := advance z.2 F (v t) (a t) (v (t+h)) hh
  have A := norm_add_le (z.1 + h • z.2 - x (t+h)) ((θ*h^2) • F)
  rw [sub_add_eq_add_sub] at A
  change ‖z.1 + h • z.2 + (θ*h^2) • F - x (t+h)‖ + ‖z.2 + h • F - v (t+h)‖ ≤
    (1+(1+2*L)*h)*D + 3*M*h^2
  have dfh := mul_le_mul_of_nonneg_left df hh.le
  unfold D at *
  linarith [mul_nonneg hh.le (norm_nonneg (z.1-x t))]

end MomentumBounds

open MomentumBounds

theorem OMA.solution : type_of% @OMA.S_mo_397531_c2.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ f x v a T L M θ h hL hm ht hh h1 ode reg lip n hn
    let C := 1+2*L
    let B := 3*M*h
    have cp : 0 < C := by unfold C; positivity
    have bp : 0 ≤ B := by unfold B; positivity
    let e (i : ℕ) := error (orbit f θ h (x 0,v 0) i) (x (i*h),v (i*h))
    have bound : ∀ i : ℕ, i*h ≤ T → e i + B ≤ B*Real.exp (C*(i*h)) := by
      intro i
      induction i with
      | zero => intro _; simp [e, orbit, error]
      | succ i ih =>
        intro hi
        rw [Nat.cast_succ, add_mul, one_mul] at hi
        have prev := ih (by linarith)
        have one : e (i+1) ≤ (1+C*h)*e i + 3*M*h^2 := by
          unfold e
          rw [orbit, Nat.cast_succ, add_mul, one_mul]
          exact localBound f x v a T L M θ h (i*h) hL hm ht hh h1 ode reg lip
            (by positivity) hi _
        calc
          _ ≤ (1+C*h)*(e i+B) := by
            have enoughB : 3*M*h^2 ≤ C*h*B := by
              unfold C B
              linarith [show 0 ≤ L*M*h^2 by positivity]
            linarith
          _ ≤ (1+C*h)*(B*Real.exp (C*(i*h))) :=
            mul_le_mul_of_nonneg_left prev (by positivity)
          _ ≤ Real.exp (C*h)*(B*Real.exp (C*(i*h))) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (C*h)]) (by positivity)
          _ = _ := by
            rw [show C*((↑(i+1) : ℝ)*h) = C*(i*h)+C*h by push_cast; ring, Real.exp_add]
            ring
    exact (le_add_of_nonneg_right bp).trans ((bound n hn).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn cp.le)) bp))
  · have law (k α h θ : ℝ) (hk : 0 < k)
        (disc : (α-θ*h*k)^2 < 4*k*(1-θ*h*α)) :
        (∀ z : ℝ × ℝ, z ≠ 0 → 0 < energy k α h θ z) ∧
        ∀ z : ℝ × ℝ, ∀ n : ℕ,
          energy k α h θ (orbit (damped k α) θ h z n) =
            factor k α h θ ^ n * energy k α h θ z := by
      constructor
      · rintro ⟨x,v⟩ hz
        simp only [energy]
        by_cases hv : v = 0
        · have hx : x ≠ 0 := by
            intro hzero
            exact hz (Prod.ext hzero hv)
          simp only [hv, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
          positivity
        · have P := mul_pos (sub_pos.mpr disc) (sq_pos_of_ne_zero hv)
          apply pos_of_mul_pos_right _ (show 0 ≤ 4*k by positivity)
          linarith only [P, sq_nonneg (2*k*x+(α-θ*h*k)*v)]
      · have update (t : ℝ) (z : ℝ × ℝ) :
            energy k α h θ (step (damped k α) θ h t z) =
            factor k α h θ * energy k α h θ z := by
          simp only [energy, step, damped, smul_eq_mul, factor]
          ring
        intro z n
        induction n with
        | zero => simp [orbit]
        | succ n ih => rw [orbit, update, ih, pow_succ']; ring
    constructor
    · intro k α h θ hk _ hh ht disc
      refine ⟨?_, law k α h θ hk disc⟩
      unfold factor
      linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg h)) hk.le]
    · intro k α h hk ha hh gap d0 d1 z hz
      obtain ⟨p0, e0⟩ := law k α h 0 hk (by simpa using d0)
      obtain ⟨_, e1⟩ := law k α h 1 hk (by simpa using d1)
      have grow : 1 < factor k α h 0 := by
        unfold factor
        linarith [mul_lt_mul_of_pos_left gap hh]
      have small : factor k α h 1 < 1 := by
        unfold factor
        linarith [mul_pos hh ha]
      have pos : 0 ≤ factor k α h 1 := by
        have hp := pos_of_mul_pos_right ((sq_nonneg _).trans_lt d1)
          (show 0 ≤ 4*k by positivity)
        unfold factor
        linarith
      constructor
      · simp_rw [e0 z]
        exact (tendsto_pow_atTop_atTop_of_one_lt grow).atTop_mul_const (p0 z hz)
      · simp_rw [e1 z]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pos small).mul_const (energy k α h 1 z)
