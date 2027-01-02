import OMAStatements.S_mo_458433_c2
import Mathlib

namespace Wrap458433
open OMA.S_mo_458433_c2 Real

/-- convolution with the exponential density of rate `r` -/
private noncomputable def K (r : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..T, r * exp (-(r * s)) * f (T - s)

private lemma tail_succ (k : ℕ) (a b : ℝ) : tail (k+1) a b = K a (tail k b a) := by
  ext T; rw [tail, K]

private lemma K_eq {r : ℝ} {f h : ℝ → ℝ} (hf : Continuous f)
    (hh : ∀ t, HasDerivAt h (r * (f t - h t)) t) (h0 : h 0 = 0) : K r f = h := by
  ext T
  have hc : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) T, HasDerivAt (fun s => -exp (-(r*s)) * h (T - s))
      (r * exp (-(r * s)) * f (T - s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s => exp (-(r*s))) (exp (-(r*s)) * (-(r*1))) s :=
      (((hasDerivAt_id s).const_mul r).neg).exp
    have h2 : HasDerivAt (fun s => h (T - s)) (r * (f (T-s) - h (T-s)) * (-1)) s := by
      have := (hh (T - s)).comp s ((hasDerivAt_id s).const_sub T)
      exact this
    have := h1.neg.mul h2
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hi : IntervalIntegrable (fun s => r * exp (-(r * s)) * f (T - s)) MeasureTheory.volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [K, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [h0]

private lemma K_deriv (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∀ t, HasDerivAt (K r f) (r * (f t - K r f t)) t) ∧ K r f 0 = 0 := by
  let h : ℝ → ℝ := fun t => exp (-(r*t)) * ∫ u in (0:ℝ)..t, r * exp (r*u) * f u
  have h0 : h 0 = 0 := by simp [h]
  have hh : ∀ t, HasDerivAt h (r * (f t - h t)) t := by
    intro t
    have h1 : HasDerivAt (fun s => exp (-(r*s))) (exp (-(r*t)) * (-(r*1))) t :=
      (((hasDerivAt_id t).const_mul r).neg).exp
    have hc : Continuous (fun u => r * exp (r*u) * f u) := by fun_prop
    have h2 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    refine (h1.mul h2).congr_deriv ?_
    have e : exp (-(r*t)) * exp (r*t) = 1 := by rw [← exp_add]; simp
    simp only [h]
    linear_combination (r * f t) * e
  rw [K_eq hf hh h0]
  exact ⟨hh, h0⟩

private lemma K_cont (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (K r f) :=
  continuous_iff_continuousAt.2 fun t => ((K_deriv r hf).1 t).continuousAt

private lemma K_lin (r c : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    K r (fun t => f t + c * g t) = fun t => K r f t + c * K r g t := by
  apply K_eq (by fun_prop)
  · intro t
    refine (((K_deriv r hf).1 t).add (((K_deriv r hg).1 t).const_mul c)).congr_deriv ?_
    ring
  · simp [(K_deriv r hf).2, (K_deriv r hg).2]

private lemma K_const (r C : ℝ) : K r (fun _ => C) = fun t => C * (1 - exp (-(r*t))) := by
  apply K_eq continuous_const
  · intro t
    have h1 : HasDerivAt (fun s => exp (-(r*s))) (exp (-(r*t)) * (-(r*1))) t :=
      (((hasDerivAt_id t).const_mul r).neg).exp
    refine ((h1.const_sub 1).const_mul C).congr_deriv ?_
    ring
  · simp

private lemma K_mono {r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ s, 0 ≤ s → s ≤ t → f s ≤ g s) : K r f t ≤ K r g t := by
  unfold K
  apply intervalIntegral.integral_mono_on ht
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro s hs
    exact mul_le_mul_of_nonneg_left (h _ (by linarith [hs.2]) (by linarith [hs.1])) (by positivity)

private lemma K_bound {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f) {C t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s, 0 ≤ s → s ≤ t → |f s| ≤ C) : |K r f t| ≤ C * (1 - exp (-(r*t))) := by
  have h1 := K_mono hr hf (continuous_const (y := C)) ht fun s a b => (abs_le.1 (h s a b)).2
  have h2 := K_mono hr (continuous_const (y := -C)) hf ht fun s a b => (abs_le.1 (h s a b)).1
  rw [K_const] at h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

private lemma tail_cont (k : ℕ) : ∀ a b, Continuous (tail k a b) := by
  induction k with
  | zero => intro a b; exact continuous_const (y := (1:ℝ))
  | succ k ih => intro a b; rw [tail_succ]; exact K_cont _ (ih b a)

private lemma tail_anti (k : ℕ) : ∀ a b t, 0 < a → 0 < b → 0 ≤ t →
    tail (k+1) a b t ≤ tail k a b t := by
  induction k with
  | zero =>
    intro a b t ha hb ht
    rw [tail_succ, show tail 0 b a = fun _ => 1 from rfl, K_const, show tail 0 a b t = 1 from rfl]
    linarith [exp_pos (-(a*t))]
  | succ k ih =>
    intro a b t ha hb ht
    rw [tail_succ, tail_succ k]
    exact K_mono ha (tail_cont _ _ _) (tail_cont _ _ _) ht fun s hs _ => ih b a s hb ha hs

/-! ### a telescoping lemma -/

private lemma tele {G f : ℕ → ℝ} (hG : Summable G) (h : ∀ n, f n = G n - G (n+1)) :
    HasSum f (G 0) := by
  have h1 : Summable (fun n => G (n+1)) := (summable_nat_add_iff 1).2 hG
  have h2 := hG.hasSum.sub h1.hasSum
  have h3 : ∑' n, G n - ∑' n, G (n+1) = G 0 := by rw [hG.tsum_eq_zero_add]; ring
  rw [h3] at h2
  exact h2.congr_fun h

private lemma moments {τ M Q : ℕ → ℝ} {C ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : τ 0 = 1)
    (hM : ∀ n, M n = τ (n+1) + M (n+1)) (hQ : ∀ n, Q n = τ (n+1) + 2 * M (n+1) + Q (n+1))
    (bM : ∀ n, |M n| ≤ C * ρ^n) (bQ : ∀ n, |Q n| ≤ C * ρ^n) :
    HasSum (fun n => τ n - τ (n+1)) 1 ∧ HasSum (fun n : ℕ => n * (τ n - τ (n+1))) (M 0) ∧
    HasSum (fun n : ℕ => (n - M 0)^2 * (τ n - τ (n+1))) (Q 0 - (M 0)^2) := by
  have hρ : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1
  have key : ∀ (k : ℕ) (g : ℕ → ℝ) (D : ℝ), (∀ n, |g n| ≤ D * ρ^n) →
      Summable (fun n : ℕ => (n:ℝ)^k * g n) := by
    intro k g D hg
    refine Summable.of_norm_bounded ((summable_pow_mul_geometric_of_norm_lt_one k hρ).mul_left D) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^k)]
    calc (n:ℝ)^k * |g n| ≤ (n:ℝ)^k * (D * ρ^n) := by gcongr; exact hg n
      _ = D * ((n:ℝ)^k * ρ^n) := by ring
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (bM 0); simpa using this
  have bτ : ∀ n, |τ n| ≤ (1 + 2*C/ρ) * ρ^n := by
    intro n
    cases n with
    | zero => rw [hτ]; simp; positivity
    | succ n =>
      have e : τ (n+1) = M n - M (n+1) := by linarith [hM n]
      have b1 : ρ^(n+1) ≤ ρ^n := pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ n)
      have b2 := mul_le_mul_of_nonneg_left b1 hC
      have b3 : (1 + 2*C/ρ) * ρ^(n+1) = ρ^(n+1) + 2 * (C * ρ^n) := by field_simp; ring
      rw [e, b3]
      have := abs_sub (M n) (M (n+1))
      have p : 0 < ρ^(n+1) := by positivity
      linarith [bM n, bM (n+1)]
  have s0 := key 0 τ _ bτ
  have s1 := (key 1 τ _ bτ).add (key 0 M _ bM)
  have s2 := ((key 2 τ _ bτ).add ((key 1 M _ bM).mul_left 2)).add (key 0 Q _ bQ)
  have t0 : HasSum (fun n => τ n - τ (n+1)) 1 := by
    have := tele s0 (f := fun n => τ n - τ (n+1)) (fun n => by simp)
    simpa [hτ] using this
  have t1 : HasSum (fun n : ℕ => n * (τ n - τ (n+1))) (M 0) := by
    have := tele s1 (f := fun n : ℕ => n * (τ n - τ (n+1)))
      (fun n => by simp only [pow_one, pow_zero, one_mul]; push_cast; linarith [hM n])
    simpa using this
  have t2 : HasSum (fun n : ℕ => (n:ℝ)^2 * (τ n - τ (n+1))) (Q 0) := by
    have := tele s2 (f := fun n : ℕ => (n:ℝ)^2 * (τ n - τ (n+1)))
      (fun n => by
        simp only [pow_one, pow_zero, one_mul]; push_cast
        linear_combination (-1:ℝ) * hQ n - 2 * (n:ℝ) * hM n)
    simpa using this
  refine ⟨t0, t1, ?_⟩
  have := (t2.sub (t1.mul_left (2 * M 0))).add (t0.mul_left ((M 0)^2))
  have e : Q 0 - 2 * M 0 * M 0 + (M 0)^2 * 1 = Q 0 - (M 0)^2 := by ring
  rw [e] at this
  exact this.congr_fun fun n => by ring

/-- the renewal equations `m = t + Lm`, `q = t + L(2m+q)`, `L = K_a K_b`, give the moments -/
private lemma renewal {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) {t : ℕ → ℝ → ℝ}
    {m q : ℝ → ℝ} (ct : ∀ n, Continuous (t n)) (cm : Continuous m) (cq : Continuous q)
    (ht : ∀ n, t (n+1) = K a (K b (t n)))
    (hm : ∀ s, m s = t 0 s + K a (K b m) s)
    (hq : ∀ s, q s = t 0 s + 2 * K a (K b m) s + K a (K b q) s)
    {τ : ℕ → ℝ} (τ0 : τ 0 = 1) (τs : ∀ n, τ (n+1) = t n T) :
    HasSum (fun n => τ n - τ (n+1)) 1 ∧ HasSum (fun n : ℕ => n * (τ n - τ (n+1))) (m T) ∧
    HasSum (fun n : ℕ => (n - m T)^2 * (τ n - τ (n+1))) (q T - (m T)^2) := by
  let L : (ℝ → ℝ) → (ℝ → ℝ) := fun f => K a (K b f)
  have Lc : ∀ f, Continuous f → Continuous (L f) := fun f hf => K_cont a (K_cont b hf)
  have Lit : ∀ n f, Continuous f → Continuous (L^[n] f) := by
    intro n; induction n with
    | zero => intro f hf; exact hf
    | succ n ih => intro f hf; rw [Function.iterate_succ_apply]; exact ih _ (Lc f hf)
  have Ladd : ∀ (c : ℝ) f g, Continuous f → Continuous g →
      L (fun s => f s + c * g s) = fun s => L f s + c * L g s := by
    intro c f g hf hg
    change K a (K b _) = _
    rw [K_lin b c hf hg, K_lin a c (K_cont b hf) (K_cont b hg)]
  have hM : ∀ n, L^[n] m = fun s => t n s + 1 * L^[n+1] m s := by
    intro n; induction n with
    | zero => ext s; simpa using hm s
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Ladd 1 _ _ (ct n) (Lit _ _ cm), ht n,
        ← Function.iterate_succ_apply' L (n+1)]
  have hQ : ∀ n, L^[n] q = fun s => (t n s + 2 * L^[n+1] m s) + 1 * L^[n+1] q s := by
    intro n; induction n with
    | zero => ext s; simpa using hq s
    | succ n ih =>
      have c1 : Continuous (fun s => t n s + 2 * L^[n+1] m s) :=
        (ct n).add (continuous_const.mul (Lit _ _ cm))
      rw [Function.iterate_succ_apply', ih, Ladd 1 _ _ c1 (Lit _ _ cq),
        Ladd 2 _ _ (ct n) (Lit _ _ cm), ht n,
        ← Function.iterate_succ_apply' L (n+1), ← Function.iterate_succ_apply' L (n+1)]
  set ρ : ℝ := 1 - exp (-(a*T)) / 2 with hρ
  have e1 : exp (-(a*T)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_nonneg ha.le hT])
  have e0 := exp_pos (-(a*T))
  have ρ0 : 0 < ρ := by rw [hρ]; linarith
  have ρ1 : ρ < 1 := by rw [hρ]; linarith
  have bd : ∀ f, Continuous f → ∀ C, (∀ s, 0 ≤ s → s ≤ T → |f s| ≤ C) →
      ∀ n s, 0 ≤ s → s ≤ T → |L^[n] f s| ≤ C * ρ^n := by
    intro f hf C hC n
    have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 le_rfl hT)
    induction n with
    | zero => simpa using hC
    | succ n ih =>
      intro s hs hsT
      rw [Function.iterate_succ_apply']
      have D0 : 0 ≤ C * ρ^n := by positivity
      have i1 : ∀ u, 0 ≤ u → u ≤ s → |K b (L^[n] f) u| ≤ C * ρ^n := by
        intro u hu hus
        refine (K_bound hb (Lit n f hf) hu fun v hv hvu => ih v hv (by linarith)).trans ?_
        nlinarith [exp_pos (-(b*u))]
      refine (K_bound ha (K_cont b (Lit n f hf)) hs i1).trans ?_
      have i2 : exp (-(a*T)) ≤ exp (-(a*s)) := exp_le_exp.2 (by nlinarith)
      rw [pow_succ, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ D0
      rw [hρ]; linarith
  have cpt : ∀ f : ℝ → ℝ, Continuous f → ∃ C, ∀ s, 0 ≤ s → s ≤ T → |f s| ≤ C := by
    intro f hf
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
      hf.continuousOn
    exact ⟨C, fun s h1 h2 => by simpa using hC s ⟨h1, h2⟩⟩
  obtain ⟨C1, hC1⟩ := cpt m cm
  obtain ⟨C2, hC2⟩ := cpt q cq
  exact moments (M := fun n => L^[n] m T) (Q := fun n => L^[n] q T) (C := max C1 C2) ρ0 ρ1 τ0
    (fun n => by rw [τs]; have := congrFun (hM n) T; simpa using this)
    (fun n => by rw [τs]; have := congrFun (hQ n) T; simpa using this)
    (fun n => bd m cm _ (fun s h1 h2 => (hC1 s h1 h2).trans (le_max_left _ _)) n T hT le_rfl)
    (fun n => bd q cq _ (fun s h1 h2 => (hC2 s h1 h2).trans (le_max_right _ _)) n T hT le_rfl)

/-! ### the closed forms -/

private noncomputable def qA (a b t : ℝ) : ℝ :=
  a^2*b^2/(a+b)^2*t^2 + a*b*(3*a^2+b^2)/(a+b)^3*t + 2*a^3*b/(a+b)^3*t*exp (-((a+b)*t))
    + a^2*(a^2-2*a*b+3*b^2)/(a+b)^4*(1 - exp (-((a+b)*t)))

private noncomputable def qB (a b t : ℝ) : ℝ :=
  a^2*b^2/(a+b)^2*t^2 + a*b*(a-b)^2/(a+b)^3*t - 2*a^2*b^2/(a+b)^3*t*exp (-((a+b)*t))
    - a*b*(a^2-4*a*b+b^2)/(a+b)^4*(1 - exp (-((a+b)*t)))

private lemma dexp (R t : ℝ) : HasDerivAt (fun s => exp (-(R*s))) (exp (-(R*t)) * (-(R*1))) t :=
  (((hasDerivAt_id t).const_mul R).neg).exp

private lemma cmA (a b : ℝ) : Continuous (meanA a b) := by unfold meanA; fun_prop
private lemma cmB (a b : ℝ) : Continuous (meanB a b) := by unfold meanB; fun_prop
private lemma cqA (a b : ℝ) : Continuous (qA a b) := by unfold qA; fun_prop
private lemma cqB (a b : ℝ) : Continuous (qB a b) := by unfold qB; fun_prop

private lemma mB_symm (a b : ℝ) : meanB b a = meanB a b := by
  ext t; unfold meanB; rw [add_comm b a]; ring
private lemma qB_symm (a b : ℝ) : qB b a = qB a b := by
  ext t; unfold qB; rw [add_comm b a]; ring

private lemma K_mA {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : K b (meanA a b) = meanB a b := by
  have hR : a + b ≠ 0 := by positivity
  apply K_eq (cmA a b)
  · intro t
    have h := (((hasDerivAt_id t).const_mul (a*b)).div_const (a+b)).sub
      ((((dexp (a+b) t).const_sub 1).const_mul (a*b)).div_const ((a+b)^2))
    refine h.congr_deriv ?_
    unfold meanA meanB
    field_simp
    ring
  · simp [meanB]

private lemma K_mB {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    K a (fun t => 1 + 1 * meanB a b t) = meanA a b := by
  have hR : a + b ≠ 0 := by positivity
  apply K_eq (by have := cmB a b; fun_prop)
  · intro t
    have h := (((hasDerivAt_id t).const_mul (a*b)).div_const (a+b)).add
      ((((dexp (a+b) t).const_sub 1).const_mul (a^2)).div_const ((a+b)^2))
    refine h.congr_deriv ?_
    unfold meanA meanB
    field_simp
    ring
  · simp [meanA]

private lemma K_qA {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : K b (qA a b) = qB a b := by
  have hR : a + b ≠ 0 := by positivity
  apply K_eq (cqA a b)
  · intro t
    have h := ((((hasDerivAt_pow 2 t).const_mul (a^2*b^2/(a+b)^2)).add
      ((hasDerivAt_id t).const_mul (a*b*(a-b)^2/(a+b)^3))).sub
      (((hasDerivAt_id t).const_mul (2*a^2*b^2/(a+b)^3)).mul (dexp (a+b) t))).sub
      (((dexp (a+b) t).const_sub 1).const_mul (a*b*(a^2-4*a*b+b^2)/(a+b)^4))
    refine h.congr_deriv ?_
    unfold qA qB
    simp only [id]
    field_simp
    ring
  · simp [qB]

private lemma K_qB {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    K a (fun t => (1 + 2 * meanB a b t) + 1 * qB a b t) = qA a b := by
  have hR : a + b ≠ 0 := by positivity
  apply K_eq (by have := cmB a b; have := cqB a b; fun_prop)
  · intro t
    have h := ((((hasDerivAt_pow 2 t).const_mul (a^2*b^2/(a+b)^2)).add
      ((hasDerivAt_id t).const_mul (a*b*(3*a^2+b^2)/(a+b)^3))).add
      (((hasDerivAt_id t).const_mul (2*a^3*b/(a+b)^3)).mul (dexp (a+b) t))).add
      (((dexp (a+b) t).const_sub 1).const_mul (a^2*(a^2-2*a*b+3*b^2)/(a+b)^4))
    refine h.congr_deriv ?_
    unfold qA qB meanB
    simp only [id]
    field_simp
    ring
  · simp [qA]

private lemma tail_one (a b : ℝ) : tail 1 a b = K a (fun _ => 1) := by
  rw [tail_succ]; rfl

private lemma tail_two (k : ℕ) (a b : ℝ) : tail (k+2) a b = K a (K b (tail k a b)) := by
  rw [tail_succ, tail_succ]

private lemma partA {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) :
    HasSum (pmfA a b T) 1 ∧
      HasSum (fun n : ℕ => n * pmfA a b T n) (meanA a b T) ∧
      HasSum (fun n : ℕ => (n - meanA a b T)^2 * pmfA a b T n) (varA a b T) := by
  have c1 : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
  have hR : a + b ≠ 0 := by positivity
  have h1 : ∀ s, meanA a b s = tail 1 a b s + K a (K b (meanA a b)) s := by
    intro s
    have := congrFun (K_mB ha hb) s
    rw [K_lin a 1 c1 (cmB a b)] at this
    rw [K_mA ha hb, tail_one, ← this]; ring
  have h2 : ∀ s, qA a b s = tail 1 a b s + 2 * K a (K b (meanA a b)) s + K a (K b (qA a b)) s := by
    intro s
    have := congrFun (K_qB ha hb) s
    rw [K_lin a 1 (by have := cmB a b; fun_prop) (cqB a b), K_lin a 2 c1 (cmB a b)] at this
    rw [K_mA ha hb, K_qA ha hb, tail_one, ← this]; ring
  have := renewal ha hb hT (t := fun n => tail (2*n+1) a b) (fun n => tail_cont _ _ _) (cmA a b)
    (cqA a b) (fun n => tail_two (2*n+1) a b) h1 h2
    (τ := fun n => if n = 0 then 1 else tail (2*n-1) a b T) (by simp)
    (fun n => by simp only [Nat.succ_ne_zero, if_false]; congr 1)
  have e : ∀ n, pmfA a b T n = (if n = 0 then 1 else tail (2*n-1) a b T) -
      (if n + 1 = 0 then 1 else tail (2*(n+1)-1) a b T) := by
    intro n; rw [if_neg (Nat.succ_ne_zero n)]; rfl
  have v : varA a b T = qA a b T - (meanA a b T)^2 := by
    unfold varA qA meanA; field_simp; ring
  rw [v]
  simp only [← e] at this
  exact this

private lemma partB {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) :
    HasSum (pmfB a b T) 1 ∧
      HasSum (fun n : ℕ => n * pmfB a b T n) (meanB a b T) ∧
      HasSum (fun n : ℕ => (n - meanB a b T)^2 * pmfB a b T n) (varB a b T) := by
  have c1 : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
  have hR : a + b ≠ 0 := by positivity
  have g1 : K b (fun t => 1 + 1 * meanB a b t) = meanA b a := by
    rw [← mB_symm]; exact K_mB hb ha
  have g2 : K a (meanA b a) = meanB a b := by rw [← mB_symm]; exact K_mA hb ha
  have g3 : K b (fun t => (1 + 2 * meanB a b t) + 1 * qB a b t) = qA b a := by
    rw [← mB_symm, ← qB_symm]; exact K_qB hb ha
  have g4 : K a (qA b a) = qB a b := by rw [← qB_symm]; exact K_qA hb ha
  have t2 : tail 2 a b = K a (K b (fun _ => 1)) := by rw [tail_two]; rfl
  have h1 : ∀ s, meanB a b s = tail 2 a b s + K a (K b (meanB a b)) s := by
    intro s
    have := congrFun g2 s
    rw [← g1, K_lin b 1 c1 (cmB a b), K_lin a 1 (K_cont b c1) (K_cont b (cmB a b))] at this
    rw [t2, ← this]; ring
  have h2 : ∀ s, qB a b s = tail 2 a b s + 2 * K a (K b (meanB a b)) s + K a (K b (qB a b)) s := by
    intro s
    have := congrFun g4 s
    have c2 : Continuous (fun t => 1 + 2 * meanB a b t) := by have := cmB a b; fun_prop
    rw [← g3, K_lin b 1 c2 (cqB a b), K_lin a 1 (K_cont b c2) (K_cont b (cqB a b)),
      K_lin b 2 c1 (cmB a b), K_lin a 2 (K_cont b c1) (K_cont b (cmB a b))] at this
    rw [t2, ← this]; ring
  have := renewal ha hb hT (t := fun n => tail (2*n+2) a b) (fun n => tail_cont _ _ _) (cmB a b)
    (cqB a b) (fun n => tail_two (2*n+2) a b) h1 h2
    (τ := fun n => tail (2*n) a b T) rfl (fun n => rfl)
  have v : varB a b T = qB a b T - (meanB a b T)^2 := by
    unfold varB qB meanB; field_simp; ring
  rw [v]
  exact this

end Wrap458433

open Wrap458433 OMA.S_mo_458433_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_458433_c2.main := by
  intro a b T ha hb hT
  refine ⟨⟨fun n => ?_, partA ha hb hT⟩, ⟨fun n => ?_, partB ha hb hT⟩⟩
  · unfold pmfA
    cases n with
    | zero =>
      have h := tail_anti 0 a b T ha hb hT
      change 0 ≤ 1 - tail 1 a b T
      change tail 1 a b T ≤ 1 at h
      linarith
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n), show 2*(n+1)-1 = 2*n+1 by omega]
      have h1 := tail_anti (2*n+1) a b T ha hb hT
      have h2 := tail_anti (2*n+1+1) a b T ha hb hT
      change 0 ≤ tail (2*n+1) a b T - tail (2*n+1+1+1) a b T
      linarith
  · unfold pmfB
    have h1 := tail_anti (2*n) a b T ha hb hT
    have h2 := tail_anti (2*n+1) a b T ha hb hT
    change 0 ≤ tail (2*n) a b T - tail (2*n+1+1) a b T
    linarith
