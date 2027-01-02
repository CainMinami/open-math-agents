import OMAStatements.S_arxiv_2108_10498_c2
import Mathlib

/-!
Proof of arxiv-2108.10498-c2. The theorem is Jian Zhou's, quoted as Theorem 9.1 in Wang and Zhou,
https://arxiv.org/abs/2108.10498. The argument: in the coordinate s = (z + T)/(z - T) the involution of the curve is
s -> -s and the branch points are 0 and infinity. By induction every W_{g,n} other than W_{0,1} and W_{0,2} is a product
of the factors (s_i^2 - 1)^2 / s_i times a Laurent polynomial in the s_i^2. The quadratic expression of the topological
recursion equals, by the quadratic recursion, 2 y W_{g,n} plus a function of x that is regular at the branch points, and
the residues of the kernel against such an expression reproduce W_{g,n}. Hence one explicit family solves both
recursions, and each recursion determines its solution.
-/

open OMA.S_arxiv_2108_10498_c2

namespace OMAP

/-- the coordinate in which the involution is a sign change -/
noncomputable def S (T z : ℂ) : ℂ := (z + T) / (z - T)

noncomputable def SU (T z : ℂ) : ℂˣ := if h : S T z ≠ 0 then Units.mk0 _ h else 1

noncomputable def pref (T z : ℂ) : ℂ := ((S T z) ^ 2 - 1) ^ 2 / S T z

noncomputable def W02 (t a b : ℂ) : ℂ :=
  t * a ^ 2 * b ^ 2 / ((a * b - t) ^ 2 * (a ^ 2 - t) * (b ^ 2 - t))

theorem U_ne {T z : ℂ} (h : z ∈ U (T ^ 2)) : z ≠ 0 ∧ z - T ≠ 0 ∧ z + T ≠ 0 := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨h0, fun h => h1 ?_, fun h => h1 ?_⟩
  · rw [sub_eq_zero.1 h]
  · rw [eq_neg_of_add_eq_zero_left h]; ring

theorem param {T z : ℂ} (hT : T ≠ 0) (h : z ∈ U (T ^ 2)) :
    ∃ s : ℂ, s ≠ 0 ∧ s - 1 ≠ 0 ∧ s + 1 ≠ 0 ∧ z = T * (s + 1) / (s - 1) ∧ S T z = s := by
  obtain ⟨h0, h1, h2⟩ := U_ne h
  have e1 : S T z - 1 = 2 * T / (z - T) := by unfold S; field_simp; ring
  have e2 : S T z + 1 = 2 * z / (z - T) := by unfold S; field_simp; ring
  have h3 : S T z - 1 ≠ 0 := by rw [e1]; exact div_ne_zero (mul_ne_zero two_ne_zero hT) h1
  refine ⟨S T z, div_ne_zero h2 h1, h3, ?_, ?_, rfl⟩
  · rw [e2]; exact div_ne_zero (mul_ne_zero two_ne_zero h0) h1
  · rw [e1, e2]; field_simp

theorem S_ne {T z : ℂ} (h : z ∈ U (T ^ 2)) : S T z ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := U_ne h
  exact div_ne_zero h2 h1

theorem SU_coe {T z : ℂ} (h : z ∈ U (T ^ 2)) : (SU T z : ℂ) = S T z := by
  simp [SU, S_ne h]

theorem U_open (t : ℂ) : IsOpen (U t) := by
  have : U t = {z | z ≠ 0} ∩ {z | z ^ 2 ≠ t} := rfl
  rw [this]
  exact (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

theorem hasDeriv_xc {t z : ℂ} (h : z ≠ 0) : HasDerivAt (xc t) (1 - t / z ^ 2) z := by
  have : HasDerivAt (xc t) _ z := (hasDerivAt_id z).add ((hasDerivAt_const z t).div (hasDerivAt_id z) h)
  refine this.congr_deriv ?_
  simp only [id, zero_mul, mul_one, zero_sub]
  ring

theorem deriv_xc {t z : ℂ} (h : z ≠ 0) : deriv (xc t) z = 1 - t / z ^ 2 := (hasDeriv_xc h).deriv

theorem deriv_xc_ne {t z : ℂ} (h : z ∈ U t) : deriv (xc t) z ≠ 0 := by
  rw [deriv_xc h.1, sub_ne_zero]
  intro h1
  have := h.1
  field_simp at h1
  exact h.2 h1

theorem hasDeriv_S {T z : ℂ} (h : z - T ≠ 0) : HasDerivAt (S T) (-2 * T / (z - T) ^ 2) z := by
  have : HasDerivAt (S T) _ z := ((hasDerivAt_id z).add_const T).div ((hasDerivAt_id z).sub_const T) h
  refine this.congr_deriv ?_
  simp only [id]
  ring

/-- Laurent polynomials in the squares of the coordinates -/
inductive Lq {n : ℕ} : ((Fin n → ℂˣ) → ℂ) → Prop
  | mono (c : ℂ) (k : Fin n → ℤ) : Lq (fun s => c * ((∏ i, (s i) ^ (2 * k i) : ℂˣ) : ℂ))
  | add {f g} : Lq f → Lq g → Lq (fun s => f s + g s)

theorem Lq.const {n : ℕ} (c : ℂ) : Lq (fun _ : Fin n → ℂˣ => c) := by
  have := Lq.mono c (fun _ : Fin n => (0 : ℤ))
  simpa using this

theorem Lq.mul {n : ℕ} {f g : (Fin n → ℂˣ) → ℂ} (hf : Lq f) (hg : Lq g) : Lq (fun s => f s * g s) := by
  induction hf with
  | mono c k =>
    induction hg with
    | mono c' k' =>
      have := Lq.mono (c * c') (fun i => k i + k' i)
      convert this using 2 with s
      simp only [mul_add, zpow_add, Finset.prod_mul_distrib, Units.val_mul]
      ring
    | add _ _ h1 h2 => simpa only [mul_add] using h1.add h2
  | add _ _ h1 h2 => simpa only [add_mul] using h1.add h2

theorem Lq.zp {n : ℕ} (i : Fin n) (k : ℤ) : Lq (fun s : Fin n → ℂˣ => (s i : ℂ) ^ (2 * k)) := by
  have := Lq.mono (1 : ℂ) (fun j : Fin n => if j = i then k else 0)
  convert this using 2 with s
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem Lq.sq {n : ℕ} (i : Fin n) : Lq (fun s : Fin n → ℂˣ => (s i : ℂ) ^ 2) := by
  have := Lq.zp i 1
  simpa using this

theorem Lq.isq {n : ℕ} (i : Fin n) : Lq (fun s : Fin n → ℂˣ => ((s i : ℂ) ^ 2)⁻¹) := by
  have := Lq.zp i (-1)
  convert this using 2 with s
  rw [show (2 * (-1) : ℤ) = -2 by norm_num, zpow_neg]; norm_cast

theorem Lq.cmul {n : ℕ} {f : (Fin n → ℂˣ) → ℂ} (c : ℂ) (hf : Lq f) : Lq (fun s => c * f s) :=
  (Lq.const c).mul hf

theorem Lq.sub {n : ℕ} {f g : (Fin n → ℂˣ) → ℂ} (hf : Lq f) (hg : Lq g) : Lq (fun s => f s - g s) := by
  have := hf.add (hg.cmul (-1))
  convert this using 2 with s
  ring

theorem Lq.pow {n : ℕ} {f : (Fin n → ℂˣ) → ℂ} (hf : Lq f) (m : ℕ) : Lq (fun s => f s ^ m) := by
  induction m with
  | zero => simpa using Lq.const 1
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem Lq.sum {n : ℕ} {ι : Type*} (I : Finset ι) {f : ι → (Fin n → ℂˣ) → ℂ} (hf : ∀ i ∈ I, Lq (f i)) :
    Lq (fun s => ∑ i ∈ I, f i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Lq.const 0
  | insert a I ha ih =>
    have h1 := (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))
    simpa only [Finset.sum_insert ha] using h1

theorem Lq.prod {n : ℕ} {ι : Type*} (I : Finset ι) {f : ι → (Fin n → ℂˣ) → ℂ} (hf : ∀ i ∈ I, Lq (f i)) :
    Lq (fun s => ∏ i ∈ I, f i s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Lq.const 1
  | insert a I ha ih =>
    have h1 := (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))
    simpa only [Finset.prod_insert ha] using h1

theorem Lq.pull {m n : ℕ} {f : (Fin m → ℂˣ) → ℂ} (hf : Lq f) (τ : Fin m → Fin n) :
    Lq (fun s => f (fun i => s (τ i))) := by
  induction hf with
  | mono c k =>
    have := (Lq.prod (n := n) Finset.univ (fun i _ => Lq.zp (τ i) (k i))).cmul c
    convert this using 2 with s
    simp
  | add _ _ h1 h2 => exact h1.add h2

theorem Qex (m : ℤ) : ∃ R : (Fin 2 → ℂˣ) → ℂ, Lq R ∧ ∀ s, R s * ((s 0 : ℂ) ^ 2 - (s 1 : ℂ) ^ 2) ^ 2 =
    (s 0 : ℂ) ^ (2 * m) * ((s 0 : ℂ) ^ 2 + (s 1 : ℂ) ^ 2)
      - (2 * m + 1) * (s 1 : ℂ) ^ (2 * m) * ((s 0 : ℂ) ^ 2 - (s 1 : ℂ) ^ 2)
      - 2 * (s 1 : ℂ) ^ (2 * m) * (s 1 : ℂ) ^ 2 := by
  have key : ∀ (x : ℂˣ) (m : ℤ), (x : ℂ) ^ (2 * (m + 1)) = (x : ℂ) ^ (2 * m) * (x : ℂ) ^ 2 := by
    intro x m
    rw [mul_add, zpow_add₀ x.ne_zero]; norm_cast
  induction m using Int.induction_on with
  | zero => exact ⟨_, Lq.const 0, fun s => by simp; ring⟩
  | succ m ih =>
    obtain ⟨R, hR, h⟩ := ih
    refine ⟨_, ((Lq.sq 0).mul hR).add ((Lq.zp 1 m).cmul (2 * m + 1)), fun s => ?_⟩
    have h := h s
    rw [key, key]
    push_cast at h ⊢
    linear_combination (s 0 : ℂ) ^ 2 * h
  | pred m ih =>
    obtain ⟨R, hR, h⟩ := ih
    refine ⟨_, (Lq.isq 0).mul (hR.sub ((Lq.zp 1 (-m - 1)).cmul (2 * (-m - 1) + 1))), fun s => ?_⟩
    have h := h s
    have k0 := key (s 0) (-m - 1)
    have k1 := key (s 1) (-m - 1)
    rw [show (-(m : ℤ) - 1 + 1) = -m by ring] at k0 k1
    rw [k0, k1] at h
    have h0 : (s 0 : ℂ) ≠ 0 := (s 0).ne_zero
    push_cast at h ⊢
    field_simp
    linear_combination h

/-- the value of the x-derivative of `pref * S^(2k)` -/
noncomputable def Gx (T r : ℂ) (k : ℤ) : ℂ :=
  -(r ^ 2 - 1) ^ 3 * r ^ (2 * k) * (4 * r ^ 2 + (2 * k - 1) * (r ^ 2 - 1)) / (8 * T * r ^ 3)

theorem hasDeriv_G {T b : ℂ} (hT : T ≠ 0) (hb : b ∈ U (T ^ 2)) (k : ℤ) :
    HasDerivAt (fun a => pref T a * (SU T a : ℂ) ^ (2 * k))
      (deriv (xc (T ^ 2)) b * Gx T (S T b) k) b := by
  have hS := hasDeriv_S (T := T) (z := b) (U_ne hb).2.1
  have h0 := S_ne hb
  have h1 : HasDerivAt (fun a => ((S T a) ^ 2 - 1) ^ 2 / S T a * (S T a) ^ (2 * k)) _ b :=
    ((((hS.pow 2).sub_const 1).pow 2).div hS h0).mul ((hasDerivAt_zpow (2 * k) (S T b) (Or.inl h0)).comp b hS)
  have h2 : (fun a => pref T a * (SU T a : ℂ) ^ (2 * k)) =ᶠ[nhds b]
      (fun a => ((S T a) ^ 2 - 1) ^ 2 / S T a * (S T a) ^ (2 * k)) := by
    filter_upwards [(U_open (T ^ 2)).mem_nhds hb] with a ha
    rw [SU_coe ha]; rfl
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [deriv_xc hb.1]
  obtain ⟨s, s0, s1, s2, hz, hs⟩ := param hT hb
  unfold Gx
  simp only [Pi.pow_apply, Pi.div_apply]
  rw [hs, hz, zpow_sub_one₀ s0]
  have e : T * (s + 1) / (s - 1) - T = 2 * T / (s - 1) := by field_simp; ring
  rw [e]
  generalize s ^ (2 * k) = B
  push_cast
  field_simp
  ring

/-- The one-variable form of the D operator. -/
theorem Dstep1 {T : ℂ} (hT : T ≠ 0) (k : ℤ) : ∃ R : (Fin 2 → ℂˣ) → ℂ, Lq R ∧
    ∀ z b : ℂ, z ∈ U (T ^ 2) → b ∈ U (T ^ 2) → xc (T ^ 2) z ≠ xc (T ^ 2) b →
      2 * W02 (T ^ 2) z b * (pref T z * (SU T z : ℂ) ^ (2 * k)) +
      ((pref T z * (SU T z : ℂ) ^ (2 * k) - pref T b * (SU T b : ℂ) ^ (2 * k)) /
        (xc (T ^ 2) z - xc (T ^ 2) b) ^ 2 - Gx T (S T b) k / (xc (T ^ 2) z - xc (T ^ 2) b))
      = (z - T ^ 2 / z) * (pref T z * pref T b * R ![SU T z, SU T b]) := by
  obtain ⟨R1, l1, h1⟩ := Qex (k + 2)
  obtain ⟨R2, l2, h2⟩ := Qex (k + 1)
  obtain ⟨R3, l3, h3⟩ := Qex k
  obtain ⟨R4, l4, h4⟩ := Qex (k - 1)
  refine ⟨_, (((l1.sub (l2.cmul 3)).add (l3.cmul 3)).sub l4).cmul (1 / (128 * T ^ 3)), ?_⟩
  intro z b hz hb hx
  have h1 := h1 ![SU T z, SU T b]
  have h2 := h2 ![SU T z, SU T b]
  have h3 := h3 ![SU T z, SU T b]
  have h4 := h4 ![SU T z, SU T b]
  generalize R1 ![SU T z, SU T b] = r1 at h1 ⊢
  generalize R2 ![SU T z, SU T b] = r2 at h2 ⊢
  generalize R3 ![SU T z, SU T b] = r3 at h3 ⊢
  generalize R4 ![SU T z, SU T b] = r4 at h4 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4
  rw [SU_coe hz, SU_coe hb] at h1 h2 h3 h4 ⊢
  unfold xc at hx
  unfold pref Gx xc W02
  obtain ⟨s, s0, s1, s2, ez, es⟩ := param hT hz
  obtain ⟨r, r0, r1', r2', eb, er⟩ := param hT hb
  rw [es, er] at h1 h2 h3 h4 ⊢
  have key : ∀ x : ℂ, x ≠ 0 → x ^ (2 * (k + 2)) = x ^ (2 * k) * x ^ 4 ∧
      x ^ (2 * (k + 1)) = x ^ (2 * k) * x ^ 2 ∧ x ^ (2 * (k - 1)) = x ^ (2 * k) / x ^ 2 := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_add, zpow_add₀ hx]; norm_cast
    · rw [mul_add, zpow_add₀ hx]; norm_cast
    · rw [mul_sub, zpow_sub₀ hx]; norm_cast
  rw [(key s s0).1, (key r r0).1] at h1
  rw [(key s s0).2.1, (key r r0).2.1] at h2
  rw [(key s s0).2.2, (key r r0).2.2] at h4
  generalize s ^ (2 * k) = A at h1 h2 h3 h4 ⊢
  generalize r ^ (2 * k) = B at h1 h2 h3 h4 ⊢
  have ex : z + T ^ 2 / z - (b + T ^ 2 / b) =
      -4 * T * (s ^ 2 - r ^ 2) / ((s - 1) * (s + 1) * ((r - 1) * (r + 1))) := by
    rw [ez, eb]; field_simp; ring
  have hsr : s ^ 2 - r ^ 2 ≠ 0 := by
    intro h
    apply hx
    rw [← sub_eq_zero, ex, h]; simp
  have hsr1 : s - r ≠ 0 := fun h => hsr (by linear_combination (s + r) * h)
  have hsr2 : s + r ≠ 0 := fun h => hsr (by linear_combination (s - r) * h)
  have e1 : z * b - T ^ 2 = 2 * T ^ 2 * (s + r) / ((s - 1) * (r - 1)) := by
    rw [ez, eb]; field_simp; ring
  have e2 : z ^ 2 - T ^ 2 = 4 * T ^ 2 * s / (s - 1) ^ 2 := by rw [ez]; field_simp; ring
  have e3 : b ^ 2 - T ^ 2 = 4 * T ^ 2 * r / (r - 1) ^ 2 := by rw [eb]; field_simp; ring
  have e4 : z - T ^ 2 / z = 4 * T * s / ((s - 1) * (s + 1)) := by rw [ez]; field_simp; ring
  rw [ex, e1, e2, e3, e4, ez, eb]
  rw [← eq_div_iff (pow_ne_zero 2 hsr)] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  push_cast
  field_simp
  ring

/-- `c` is the residue of `f` at `a`, with integrability. -/
def HR (f : ℂ → ℂ) (a c : ℂ) : Prop :=
  ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), CircleIntegrable f a r ∧
    (2 * Real.pi * Complex.I)⁻¹ * (∮ p in C(a, r), f p) = c

theorem HR.res {f : ℂ → ℂ} {a c : ℂ} (h : HR f a c) : res a f = c := by
  unfold OMA.S_arxiv_2108_10498_c2.res
  apply Filter.Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr' (h.mono fun r hr => hr.2.symm)

theorem HR.congr {f g : ℂ → ℂ} {a c : ℂ} (h : HR g a c) (hfg : f =ᶠ[nhdsWithin a {a}ᶜ] g) : HR f a c := by
  have h1 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), Set.EqOn f g (Metric.sphere a r) := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hfg
    obtain ⟨ε, hε, h⟩ := hfg
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr p hp
    apply h
    · rw [Metric.mem_sphere.1 hp]; exact hr.2
    · intro hpa
      rw [Set.mem_singleton_iff] at hpa
      subst hpa
      rw [Metric.mem_sphere, dist_self] at hp
      exact absurd hp hr.1.ne
  filter_upwards [h, h1, self_mem_nhdsWithin] with r hr h1 hr0
  refine ⟨?_, ?_⟩
  · refine (circleIntegrable_congr ?_).2 hr.1
    rwa [abs_of_pos hr0]
  · rw [circleIntegral.integral_congr (le_of_lt hr0) h1]; exact hr.2

theorem HR.add {f g : ℂ → ℂ} {a c d : ℂ} (h : HR f a c) (h' : HR g a d) :
    HR (fun p => f p + g p) a (c + d) := by
  filter_upwards [h, h'] with r h1 h2
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [circleIntegral.integral_add h1.1 h2.1, mul_add, h1.2, h2.2]

theorem HR.cmul {f : ℂ → ℂ} {a c : ℂ} (k : ℂ) (h : HR f a c) : HR (fun p => k * f p) a (k * c) := by
  filter_upwards [h] with r h1
  refine ⟨h1.1.const_smul (a := k), ?_⟩
  rw [circleIntegral.integral_const_mul, ← h1.2]; ring

theorem HR.analytic {f : ℂ → ℂ} {a : ℂ} (h : ∀ᶠ p in nhds a, DifferentiableAt ℂ f p) : HR f a 0 := by
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hc : ContinuousOn f (Metric.closedBall a r) := fun p hp =>
    (h (lt_of_le_of_lt (Metric.mem_closedBall.1 hp) hr.2)).continuousAt.continuousWithinAt
  refine ⟨(hc.mono Metric.sphere_subset_closedBall).circleIntegrable hr.1.le, ?_⟩
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.1.le Set.countable_empty hc]
  · simp
  · intro p hp
    exact h (lt_trans (Metric.mem_ball.1 hp.1) hr.2)

theorem HR.powone (a : ℂ) : HR (fun p => (p - a)⁻¹ ^ (0 + 1)) a 1 := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := ne_of_gt hr
  simp only [zero_add, pow_one]
  refine ⟨?_, ?_⟩
  · rw [circleIntegrable_sub_inv_iff]
    right
    simpa using fun h : 0 = |r| => hr' (abs_eq_zero.1 h.symm)
  · rw [circleIntegral.integral_sub_center_inv a hr']
    exact inv_mul_cancel₀ Complex.two_pi_I_ne_zero

theorem HR.powtwo (a : ℂ) (m : ℕ) : HR (fun p => (p - a)⁻¹ ^ (m + 2)) a 0 := by
  have e : (fun p : ℂ => (p - a)⁻¹ ^ (m + 2)) = fun p => (p - a) ^ (-(m + 2 : ℤ)) := by
    funext p
    rw [zpow_neg, inv_pow]; norm_cast
  rw [e]
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := ne_of_gt hr
  refine ⟨?_, ?_⟩
  · rw [circleIntegrable_sub_zpow_iff]
    right; right
    simpa using fun h : 0 = |r| => hr' (abs_eq_zero.1 h.symm)
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega)]; simp

theorem HR.frac {a z : ℂ} (hz : z ≠ a) (m : ℕ) :
    HR (fun p => (p - a)⁻¹ ^ (m + 1) * (z - p)⁻¹) a ((z - a)⁻¹ ^ (m + 1)) := by
  have hza : z - a ≠ 0 := sub_ne_zero.2 hz
  have hnz : ∀ᶠ p in nhds a, p ≠ z := isOpen_ne.mem_nhds hz.symm
  have step : ∀ m : ℕ, (fun p => (p - a)⁻¹ ^ (m + 1) * (z - p)⁻¹) =ᶠ[nhdsWithin a {a}ᶜ]
      fun p => (z - a)⁻¹ * ((p - a)⁻¹ ^ (m + 1) + (p - a)⁻¹ ^ m * (z - p)⁻¹) := by
    intro m
    filter_upwards [nhdsWithin_le_nhds hnz, self_mem_nhdsWithin] with p hp hp'
    have h1 : p - a ≠ 0 := sub_ne_zero.2 hp'
    have h2 : z - p ≠ 0 := sub_ne_zero.2 hp.symm
    rw [pow_succ]
    generalize (p - a)⁻¹ ^ m = A
    field_simp
    ring
  induction m with
  | zero =>
    have h0 : HR (fun p => (p - a)⁻¹ ^ 0 * (z - p)⁻¹) a 0 := by
      simp only [pow_zero, one_mul]
      apply HR.analytic
      filter_upwards [hnz] with p hp
      have h2 : z - p ≠ 0 := sub_ne_zero.2 hp.symm
      fun_prop (disch := assumption)
    have := (((HR.powone a).add h0).cmul (z - a)⁻¹).congr (step 0)
    simpa using this
  | succ m ih =>
    have := (((HR.powtwo a m).add ih).cmul (z - a)⁻¹).congr (step (m + 1))
    convert this using 1
    ring

theorem HR.main1 {T a z : ℂ} (ha : a ^ 2 = T ^ 2) (hT : T ≠ 0) (hz : z ∈ U (T ^ 2)) (Q : Polynomial ℂ) :
    HR (fun p => (1 / (z - p) - 1 / (z - T ^ 2 / p)) * ((p - a)⁻¹ ^ 2 * Q.eval (p - a)⁻¹)) a
      ((z - a)⁻¹ ^ 2 * Q.eval (z - a)⁻¹ +
        T ^ 2 / z ^ 2 * ((T ^ 2 / z - a)⁻¹ ^ 2 * Q.eval (T ^ 2 / z - a)⁻¹)) := by
  have z0 := hz.1
  have a0 : a ≠ 0 := by rintro rfl; apply hT; simpa using ha.symm
  have hza : z ≠ a := by rintro rfl; exact hz.2 ha
  have hwa : T ^ 2 / z ≠ a := by
    intro h
    apply hz.2
    field_simp at h
    have : a * z = a * a := by linear_combination -h - ha
    rw [mul_left_cancel₀ a0 this, ha]
  induction Q using Polynomial.induction_on' with
  | add P Q h1 h2 =>
    have := h1.add h2
    simp only [Polynomial.eval_add]
    convert this using 1
    · funext p; ring
    · ring
  | monomial n c =>
    have h1 := (HR.frac hza (n + 1)).cmul c
    have h2 := (HR.frac hwa (n + 1)).cmul (c * (T ^ 2 / z ^ 2))
    have h3 := (HR.powtwo a n).cmul (-c / z)
    have h4 := ((h1.add h2).add h3).congr (f := fun p => (1 / (z - p) - 1 / (z - T ^ 2 / p)) *
      ((p - a)⁻¹ ^ 2 * (Polynomial.monomial n c).eval (p - a)⁻¹)) ?_
    · convert h4 using 1
      simp only [Polynomial.eval_monomial]
      ring
    · have hnz : ∀ᶠ p in nhds a, p ≠ z := isOpen_ne.mem_nhds hza.symm
      have hnw : ∀ᶠ p in nhds a, p ≠ T ^ 2 / z := isOpen_ne.mem_nhds hwa.symm
      have hn0 : ∀ᶠ p in nhds a, p ≠ 0 := isOpen_ne.mem_nhds a0
      filter_upwards [nhdsWithin_le_nhds hnz, nhdsWithin_le_nhds hnw, nhdsWithin_le_nhds hn0] with p p1 p2 p3
      have q1 : z - p ≠ 0 := sub_ne_zero.2 p1.symm
      have q2 : z * p - T ^ 2 ≠ 0 := by
        intro h; apply p2; field_simp; linear_combination h
      have q3 : T ^ 2 / z - p = -(z * p - T ^ 2) / z := by field_simp; ring
      have q4 : z - T ^ 2 / p = (z * p - T ^ 2) / p := by field_simp
      simp only [Polynomial.eval_monomial]
      rw [q3, q4, show n + 1 + 1 = n + 2 from rfl, pow_add]
      generalize (p - a)⁻¹ ^ n = A
      generalize (p - a)⁻¹ ^ 2 = B
      field_simp
      ring

theorem DstepN {T : ℂ} (hT : T ≠ 0) {n : ℕ} {P : (Fin (n + 1) → ℂˣ) → ℂ} (hP : Lq P) :
    ∃ R : (Fin (n + 2) → ℂˣ) → ℂ, Lq R ∧ ∀ (z b : ℂ) (w : Fin n → ℂˣ), z ∈ U (T ^ 2) → b ∈ U (T ^ 2) →
      xc (T ^ 2) z ≠ xc (T ^ 2) b →
      DifferentiableAt ℂ (fun a => pref T a * P (Fin.cons (SU T a) w)) b ∧
      2 * W02 (T ^ 2) z b * (pref T z * P (Fin.cons (SU T z) w)) +
        opD (T ^ 2) (fun a => pref T a * P (Fin.cons (SU T a) w)) z b
      = (z - T ^ 2 / z) * (pref T z * pref T b * R (Fin.cons (SU T z) (Fin.cons (SU T b) w))) := by
  induction hP with
  | mono c k =>
    obtain ⟨R0, l0, h0⟩ := Dstep1 hT (k 0)
    refine ⟨_, (l0.pull ![0, 1]).mul ((Lq.mono c (fun i : Fin n => k i.succ)).pull (fun i => i.succ.succ)), ?_⟩
    intro z b w hz hb hx
    have h0 := h0 z b hz hb hx
    set ρ : ℂ := c * ((∏ i : Fin n, w i ^ (2 * k i.succ) : ℂˣ) : ℂ) with hρ
    have e : ∀ a : ℂ, pref T a * (c * ((∏ i, (Fin.cons (SU T a) w : Fin (n + 1) → ℂˣ) i ^ (2 * k i) : ℂˣ) : ℂ)) =
        ρ * (pref T a * (SU T a : ℂ) ^ (2 * k 0)) := by
      intro a
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Units.val_mul, Units.val_zpow_eq_zpow_val, hρ]
      ring
    have hd := (hasDeriv_G hT hb (k 0)).const_mul ρ
    simp only [e]
    refine ⟨hd.differentiableAt, ?_⟩
    unfold opD ddx
    rw [hd.deriv]
    have h2 : (fun i : Fin 2 => (Fin.cons (SU T z) (Fin.cons (SU T b) w) : Fin (n + 2) → ℂˣ) (![0, 1] i)) =
        ![SU T z, SU T b] := by
      funext i
      fin_cases i <;> rfl
    have h3 : ∀ i : Fin n, (Fin.cons (SU T z) (Fin.cons (SU T b) w) : Fin (n + 2) → ℂˣ) i.succ.succ = w i :=
      fun i => rfl
    simp only [h2, h3]
    rw [← hρ]
    have h4 : ρ * (deriv (xc (T ^ 2)) b * Gx T (S T b) (k 0)) / deriv (xc (T ^ 2)) b = ρ * Gx T (S T b) (k 0) := by
      have := deriv_xc_ne hb
      field_simp
    rw [h4]
    linear_combination ρ * h0
  | @add f g _ _ h1 h2 =>
    obtain ⟨R1, l1, h1⟩ := h1
    obtain ⟨R2, l2, h2⟩ := h2
    refine ⟨_, l1.add l2, ?_⟩
    intro z b w hz hb hx
    obtain ⟨d1, h1⟩ := h1 z b w hz hb hx
    obtain ⟨d2, h2⟩ := h2 z b w hz hb hx
    have e : (fun a => pref T a * (f (Fin.cons (SU T a) w) + g (Fin.cons (SU T a) w))) =
        fun a => pref T a * f (Fin.cons (SU T a) w) + pref T a * g (Fin.cons (SU T a) w) := by
      funext a; ring
    have e' : deriv (fun a => pref T a * f (Fin.cons (SU T a) w) + pref T a * g (Fin.cons (SU T a) w)) b =
      deriv (fun a => pref T a * f (Fin.cons (SU T a) w)) b + deriv (fun a => pref T a * g (Fin.cons (SU T a) w)) b :=
      deriv_add d1 d2
    rw [e]
    refine ⟨d1.add d2, ?_⟩
    unfold opD ddx at h1 h2 ⊢
    rw [e']
    linear_combination h1 + h2

theorem prod_sub {n : ℕ} (F : ℂ → ℂ) (z : Fin n → ℂ) (J : Finset (Fin n)) :
    ∏ i, F (sub z J i) = ∏ i ∈ J, F (z i) := by
  rw [← Finset.prod_coe_sort J (fun i => F (z i)), ← (J.orderIsoOfFin rfl).toEquiv.prod_comp]
  rfl

theorem prod_split {n : ℕ} (F : ℂ → ℂ) (z : Fin n → ℂ) (J : Finset (Fin n)) :
    (∏ i, F (sub z J i)) * ∏ i, F (sub z Jᶜ i) = ∏ i, F (z i) := by
  rw [prod_sub, prod_sub, Finset.prod_mul_prod_compl]

theorem sub_mem' {n : ℕ} (z : Fin n → ℂ) (J : Finset (Fin n)) (i : Fin J.card) :
    ∃ j ∈ J, sub z J i = z j := ⟨_, Finset.orderEmbOfFin_mem J rfl i, rfl⟩

theorem sub_U {n : ℕ} {t : ℂ} {z : Fin n → ℂ} (hz : ∀ i, z i ∈ U t) (J : Finset (Fin n)) (i : Fin J.card) :
    sub z J i ∈ U t := hz _

theorem sub_single {n : ℕ} (z : Fin n → ℂ) (j : Fin n) (i : Fin ({j} : Finset (Fin n)).card) :
    sub z {j} i = z j := by
  obtain ⟨k, hk, h⟩ := sub_mem' z {j} i
  rw [h, Finset.mem_singleton.1 hk]

/-- a function of the form `∏ pref * Laurent polynomial` -/
def Gd (T : ℂ) {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ P : (Fin n → ℂˣ) → ℂ, Lq P ∧ ∀ z, (∀ i, z i ∈ U (T ^ 2)) →
    f z = (∏ i, pref T (z i)) * P (fun i => SU T (z i))

/-- term of the splitting sum -/
noncomputable def tm (V : Fam) (g : ℕ) {n : ℕ} (z : Fin n → ℂ) (p : ℂ) (q : ℕ) (J : Finset (Fin n)) : ℂ :=
  if (q = 0 ∧ J = ∅) ∨ (g - q = 0 ∧ Jᶜ = ∅) then 0
    else V q (J.card + 1) (Fin.cons p (sub z J)) * V (g - q) (Jᶜ.card + 1) (Fin.cons p (sub z Jᶜ))

noncomputable def fj (V : Fam) (g : ℕ) {n : ℕ} (z : Fin n → ℂ) (j : Fin n) (a : ℂ) : ℂ :=
  V g (({j}ᶜ : Finset (Fin n)).card + 1) (Fin.cons a (sub z {j}ᶜ))

theorem cons_U {n : ℕ} {t p : ℂ} {z : Fin n → ℂ} (hp : p ∈ U t) (hz : ∀ i, z i ∈ U t) :
    ∀ i, (Fin.cons p z : Fin (n + 1) → ℂ) i ∈ U t := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hp
  · exact hz i

theorem V02 {V : Fam} {t : ℂ} (h : ∀ z, V 0 2 z = W02 t (z 0) (z 1)) (m : ℕ) (hm : m = 1) (a c : ℂ)
    (u : Fin m → ℂ) (hu : ∀ i, u i = c) : V 0 (m + 1) (Fin.cons a u) = W02 t a c := by
  subst hm
  rw [h]
  congr 1
  exact hu 0

/-- `1/(p - t/p)` times `pref` is a Laurent polynomial -/
theorem pref_div {T p : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) :
    pref T p = (p - T ^ 2 / p) * (((SU T p : ℂ) ^ 2 - 1) ^ 3 * ((SU T p : ℂ) ^ 2)⁻¹ * (1 / (4 * T))) := by
  rw [SU_coe hp]
  unfold pref
  obtain ⟨s, s0, s1, s2, ez, es⟩ := param hT hp
  have e4 : p - T ^ 2 / p = 4 * T * s / ((s - 1) * (s + 1)) := by rw [ez]; field_simp; ring
  rw [e4, es]
  field_simp
  ring

theorem sumsel1 {g n : ℕ} (X : Fin n → ℂ) :
    ∑ q : Fin (g + 1), ∑ J : Finset (Fin n), ∑ j, (if (q : ℕ) = 0 ∧ J = {j} then X j else 0) = ∑ j, X j := by
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_comm]
    simp
  · intro q _ hq
    have : (q : ℕ) ≠ 0 := fun h => hq (Fin.ext h)
    simp [this]
  · simp

theorem sumsel2 {g n : ℕ} (X : Fin n → ℂ) :
    ∑ q : Fin (g + 1), ∑ J : Finset (Fin n), ∑ j, (if g - (q : ℕ) = 0 ∧ Jᶜ = {j} then X j else 0) = ∑ j, X j := by
  rw [Finset.sum_eq_single (Fin.last g)]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ J : Finset (Fin n), (Jᶜ = {j}) = (J = {j}ᶜ) := fun J => by
      rw [eq_iff_iff]; constructor
      · intro h; rw [← h, compl_compl]
      · intro h; rw [h, compl_compl]
    simp [this]
  · intro q _ hq
    have : g - (q : ℕ) ≠ 0 := by
      intro h; apply hq; apply Fin.ext; have := q.2; simp; omega
    simp [this]
  · simp

/-- lower members of the family have the right form -/
structure Low (T : ℂ) (V : Fam) (g n : ℕ) : Prop where
  h02 : ∀ z, V 0 2 z = W02 (T ^ 2) (z 0) (z 1)
  gd : ∀ g' n', 2 * g' + n' < 2 * g + n → (g', n') ≠ (0, 0) → (g', n') ≠ (0, 1) → Gd T (V g' (n' + 1))

theorem compl_card {n : ℕ} (J : Finset (Fin n)) : J.card + Jᶜ.card = n := by
  have := Finset.card_add_card_compl J
  simpa using this

/-- an index map for a tuple with a distinguished first point -/
theorem pull_cons {n : ℕ} {T : ℂ} (z0 : ℂ) (z : Fin n → ℂ) (J : Finset (Fin n)) :
    (fun i => SU T ((Fin.cons z0 (sub z J) : Fin (J.card + 1) → ℂ) i)) =
      fun i => (Fin.cons (SU T z0) (fun i => SU T (z i)) : Fin (n + 1) → ℂˣ)
        ((Fin.cons 0 (fun i => (J.orderEmbOfFin rfl i).succ) : Fin (J.card + 1) → Fin (n + 1)) i) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem term {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : Low T V g n) (h1 : (g, n) ≠ (0, 0)) (h2 : (g, n) ≠ (0, 1))
    (h3 : (g, n) ≠ (0, 2)) (q : Fin (g + 1)) (J : Finset (Fin n)) :
    ∃ R : (Fin (n + 1) → ℂˣ) → ℂ, Lq R ∧ ∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
      tm V g z z0 q J = (z0 - T ^ 2 / z0) * (pref T z0 * (∏ i, pref T (z i)) *
          R (Fin.cons (SU T z0) (fun i => SU T (z i))))
        + (∑ j, if (q : ℕ) = 0 ∧ J = {j} then W02 (T ^ 2) z0 (z j) * fj V g z j z0 else 0)
        + ∑ j, if g - (q : ℕ) = 0 ∧ Jᶜ = {j} then W02 (T ^ 2) z0 (z j) * fj V g z j z0 else 0 := by
  have hc := compl_card J
  have hq := q.2
  have nq : ∀ j : Fin n, n ≠ 0 := fun j h => by subst h; exact j.elim0
  by_cases hcond : ((q : ℕ) = 0 ∧ J = ∅) ∨ (g - (q : ℕ) = 0 ∧ Jᶜ = ∅)
  · refine ⟨_, Lq.const 0, fun z0 z _ _ => ?_⟩
    have a1 : ∀ j : Fin n, ¬ ((q : ℕ) = 0 ∧ J = {j}) := by
      rintro j ⟨a, b⟩
      rcases hcond with h | h
      · rw [h.2] at b; exact (Finset.singleton_ne_empty j) b.symm
      · rw [b] at hc h
        rw [h.2] at hc
        simp at hc
        apply h2; simp; omega
    have a2 : ∀ j : Fin n, ¬ (g - (q : ℕ) = 0 ∧ Jᶜ = {j}) := by
      rintro j ⟨a, b⟩
      rcases hcond with h | h
      · rw [b, h.2] at hc
        simp at hc
        apply h2; simp; omega
      · rw [h.2] at b; exact (Finset.singleton_ne_empty j) b.symm
    simp only [tm, if_pos hcond, a1, a2, if_false, Finset.sum_const_zero]
    simp
  · by_cases hA : (q : ℕ) = 0 ∧ ∃ j, J = {j}
    · obtain ⟨hq0, j, rfl⟩ := hA
      refine ⟨_, Lq.const 0, fun z0 z _ _ => ?_⟩
      have a2 : ∀ i : Fin n, ¬ (g - (q : ℕ) = 0 ∧ ({j} : Finset (Fin n))ᶜ = {i}) := by
        rintro i ⟨a, b⟩
        rw [b] at hc
        simp at hc
        apply h3; simp; omega
      have a1 : ∀ i : Fin n, ((q : ℕ) = 0 ∧ ({j} : Finset (Fin n)) = {i}) = (j = i) := by
        intro i; simp [hq0]
      simp only [a1, a2, tm, if_neg hcond, if_false, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hq0, V02 hV.h02 _ (by simp) z0 (z j) _ (sub_single z j)]
      simp [fj]
    · by_cases hB : g - (q : ℕ) = 0 ∧ ∃ j, Jᶜ = {j}
      · obtain ⟨hq0, j, hj⟩ := hB
        obtain rfl : J = {j}ᶜ := by rw [← hj, compl_compl]
        refine ⟨_, Lq.const 0, fun z0 z _ _ => ?_⟩
        have a1 : ∀ i : Fin n, ¬ ((q : ℕ) = 0 ∧ ({j} : Finset (Fin n))ᶜ = {i}) := by
          rintro i ⟨a, b⟩
          exact hA ⟨a, i, b⟩
        have a2 : ∀ i : Fin n, (g - (q : ℕ) = 0 ∧ ({j} : Finset (Fin n))ᶜᶜ = {i}) = (j = i) := by
          intro i; simp [hq0]
        simp only [a1, a2, tm, if_neg hcond, if_false, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hqg : (q : ℕ) = g := by omega
        have h4 : ∀ i, sub z ({j} : Finset (Fin n))ᶜᶜ i = z j := by
          intro i
          obtain ⟨k, hk, h⟩ := sub_mem' z _ i
          rw [compl_compl] at hk
          rw [h, Finset.mem_singleton.1 hk]
        rw [hq0, V02 hV.h02 _ (by simp) z0 (z j) _ h4, hqg]
        simp [fj, mul_comm]
      · have hJ0 : J.card = 0 ↔ J = ∅ := Finset.card_eq_zero
        have hJ0' : Jᶜ.card = 0 ↔ Jᶜ = ∅ := Finset.card_eq_zero
        have hJ1 : J.card = 1 ↔ ∃ j, J = {j} := Finset.card_eq_one
        have hJ1' : Jᶜ.card = 1 ↔ ∃ j, Jᶜ = {j} := Finset.card_eq_one
        rw [← hJ0, ← hJ0'] at hcond
        rw [← hJ1] at hA
        rw [← hJ1'] at hB
        obtain ⟨P1, l1, p1⟩ := hV.gd q J.card (by omega) (fun h => hcond (Or.inl (by rwa [Prod.mk.injEq] at h)))
          (fun h => hA (by rwa [Prod.mk.injEq] at h))
        obtain ⟨P2, l2, p2⟩ := hV.gd (g - q) Jᶜ.card (by omega) (fun h => hcond (Or.inr (by rwa [Prod.mk.injEq] at h)))
          (fun h => hB (by rwa [Prod.mk.injEq] at h))
        refine ⟨_, ((((((Lq.sq 0).sub (Lq.const 1)).pow 3).mul (Lq.isq 0)).mul (Lq.const (1 / (4 * T)))).mul
          ((l1.pull (Fin.cons 0 (fun i => (J.orderEmbOfFin rfl i).succ))).mul
          (l2.pull (Fin.cons 0 (fun i => (Jᶜ.orderEmbOfFin rfl i).succ))))), fun z0 z hz0 hz => ?_⟩
        have a1 : ∀ i : Fin n, ¬ ((q : ℕ) = 0 ∧ J = {i}) := by
          rintro i ⟨a, b⟩
          exact hA ⟨a, hJ1.2 ⟨i, b⟩⟩
        have a2 : ∀ i : Fin n, ¬ (g - (q : ℕ) = 0 ∧ Jᶜ = {i}) := by
          rintro i ⟨a, b⟩
          exact hB ⟨a, hJ1'.2 ⟨i, b⟩⟩
        rw [hJ0, hJ0'] at hcond
        simp only [a1, a2, tm, if_neg hcond, if_false, Finset.sum_const_zero, add_zero]
        rw [p1 _ (cons_U hz0 (sub_U hz J)), p2 _ (cons_U hz0 (sub_U hz Jᶜ)), pull_cons, pull_cons,
          ← prod_split (pref T) z J, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        generalize P1 _ = A1
        generalize P2 _ = A2
        generalize ∏ i, pref T (sub z J i) = B1
        generalize ∏ i, pref T (sub z Jᶜ i) = B2
        have e := pref_div hT hz0
        generalize (((SU T z0 : ℂ) ^ 2 - 1) ^ 3 * ((SU T z0 : ℂ) ^ 2)⁻¹ * (1 / (4 * T))) = Y at e ⊢
        linear_combination (pref T z0 * B1 * B2 * A1 * A2) * e

theorem opD_congr {t : ℂ} {f f' : ℂ → ℂ} {a b : ℂ} (h1 : f a = f' a) (h2 : f =ᶠ[nhds b] f') :
    opD t f a b = opD t f' a b := by
  unfold opD ddx
  rw [h1, h2.eq_of_nhds, h2.deriv_eq]

theorem opD_cmul {t : ℂ} (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) : opD t (fun x => c * f x) a b = c * opD t f a b := by
  unfold opD ddx
  rw [deriv_const_mul_field]
  ring

theorem jpart {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : Low T V g n) (h1 : (g, n) ≠ (0, 0)) (h2 : (g, n) ≠ (0, 1))
    (h3 : (g, n) ≠ (0, 2)) (j : Fin n) :
    ∃ R : (Fin (n + 1) → ℂˣ) → ℂ, Lq R ∧ ∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
      (∀ i, xc (T ^ 2) z0 ≠ xc (T ^ 2) (z i)) →
      2 * (W02 (T ^ 2) z0 (z j) * fj V g z j z0) + opD (T ^ 2) (fj V g z j) z0 (z j) =
        (z0 - T ^ 2 / z0) * (pref T z0 * (∏ i, pref T (z i)) * R (Fin.cons (SU T z0) (fun i => SU T (z i)))) := by
  have hc := compl_card ({j} : Finset (Fin n))
  rw [Finset.card_singleton] at hc
  obtain ⟨P, l, hP⟩ := hV.gd g ({j}ᶜ : Finset (Fin n)).card (by omega)
    (fun h => h2 (by rw [Prod.mk.injEq] at h ⊢; omega)) (fun h => h3 (by rw [Prod.mk.injEq] at h ⊢; omega))
  obtain ⟨R, lR, hR⟩ := DstepN hT l
  refine ⟨_, lR.pull (Fin.cons 0 (Fin.cons j.succ (fun i => ((({j}ᶜ : Finset (Fin n)).orderEmbOfFin rfl) i).succ))), ?_⟩
  intro z0 z hz0 hz hx
  set w : Fin ({j}ᶜ : Finset (Fin n)).card → ℂˣ := fun i => SU T (sub z {j}ᶜ i) with hw
  obtain ⟨-, hR⟩ := hR z0 (z j) w hz0 (hz j) (hx j)
  set C := ∏ i, pref T (sub z {j}ᶜ i) with hC
  have e : ∀ a ∈ U (T ^ 2), fj V g z j a = C * (pref T a * P (Fin.cons (SU T a) w)) := by
    intro a ha
    unfold fj
    rw [hP _ (cons_U ha (sub_U hz _)), Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have : (fun i => SU T ((Fin.cons a (sub z {j}ᶜ) : Fin (({j}ᶜ : Finset (Fin n)).card + 1) → ℂ) i)) =
        Fin.cons (SU T a) w := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rw [this]; ring
  have e2 : (fun i => (Fin.cons (SU T z0) (fun i => SU T (z i)) : Fin (n + 1) → ℂˣ)
      ((Fin.cons 0 (Fin.cons j.succ (fun i => ((({j}ᶜ : Finset (Fin n)).orderEmbOfFin rfl) i).succ)) :
        Fin (({j}ᶜ : Finset (Fin n)).card + 2) → Fin (n + 1)) i)) = Fin.cons (SU T z0) (Fin.cons (SU T (z j)) w) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [e2, opD_congr (e z0 hz0) (Filter.eventually_of_mem ((U_open _).mem_nhds (hz j)) e), opD_cmul, e z0 hz0]
  have e3 : ∏ i, pref T (z i) = pref T (z j) * C := by
    rw [hC, ← prod_split (pref T) z {j}, prod_sub (pref T) z {j}, Finset.prod_singleton]
  rw [e3]
  linear_combination C * hR

theorem W02_diag {T p : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) :
    W02 (T ^ 2) p p = pref T p * pref T p * (1 / (256 * T ^ 2) * ((SU T p : ℂ) ^ 2)⁻¹) := by
  rw [SU_coe hp]
  unfold pref W02
  obtain ⟨s, s0, s1, s2, ez, es⟩ := param hT hp
  have e1 : p * p - T ^ 2 = 4 * T ^ 2 * s / (s - 1) ^ 2 := by rw [ez]; field_simp; ring
  have e2 : p ^ 2 - T ^ 2 = 4 * T ^ 2 * s / (s - 1) ^ 2 := by rw [ez]; field_simp; ring
  rw [e1, e2, es, ez]
  field_simp
  ring

theorem gpart {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : Low T V g n) (h1 : (g, n) ≠ (0, 0)) :
    ∃ R : (Fin (n + 1) → ℂˣ) → ℂ, Lq R ∧ ∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
      (if g = 0 then 0 else V (g - 1) (n + 2) (Fin.cons z0 (Fin.cons z0 z))) =
        (z0 - T ^ 2 / z0) * (pref T z0 * (∏ i, pref T (z i)) * R (Fin.cons (SU T z0) (fun i => SU T (z i)))) := by
  by_cases hg : g = 0
  · exact ⟨_, Lq.const 0, fun z0 z _ _ => by simp [hg]⟩
  have key : ∃ P : (Fin (n + 1) → ℂˣ) → ℂ, Lq P ∧ ∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) →
      (∀ i, z i ∈ U (T ^ 2)) → V (g - 1) (n + 2) (Fin.cons z0 (Fin.cons z0 z)) =
        pref T z0 * (pref T z0 * ∏ i, pref T (z i)) * P (Fin.cons (SU T z0) (fun i => SU T (z i))) := by
    by_cases h : g = 1 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, (Lq.const (1 / (256 * T ^ 2))).mul (Lq.isq 0), fun z0 z hz0 _ => ?_⟩
      have := hV.h02 (Fin.cons z0 (Fin.cons z0 z))
      simp only [Nat.sub_self]
      rw [this]
      simp only [Fin.cons_zero, Finset.univ_eq_empty, Finset.prod_empty]
      rw [mul_one, ← W02_diag hT hz0]
      rfl
    · obtain ⟨P, l, hP⟩ := hV.gd (g - 1) (n + 1) (by omega) (by simp) (fun h' => h (by rw [Prod.mk.injEq] at h'; omega))
      refine ⟨_, l.pull (Fin.cons 0 id), fun z0 z hz0 hz => ?_⟩
      rw [hP _ (cons_U hz0 (cons_U hz0 hz)), Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 2
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  obtain ⟨P, l, hP⟩ := key
  refine ⟨_, ((((Lq.sq 0).sub (Lq.const 1)).pow 3).mul (Lq.isq 0)).mul (Lq.const (1 / (4 * T))) |>.mul l,
    fun z0 z hz0 hz => ?_⟩
  rw [if_neg hg, hP z0 z hz0 hz]
  change _ = (z0 - T ^ 2 / z0) * (pref T z0 * (∏ i, pref T (z i)) *
    (((SU T z0 : ℂ) ^ 2 - 1) ^ 3 * ((SU T z0 : ℂ) ^ 2)⁻¹ * (1 / (4 * T)) *
      P (Fin.cons (SU T z0) (fun i => SU T (z i)))))
  have e := pref_div hT hz0
  generalize (((SU T z0 : ℂ) ^ 2 - 1) ^ 3 * ((SU T z0 : ℂ) ^ 2)⁻¹ * (1 / (4 * T))) = Y at e ⊢
  linear_combination (pref T z0 * (∏ i, pref T (z i)) * P (Fin.cons (SU T z0) (fun i => SU T (z i)))) * e

/-- the right side of the quadratic recursion -/
noncomputable def rhs (t : ℂ) (V : Fam) (g : ℕ) {n : ℕ} (z0 : ℂ) (z : Fin n → ℂ) : ℂ :=
  (∑ j : Fin n, opD t (fj V g z j) z0 (z j))
      + (if g = 0 then 0 else V (g - 1) (n + 2) (Fin.cons z0 (Fin.cons z0 z)))
      + ∑ q : Fin (g + 1), ∑ J : Finset (Fin n), tm V g z z0 q J

theorem QRstep {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : Low T V g n) (h1 : (g, n) ≠ (0, 0))
    (h2 : (g, n) ≠ (0, 1)) (h3 : (g, n) ≠ (0, 2)) :
    ∃ P : (Fin (n + 1) → ℂˣ) → ℂ, Lq P ∧ ∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
      (∀ i, xc (T ^ 2) z0 ≠ xc (T ^ 2) (z i)) →
      rhs (T ^ 2) V g z0 z =
        (z0 - T ^ 2 / z0) * (pref T z0 * (∏ i, pref T (z i)) * P (Fin.cons (SU T z0) (fun i => SU T (z i)))) := by
  choose R lR hR using term hT hV h1 h2 h3
  choose Q lQ hQ using jpart hT hV h1 h2 h3
  obtain ⟨G, lG, hG⟩ := gpart hT hV h1
  refine ⟨_, ((Lq.sum Finset.univ fun j _ => lQ j).add lG).add
    (Lq.sum Finset.univ fun q _ => Lq.sum Finset.univ fun J _ => lR q J), fun z0 z hz0 hz hx => ?_⟩
  unfold rhs
  rw [hG z0 z hz0 hz]
  have e1 : ∑ q : Fin (g + 1), ∑ J : Finset (Fin n), tm V g z z0 q J =
      (∑ q : Fin (g + 1), ∑ J : Finset (Fin n), (z0 - T ^ 2 / z0) * (pref T z0 * (∏ i, pref T (z i)) *
          R q J (Fin.cons (SU T z0) (fun i => SU T (z i)))))
        + ∑ j, W02 (T ^ 2) z0 (z j) * fj V g z j z0 + ∑ j, W02 (T ^ 2) z0 (z j) * fj V g z j z0 := by
    have s1 := sumsel1 (g := g) (fun j => W02 (T ^ 2) z0 (z j) * fj V g z j z0)
    have s2 := sumsel2 (g := g) (fun j => W02 (T ^ 2) z0 (z j) * fj V g z j z0)
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun J _ => hR q J z0 z hz0 hz]
    simp only [Finset.sum_add_distrib]
    rw [s1, s2]
  have e2 : ∑ j : Fin n, opD (T ^ 2) (fj V g z j) z0 (z j) =
      ∑ j, ((z0 - T ^ 2 / z0) * (pref T z0 * (∏ i, pref T (z i)) * Q j (Fin.cons (SU T z0) (fun i => SU T (z i)))))
      - ∑ j, W02 (T ^ 2) z0 (z j) * fj V g z j z0 - ∑ j, W02 (T ^ 2) z0 (z j) * fj V g z j z0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hQ j z0 z hz0 hz hx]; ring
  rw [e1, e2]
  simp only [← Finset.mul_sum]
  ring

theorem Lq.even {n : ℕ} {P : (Fin n → ℂˣ) → ℂ} (hP : Lq P) {s s' : Fin n → ℂˣ}
    (h : ∀ i, (s i) ^ 2 = (s' i) ^ 2) : P s = P s' := by
  induction hP with
  | mono c k =>
    have : ∀ i, s i ^ (2 * k i) = s' i ^ (2 * k i) := fun i => by
      rw [zpow_mul, zpow_mul]
      have := h i
      norm_cast at this ⊢
      rw [this]
    simp only [this]
  | add _ _ h1 h2 => simp only [h1, h2]

theorem sg_U {T p : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) : sg (T ^ 2) p ∈ U (T ^ 2) := by
  obtain ⟨h0, h1⟩ := hp
  refine ⟨div_ne_zero (pow_ne_zero 2 hT) h0, fun h => h1 ?_⟩
  unfold sg at h
  have hT2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT
  field_simp at h
  have h3 : T ^ 2 * (p ^ 2 - T ^ 2) = 0 := by linear_combination -T ^ 2 * h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hT2
  · exact sub_eq_zero.1 h4

theorem S_sg {T p : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) : S T (sg (T ^ 2) p) = -S T p := by
  obtain ⟨h0, h1, h2⟩ := U_ne hp
  obtain ⟨g0, g1, g2⟩ := U_ne (sg_U hT hp)
  unfold S
  unfold sg at *
  rw [div_eq_iff g1, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff h1]
  field_simp
  ring

theorem pref_sg {T p : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) : pref T (sg (T ^ 2) p) = -pref T p := by
  unfold pref
  rw [S_sg hT hp, neg_sq, div_neg]

theorem Gd.odd {T : ℂ} (hT : T ≠ 0) {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Gd T f) (z : Fin n → ℂ)
    (hz : ∀ i, z i ∈ U (T ^ 2)) (k : Fin n) : f (Function.update z k (sg (T ^ 2) (z k))) = -f z := by
  obtain ⟨P, l, hP⟩ := hf
  have hz' : ∀ i, Function.update z k (sg (T ^ 2) (z k)) i ∈ U (T ^ 2) := by
    intro i
    by_cases h : i = k
    · subst h; simpa using sg_U hT (hz i)
    · simpa [h] using hz i
  rw [hP _ hz, hP _ hz']
  have e1 : P (fun i => SU T (Function.update z k (sg (T ^ 2) (z k)) i)) = P (fun i => SU T (z i)) := by
    apply l.even
    intro i
    by_cases h : i = k
    · subst h
      ext
      simp only [Function.update_self, Units.val_pow_eq_pow_val]
      rw [SU_coe (sg_U hT (hz i)), SU_coe (hz i), S_sg hT (hz i), neg_sq]
    · simp [h]
  rw [e1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i => pref T (z i)) (Finset.mem_univ k)]
  have e2 : ∏ i ∈ Finset.univ.erase k, pref T (Function.update z k (sg (T ^ 2) (z k)) i) =
      ∏ i ∈ Finset.univ.erase k, pref T (z i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e2, Function.update_self, pref_sg hT (hz k)]
  ring

theorem deriv_sg {t p : ℂ} (hp : p ≠ 0) : deriv (sg t) p = -t / p ^ 2 := by
  have : HasDerivAt (sg t) _ p := (hasDerivAt_const p t).div (hasDerivAt_id p) hp
  rw [this.deriv]
  simp only [id, zero_mul, mul_one, zero_sub]

theorem xc_ne {t a b : ℂ} (ha : a ∈ U t) (hb : b ∈ U t) (h : xc t a ≠ xc t b) : a - b ≠ 0 ∧ a * b - t ≠ 0 := by
  refine ⟨fun h1 => h ?_, fun h1 => h ?_⟩
  · rw [sub_eq_zero.1 h1]
  · unfold xc
    have a0 := ha.1
    have b0 := hb.1
    have : t = a * b := by linear_combination -h1
    rw [this]; field_simp; ring

/-- the lower invariants are given by the family -/
structure LowE (T : ℂ) (V : Fam) (g n : ℕ) : Prop extends Low T V g n where
  om : ∀ g' n', 2 * g' + n' < 2 * g + n → (g', n') ≠ (0, 0) → (g', n') ≠ (0, 1) → ∀ z : Fin (n' + 1) → ℂ,
    (∀ i, z i ∈ U (T ^ 2)) →
    omegaEO (T ^ 2) T g' (n' + 1) z = V g' (n' + 1) z * ∏ i, deriv (xc (T ^ 2)) (z i)

theorem om02 (t T : ℂ) (z : Fin 2 → ℂ) : omegaEO t T 0 2 z = 1 / (z 0 - z 1) ^ 2 := by
  rw [omegaEO]

theorem E02 {t T : ℂ} (m : ℕ) (hm : m = 1) (a c : ℂ)
    (u : Fin m → ℂ) (hu : ∀ i, u i = c) : omegaEO t T 0 (m + 1) (Fin.cons a u) = 1 / (a - c) ^ 2 := by
  subst hm
  rw [om02]
  have : (Fin.cons a u : Fin 2 → ℂ) 1 = c := hu 0
  rw [this]; rfl

theorem fact1 {T : ℂ} {V : Fam} {g n : ℕ} (hV : LowE T V g n) {g' m : ℕ} (hl : 2 * g' + m < 2 * g + n)
    (h0 : (g', m) ≠ (0, 0)) {p c : ℂ} {u : Fin m → ℂ} (hp : p ∈ U (T ^ 2)) (hu : ∀ i, u i ∈ U (T ^ 2))
    (hx : ∀ i, xc (T ^ 2) p ≠ xc (T ^ 2) (u i)) (hc : (g', m) = (0, 1) → ∀ i, u i = c) :
    omegaEO (T ^ 2) T g' (m + 1) (Fin.cons p u) = deriv (xc (T ^ 2)) p * (∏ i, deriv (xc (T ^ 2)) (u i)) *
      (V g' (m + 1) (Fin.cons p u) +
        if (g', m) = (0, 1) then 1 / (xc (T ^ 2) p - xc (T ^ 2) c) ^ 2 else 0) := by
  by_cases h : (g', m) = (0, 1)
  · specialize hc h
    rw [if_pos h]
    rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [E02 1 rfl p c u hc, V02 hV.h02 1 rfl p c u hc]
    have hx := hx 0
    have hu := hu 0
    rw [hc 0] at hx hu
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, hc 0]
    obtain ⟨e1, e2⟩ := xc_ne hp hu hx
    rw [deriv_xc hp.1, deriv_xc hu.1]
    have p0 := hp.1
    have c0 := hu.1
    have p1 := sub_ne_zero.2 hp.2
    have c1 := sub_ne_zero.2 hu.2
    have e3 : xc (T ^ 2) p - xc (T ^ 2) c = (p - c) * (p * c - T ^ 2) / (p * c) := by
      unfold xc; field_simp; ring
    rw [e3]
    unfold W02
    field_simp
    ring
  · rw [if_neg h, hV.om g' m hl h0 h _ (cons_U hp hu), Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, add_zero]
    ring

theorem xc_sg_deriv {T p : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) :
    deriv (sg (T ^ 2)) p * deriv (xc (T ^ 2)) (sg (T ^ 2) p) = deriv (xc (T ^ 2)) p := by
  rw [deriv_sg hp.1, deriv_xc hp.1, deriv_xc (sg_U hT hp).1]
  unfold sg
  have := hp.1
  field_simp
  ring

theorem fact2 {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : LowE T V g n) {g' m : ℕ} (hl : 2 * g' + m < 2 * g + n)
    (h0 : (g', m) ≠ (0, 0)) {p : ℂ} {u : Fin m → ℂ} (hp : p ∈ U (T ^ 2)) (hu : ∀ i, u i ∈ U (T ^ 2))
    (hx : ∀ i, xc (T ^ 2) p ≠ xc (T ^ 2) (u i)) :
    deriv (sg (T ^ 2)) p * omegaEO (T ^ 2) T g' (m + 1) (Fin.cons (sg (T ^ 2) p) u) =
      -(deriv (xc (T ^ 2)) p * (∏ i, deriv (xc (T ^ 2)) (u i)) * V g' (m + 1) (Fin.cons p u)) := by
  by_cases h : (g', m) = (0, 1)
  · rw [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hc : ∀ i, u i = u 0 := fun i => by rw [Subsingleton.elim i 0]
    rw [E02 1 rfl _ _ u hc, V02 hV.h02 1 rfl p _ u hc]
    have hx := hx 0
    have hu := hu 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    generalize u 0 = c at *
    obtain ⟨e1, e2⟩ := xc_ne hp hu hx
    rw [deriv_xc hp.1, deriv_xc hu.1, deriv_sg hp.1]
    have p0 := hp.1
    have c0 := hu.1
    have p1 := sub_ne_zero.2 hp.2
    have c1 := sub_ne_zero.2 hu.2
    have e3 : sg (T ^ 2) p - c = -(p * c - T ^ 2) / p := by
      unfold sg; field_simp; ring
    rw [e3]
    unfold W02
    field_simp
  · rw [hV.om g' m hl h0 h _ (cons_U (sg_U hT hp) hu), Fin.prod_univ_succ]
    have e := (hV.gd g' m hl h0 h).odd hT (Fin.cons p u) (cons_U hp hu) 0
    rw [Fin.update_cons_zero] at e
    simp only [Fin.cons_zero, Fin.cons_succ] at e ⊢
    rw [e]
    linear_combination (-(V g' (m + 1) (Fin.cons p u) * ∏ i, deriv (xc (T ^ 2)) (u i))) * xc_sg_deriv hT hp

/-- the first term of the bracket -/
theorem apart {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : LowE T V g n) 
    {p : ℂ} {z : Fin n → ℂ} (hp : p ∈ U (T ^ 2)) (hz : ∀ i, z i ∈ U (T ^ 2)) (hg : g ≠ 0) :
    deriv (sg (T ^ 2)) p * omegaEO (T ^ 2) T (g - 1) (n + 2) (Fin.cons p (Fin.cons (sg (T ^ 2) p) z)) =
      -(deriv (xc (T ^ 2)) p ^ 2 * (∏ i, deriv (xc (T ^ 2)) (z i)) *
        V (g - 1) (n + 2) (Fin.cons p (Fin.cons p z))) := by
  by_cases h : g = 1 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    have h1 := hV.h02 (Fin.cons p (Fin.cons p z))
    have h2 := om02 (T ^ 2) T (Fin.cons p (Fin.cons (sg (T ^ 2) p) z))
    simp only [Nat.sub_self]
    rw [h1, h2]
    change _ * (1 / (p - sg (T ^ 2) p) ^ 2) = -(_ * _ * W02 (T ^ 2) p p)
    rw [deriv_xc hp.1, deriv_sg hp.1]
    have p0 := hp.1
    have p1 := sub_ne_zero.2 hp.2
    have e3 : p - sg (T ^ 2) p = (p ^ 2 - T ^ 2) / p := by
      unfold sg; field_simp
    have e4 : p * p - T ^ 2 = p ^ 2 - T ^ 2 := by ring
    rw [e3]
    unfold W02
    rw [e4]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    field_simp
  · have h0 : (g - 1, n + 1) ≠ (0, 0) := by simp
    have h1 : (g - 1, n + 1) ≠ (0, 1) := fun h' => h (by rw [Prod.mk.injEq] at h'; omega)
    have hl : 2 * (g - 1) + (n + 1) < 2 * g + n := by omega
    rw [hV.om (g - 1) (n + 1) hl h0 h1 _ (cons_U hp (cons_U (sg_U hT hp) hz)), Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e := (hV.gd (g - 1) (n + 1) hl h0 h1).odd hT (Fin.cons p (Fin.cons p z)) (cons_U hp (cons_U hp hz)) (Fin.succ 0)
    rw [← Fin.cons_update] at e
    simp only [Fin.cons_succ, Fin.cons_zero] at e ⊢
    rw [Fin.update_cons_zero] at e
    rw [e]
    linear_combination (-(V (g - 1) (n + 2) (Fin.cons p (Fin.cons p z)) * deriv (xc (T ^ 2)) p *
      ∏ i, deriv (xc (T ^ 2)) (z i))) * xc_sg_deriv hT hp

/-- a term of the splitting sum in the topological recursion -/
theorem eterm {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : LowE T V g n) (h2 : (g, n) ≠ (0, 1))
    {p : ℂ} {z : Fin n → ℂ} (hp : p ∈ U (T ^ 2)) (hz : ∀ i, z i ∈ U (T ^ 2))
    (hx : ∀ i, xc (T ^ 2) p ≠ xc (T ^ 2) (z i)) (q : Fin (g + 1)) (J : Finset (Fin n)) :
    deriv (sg (T ^ 2)) p * (if ((q : ℕ) = 0 ∧ J = ∅) ∨ (g - (q : ℕ) = 0 ∧ Jᶜ = ∅) then 0
          else omegaEO (T ^ 2) T q (J.card + 1) (Fin.cons p (sub z J)) *
            omegaEO (T ^ 2) T (g - q) (Jᶜ.card + 1) (Fin.cons (sg (T ^ 2) p) (sub z Jᶜ))) =
      -(deriv (xc (T ^ 2)) p ^ 2 * (∏ i, deriv (xc (T ^ 2)) (z i)) * (tm V g z p q J +
        ∑ j, if (q : ℕ) = 0 ∧ J = {j} then fj V g z j p / (xc (T ^ 2) p - xc (T ^ 2) (z j)) ^ 2 else 0)) := by
  have hc := compl_card J
  have hq := q.2
  by_cases hcond : ((q : ℕ) = 0 ∧ J = ∅) ∨ (g - (q : ℕ) = 0 ∧ Jᶜ = ∅)
  · have nq : ∀ j : Fin n, n ≠ 0 := fun j h => by subst h; exact j.elim0
    have a1 : ∀ j : Fin n, ¬ ((q : ℕ) = 0 ∧ J = {j}) := by
      rintro j ⟨a, b⟩
      rcases hcond with h | h
      · rw [h.2] at b; exact (Finset.singleton_ne_empty j) b.symm
      · rw [b] at hc h
        rw [h.2] at hc
        simp at hc
        apply h2; simp; omega
    simp only [tm, if_pos hcond, a1, if_false, Finset.sum_const_zero]
    simp
  · have hJ0 : J.card = 0 ↔ J = ∅ := Finset.card_eq_zero
    have hJ0' : Jᶜ.card = 0 ↔ Jᶜ = ∅ := Finset.card_eq_zero
    have c1 := hcond
    rw [← hJ0, ← hJ0'] at c1
    have hx1 : ∀ i, xc (T ^ 2) p ≠ xc (T ^ 2) (sub z J i) := fun i => hx _
    have hx2 : ∀ i, xc (T ^ 2) p ≠ xc (T ^ 2) (sub z Jᶜ i) := fun i => hx _
    have f2 := fact2 hT hV (g' := g - q) (m := Jᶜ.card) (by omega)
      (fun h => c1 (Or.inr (by rwa [Prod.mk.injEq] at h))) hp (sub_U hz Jᶜ) hx2
    rw [if_neg hcond, tm, if_neg hcond, ← prod_split (deriv (xc (T ^ 2))) z J]
    by_cases hA : (q : ℕ) = 0 ∧ ∃ j, J = {j}
    · obtain ⟨hq0, j, rfl⟩ := hA
      have f1 := fact1 hV (g' := q) (m := ({j} : Finset (Fin n)).card) (c := z j) (by omega)
        (fun h => c1 (Or.inl (by rwa [Prod.mk.injEq] at h))) hp (sub_U hz {j}) hx1 (fun _ => sub_single z j)
      have a1 : ∀ i : Fin n, ((q : ℕ) = 0 ∧ ({j} : Finset (Fin n)) = {i}) = (j = i) := by
        intro i; simp [hq0]
      rw [if_pos (by rw [hq0]; simp)] at f1
      simp only [a1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have f3 : fj V g z j p = V (g - q) (({j}ᶜ : Finset (Fin n)).card + 1) (Fin.cons p (sub z {j}ᶜ)) := by
        rw [hq0]; rfl
      rw [f1, f3]
      linear_combination (deriv (xc (T ^ 2)) p * (∏ i, deriv (xc (T ^ 2)) (sub z {j} i)) *
        (V q (({j} : Finset (Fin n)).card + 1) (Fin.cons p (sub z {j})) +
          1 / (xc (T ^ 2) p - xc (T ^ 2) (z j)) ^ 2)) * f2
    · have f1 := fact1 hV (g' := q) (m := J.card) (c := 0) (by omega)
        (fun h => c1 (Or.inl (by rwa [Prod.mk.injEq] at h))) hp (sub_U hz J) hx1
        (fun h => absurd (by rw [Prod.mk.injEq] at h; exact ⟨h.1, Finset.card_eq_one.1 h.2⟩) hA)
      have a1 : ∀ i : Fin n, ¬ ((q : ℕ) = 0 ∧ J = {i}) := by
        rintro i ⟨a, b⟩
        exact hA ⟨a, i, b⟩
      rw [if_neg (fun h => hA (by rw [Prod.mk.injEq] at h; exact ⟨h.1, Finset.card_eq_one.1 h.2⟩))] at f1
      simp only [a1, if_false, Finset.sum_const_zero, add_zero] at f1 ⊢
      rw [f1]
      linear_combination (deriv (xc (T ^ 2)) p * (∏ i, deriv (xc (T ^ 2)) (sub z J i)) *
        V q (J.card + 1) (Fin.cons p (sub z J))) * f2

/-- the quadratic expression of the topological recursion -/
theorem bracket {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : LowE T V g n) (h2 : (g, n) ≠ (0, 1))
    {p : ℂ} {z : Fin n → ℂ} (hp : p ∈ U (T ^ 2)) (hz : ∀ i, z i ∈ U (T ^ 2))
    (hx : ∀ i, xc (T ^ 2) p ≠ xc (T ^ 2) (z i)) :
    deriv (sg (T ^ 2)) p * ((if g = 0 then 0 else
        omegaEO (T ^ 2) T (g - 1) (n + 2) (Fin.cons p (Fin.cons (sg (T ^ 2) p) z)))
      + ∑ q : Fin (g + 1), ∑ J : Finset (Fin n),
        (if ((q : ℕ) = 0 ∧ J = ∅) ∨ (g - (q : ℕ) = 0 ∧ Jᶜ = ∅) then 0
          else omegaEO (T ^ 2) T q (J.card + 1) (Fin.cons p (sub z J)) *
            omegaEO (T ^ 2) T (g - q) (Jᶜ.card + 1) (Fin.cons (sg (T ^ 2) p) (sub z Jᶜ)))) =
      -(deriv (xc (T ^ 2)) p ^ 2 * (∏ i, deriv (xc (T ^ 2)) (z i)) *
        ((if g = 0 then 0 else V (g - 1) (n + 2) (Fin.cons p (Fin.cons p z)))
          + ∑ q : Fin (g + 1), ∑ J : Finset (Fin n), tm V g z p q J
          + ∑ j, fj V g z j p / (xc (T ^ 2) p - xc (T ^ 2) (z j)) ^ 2)) := by
  rw [← sumsel1 (g := g) (fun j => fj V g z j p / (xc (T ^ 2) p - xc (T ^ 2) (z j)) ^ 2), add_assoc,
    ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  rw [mul_add, mul_add, neg_add]
  congr 1
  · by_cases hg : g = 0
    · simp [hg]
    · rw [if_neg hg, if_neg hg, apart hT hV hp hz hg]
  · simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun J _ => ?_
    have := eterm hT hV h2 hp hz hx q J
    simpa only [Finset.mul_sum] using this

/-- the one-variable reproducing property -/
theorem Ek {T z : ℂ} (hT : T ≠ 0) (hz : z ∈ U (T ^ 2)) (k : ℤ) : ∃ c1 c2 : ℂ,
    HR (fun p => (1 / (z - p) - 1 / (z - T ^ 2 / p)) * (16 * T ^ 2 / (p - T) ^ 2 * S T p ^ (2 * k))) T c1 ∧
    HR (fun p => (1 / (z - p) - 1 / (z - T ^ 2 / p)) * (16 * T ^ 2 / (p - T) ^ 2 * S T p ^ (2 * k))) (-T) c2 ∧
    c1 + c2 = 2 * (16 * T ^ 2 / (z - T) ^ 2 * S T z ^ (2 * k)) := by
  have hwU := sg_U hT hz
  have hSw := S_sg hT hz
  unfold sg at hwU hSw
  obtain ⟨z0, z1, z2⟩ := U_ne hz
  obtain ⟨w0, w1, w2⟩ := U_ne hwU
  have hTT : -T ≠ T := fun h => hT (by linear_combination (-1 / 2 : ℂ) * h)
  have hwT : T ^ 2 / z ^ 2 * (16 * T ^ 2 / (T ^ 2 / z - T) ^ 2) = 16 * T ^ 2 / (z - T) ^ 2 := by
    have e : T ^ 2 / z - T = -T * (z - T) / z := by field_simp; ring
    rw [e]; field_simp
  have hpar : T ^ 2 / z ^ 2 * (16 * T ^ 2 / (T ^ 2 / z - T) ^ 2 * S T (T ^ 2 / z) ^ (2 * k)) =
      16 * T ^ 2 / (z - T) ^ 2 * S T z ^ (2 * k) := by
    rw [hSw, zpow_mul, zpow_mul, ← mul_assoc, hwT]
    congr 2
    have : (-S T z) ^ (2 : ℤ) = (S T z) ^ (2 : ℤ) := by norm_cast; exact neg_sq _
    rw [this]
  -- the kernel is differentiable near both branch points
  have hker : ∀ a, a ^ 2 = T ^ 2 → ∀ᶠ p in nhds a, z - p ≠ 0 ∧ p ≠ 0 ∧ z - T ^ 2 / p ≠ 0 := by
    intro a ha
    have a0 : a ≠ 0 := by rintro rfl; apply hT; simpa using ha.symm
    have hza : a ≠ z := by rintro rfl; exact hz.2 ha
    have hwa : a ≠ T ^ 2 / z := by rintro rfl; exact hwU.2 ha
    filter_upwards [isOpen_ne.mem_nhds hza, isOpen_ne.mem_nhds hwa, isOpen_ne.mem_nhds a0] with p p1 p2 p3
    have p1 : p ≠ z := p1
    have p2 : p ≠ T ^ 2 / z := p2
    have p3 : p ≠ 0 := p3
    refine ⟨sub_ne_zero.2 p1.symm, p3, fun h => p2 ?_⟩
    field_simp at h ⊢
    linear_combination h
  cases k with
  | ofNat m =>
    have e : ∀ p : ℂ, S T p ^ (2 * (Int.ofNat m)) = ((p + T) / (p - T)) ^ (2 * m) := by
      intro p; unfold S; norm_cast
    have E1 : ∀ p : ℂ, p - T ≠ 0 → 16 * T ^ 2 / (p - T) ^ 2 * S T p ^ (2 * (Int.ofNat m)) =
        (p - T)⁻¹ ^ 2 * (Polynomial.C (16 * T ^ 2) * (1 + Polynomial.C (2 * T) * Polynomial.X) ^ (2 * m)).eval (p - T)⁻¹ := by
      intro p hp
      rw [e]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X]
      have : (p + T) / (p - T) = 1 + 2 * T * (p - T)⁻¹ := by field_simp; ring
      rw [this, div_eq_mul_inv, ← inv_pow]
      ring
    have H1 := HR.main1 (T := T) (a := T) rfl hT hz
      (Polynomial.C (16 * T ^ 2) * (1 + Polynomial.C (2 * T) * Polynomial.X) ^ (2 * m))
    rw [← E1 z z1, ← E1 _ w1, hpar] at H1
    refine ⟨_, 0, H1.congr ?_, HR.analytic ?_, by ring⟩
    · filter_upwards [self_mem_nhdsWithin] with p hp
      rw [E1 p (sub_ne_zero.2 hp)]
    · filter_upwards [hker (-T) (by ring), isOpen_ne.mem_nhds hTT] with p ⟨p1, p2, p3⟩ p4
      have p4 : p - T ≠ 0 := sub_ne_zero.2 p4
      simp only [e]
      fun_prop (disch := first | assumption | exact pow_ne_zero 2 p4)
  | negSucc m =>
    have e : ∀ p : ℂ, 16 * T ^ 2 / (p - T) ^ 2 * S T p ^ (2 * (Int.negSucc m)) =
        16 * T ^ 2 / (p - T) ^ 2 * (((p + T) / (p - T)) ^ (2 * (m + 1)))⁻¹ := by
      intro p; unfold S
      rw [Int.negSucc_eq, mul_neg, zpow_neg]; norm_cast
    have e' : ∀ p : ℂ, p - T ≠ 0 → p + T ≠ 0 → 16 * T ^ 2 / (p - T) ^ 2 * S T p ^ (2 * (Int.negSucc m)) =
        16 * T ^ 2 * (p - T) ^ (2 * m) / (p + T) ^ (2 * m + 2) := by
      intro p hp hp'
      rw [e, div_pow, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_add]
      field_simp
    have E1 : ∀ p : ℂ, p - T ≠ 0 → p + T ≠ 0 → 16 * T ^ 2 / (p - T) ^ 2 * S T p ^ (2 * (Int.negSucc m)) =
        (p - -T)⁻¹ ^ 2 * (Polynomial.C (16 * T ^ 2) * (1 + Polynomial.C (-2 * T) * Polynomial.X) ^ (2 * m)).eval (p - -T)⁻¹ := by
      intro p hp hp'
      rw [e' p hp hp']
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X, sub_neg_eq_add]
      have : 1 + -2 * T * (p + T)⁻¹ = (p - T) / (p + T) := by field_simp; ring
      rw [this, div_pow, pow_add]
      field_simp
    have H1 := HR.main1 (T := T) (a := -T) (by ring) hT hz
      (Polynomial.C (16 * T ^ 2) * (1 + Polynomial.C (-2 * T) * Polynomial.X) ^ (2 * m))
    rw [← E1 z z1 z2, ← E1 _ w1 w2, hpar] at H1
    refine ⟨0, _, HR.congr (g := fun p => (1 / (z - p) - 1 / (z - T ^ 2 / p)) *
      (16 * T ^ 2 * (p - T) ^ (2 * m) / (p + T) ^ (2 * m + 2))) (HR.analytic ?_) ?_, H1.congr ?_, by ring⟩
    · filter_upwards [hker T rfl, isOpen_ne.mem_nhds hTT.symm] with p ⟨p1, p2, p3⟩ p4
      have p4 : p + T ≠ 0 := fun h => p4 (by linear_combination h)
      fun_prop (disch := first | assumption | exact pow_ne_zero _ p4)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hTT.symm)] with p p3 p4
      have p4 : p + T ≠ 0 := fun h => p4 (by linear_combination h)
      rw [e' p (sub_ne_zero.2 p3) p4]
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hTT)] with p p3 p4
      have p3 : p + T ≠ 0 := fun h => p3 (by simp only [Set.mem_singleton_iff]; linear_combination h)
      rw [E1 p (sub_ne_zero.2 p4) p3]

theorem xp {T p : ℂ} (hp : p ∈ U (T ^ 2)) :
    deriv (xc (T ^ 2)) p * pref T p = 16 * T ^ 2 / (p - T) ^ 2 := by
  obtain ⟨z0, z1, z2⟩ := U_ne hp
  rw [deriv_xc z0]
  unfold pref S
  have e : ((p + T) / (p - T)) ^ 2 - 1 = 4 * T * p / (p - T) ^ 2 := by field_simp; ring
  rw [e]
  field_simp
  ring

theorem near_U {T a : ℂ} (hT : T ≠ 0) (ha : a ^ 2 = T ^ 2) : ∀ᶠ p in nhdsWithin a {a}ᶜ, p ∈ U (T ^ 2) := by
  have a0 : a ≠ 0 := by rintro rfl; apply hT; simpa using ha.symm
  have a1 : a ≠ -a := fun h => a0 (by linear_combination (1 / 2 : ℂ) * h)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds a1),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds a0)] with p p1 p2 p3
  refine ⟨p3, fun h => ?_⟩
  rw [← ha] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact p1 h
  · exact p2 h

theorem Eres {T z : ℂ} (hT : T ≠ 0) (hz : z ∈ U (T ^ 2)) {n : ℕ} {P : (Fin (n + 1) → ℂˣ) → ℂ} (hP : Lq P)
    (w : Fin n → ℂˣ) : ∃ c1 c2 : ℂ,
    HR (fun p => (1 / (z - p) - 1 / (z - T ^ 2 / p)) *
      (deriv (xc (T ^ 2)) p * (pref T p * P (Fin.cons (SU T p) w)))) T c1 ∧
    HR (fun p => (1 / (z - p) - 1 / (z - T ^ 2 / p)) *
      (deriv (xc (T ^ 2)) p * (pref T p * P (Fin.cons (SU T p) w)))) (-T) c2 ∧
    c1 + c2 = 2 * (deriv (xc (T ^ 2)) z * (pref T z * P (Fin.cons (SU T z) w))) := by
  induction hP with
  | mono c k =>
    obtain ⟨c1, c2, h1, h2, h3⟩ := Ek hT hz (k 0)
    set ρ : ℂ := c * ((∏ i : Fin n, w i ^ (2 * k i.succ) : ℂˣ) : ℂ) with hρ
    have e : ∀ a ∈ U (T ^ 2), deriv (xc (T ^ 2)) a *
        (pref T a * (c * ((∏ i, (Fin.cons (SU T a) w : Fin (n + 1) → ℂˣ) i ^ (2 * k i) : ℂˣ) : ℂ))) =
        ρ * (16 * T ^ 2 / (a - T) ^ 2 * S T a ^ (2 * k 0)) := by
      intro a ha
      rw [Fin.prod_univ_succ, ← mul_assoc, xp ha]
      simp only [Fin.cons_zero, Fin.cons_succ, Units.val_mul, Units.val_zpow_eq_zpow_val, hρ]
      rw [SU_coe ha]
      ring
    refine ⟨ρ * c1, ρ * c2, (h1.cmul ρ).congr ?_, (h2.cmul ρ).congr ?_, ?_⟩
    · filter_upwards [near_U hT (a := T) rfl] with p hp
      rw [e p hp]; ring
    · filter_upwards [near_U hT (a := -T) (by ring)] with p hp
      rw [e p hp]; ring
    · rw [e z hz]; linear_combination ρ * h3
  | add _ _ h h' =>
    obtain ⟨c1, c2, h1, h2, h3⟩ := h
    obtain ⟨d1, d2, h1', h2', h3'⟩ := h'
    refine ⟨c1 + d1, c2 + d2, (h1.add h1').congr (Filter.Eventually.of_forall fun p => ?_),
      (h2.add h2').congr (Filter.Eventually.of_forall fun p => ?_), ?_⟩
    · ring
    · ring
    · linear_combination h3 + h3'

theorem EOres {T z : ℂ} (hT : T ≠ 0) (hz : z ∈ U (T ^ 2)) {n : ℕ} {P : (Fin (n + 1) → ℂˣ) → ℂ} (hP : Lq P)
    (w : Fin n → ℂˣ) (C : ℂ) (h : ℂ → ℂ) (hh : ∀ a, a ^ 2 = T ^ 2 → ∀ᶠ p in nhds a, DifferentiableAt ℂ h p)
    (G : ℂ → ℂ) (hG : ∀ a, a ^ 2 = T ^ 2 → G =ᶠ[nhdsWithin a {a}ᶜ] fun p => C * (1 / 2 *
      ((1 / (z - p) - 1 / (z - T ^ 2 / p)) * (deriv (xc (T ^ 2)) p * (pref T p * P (Fin.cons (SU T p) w)) + h p)))) :
    ∑ a ∈ ({T, -T} : Finset ℂ), res a G = C * (deriv (xc (T ^ 2)) z * (pref T z * P (Fin.cons (SU T z) w))) := by
  have hTT : T ≠ -T := fun h => hT (by linear_combination (1 / 2 : ℂ) * h)
  have hwU := sg_U hT hz
  unfold sg at hwU
  rw [Finset.sum_pair hTT]
  obtain ⟨c1, c2, h1, h2, h3⟩ := Eres hT hz hP w
  have hk : ∀ a, a ^ 2 = T ^ 2 → HR (fun p => (1 / (z - p) - 1 / (z - T ^ 2 / p)) * h p) a 0 := by
    intro a ha
    apply HR.analytic
    have a0 : a ≠ 0 := by rintro rfl; apply hT; simpa using ha.symm
    have hza : a ≠ z := by rintro rfl; exact hz.2 ha
    have hwa : a ≠ T ^ 2 / z := by rintro rfl; exact hwU.2 ha
    have z0 := hz.1
    filter_upwards [isOpen_ne.mem_nhds hza, isOpen_ne.mem_nhds hwa, isOpen_ne.mem_nhds a0, hh a ha] with p p1 p2 p3 p4
    have p1 : z - p ≠ 0 := sub_ne_zero.2 (Ne.symm p1)
    have p2 : p ≠ T ^ 2 / z := p2
    have p3 : p ≠ 0 := p3
    have p5 : z - T ^ 2 / p ≠ 0 := fun h => p2 (by field_simp at h ⊢; linear_combination h)
    fun_prop (disch := assumption)
  have r1 := (((h1.add (hk T rfl)).cmul (1 / 2)).cmul C).congr (f := G) ((hG T rfl).trans
    (Filter.Eventually.of_forall fun p => by ring))
  have r2 := (((h2.add (hk (-T) (by ring))).cmul (1 / 2)).cmul C).congr (f := G) ((hG (-T) (by ring)).trans
    (Filter.Eventually.of_forall fun p => by ring))
  rw [r1.res, r2.res]
  linear_combination C / 2 * h3

theorem omega_eq {t T : ℂ} {g n : ℕ} (h1 : (g, n) ≠ (0, 0)) (h2 : (g, n) ≠ (0, 1)) (z : Fin (n + 1) → ℂ) :
    omegaEO t T g (n + 1) z = ∑ a ∈ ({T, -T} : Finset ℂ), res a fun p => kernel t (z 0) p * deriv (sg t) p *
      ((if g = 0 then 0 else omegaEO t T (g - 1) (n + 2) (Fin.cons p (Fin.cons (sg t p) (Fin.tail z))))
      + ∑ q : Fin (g + 1), ∑ J : Finset (Fin n),
          (if ((q : ℕ) = 0 ∧ J = ∅) ∨ (g - (q : ℕ) = 0 ∧ Jᶜ = ∅) then 0
          else omegaEO t T q (J.card + 1) (Fin.cons p (sub (Fin.tail z) J)) *
            omegaEO t T (g - q) (Jᶜ.card + 1) (Fin.cons (sg t p) (sub (Fin.tail z) Jᶜ)))) := by
  rw [omegaEO]
  · simp only [dite_eq_ite]
  · intro _ hg _ hn; exact h1 (by rw [Prod.mk.injEq]; exact ⟨hg, hn⟩)
  · intro _ hg _ hn; exact h2 (by rw [Prod.mk.injEq]; exact ⟨hg, hn⟩)

theorem kernel_eq {T z p : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) (A : ℂ) :
    kernel (T ^ 2) z p * (-(deriv (xc (T ^ 2)) p ^ 2 * A)) =
      1 / 2 * ((1 / (z - p) - 1 / (z - T ^ 2 / p)) * (deriv (xc (T ^ 2)) p / (p - T ^ 2 / p) * A)) := by
  have h1 := deriv_xc_ne hp
  have e : yc (T ^ 2) p - yc (T ^ 2) (sg (T ^ 2) p) = -(p - T ^ 2 / p) := by
    have p0 := hp.1
    have T2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT
    unfold yc sg
    field_simp
    ring
  have h2 : p - T ^ 2 / p ≠ 0 := by
    have p0 := hp.1
    intro h
    field_simp at h
    exact hp.2 (by linear_combination h)
  unfold kernel
  rw [e]
  unfold sg
  generalize 1 / (z - p) - 1 / (z - T ^ 2 / p) = B
  field_simp

/-- from a decomposition of the quadratic expression to the value of the invariant -/
theorem EOmain {T : ℂ} (hT : T ≠ 0) {V : Fam} {g n : ℕ} (hV : LowE T V g n) (h1 : (g, n) ≠ (0, 0))
    (h2 : (g, n) ≠ (0, 1)) {z0 : ℂ} {z : Fin n → ℂ} (hz0 : z0 ∈ U (T ^ 2)) (hz : ∀ i, z i ∈ U (T ^ 2))
    {P : (Fin (n + 1) → ℂˣ) → ℂ} (hP : Lq P) (H : ℂ → ℂ)
    (hH : ∀ a, a ^ 2 = T ^ 2 → ∀ᶠ p in nhds a, DifferentiableAt ℂ H p)
    (hd : ∀ a, a ^ 2 = T ^ 2 → ∀ᶠ p in nhdsWithin a {a}ᶜ,
      (if g = 0 then 0 else V (g - 1) (n + 2) (Fin.cons p (Fin.cons p z)))
          + ∑ q : Fin (g + 1), ∑ J : Finset (Fin n), tm V g z p q J
          + ∑ j, fj V g z j p / (xc (T ^ 2) p - xc (T ^ 2) (z j)) ^ 2 =
        (p - T ^ 2 / p) * (pref T p * (∏ i, pref T (z i)) * P (Fin.cons (SU T p) (fun i => SU T (z i)))) + H p) :
    omegaEO (T ^ 2) T g (n + 1) (Fin.cons z0 z) = deriv (xc (T ^ 2)) z0 * (∏ i, deriv (xc (T ^ 2)) (z i)) *
      (pref T z0 * (∏ i, pref T (z i)) * P (Fin.cons (SU T z0) (fun i => SU T (z i)))) := by
  rw [omega_eq h1 h2]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [EOres hT hz0 (hP.cmul (∏ i, pref T (z i))) (fun i => SU T (z i)) (∏ i, deriv (xc (T ^ 2)) (z i))
    (fun p => H p / p) ?_ _ ?_]
  · ring
  · intro a ha
    have a0 : a ≠ 0 := by rintro rfl; apply hT; simpa using ha.symm
    filter_upwards [hH a ha, isOpen_ne.mem_nhds a0] with p p1 p2
    exact p1.div differentiableAt_id p2
  · intro a ha
    have hx : ∀ i, ∀ᶠ p in nhds a, xc (T ^ 2) p ≠ xc (T ^ 2) (z i) := by
      intro i
      have a0 : a ≠ 0 := by rintro rfl; apply hT; simpa using ha.symm
      have hc : ContinuousAt (xc (T ^ 2)) a := (hasDeriv_xc a0).continuousAt
      refine hc.eventually_ne ?_
      intro h
      have z1 := (hz i).1
      have e : xc (T ^ 2) a = 2 * a := by
        unfold xc; rw [← ha]; field_simp; ring
      rw [e] at h
      unfold xc at h
      field_simp at h
      apply (hz i).2
      have e2 : (z i - a) ^ 2 = 0 := by linear_combination -h + ha
      have e3 : z i = a := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 e2)
      rw [e3, ha]
    filter_upwards [near_U hT ha, nhdsWithin_le_nhds (Filter.eventually_all.2 hx), hd a ha] with p hp hxp hdp
    have hb := bracket hT hV h2 hp hz hxp
    rw [hdp] at hb
    rw [mul_assoc, hb]
    rw [show deriv (xc (T ^ 2)) p ^ 2 * (∏ i, deriv (xc (T ^ 2)) (z i)) = deriv (xc (T ^ 2)) p ^ 2 *
      (∏ i, deriv (xc (T ^ 2)) (z i)) from rfl, mul_assoc (deriv (xc (T ^ 2)) p ^ 2), kernel_eq hT hp]
    have h3 : p - T ^ 2 / p ≠ 0 := by
      have p0 := hp.1
      intro h
      field_simp at h
      exact hp.2 (by linear_combination h)
    have h4 : deriv (xc (T ^ 2)) p = (p - T ^ 2 / p) / p := by
      rw [deriv_xc hp.1]
      have p0 := hp.1
      field_simp
    have p0 := hp.1
    rw [h4]
    generalize 1 / (z0 - p) - 1 / (z0 - T ^ 2 / p) = B
    generalize p - T ^ 2 / p = D at h3
    field_simp

/-- the regular part for `(g,n) = (0,3)`, in homogeneous form -/
noncomputable def H3 (T r q X Y : ℂ) : ℂ :=
  -((X - Y)*(X + Y)*(q - 1)^2*(q + 1)^2*(r - 1)^2*(r + 1)^2*(-3*X^6*q^4*r^2 + 4*X^6*q^3*r^3 - 3*X^6*q^2*r^4 + 3*X^6*q^2*r^2 - X^6 + X^4*Y^2*q^6*r^2 + 3*X^4*Y^2*q^4*r^4 + 3*X^4*Y^2*q^4*r^2 - 12*X^4*Y^2*q^3*r^3 + X^4*Y^2*q^2*r^6 + 3*X^4*Y^2*q^2*r^4 - 3*X^4*Y^2*q^2*r^2 + 2*X^4*Y^2*q^2 + 2*X^4*Y^2*r^2 - 2*X^2*Y^4*q^6*r^4 - 2*X^2*Y^4*q^4*r^6 + 3*X^2*Y^4*q^4*r^4 - 3*X^2*Y^4*q^4*r^2 - X^2*Y^4*q^4 + 12*X^2*Y^4*q^3*r^3 - 3*X^2*Y^4*q^2*r^4 - 3*X^2*Y^4*q^2*r^2 - X^2*Y^4*r^4 + Y^6*q^6*r^6 - 3*Y^6*q^4*r^4 + 3*Y^6*q^4*r^2 - 4*Y^6*q^3*r^3 + 3*Y^6*q^2*r^4))
  / (2048*T^4*q^3*r^3*((-X + Y*q)^2*(-X + Y*r)^2*(X + Y*q)^2*(X + Y*r)^2))

theorem W02_S {T a b : ℂ} (hT : T ≠ 0) (ha : a ∈ U (T ^ 2)) (hb : b ∈ U (T ^ 2)) (h : S T a + S T b ≠ 0) :
    W02 (T ^ 2) a b = ((S T a) ^ 2 - 1) ^ 2 * ((S T b) ^ 2 - 1) ^ 2 /
      (64 * T ^ 2 * S T a * S T b * (S T a + S T b) ^ 2) := by
  obtain ⟨s, s0, s1, s2, ez, es⟩ := param hT ha
  obtain ⟨r, r0, r1', r2', eb, er⟩ := param hT hb
  rw [es, er] at h ⊢
  have e1 : a * b - T ^ 2 = 2 * T ^ 2 * (s + r) / ((s - 1) * (r - 1)) := by
    rw [ez, eb]; field_simp; ring
  have e2 : a ^ 2 - T ^ 2 = 4 * T ^ 2 * s / (s - 1) ^ 2 := by rw [ez]; field_simp; ring
  have e3 : b ^ 2 - T ^ 2 = 4 * T ^ 2 * r / (r - 1) ^ 2 := by rw [eb]; field_simp; ring
  unfold W02
  rw [e1, e2, e3, ez, eb]
  field_simp
  ring

theorem xc_S {T a b : ℂ} (hT : T ≠ 0) (ha : a ∈ U (T ^ 2)) (hb : b ∈ U (T ^ 2)) :
    xc (T ^ 2) a - xc (T ^ 2) b = -4 * T * ((S T a) ^ 2 - (S T b) ^ 2) /
      (((S T a) ^ 2 - 1) * ((S T b) ^ 2 - 1)) := by
  obtain ⟨s, s0, s1, s2, ez, es⟩ := param hT ha
  obtain ⟨r, r0, r1', r2', eb, er⟩ := param hT hb
  rw [es, er]
  have h1 : s ^ 2 - 1 ≠ 0 := by
    have : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
    rw [this]; exact mul_ne_zero s1 s2
  have h2 : r ^ 2 - 1 ≠ 0 := by
    have : r ^ 2 - 1 = (r - 1) * (r + 1) := by ring
    rw [this]; exact mul_ne_zero r1' r2'
  unfold xc
  rw [ez, eb]
  field_simp
  ring

theorem S_sq {T a : ℂ} (hT : T ≠ 0) (ha : a ∈ U (T ^ 2)) : (S T a) ^ 2 - 1 ≠ 0 := by
  obtain ⟨s, s0, s1, s2, ez, es⟩ := param hT ha
  rw [es]
  have : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  rw [this]; exact mul_ne_zero s1 s2

theorem y_S {T a : ℂ} (hT : T ≠ 0) (ha : a ∈ U (T ^ 2)) : a - T ^ 2 / a = 4 * T * S T a / ((S T a) ^ 2 - 1) := by
  have h := S_sq hT ha
  obtain ⟨s, s0, s1, s2, ez, es⟩ := param hT ha
  rw [es] at h ⊢
  rw [ez]
  have : s ^ 2 - 1 = (s - 1) * (s + 1) := by ring
  rw [this]
  field_simp
  ring

theorem S_ne_of {T a b : ℂ} (hT : T ≠ 0) (ha : a ∈ U (T ^ 2)) (hb : b ∈ U (T ^ 2))
    (h : xc (T ^ 2) a ≠ xc (T ^ 2) b) : S T a - S T b ≠ 0 ∧ S T a + S T b ≠ 0 := by
  have e := xc_S hT ha hb
  constructor
  · intro h1
    apply h
    rw [← sub_eq_zero, e, show (S T a) ^ 2 - (S T b) ^ 2 = (S T a - S T b) * (S T a + S T b) by ring, h1]
    simp
  · intro h1
    apply h
    rw [← sub_eq_zero, e, show (S T a) ^ 2 - (S T b) ^ 2 = (S T a - S T b) * (S T a + S T b) by ring, h1]
    simp

theorem id3 {T p a b : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) (ha : a ∈ U (T ^ 2)) (hb : b ∈ U (T ^ 2))
    (h1 : xc (T ^ 2) p ≠ xc (T ^ 2) a) (h2 : xc (T ^ 2) p ≠ xc (T ^ 2) b) :
    2 * (W02 (T ^ 2) p a * W02 (T ^ 2) p b) + (W02 (T ^ 2) p b / (xc (T ^ 2) p - xc (T ^ 2) a) ^ 2 +
      W02 (T ^ 2) p a / (xc (T ^ 2) p - xc (T ^ 2) b) ^ 2) =
    (p - T ^ 2 / p) * (pref T p * (pref T a * pref T b) *
      (1 / (8192 * T ^ 5) * (1 - ((S T p) ^ 2)⁻¹ * (((S T a) ^ 2)⁻¹ * ((S T b) ^ 2)⁻¹))))
      + H3 T (S T a) (S T b) (p + T) (p - T) := by
  obtain ⟨d1, d2⟩ := S_ne_of hT hp ha h1
  obtain ⟨d3, d4⟩ := S_ne_of hT hp hb h2
  rw [W02_S hT hp ha d2, W02_S hT hp hb d4, xc_S hT hp ha, xc_S hT hp hb, y_S hT hp]
  have n1 := S_ne hp
  have n2 := S_ne ha
  have n3 := S_ne hb
  have m1 := S_sq hT hp
  have m2 := S_sq hT ha
  have m3 := S_sq hT hb
  have Y0 := (U_ne hp).2.1
  have hX : p + T = S T p * (p - T) := by unfold S; field_simp
  unfold pref H3
  rw [hX]
  generalize S T p = s at *
  generalize S T a = r at *
  generalize S T b = q at *
  generalize p - T = Y at *
  have f1 : s ^ 2 - r ^ 2 = (s - r) * (s + r) := by ring
  have f2 : s ^ 2 - q ^ 2 = (s - q) * (s + q) := by ring
  have g1 : -(s * Y) + Y * q = -Y * (s - q) := by ring
  have g2 : -(s * Y) + Y * r = -Y * (s - r) := by ring
  have g3 : s * Y + Y * q = Y * (s + q) := by ring
  have g4 : s * Y + Y * r = Y * (s + r) := by ring
  rw [f1, f2, g1, g2, g3, g4]
  field_simp
  ring

theorem ddxW {T a b : ℂ} (hT : T ≠ 0) (ha : a ∈ U (T ^ 2)) (hb : b ∈ U (T ^ 2)) (h : S T a + S T b ≠ 0) :
    ddx (T ^ 2) (fun u => W02 (T ^ 2) u b) a =
      -((S T b) ^ 2 - 1) ^ 2 * ((S T a) ^ 2 - 1) ^ 3 * (3 * S T b * (S T a) ^ 2 + S T b + (S T a) ^ 3 + 3 * S T a) /
        (512 * T ^ 3 * S T b * (S T a) ^ 3 * (S T b + S T a) ^ 3) := by
  have hS := hasDeriv_S (T := T) (z := a) (U_ne ha).2.1
  have h0 := S_ne ha
  have h0' := S_ne hb
  have hcont : ContinuousAt (fun u => S T u + S T b) a := (hS.add_const _).continuousAt
  have h2 : (fun u => W02 (T ^ 2) u b) =ᶠ[nhds a] fun u => ((S T u) ^ 2 - 1) ^ 2 * ((S T b) ^ 2 - 1) ^ 2 /
      (64 * T ^ 2 * S T u * S T b * (S T u + S T b) ^ 2) := by
    filter_upwards [(U_open (T ^ 2)).mem_nhds ha, hcont.eventually_ne h] with u hu hu'
    exact W02_S hT hu hb hu'
  have h1 : HasDerivAt (fun u => ((S T u) ^ 2 - 1) ^ 2 * ((S T b) ^ 2 - 1) ^ 2 /
      (64 * T ^ 2 * S T u * S T b * (S T u + S T b) ^ 2)) _ a :=
    ((((hS.fun_pow 2).sub_const 1).fun_pow 2).mul_const (((S T b) ^ 2 - 1) ^ 2)).fun_div
      (((hS.const_mul (64 * T ^ 2)).mul_const (S T b)).fun_mul ((hS.add_const (S T b)).fun_pow 2))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hT)) h0) h0') (pow_ne_zero 2 h))
  unfold ddx
  rw [h2.deriv_eq, h1.deriv, deriv_xc ha.1]
  obtain ⟨s, s0, s1, s2, hz, hs⟩ := param hT ha
  rw [hs] at h0 h ⊢
  generalize S T b = r at *
  have h' : r + s ≠ 0 := by rwa [add_comm]
  have e : a - T = 2 * T / (s - 1) := by rw [hz]; field_simp; ring
  have e' : 1 - T ^ 2 / a ^ 2 = 4 * s / (s + 1) ^ 2 := by rw [hz]; field_simp; ring
  rw [e, e']
  rw [show s + r = r + s by ring]
  field_simp
  ring

theorem qr3 {T p a b : ℂ} (hT : T ≠ 0) (hp : p ∈ U (T ^ 2)) (ha : a ∈ U (T ^ 2)) (hb : b ∈ U (T ^ 2))
    (h1 : xc (T ^ 2) p ≠ xc (T ^ 2) a) (h2 : xc (T ^ 2) p ≠ xc (T ^ 2) b) (h3 : xc (T ^ 2) a ≠ xc (T ^ 2) b) :
    opD (T ^ 2) (fun u => W02 (T ^ 2) u b) p a + opD (T ^ 2) (fun u => W02 (T ^ 2) u a) p b
      + 2 * (W02 (T ^ 2) p a * W02 (T ^ 2) p b) =
    (p - T ^ 2 / p) * (pref T p * (pref T a * pref T b) *
      (1 / (8192 * T ^ 5) * (1 - ((S T p) ^ 2)⁻¹ * (((S T a) ^ 2)⁻¹ * ((S T b) ^ 2)⁻¹)))) := by
  obtain ⟨d1, d2⟩ := S_ne_of hT hp ha h1
  obtain ⟨d3, d4⟩ := S_ne_of hT hp hb h2
  obtain ⟨d5, d6⟩ := S_ne_of hT ha hb h3
  have d7 : S T b + S T a ≠ 0 := by rwa [add_comm]
  unfold opD
  rw [ddxW hT ha hb d6, ddxW hT hb ha d7]
  beta_reduce
  rw [W02_S hT hp ha d2, W02_S hT hp hb d4, W02_S hT ha hb d6, W02_S hT hb ha d7, xc_S hT hp ha, xc_S hT hp hb,
    y_S hT hp]
  have n1 := S_ne hp
  have n2 := S_ne ha
  have n3 := S_ne hb
  have m1 := S_sq hT hp
  have m2 := S_sq hT ha
  have m3 := S_sq hT hb
  unfold pref
  generalize S T p = s at *
  generalize S T a = r at *
  generalize S T b = q at *
  have f1 : s ^ 2 - r ^ 2 = (s - r) * (s + r) := by ring
  have f2 : s ^ 2 - q ^ 2 = (s - q) * (s + q) := by ring
  rw [f1, f2, show q + r = r + q by ring]
  field_simp
  ring

theorem qr2 {T p a : ℂ} (hp : p ∈ U (T ^ 2)) (ha : a ∈ U (T ^ 2))
    (h1 : xc (T ^ 2) p ≠ xc (T ^ 2) a) :
    opD (T ^ 2) (fun u => T ^ 2 / u) p a = (p - T ^ 2 / p) * W02 (T ^ 2) p a := by
  obtain ⟨e1, e2⟩ := xc_ne hp ha h1
  have p0 := hp.1
  have a0 := ha.1
  have hd : HasDerivAt (fun u => T ^ 2 / u) _ a := (hasDerivAt_const a (T ^ 2)).div (hasDerivAt_id a) a0
  have e3 : xc (T ^ 2) p - xc (T ^ 2) a = (p - a) * (p * a - T ^ 2) / (p * a) := by
    unfold xc; field_simp; ring
  have p1 := sub_ne_zero.2 hp.2
  have c1 := sub_ne_zero.2 ha.2
  unfold opD ddx W02
  rw [hd.deriv, deriv_xc a0, e3]
  simp only [id, zero_mul, mul_one, zero_sub]
  have e4 : 1 - T ^ 2 / a ^ 2 = (a ^ 2 - T ^ 2) / a ^ 2 := by field_simp
  have e5 : p - T ^ 2 / p = (p ^ 2 - T ^ 2) / p := by field_simp
  rw [e4, e5]
  field_simp
  ring

/-- the solution of the quadratic recursion -/
noncomputable def Vt (t T : ℂ) : Fam
  | 0, 1, z => t / z 0
  | 0, 2, z => W02 t (z 0) (z 1)
  | g, n, z => omegaEO t T g n z / ∏ i, deriv (xc t) (z i)

theorem Vt_eq {t T : ℂ} {g n : ℕ} (h1 : (g, n) ≠ (0, 0)) (h2 : (g, n) ≠ (0, 1)) (z : Fin (n + 1) → ℂ) :
    Vt t T g (n + 1) z = omegaEO t T g (n + 1) z / ∏ i, deriv (xc t) (z i) := by
  rw [Vt]
  · intro _ hg hn _; exact h1 (by rw [Prod.mk.injEq]; exact ⟨hg, by omega⟩)
  · intro _ hg hn _; exact h2 (by rw [Prod.mk.injEq]; exact ⟨hg, by omega⟩)

theorem prod_ne {t : ℂ} {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, z i ∈ U t) : ∏ i, deriv (xc t) (z i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => deriv_xc_ne (hz i)

theorem near_x {T a b : ℂ} (hT : T ≠ 0) (ha : a ^ 2 = T ^ 2) (hb : b ∈ U (T ^ 2)) :
    ∀ᶠ p in nhds a, xc (T ^ 2) p ≠ xc (T ^ 2) b := by
  have a0 : a ≠ 0 := by rintro rfl; apply hT; simpa using ha.symm
  have hc : ContinuousAt (xc (T ^ 2)) a := (hasDeriv_xc a0).continuousAt
  refine hc.eventually_ne ?_
  intro h
  have z1 := hb.1
  have e : xc (T ^ 2) a = 2 * a := by
    unfold xc; rw [← ha]; field_simp; ring
  rw [e] at h
  unfold xc at h
  field_simp at h
  apply hb.2
  have e2 : (b - a) ^ 2 = 0 := by linear_combination -h + ha
  have e3 : b = a := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 e2)
  rw [e3, ha]

theorem tm3 {V : Fam} {t : ℂ} (h02 : ∀ z, V 0 2 z = W02 t (z 0) (z 1)) (z : Fin 2 → ℂ) (p : ℂ) :
    (∑ q : Fin (0 + 1), ∑ J : Finset (Fin 2), tm V 0 z p q J) = 2 * (W02 t p (z 0) * W02 t p (z 1)) := by
  have key : ∀ (q : Fin (0 + 1)) (J : Finset (Fin 2)), tm V 0 z p q J =
      ∑ j : Fin 2, if (q : ℕ) = 0 ∧ J = {j} then W02 t p (z 0) * W02 t p (z 1) else 0 := by
    intro q J
    have hq : (q : ℕ) = 0 := by omega
    have hc := compl_card J
    have hJ0 : J.card = 0 ↔ J = ∅ := Finset.card_eq_zero
    have hJ0' : Jᶜ.card = 0 ↔ Jᶜ = ∅ := Finset.card_eq_zero
    have hJ1 : J.card = 1 ↔ ∃ j, J = {j} := Finset.card_eq_one
    have h3 : J.card = 0 ∨ J.card = 1 ∨ Jᶜ.card = 0 := by omega
    have no : J.card ≠ 1 → ∀ j, ¬ ((q : ℕ) = 0 ∧ J = {j}) := fun h j hj => h (hJ1.2 ⟨j, hj.2⟩)
    rcases h3 with h3 | h3 | h3
    · simp only [no (by omega), if_false, Finset.sum_const_zero]
      rw [tm, if_pos (Or.inl ⟨hq, hJ0.1 h3⟩)]
    · obtain ⟨j, rfl⟩ := hJ1.1 h3
      have a1 : ∀ i : Fin 2, ((q : ℕ) = 0 ∧ ({j} : Finset (Fin 2)) = {i}) = (j = i) := by
        intro i; simp [hq]
      simp only [a1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have c2 : ({j}ᶜ : Finset (Fin 2)).card = 1 := by omega
      rw [tm, if_neg (by
        rintro (h | h)
        · rw [hJ0.2 h.2] at h3; omega
        · rw [hJ0'.2 h.2] at c2; omega), hq, V02 h02 _ h3 p (z j) _ (sub_single z j)]
      have h4 : ∀ i, sub z ({j}ᶜ : Finset (Fin 2)) i = z (1 - j) := by
        intro i
        obtain ⟨k, hk, h⟩ := sub_mem' z _ i
        rw [h]
        congr 1
        simp only [Finset.mem_compl, Finset.mem_singleton] at hk
        fin_cases j <;> fin_cases k <;> simp_all
      rw [show 0 - 0 = 0 from rfl, V02 h02 _ c2 p _ _ h4]
      fin_cases j
      · rfl
      · simp [mul_comm]
    · simp only [no (by omega), if_false, Finset.sum_const_zero]
      rw [tm, if_pos (Or.inr ⟨by omega, hJ0'.1 h3⟩)]
  simp only [key]
  rw [sumsel1 (g := 0) (fun _ : Fin 2 => W02 t p (z 0) * W02 t p (z 1))]
  simp

theorem fj3 {V : Fam} {t : ℂ} (h02 : ∀ z, V 0 2 z = W02 t (z 0) (z 1)) (z : Fin 2 → ℂ) (j : Fin 2) :
    fj V 0 z j = fun a => W02 t a (z (1 - j)) := by
  funext a
  have hc := compl_card ({j} : Finset (Fin 2))
  rw [Finset.card_singleton] at hc
  have h4 : ∀ i, sub z ({j}ᶜ : Finset (Fin 2)) i = z (1 - j) := by
    intro i
    obtain ⟨k, hk, h⟩ := sub_mem' z _ i
    rw [h]
    congr 1
    simp only [Finset.mem_compl, Finset.mem_singleton] at hk
    fin_cases j <;> fin_cases k <;> simp_all
  exact V02 h02 _ (by omega) a _ _ h4

theorem step {T : ℂ} (hT : T ≠ 0) (N : ℕ) : ∀ g n, 2 * g + n ≤ N → (g, n) ≠ (0, 0) → (g, n) ≠ (0, 1) →
    Gd T (Vt (T ^ 2) T g (n + 1)) ∧ ∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
      (∀ i, xc (T ^ 2) z0 ≠ xc (T ^ 2) (z i)) → (∀ i j, i ≠ j → xc (T ^ 2) (z i) ≠ xc (T ^ 2) (z j)) →
      (z0 - T ^ 2 / z0) * Vt (T ^ 2) T g (n + 1) (Fin.cons z0 z) = rhs (T ^ 2) (Vt (T ^ 2) T) g z0 z := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g n hN h1 h2
  have low : LowE T (Vt (T ^ 2) T) g n :=
    { h02 := fun z => rfl
      gd := fun g' n' hl h1' h2' => (ih (2 * g' + n') (by omega) g' n' le_rfl h1' h2').1
      om := fun g' n' hl h1' h2' z hz => by
        rw [Vt_eq h1' h2', div_mul_cancel₀ _ (prod_ne hz)] }
  -- it suffices to have a formula with a Laurent polynomial
  suffices h : ∃ P : (Fin (n + 1) → ℂˣ) → ℂ, Lq P ∧
      (∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
        omegaEO (T ^ 2) T g (n + 1) (Fin.cons z0 z) = deriv (xc (T ^ 2)) z0 * (∏ i, deriv (xc (T ^ 2)) (z i)) *
      (pref T z0 * (∏ i, pref T (z i)) * P (Fin.cons (SU T z0) (fun i => SU T (z i))))) ∧
      (∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
        (∀ i, xc (T ^ 2) z0 ≠ xc (T ^ 2) (z i)) → (∀ i j, i ≠ j → xc (T ^ 2) (z i) ≠ xc (T ^ 2) (z j)) →
        rhs (T ^ 2) (Vt (T ^ 2) T) g z0 z =
          (z0 - T ^ 2 / z0) * (pref T z0 * (∏ i, pref T (z i)) * P (Fin.cons (SU T z0) (fun i => SU T (z i))))) by
    obtain ⟨P, l, h3, h4⟩ := h
    have h5 : ∀ (z0 : ℂ) (z : Fin n → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
        Vt (T ^ 2) T g (n + 1) (Fin.cons z0 z) =
          pref T z0 * (∏ i, pref T (z i)) * P (Fin.cons (SU T z0) (fun i => SU T (z i))) := by
      intro z0 z hz0 hz
      have hp := prod_ne (cons_U hz0 hz)
      rw [Vt_eq h1 h2, div_eq_iff hp, h3 z0 z hz0 hz, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    refine ⟨⟨P, l, fun z hz => ?_⟩, fun z0 z hz0 hz hx hx' => by rw [h4 z0 z hz0 hz hx hx', h5 z0 z hz0 hz]⟩
    have := h5 (z 0) (Fin.tail z) (hz 0) (fun i => hz i.succ)
    rw [Fin.cons_self_tail] at this
    rw [this, Fin.prod_univ_succ]
    congr 2
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  by_cases h3 : (g, n) = (0, 2)
  · rw [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    have lP : Lq (fun s : Fin 3 → ℂˣ => 1 / (8192 * T ^ 5) *
        (1 - ((s 0 : ℂ) ^ 2)⁻¹ * (((s 1 : ℂ) ^ 2)⁻¹ * ((s 2 : ℂ) ^ 2)⁻¹))) :=
      ((Lq.const 1).sub ((Lq.isq 0).mul ((Lq.isq 1).mul (Lq.isq 2)))).cmul _
    have eP : ∀ (z0 : ℂ) (z : Fin 2 → ℂ), z0 ∈ U (T ^ 2) → (∀ i, z i ∈ U (T ^ 2)) →
        (fun s : Fin 3 → ℂˣ => 1 / (8192 * T ^ 5) *
        (1 - ((s 0 : ℂ) ^ 2)⁻¹ * (((s 1 : ℂ) ^ 2)⁻¹ * ((s 2 : ℂ) ^ 2)⁻¹))) (Fin.cons (SU T z0) (fun i => SU T (z i))) =
        1 / (8192 * T ^ 5) * (1 - ((S T z0) ^ 2)⁻¹ * (((S T (z 0)) ^ 2)⁻¹ * ((S T (z 1)) ^ 2)⁻¹)) := by
      intro z0 z hz0 hz
      rw [← SU_coe hz0, ← SU_coe (hz 0), ← SU_coe (hz 1)]
      rfl
    beta_reduce at eP
    refine ⟨_, lP, fun z0 z hz0 hz => ?_, fun z0 z hz0 hz hx hx' => ?_⟩
    · refine EOmain hT low h1 h2 hz0 hz lP (fun p => H3 T (S T (z 0)) (S T (z 1)) (p + T) (p - T)) ?_ ?_
      · intro a ha
        have n2 := S_ne (hz 0)
        have n3 := S_ne (hz 1)
        have hTT : -T ≠ T := fun h => hT (by linear_combination (-1 / 2 : ℂ) * h)
        have hden : ∀ b : ℂ, b ∈ U (T ^ 2) → ∀ᶠ p in nhds a, -(p + T) + (p - T) * S T b ≠ 0 ∧
            (p + T) + (p - T) * S T b ≠ 0 := by
          intro b hb
          have n := S_ne hb
          have c1 : ContinuousAt (fun p : ℂ => -(p + T) + (p - T) * S T b) a := by fun_prop
          have c2 : ContinuousAt (fun p : ℂ => (p + T) + (p - T) * S T b) a := by fun_prop
          have ha' : a = T ∨ a = -T := sq_eq_sq_iff_eq_or_eq_neg.1 ha
          have T2 : (2 : ℂ) * T ≠ 0 := mul_ne_zero two_ne_zero hT
          refine (c1.eventually_ne ?_).and (c2.eventually_ne ?_)
          · rcases ha' with rfl | rfl
            · intro h; apply T2; linear_combination -h
            · intro h; apply mul_ne_zero T2 n; linear_combination -h
          · rcases ha' with rfl | rfl
            · intro h; apply T2; linear_combination h
            · intro h; apply mul_ne_zero T2 n; linear_combination -h
        filter_upwards [hden _ (hz 0), hden _ (hz 1)] with p ⟨p1, p2⟩ ⟨p3, p4⟩
        unfold H3
        have hD : (2048*T^4*(S T (z 1))^3*(S T (z 0))^3*((-(p + T) + (p - T)*(S T (z 1)))^2*(-(p + T) + (p - T)*(S T (z 0)))^2*((p + T) + (p - T)*(S T (z 1)))^2*((p + T) + (p - T)*(S T (z 0)))^2)) ≠ 0 := by
          simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, hT, n2, n3, p1, p2, p3,
            p4, or_self]
        fun_prop (disch := exact hD)
      · intro a ha
        filter_upwards [near_U hT ha, nhdsWithin_le_nhds (near_x hT ha (hz 0)),
          nhdsWithin_le_nhds (near_x hT ha (hz 1))] with p hp hx0 hx1
        rw [tm3 low.h02, if_pos rfl, Fin.sum_univ_two, fj3 low.h02, fj3 low.h02, Fin.prod_univ_two, eP p z hp hz, zero_add]
        exact id3 hT hp (hz 0) (hz 1) hx0 hx1
    · unfold rhs
      rw [tm3 low.h02, if_pos rfl, Fin.sum_univ_two, fj3 low.h02, fj3 low.h02, Fin.prod_univ_two, eP z0 z hz0 hz, add_zero]
      exact qr3 hT hz0 (hz 0) (hz 1) (hx 0) (hx 1) (hx' 0 1 (by simp))
  · obtain ⟨P, l, hP⟩ := QRstep hT low.toLow h1 h2 h3
    refine ⟨P, l, fun z0 z hz0 hz => ?_, fun z0 z hz0 hz hx _ => hP z0 z hz0 hz hx⟩
    refine EOmain hT low h1 h2 hz0 hz l (fun p => ∑ j, (fj (Vt (T ^ 2) T) g z j (z j) /
      (xc (T ^ 2) p - xc (T ^ 2) (z j)) ^ 2 + ddx (T ^ 2) (fj (Vt (T ^ 2) T) g z j) (z j) /
      (xc (T ^ 2) p - xc (T ^ 2) (z j)))) ?_ ?_
    · intro a ha
      have a0 : a ≠ 0 := by rintro rfl; apply hT; simpa using ha.symm
      filter_upwards [Filter.eventually_all.2 fun i => near_x hT ha (hz i), isOpen_ne.mem_nhds a0] with p hp p0
      have hdx : DifferentiableAt ℂ (xc (T ^ 2)) p := (hasDeriv_xc p0).differentiableAt
      refine DifferentiableAt.fun_sum fun j _ => ?_
      have h7 := sub_ne_zero.2 (hp j)
      have h8 := pow_ne_zero 2 h7
      exact ((differentiableAt_const _).div ((hdx.sub_const _).pow 2) h8).add
        ((differentiableAt_const _).div (hdx.sub_const _) h7)
    · intro a ha
      filter_upwards [near_U hT ha, nhdsWithin_le_nhds (Filter.eventually_all.2 fun i => near_x hT ha (hz i))]
        with p hp hxp
      rw [← hP p z hp hz hxp]
      unfold rhs
      have e : ∑ j, fj (Vt (T ^ 2) T) g z j p / (xc (T ^ 2) p - xc (T ^ 2) (z j)) ^ 2 =
          ∑ j, opD (T ^ 2) (fj (Vt (T ^ 2) T) g z j) p (z j) + ∑ j, (fj (Vt (T ^ 2) T) g z j (z j) /
      (xc (T ^ 2) p - xc (T ^ 2) (z j)) ^ 2 + ddx (T ^ 2) (fj (Vt (T ^ 2) T) g z j) (z j) /
      (xc (T ^ 2) p - xc (T ^ 2) (z j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold opD
        ring
      rw [e]
      ring

/-- the domain of continuity -/
def Dm (t : ℂ) (g n : ℕ) : Set (Fin n → ℂ) :=
  {z | (∀ i, z i ∈ U t) ∧ ∀ i j, i ≠ j → (g, n) = (0, 2) → z i * z j ≠ t}

theorem Dm_open (t : ℂ) (g n : ℕ) : IsOpen (Dm t g n) := by
  have h1 : Dm t g n = (⋂ i, (fun z : Fin n → ℂ => z i) ⁻¹' U t) ∩
      ⋂ i, ⋂ j, {z : Fin n → ℂ | i ≠ j → (g, n) = (0, 2) → z i * z j ≠ t} := by
    ext z; simp [Dm]
  rw [h1]
  refine (isOpen_iInter_of_finite fun i => (U_open t).preimage (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases h : i ≠ j ∧ (g, n) = (0, 2)
  · have : {z : Fin n → ℂ | i ≠ j → (g, n) = (0, 2) → z i * z j ≠ t} = {z | z i * z j ≠ t} := by
      ext z; simp [h.1, h.2]
    rw [this]
    exact isOpen_ne_fun ((continuous_apply i).mul (continuous_apply j)) continuous_const
  · have : {z : Fin n → ℂ | i ≠ j → (g, n) = (0, 2) → z i * z j ≠ t} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun a b => absurd ⟨a, b⟩ h
    rw [this]; exact isOpen_univ

/-- pairwise distinct values of `x` -/
def Gen (t : ℂ) {n : ℕ} (z : Fin n → ℂ) : Prop := ∀ i j, i ≠ j → xc t (z i) ≠ xc t (z j)

theorem ev_ne (c : ℂ) : ∀ᶠ e in nhdsWithin (0 : ℂ) {0}ᶜ, e ≠ c := by
  by_cases h : c = 0
  · subst h; exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm h))

theorem ev_lin {A B : ℂ} (hB : B ≠ 0) : ∀ᶠ e in nhdsWithin (0 : ℂ) {0}ᶜ, A + e * B ≠ 0 := by
  filter_upwards [ev_ne (-A / B)] with e he h
  apply he
  field_simp
  linear_combination h

theorem ev_quad {a b I J t : ℂ} (hI : I ≠ 0) (ht : t ≠ 0) :
    ∀ᶠ e in nhdsWithin (0 : ℂ) {0}ᶜ, (a + e * I) * (b + e * J) - t ≠ 0 := by
  set P : Polynomial ℂ := (Polynomial.C a + Polynomial.X * Polynomial.C I) *
    (Polynomial.C b + Polynomial.X * Polynomial.C J) - Polynomial.C t with hP
  have hev : ∀ e, P.eval e = (a + e * I) * (b + e * J) - t := by intro e; simp [hP]; ring
  have h0 : P ≠ 0 := by
    intro h
    have h1 := hev (-a / I)
    rw [h] at h1
    have h2 : a + -a / I * I = 0 := by field_simp; ring
    rw [h2] at h1
    simp at h1
    exact ht h1
  have h3 : ∀ᶠ e in nhdsWithin (0 : ℂ) {0}ᶜ, ∀ c ∈ P.roots.toFinset, e ≠ c :=
    (Filter.eventually_all_finset _).2 fun c _ => ev_ne c
  filter_upwards [h3] with e he h
  refine he e ?_ rfl
  rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot, hev, h]

theorem closure_eq {t : ℂ} (ht : t ≠ 0) {n : ℕ} {f f' : (Fin n → ℂ) → ℂ} {D : Set (Fin n → ℂ)} (hD : IsOpen D)
    (hDU : ∀ z ∈ D, ∀ i, z i ∈ U t) (hf : ContinuousOn f D) (hf' : ContinuousOn f' D)
    (h : ∀ z, (∀ i, z i ∈ U t) → Gen t z → f z = f' z) {z : Fin n → ℂ} (hz : z ∈ D) : f z = f' z := by
  set γ : ℂ → Fin n → ℂ := fun e i => z i + e * ((i : ℕ) + 1 : ℂ) with hγ
  have hc : Continuous γ := by
    refine continuous_pi fun i => ?_
    simp only [hγ]
    fun_prop
  have h0 : γ 0 = z := by funext i; simp [hγ]
  have ht1 : Filter.Tendsto γ (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds z) := by
    have := hc.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hI : ∀ i : Fin n, ((i : ℕ) + 1 : ℂ) ≠ 0 := fun i => Nat.cast_add_one_ne_zero (i : ℕ)
  have hgen : ∀ᶠ e in nhdsWithin (0 : ℂ) {0}ᶜ, ∀ i j, i ≠ j → (γ e i - γ e j ≠ 0 ∧ γ e i * γ e j - t ≠ 0) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun e h => absurd hij h
    · have hB : (((i : ℕ) + 1 : ℂ) - ((j : ℕ) + 1)) ≠ 0 := by
        intro h
        apply hij
        apply Fin.ext
        have : ((i : ℕ) : ℂ) = ((j : ℕ) : ℂ) := by linear_combination h
        exact_mod_cast this
      filter_upwards [ev_lin (A := z i - z j) hB, ev_quad (a := z i) (b := z j) (J := ((j : ℕ) + 1 : ℂ)) (hI i) ht]
        with e h1 h2 _
      refine ⟨fun h => h1 ?_, h2⟩
      simp only [hγ] at h
      linear_combination h
  have hDe : ∀ᶠ e in nhdsWithin (0 : ℂ) {0}ᶜ, γ e ∈ D := ht1.eventually (hD.mem_nhds hz)
  have t1 : Filter.Tendsto (fun e => f (γ e)) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (f z)) :=
    ((hf.continuousAt (hD.mem_nhds hz)).tendsto).comp ht1
  have t2 : Filter.Tendsto (fun e => f' (γ e)) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds (f' z)) :=
    ((hf'.continuousAt (hD.mem_nhds hz)).tendsto).comp ht1
  refine tendsto_nhds_unique t1 (t2.congr' ?_)
  filter_upwards [hgen, hDe] with e h1 h2
  have hU := hDU _ h2
  refine (h _ hU fun i j hij hx => ?_).symm
  obtain ⟨h3, h4⟩ := h1 i j hij
  have a0 := (hU i).1
  have b0 := (hU j).1
  generalize γ e i = a at *
  generalize γ e j = b at *
  unfold xc at hx
  have : (a - b) * (a * b - t) = 0 := by
    field_simp at hx
    linear_combination hx
  rcases mul_eq_zero.1 this with h | h
  · exact h3 h
  · exact h4 h

theorem S_cont {T : ℂ} {n : ℕ} (i : Fin n) :
    ContinuousOn (fun z : Fin n → ℂ => S T (z i)) {z | ∀ i, z i ∈ U (T ^ 2)} := by
  unfold S
  exact ((continuous_apply i).continuousOn.add continuousOn_const).div
    ((continuous_apply i).continuousOn.sub continuousOn_const) fun z hz => (U_ne (hz i)).2.1

theorem Gd.cont {T : ℂ} {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Gd T f) :
    ContinuousOn f {z | ∀ i, z i ∈ U (T ^ 2)} := by
  obtain ⟨P, l, hP⟩ := hf
  refine ContinuousOn.congr ?_ hP
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_finsetProd _ fun i _ => ?_
    unfold pref
    exact ((((S_cont i).pow 2).sub continuousOn_const).pow 2).div (S_cont i) fun z hz => S_ne (hz i)
  · clear hP
    induction l with
    | mono c k =>
      refine continuousOn_const.mul ?_
      have e : Set.EqOn (fun z : Fin n → ℂ => ((∏ i, (SU T (z i)) ^ (2 * k i) : ℂˣ) : ℂ))
          (fun z => ∏ i, S T (z i) ^ (2 * k i)) {z | ∀ i, z i ∈ U (T ^ 2)} := by
        intro z hz
        simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
        exact Finset.prod_congr rfl fun i _ => by rw [SU_coe (hz i)]
      refine ContinuousOn.congr ?_ e
      exact continuousOn_finsetProd _ fun i _ => (S_cont i).zpow₀ _ fun z hz => Or.inl (S_ne (hz i))
    | add _ _ h1 h2 => exact h1.add h2

theorem Vt_reg {T : ℂ} (hT : T ≠ 0) : Regular (T ^ 2) (Vt (T ^ 2) T) := by
  refine ⟨fun g n hgn => ?_, ?_⟩
  · rcases n with _ | n
    · exact (continuous_of_const fun a b => by rw [Subsingleton.elim a b]).continuousOn
    · by_cases h1 : (g, n) = (0, 0)
      · rw [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have : Vt (T ^ 2) T 0 1 = fun z => T ^ 2 / z 0 := by funext z; rw [Vt]
        rw [this]
        exact continuousOn_const.div (continuous_apply 0).continuousOn fun z hz => (hz 0).1
      · have h2 : (g, n) ≠ (0, 1) := fun h => hgn (by rw [Prod.mk.injEq] at h ⊢; omega)
        exact (step hT _ g n le_rfl h1 h2).1.cont
  · have : Vt (T ^ 2) T 0 2 = fun z => W02 (T ^ 2) (z 0) (z 1) := by funext z; rw [Vt]
    rw [this]
    unfold W02
    have c0 : Continuous fun z : Fin 2 → ℂ => z 0 := continuous_apply 0
    have c1 : Continuous fun z : Fin 2 → ℂ => z 1 := continuous_apply 1
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hz.2)) (sub_ne_zero.2 (hz.1 0).2))
      (sub_ne_zero.2 (hz.1 1).2)

theorem reg_Dm {t : ℂ} {W : Fam} (h : Regular t W) (g n : ℕ) : ContinuousOn (W g n) (Dm t g n) := by
  by_cases h2 : (g, n) = (0, 2)
  · rw [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact h.2.mono fun z hz => ⟨hz.1, hz.2 0 1 (by simp) rfl⟩
  · exact (h.1 g n h2).mono fun z hz => hz.1

theorem rhs_congr {t : ℂ} {W V : Fam} {g n : ℕ}
    (hag : ∀ g' m, 2 * g' + m < 2 * g + n → ∀ (p : ℂ) (u : Fin m → ℂ), p ∈ U t → (∀ i, u i ∈ U t) →
      (∀ i, xc t p ≠ xc t (u i)) → Gen t u → W g' (m + 1) (Fin.cons p u) = V g' (m + 1) (Fin.cons p u))
    {z0 : ℂ} {z : Fin n → ℂ} (hz0 : z0 ∈ U t) (hz : ∀ i, z i ∈ U t) (hx : ∀ i, xc t z0 ≠ xc t (z i)) (hx' : Gen t z)
    (hd : g ≠ 0 → W (g - 1) (n + 2) (Fin.cons z0 (Fin.cons z0 z)) = V (g - 1) (n + 2) (Fin.cons z0 (Fin.cons z0 z))) :
    rhs t W g z0 z = rhs t V g z0 z := by
  have gsub : ∀ J : Finset (Fin n), Gen t (sub z J) := fun J i j hij =>
    hx' _ _ fun h => hij ((J.orderEmbOfFin rfl).injective h)
  unfold rhs
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hc := compl_card ({j} : Finset (Fin n))
      rw [Finset.card_singleton] at hc
      have hl : 2 * g + ({j}ᶜ : Finset (Fin n)).card < 2 * g + n := by omega
      refine opD_congr (hag g _ hl z0 _ hz0 (sub_U hz _) (fun i => hx _) (gsub _)) ?_
      have h1 : ∀ i, ∀ᶠ a in nhds (z j), xc t a ≠ xc t (sub z {j}ᶜ i) := by
        intro i
        obtain ⟨k, hk, h⟩ := sub_mem' z _ i
        rw [h]
        refine (hasDeriv_xc (hz j).1).continuousAt.eventually_ne (hx' j k ?_)
        rintro rfl
        simp at hk
      filter_upwards [(U_open t).mem_nhds (hz j), Filter.eventually_all.2 h1] with a ha ha'
      exact hag g _ hl a _ ha (sub_U hz _) ha' (gsub _)
    · by_cases hg : g = 0
      · simp [hg]
      · rw [if_neg hg, if_neg hg, hd hg]
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun J _ => ?_
    unfold tm
    split_ifs with h
    · rfl
    · have hc := compl_card J
      have hq := q.2
      have hJ0 : J.card = 0 ↔ J = ∅ := Finset.card_eq_zero
      have hJ0' : Jᶜ.card = 0 ↔ Jᶜ = ∅ := Finset.card_eq_zero
      rw [← hJ0, ← hJ0'] at h
      rw [hag q _ (by omega) z0 _ hz0 (sub_U hz _) (fun i => hx _) (gsub _),
        hag (g - q) _ (by omega) z0 _ hz0 (sub_U hz _) (fun i => hx _) (gsub _)]

theorem gen_cons {t : ℂ} {n : ℕ} {z0 : ℂ} {z : Fin n → ℂ} (hx : ∀ i, xc t z0 ≠ xc t (z i)) (hx' : Gen t z) :
    Gen t (Fin.cons z0 z : Fin (n + 1) → ℂ) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h; exact absurd rfl h
  · intro _; exact hx j
  · intro _; exact (hx i).symm
  · intro h; exact hx' i j fun h' => h (by rw [h'])

theorem diag_Dm {t : ℂ} {g n : ℕ} {z0 : ℂ} {z : Fin n → ℂ} (hz0 : z0 ∈ U t) (hz : ∀ i, z i ∈ U t) :
    (Fin.cons z0 (Fin.cons z0 z) : Fin (n + 2) → ℂ) ∈ Dm t g (n + 2) := by
  refine ⟨cons_U hz0 (cons_U hz0 hz), fun i j _ h => ?_⟩
  rw [Prod.mk.injEq] at h
  obtain ⟨-, h⟩ := h
  obtain rfl : n = 0 := by omega
  have e : ∀ i, (Fin.cons z0 (Fin.cons z0 z) : Fin (0 + 2) → ℂ) i = z0 := by
    intro i
    refine Fin.cases rfl (fun i => ?_) i
    exact Fin.cases rfl (fun i => i.elim0) i
  rw [e, e, ← sq]
  exact hz0.2

theorem lhs_eq {t : ℂ} {z0 : ℂ} (hz0 : z0 ∈ U t) : xc t z0 - 2 * (t / z0) = z0 - t / z0 := by
  unfold xc; ring

theorem one_eta (z : Fin 1 → ℂ) : z = ![z 0] := by
  funext i; rw [Subsingleton.elim i 0]; rfl

/-- agreement everywhere implies the recursion -/
theorem quad_of_agree {T : ℂ} (hT : T ≠ 0) {W : Fam}
    (h : ∀ g n, ∀ z ∈ Dm (T ^ 2) g (n + 1), W g (n + 1) z = Vt (T ^ 2) T g (n + 1) z) : QuadRec (T ^ 2) W := by
  have hgen : ∀ g n (z : Fin (n + 1) → ℂ), (∀ i, z i ∈ U (T ^ 2)) → Gen (T ^ 2) z → z ∈ Dm (T ^ 2) g (n + 1) :=
    fun g n z hz hx => ⟨hz, fun i j hij _ h' => (xc_ne (hz i) (hz j) (hx i j hij)).2 (by rw [h', sub_self])⟩
  have h01 : ∀ z ∈ U (T ^ 2), W 0 1 ![z] = T ^ 2 / z := by
    intro z hz
    rw [h 0 0 ![z] (hgen 0 0 _ (fun i => by
        obtain rfl : i = 0 := Fin.ext (by omega)
        exact hz) (fun i j hij => absurd (Fin.ext (by omega)) hij)), Vt]
    rfl
  refine ⟨h01, fun g n z0 z h1 hz0 hz hx hx' => ?_⟩
  rw [h01 z0 hz0, lhs_eq hz0, h g n _ (hgen g n _ (cons_U hz0 hz) (gen_cons hx hx'))]
  have e : rhs (T ^ 2) W g z0 z = rhs (T ^ 2) (Vt (T ^ 2) T) g z0 z := by
    refine rhs_congr (fun g' m _ p u hp hu hxp hgu => h g' m _ (hgen g' m _ (cons_U hp hu) (gen_cons hxp hgu)))
      hz0 hz hx hx' (fun _ => h _ _ _ (diag_Dm hz0 hz))
  refine Eq.trans ?_ e.symm
  by_cases h2 : (g, n) = (0, 1)
  · rw [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have e1 : Vt (T ^ 2) T 0 (1 + 1) (Fin.cons z0 z) = W02 (T ^ 2) z0 (z 0) := rfl
    have e2 : fj (Vt (T ^ 2) T) 0 z 0 = fun a => T ^ 2 / a := by
      funext a
      have hc := compl_card ({0} : Finset (Fin 1))
      rw [Finset.card_singleton] at hc
      have key : ∀ (m : ℕ) (_ : m = 0) (u : Fin m → ℂ), Vt (T ^ 2) T 0 (m + 1) (Fin.cons a u) = T ^ 2 / a := by
        intro m hm u; subst hm; rw [Vt]; rfl
      exact key _ (by omega) _
    have e3 : ∀ (q : Fin (0 + 1)) (J : Finset (Fin 1)), tm (Vt (T ^ 2) T) 0 z z0 q J = 0 := by
      intro q J
      have hc := compl_card J
      have hJ0 : J.card = 0 ↔ J = ∅ := Finset.card_eq_zero
      have hJ0' : Jᶜ.card = 0 ↔ Jᶜ = ∅ := Finset.card_eq_zero
      rw [tm, if_pos]
      rw [← hJ0, ← hJ0']
      omega
    unfold rhs
    simp only [e3, Finset.sum_const_zero, if_true, add_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    rw [e1, e2, qr2 hz0 (hz 0) (hx 0)]
  · exact (step hT _ g n le_rfl h1 h2).2 z0 z hz0 hz hx hx'

theorem agree_of_gen {T : ℂ} (hT : T ≠ 0) {W : Fam} (hW : Regular (T ^ 2) W) {g n : ℕ}
    (h : ∀ z : Fin (n + 1) → ℂ, (∀ i, z i ∈ U (T ^ 2)) → Gen (T ^ 2) z → W g (n + 1) z = Vt (T ^ 2) T g (n + 1) z) :
    ∀ z ∈ Dm (T ^ 2) g (n + 1), W g (n + 1) z = Vt (T ^ 2) T g (n + 1) z := fun z hz =>
  closure_eq (pow_ne_zero 2 hT) (Dm_open _ _ _) (fun _ h => h.1) (reg_Dm hW _ _) (reg_Dm (Vt_reg hT) _ _) h hz

theorem gen_of_quad {T : ℂ} (hT : T ≠ 0) {W : Fam} (hW : Regular (T ^ 2) W) (hQ : QuadRec (T ^ 2) W) (N : ℕ) :
    ∀ g n, 2 * g + n ≤ N → ∀ z : Fin (n + 1) → ℂ, (∀ i, z i ∈ U (T ^ 2)) → Gen (T ^ 2) z →
      W g (n + 1) z = Vt (T ^ 2) T g (n + 1) z := by
  have hV := quad_of_agree hT (W := Vt (T ^ 2) T) (fun _ _ _ _ => rfl)
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g n hN z hz hx
  by_cases h1 : (g, n) = (0, 0)
  · rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [one_eta z]
    exact (hQ.1 _ (hz 0)).trans (hV.1 _ (hz 0)).symm
  · have low : ∀ g' m, 2 * g' + m < 2 * g + n → ∀ z ∈ Dm (T ^ 2) g' (m + 1),
        W g' (m + 1) z = Vt (T ^ 2) T g' (m + 1) z := fun g' m hl =>
      agree_of_gen hT hW (ih (2 * g' + m) (by omega) g' m le_rfl)
    have hz0 : z 0 ∈ U (T ^ 2) := hz 0
    have hzt : ∀ i, Fin.tail z i ∈ U (T ^ 2) := fun i => hz i.succ
    have hx0 : ∀ i, xc (T ^ 2) (z 0) ≠ xc (T ^ 2) (Fin.tail z i) := fun i => hx 0 i.succ (Fin.succ_ne_zero i).symm
    have hxt : Gen (T ^ 2) (Fin.tail z) := fun i j hij => hx i.succ j.succ fun h => hij (Fin.succ_injective _ h)
    have q1 := hQ.2 g n (z 0) (Fin.tail z) h1 hz0 hzt hx0 hxt
    have q2 := hV.2 g n (z 0) (Fin.tail z) h1 hz0 hzt hx0 hxt
    have e : rhs (T ^ 2) W g (z 0) (Fin.tail z) = rhs (T ^ 2) (Vt (T ^ 2) T) g (z 0) (Fin.tail z) := by
      refine rhs_congr (fun g' m hl p u hp hu hxp hgu => low g' m hl _ ⟨cons_U hp hu, fun i j hij _ h' =>
        (xc_ne (cons_U hp hu i) (cons_U hp hu j) (gen_cons hxp hgu i j hij)).2 (by rw [h', sub_self])⟩)
        hz0 hzt hx0 hxt (fun hg => low (g - 1) (n + 1) (by omega) _ (diag_Dm hz0 hzt))
    have q3 := q1.trans (e.trans q2.symm)
    rw [hQ.1 _ hz0, hV.1 _ hz0, lhs_eq hz0, Fin.cons_self_tail] at q3
    refine mul_left_cancel₀ ?_ q3
    rw [y_S hT hz0]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hT) (S_ne hz0)) (S_sq hT hz0)

theorem shift_id {t a b : ℂ} (ha : a ∈ U t) (hb : b ∈ U t) (h : xc t a ≠ xc t b) :
    (1 / (xc t a - xc t b) ^ 2 + W02 t a b) * (deriv (xc t) a * deriv (xc t) b) = 1 / (a - b) ^ 2 := by
  obtain ⟨e1, e2⟩ := xc_ne ha hb h
  rw [deriv_xc ha.1, deriv_xc hb.1]
  have p0 := ha.1
  have c0 := hb.1
  have p1 := sub_ne_zero.2 ha.2
  have c1 := sub_ne_zero.2 hb.2
  have e3 : xc t a - xc t b = (a - b) * (a * b - t) / (a * b) := by
    unfold xc; field_simp; ring
  rw [e3]
  unfold W02
  field_simp
  ring

/-- at generic points, the relation with the invariants is equality with the solution -/
theorem shifted_iff {t T : ℂ} (W : Fam) (g n : ℕ) (z : Fin (n + 1) → ℂ) (hz : ∀ i, z i ∈ U t) (hx : Gen t z) :
    shifted t W g (n + 1) z * ∏ i, deriv (xc t) (z i) = omegaEO t T g (n + 1) z ↔
      W g (n + 1) z = Vt t T g (n + 1) z := by
  have hp := prod_ne hz
  by_cases h1 : (g, n) = (0, 0)
  · rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have e1 : shifted t W 0 (0 + 1) z = -xc t (z 0) / 2 + W 0 1 z := rfl
    have e2 : omegaEO t T 0 (0 + 1) z = yc t (z 0) * deriv (xc t) (z 0) := by rw [omegaEO]
    have e3 : Vt t T 0 (0 + 1) z = t / z 0 := rfl
    have e4 : ∏ i, deriv (xc t) (z i) = deriv (xc t) (z 0) := by simp
    rw [e1, e2, e3, e4, mul_left_inj' (deriv_xc_ne (hz 0))]
    unfold xc yc
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · by_cases h2 : (g, n) = (0, 1)
    · rw [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have e1 : shifted t W 0 (1 + 1) z = 1 / (xc t (z 0) - xc t (z 1)) ^ 2 + W 0 2 z := rfl
      have e3 : Vt t T 0 (1 + 1) z = W02 t (z 0) (z 1) := rfl
      have e4 : ∏ i, deriv (xc t) (z i) = deriv (xc t) (z 0) * deriv (xc t) (z 1) := Fin.prod_univ_two _
      have e5 := shift_id (hz 0) (hz 1) (hx 0 1 (by simp))
      rw [e4] at hp
      rw [e1, e3, e4, om02, ← e5, mul_left_inj' hp, add_right_inj]
    · have e1 : shifted t W g (n + 1) z = W g (n + 1) z := by
        rw [shifted]
        · intro _ hg hn _; exact h1 (by rw [Prod.mk.injEq]; exact ⟨hg, by omega⟩)
        · intro _ hg hn _; exact h2 (by rw [Prod.mk.injEq]; exact ⟨hg, by omega⟩)
      rw [e1, Vt_eq h1 h2, eq_div_iff hp]


end OMAP

open OMAP in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_10498_c2.main := by
  rintro t T ht rfl
  have hT : T ≠ 0 := by rintro rfl; apply ht; simp
  refine ⟨⟨Vt (T ^ 2) T, Vt_reg hT, quad_of_agree hT fun _ _ _ _ => rfl⟩, fun W hW => ⟨fun hQ g n z hz hx => ?_, fun h => ?_⟩⟩
  · exact (shifted_iff W g n z hz hx).2 (gen_of_quad hT hW hQ _ g n le_rfl z hz hx)
  · exact quad_of_agree hT fun g n => agree_of_gen hT hW fun z hz hx => (shifted_iff W g n z hz hx).1 (h g n z hz hx)
